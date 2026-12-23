"""Check the proof inventory and optionally rebuild and replay it. Python 3.14 or later."""
import argparse
import ctypes
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
ABC = ROOT / 'abc-lean'
PIN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
TOOLS = {
    'lean': 'f567cc855e5f8006f65076bc813711d581edbae54f1d1d138462e7114351b532',
    'leanexport': '9e5cbe27d714a7c16dc3e35881a6a66c871ec4339c1bb15f640f8998aa0ddcc5',
    'nanoda_bin': 'a76bed8bc1091842ea7f85996464687ca3945edc6f8194237bf6963503d2d31b',
    'con-leche': '5dc6d10f2608e217464b92fbcf823dbff3fc82f80f2610654da5d0b5f58e8538'}
AGGREGATE = '363d54c52d97d4862ef130b874519053f6f5da4095f1b825bf6d9cd8063ebee5'
ST = 'Theorems.Subspace'
ABC_FLAGS = ['-DautoImplicit=false', '-DmaxSynthPendingDepth=3', '-Dlinter.concreteInstances=false']
EFFECTIVE = 'Theorems.schmidt_subspace_effective'
GOALS = ['End92.ordinary_rotation92', 'End92.ordinary_first_hits92', 'End92.certified_target92']
REQUIRED = [EFFECTIVE, 'End92.rotation92_of_effective', 'End92.V12.target_iff_direct']
ALLOWED = ['propext', 'Classical.choice', 'Quot.sound']


def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def inventory():
    checks = ROOT / 'SHA256SUMS.txt'
    got = {p.relative_to(ROOT).as_posix(): sha(p) for p in ROOT.rglob('*')
           if p.is_file() and p != checks}
    expected = checks.read_text(encoding='utf8').splitlines()
    need([h+'  '+n for n, h in sorted(got.items())] == expected, 'missing, changed or extra file')
    need(len(got) == 681, 'inventory length')
    print('Checked', len(got), 'payload files. SHA256SUMS.txt', sha(checks))
    modules, deps, order, headers, visiting = {}, {}, [], {}, set()
    for directory, size in ((ABC / 'src', 604), (ROOT / 'proof', 67)):
        files = sorted(directory.rglob('*.lean'))
        need(len(files) == size, directory)
        for p in files:
            m = '.'.join(p.relative_to(directory).with_suffix('').parts)
            need(m not in modules and all(x.isidentifier() for x in m.split('.')), m)
            modules[m] = (directory, p)
    for m, (directory, p) in modules.items():
        text = p.read_text(encoding='utf-8-sig')
        headers[m] = re.findall(r'^(?:(?:public|meta|private|all) )*import (\S+)', text, re.M)
        need(all(x in modules or x.split('.')[0] in ('Mathlib', 'Init') for x in headers[m]), m)
        deps[m] = [x for x in headers[m] if x in modules]
        if directory == ROOT / 'proof':
            need(not re.search(r'\b(?:sorry|admit|native_decide|axiom|unsafe|sorryAx|implemented_by|run_tac)\b', text), m)
    def visit(m):
        if m in order:
            return
        need(m not in visiting, 'circular import')
        visiting.add(m)
        for x in deps[m]:
            visit(x)
        order.append(m)
        visiting.remove(m)
    for m in ('Theorems.Bridge.Northcott', ST, 'V12Edges', 'Rotation92'):
        visit(m)
    need(order.index(ST) == 603 and set(order) == set(modules), 'import closure')
    print('Proof inventory', len(order), 'modules including 604 arithmetic modules and V12Edges')
    return [(m, *modules[m], deps[m], headers[m]) for m in order]


def environment(base, strict, kernels):
    bindir = base / 'lean-4.36.0' / 'bin'
    mathlib = base / 'mathlib4'
    tools = {}
    for name, pin in TOOLS.items():
        if not kernels and name != 'lean':
            continue
        p = bindir / (name + ('.exe' if os.name == 'nt' else ''))
        actual = sha(p)
        print('Tool', name, actual)
        need(not strict or actual == pin, 'Windows binary pin for '+name)
        tools[name] = str(p)
    version = subprocess.check_output([tools['lean'], '--version']).decode().strip()
    print(version)
    need(PIN in version and '4.36.0' in version, 'Lean commit')
    packages = json.loads((ABC / 'lake-manifest.json').read_bytes())['packages']
    libs = []
    need(len(packages) == 9 and packages[0]['name'] == 'mathlib', 'package inventory')
    for pkg in packages:
        name = pkg['name']
        directory = mathlib if name == 'mathlib' else mathlib / '.lake/packages' / name
        git = ['git', '--no-optional-locks', '-C', str(directory)]
        rev = subprocess.check_output([*git, 'rev-parse', 'HEAD']).decode().strip()
        need(rev == pkg['rev'], name+' revision')
        need(not subprocess.check_output([*git, 'status', '--short', '--untracked-files=no']),
             name+' has tracked changes')
        print('Package', name, rev)
        lib = directory / '.lake/build/lib/lean'
        need(name == 'Cli' or lib.is_dir(), name+' library directory')
        libs.append(lib)
    aggregate = sha(libs[0] / 'Mathlib.olean')
    need(not strict or aggregate == AGGREGATE, 'Windows Mathlib aggregate object')
    print('Mathlib.olean', aggregate, 'Windows pins enforced', strict, flush=True)
    return tools, libs


def free_mib():
    if os.name != 'nt':
        return None
    mem = ctypes.create_string_buffer(64)
    mem[0] = 64
    need(ctypes.windll.kernel32.GlobalMemoryStatusEx(mem), 'memory status')
    fields = struct.unpack('II7Q', mem.raw)
    return fields[3] >> 20, fields[5] >> 20


def capacity():
    while (room := free_mib()) and (room[0] < 5500 or room[1] < 9550):
        print('Waiting for available RAM and commit headroom in MiB', room, flush=True)
        time.sleep(20)


def run(stage, order, tools, libs, args):
    need(stage != ROOT and ROOT not in stage.parents and stage != args.base and
         args.base not in stage.parents, 'use a separate working directory')
    stage.mkdir(parents=True, exist_ok=True)
    logs, objects = stage / 'logs', stage / 'objects'
    settings = dict(inventory=sha(ROOT / 'SHA256SUMS.txt'), tools={n: sha(Path(t)) for n, t in tools.items()},
                    mathlib=sha(libs[0] / 'Mathlib.olean'), headers=args.headers)
    context = stage / 'run.json'
    if args.resume:
        need(settings == json.loads(context.read_bytes()), 'different run settings')
    else:
        need(not any(stage.iterdir()), 'start from an empty stage')
        context.write_text(json.dumps(settings, indent=2)+'\n', encoding='utf8')
    for d in (logs, objects):
        d.mkdir(exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [objects, *libs])),
               LEAN_ABORT_ON_PANIC='1', LEAN_NUM_THREADS='1', RAYON_NUM_THREADS='1',
               PATH=str(Path(tools['lean']).parent)+os.pathsep+os.environ['PATH'])
    results = {}
    start = time.monotonic()
    snap = stage / 'mathlib.snap'
    for i, (m, directory, p, deps, headers) in enumerate(order, 1):
        local = directory == ROOT / 'proof'
        rel = p.relative_to(directory)
        out = objects / rel.with_suffix('.olean')
        out.parent.mkdir(parents=True, exist_ok=True)
        flags = ['-j1' if local else '-j5', '-DwarningAsError=true']
        if not local:
            flags.extend(ABC_FLAGS)
        mode = 'ordinary'
        if args.headers and not local and headers == ['Mathlib']:
            mode = 'save' if i == 1 else 'load'
        log, receipt = logs / (m+'.txt'), logs / (m+'.json')
        record = dict(name=m, flags=flags, mode=mode, source=sha(p),
                      dependencies={name: results[name] for name in deps})
        if args.resume and receipt.exists():
            record.update(object=sha(out), diagnostics=sha(log))
            need(record == json.loads(receipt.read_bytes()), 'changed module '+m)
        else:
            need(not receipt.exists(), 'unexpected receipt '+m)
            capacity()
            cmd = [tools['lean'], *flags]
            if mode == 'save':
                cmd.append('--incr-header-save='+str(snap))
            if mode == 'load':
                need(snap.is_file(), 'missing header snapshot')
                cmd.append('--incr-load='+str(snap))
            with log.open('wb') as f:
                proc = subprocess.run([*cmd, '-o', str(out), str(rel)], cwd=directory,
                                      env=env, stdout=f, stderr=subprocess.STDOUT)
            text = log.read_text(encoding='utf8', errors='replace')
            if proc.returncode or not out.exists() or re.search(r'\bsorry\b|error:|warning:', text):
                print(text, flush=True)
                raise RuntimeError('failed module '+m)
            record.update(object=sha(out), diagnostics=sha(log))
            receipt.write_text(json.dumps(record, sort_keys=True)+'\n', encoding='utf8')
        results[m] = record['object']
        print(f'{i}/{len(order)} {time.monotonic()-start:.1f}s {m} {mode}', flush=True)

    # Match the imported number field theorem independently of its use in the application.
    capacity()
    probe = subprocess.run([tools['lean'], '-j2', '-DwarningAsError=true', *ABC_FLAGS, 'VerifyST.lean'],
                           cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (logs / 'VerifyST.txt').write_bytes(probe.stdout)
    print(probe.stdout.decode('utf8'), flush=True)
    probe.check_returncode()
    reports = {'VerifyST': [EFFECTIVE], 'Rotation92': [*GOALS, EFFECTIVE],
               'Integration92': [REQUIRED[1]], 'V12Target': [REQUIRED[2]],
               'V12Edges': ['End92.V12.standard_phases', 'End92.V12.no_bound_without_least']}
    for module, declarations in reports.items():
        text = (logs / (module+'.txt')).read_text(encoding='utf8')
        for name in declarations:
            need(f"'{name}' depends on axioms: [{', '.join(ALLOWED)}]" in text.splitlines(), name)
        if module != 'VerifyST':
            print(text, flush=True)
    summaries = []
    for m, directory, p, deps, headers in order:
        record = json.loads((logs / (m+'.json')).read_bytes())
        out = objects / p.relative_to(directory).with_suffix('.olean')
        need(record['object'] == results[m] == sha(out) and record['source'] == sha(p) and
             record['diagnostics'] == sha(logs / (m+'.txt')) and
             record['dependencies'] == {dep: results[dep] for dep in deps}, 'digest chain '+m)
        summaries.append(' '.join([m, record['source'], record['object'], record['mode']]))
    summary = stage / 'modules.txt'
    summary.write_bytes(('\n'.join(summaries)+'\n').encode())
    print('PASS build, statement probe, module digest chain and axiom reports',
          len(results), 'modules. modules.txt SHA256', sha(summary), flush=True)
    if not args.lean_only:
        sys.path.insert(0, str(ROOT))
        from replay import replay
        replay(stage, tools, env, results['Rotation92'], args.resume)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--base', type=Path, help='pinned tools and installed libraries')
    cli.add_argument('--stage', type=Path, help='build into a fresh working directory')
    cli.add_argument('--windows-pins', action='store_true', help='also require reference Windows binary hashes')
    cli.add_argument('--headers', action='store_true', help='reuse one Lean Mathlib-only header snapshot')
    cli.add_argument('--lean-only', action='store_true', help='omit export and both independent checkers')
    cli.add_argument('--resume', action='store_true', help='reuse only this trusted interrupted stage')
    args = cli.parse_args()
    order = inventory()
    if args.base is None:
        need(not any(vars(args).values()), 'provide --base')
        return
    args.base = args.base.resolve(strict=True)
    tools, libs = environment(args.base, args.windows_pins, not args.lean_only)
    if args.stage:
        run(args.stage.resolve(), order, tools, libs, args)


if __name__ == '__main__':
    main()
