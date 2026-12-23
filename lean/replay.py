"""Export three roots, inspect dependency records and run two independent kernels."""
import collections
import hashlib
import json
import re
import shutil
import subprocess
import time
from compression import zstd
from pathlib import Path
from threading import Event, Thread
from verify import PIN, ALLOWED, GOALS, REQUIRED, free_mib, capacity


def require(c,message):
    if not c:raise RuntimeError(message)


def hashfile(p):
    with open(p,'rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()


def write_json(p,x):
    Path(p).write_text(json.dumps(x,indent=2)+'\n',encoding='utf8')


def watch(proc,done):
    """Constrain only our own child on sustained critical memory pressure."""
    strikes=0
    while not done.wait(2):
        room = free_mib()
        if room is None: return
        free,commit=room
        strikes=(strikes+1 if free<1900 or commit<1200 else 0)
        if strikes>=4 and proc.poll() is None:
            print('Memory pressure. Stopping own replay child',proc.pid,flush=True)
            proc.terminate()
            break


def export(modules,goals,env,p,binary):
    print('leanexport',*modules,'--',*goals,flush=True)
    raw=hashlib.sha256()
    size=0
    started=time.monotonic()
    with subprocess.Popen([binary,*modules,'--',*goals],env=env,stdout=subprocess.PIPE) as proc:
        end=Event()
        Thread(target=watch,args=(proc,end),daemon=True).start()
        try:
            with zstd.open(p,'wb',level=1) as dest:
                while b:=proc.stdout.read(1024*1024):
                    raw.update(b)
                    size+=len(b)
                    dest.write(b)
                    if size%(512*1024*1024)==0:
                        print('export MiB',size>>20,'headroom MiB',free_mib(),flush=True)
                        require(shutil.disk_usage(p.parent).free>2*1024**3,'disk headroom')
            require(proc.wait()==0,'export failed')
        finally:
            end.set()
            if proc.poll() is None:proc.terminate()
    print('Exported',size,'bytes, SHA256',raw.hexdigest(),'compressed',p.stat().st_size,
          'seconds',round(time.monotonic()-started,2),flush=True)
    return raw.hexdigest()


def inspect(p,targets):
    want={tuple(n.split('.')) for n in targets}
    axes={tuple(n.split('.')) for n in ALLOWED}
    prefixes={r[:i] for r in want|axes for i in range(len(r)+1)}
    names={0:()}
    got={}
    axioms=[]
    recent = collections.deque(maxlen=120)
    nodes = {}
    declarations = {}
    with zstd.open(p,'rb') as f:
        meta=json.loads(next(f))['meta']
        print('Metadata',meta)
        require(meta['format']['version']=='3.1.0' and meta['lean']['githash']==PIN,'version pin')
        for line in f:
            recent.append(line)
            if line.startswith(b'{"in":'):
                rec=json.loads(line)
                if 'str' not in rec:continue
                n=rec['str']
                if n['pre'] in names:
                    path=names[n['pre']]+(n['str'],)
                    if path in prefixes:names[rec['in']]=path
            elif line.startswith(b'{"axiom":'):
                a=json.loads(line)['axiom']
                require(not a['isUnsafe'],'unsafe axiom')
                n='.'.join(names.get(a['name'],()))
                require(n in ALLOWED,'unexpected axiom '+str(a))
                axioms.append(n)
            elif line.startswith(b'{"thm":'):
                t=json.loads(line)['thm']
                path=names.get(t['name'])
                if path in want:
                    require(path not in got,'duplicate root '+str(path))
                    require(isinstance(t['value'],int),'theorem without proof '+str(t))
                    got[path]=(t['type'],t['value'])
                    declarations['.'.join(path)] = t
                    if '.'.join(path) == GOALS[0]:
                        for row in recent:
                            rec = json.loads(row)
                            if 'ie' in rec:
                                nodes[rec['ie']] = rec
    require(set(got)==want,'missing theorems '+str(want-set(got)))
    term = declarations[GOALS[0]]['value']
    arity = 0
    while 'lam' in nodes[term]:
        term = nodes[term]['lam']['body']
        arity += 1
    args = []
    while 'app' in nodes[term]:
        args.append(nodes[term]['app']['arg'])
        term = nodes[term]['app']['fn']
    args.reverse()
    require(arity == 12 and len(args) == 13, 'proof arity')
    require(nodes[term]['const']['name'] == declarations[REQUIRED[1]]['name'], 'conditional theorem')
    require(nodes[args[0]]['const']['name'] == declarations[REQUIRED[0]]['name'], 'effective theorem')
    print('PASS direct application with 12 binders and 13 arguments including',REQUIRED[0])
    print('Theorem type and value indices', {'.'.join(k):v for k,v in got.items()})
    require(sorted(axioms)==sorted(ALLOWED),'axiom set')
    print('Export axiom records',sorted(axioms),flush=True)


def independent(p,sha,targets,env,binary):
    config=dict(use_stdin=True,permitted_axioms=ALLOWED,unpermitted_axiom_hard_error=True,
                num_threads=1,nat_extension=True,string_extension=True,pp_declars=targets,
                pp_to_stdout=True,pp_options=dict(proofs=False),print_success_message=True)
    cfg=p.parent/'strict.json'
    write_json(cfg,config)
    digest=hashlib.sha256()
    started=time.monotonic()
    text=p.parent/'nanoda.out'
    with text.open('wb') as outf, subprocess.Popen([binary,str(cfg)],env=env,stdin=subprocess.PIPE,
          stdout=outf,stderr=subprocess.STDOUT) as proc:
        end=Event()
        Thread(target=watch,args=(proc,end),daemon=True).start()
        try:
            try:
                with zstd.open(p,'rb') as f, proc.stdin as dest:
                    while b:=f.read(1024*1024):
                        dest.write(b)
                        digest.update(b)
            except BrokenPipeError:
                pass
            code=proc.wait()
        finally:
            end.set()
            if proc.poll() is None:proc.terminate()
    result=text.read_text(encoding='utf8',errors='replace')
    print(result,flush=True)
    require(code==0,'nanoda failed '+str(code))
    require(digest.hexdigest()==sha,'checker input digest')
    require(re.search(r'Checked [1-9][0-9]* declarations with no errors',result),'no checker success')
    for name in targets:
        require(re.search(r'(?m)^theorem\s+'+re.escape(name)+r'(?=\s|[.:])',result),
                'missing checker output '+name)
    print('Independent replay seconds',round(time.monotonic()-started,2),flush=True)


def replay(stage, tools, env, root_hash, resume):
    p = stage / 'Rotation92.ndjson.zst'
    receipt = stage / 'export.json'
    targets = GOALS + REQUIRED
    request = dict(module='Rotation92', object=root_hash, goals=GOALS)
    if resume and receipt.exists():
        previous = json.loads(receipt.read_bytes())
        require(previous['request'] == request and previous['compressed'] == hashfile(p), 'stale export')
        raw = previous['sha256']
    else:
        capacity()
        raw = export(['Rotation92'], GOALS, env, p, tools['leanexport'])
        write_json(receipt, dict(request=request, sha256=raw, compressed=hashfile(p)))
    print('Compressed proof SHA256', hashfile(p), 'uncompressed', raw, flush=True)
    inspect(p, targets)
    capacity()
    independent(p, raw, targets, env, tools['nanoda_bin'])

    capacity()
    proof = stage / 'Rotation92.ndjson'
    with zstd.open(p, 'rb') as source, proof.open('wb') as dest:
        shutil.copyfileobj(source, dest, 2**20)
    require(hashfile(proof) == raw, 'second checker input digest')
    cmd = [tools['con-leche'], '--verified', '--jobs=1', '--progress=25000', str(proof)]
    with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env) as proc:
        done = Event()
        Thread(target=watch, args=(proc, done), daemon=True).start()
        try:
            output, _ = proc.communicate()
        finally:
            done.set()
    (stage / 'con-leche.out').write_bytes(output)
    print(output.decode('utf8', 'replace'), flush=True)
    require(proc.returncode == 0 and re.search(rb'accepted [1-9][0-9]* declarations \(--verified\)', output),
            'con-leche failed')
    require(hashfile(proof) == raw, 'changed proof')
    print('PASS both independent kernels on SHA256', raw, flush=True)
