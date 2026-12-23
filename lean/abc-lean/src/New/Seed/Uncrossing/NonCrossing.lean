import New.Seed.Uncrossing.Network

/-!
# Networks without crossings need few vertices

In step 1 (Seed) this file is used once all crossings of a network are removed
(`New.Seed.Uncrossing.PatchLemma`). A *network* (`IsNetwork`) counts the ways to put bits on the
*chords* of a multigraph that pass a test at each *party*; the word *vertex* is kept for plane
graphs. Put the parties in a row, with at most `w` chords at each, and let the first `q ≥ 1` of them
read one datum each, from a set with at least `2 ^ w` data.

Main result (`IsNetwork.isPlanarContraction_of_isNonCrossing`): if no chords cross, the network is a
*planar contraction* (`IsPlanarContraction`, a sum on a plane graph of degree at most four) with at
most `q` vertices, however many parties there are. Its entries are arbitrary integers; their
digits in the base `-2` give the main terms of the patch lemma. The plane graph built in the proof
is a tree.

Idea: of three or more parties, one has chords only to itself and its two neighbours in the row
(`IsNonCrossing.exists_ear`), and together with one of them it has at most `w` chords to the
others. Merge the two into one party.
If both had a datum, one vertex replaces the two data by a single one, which tells the bits on these
chords (`IsNetwork.exists_eq_sum_mul`). This is the known contraction of a tensor network along a
tree of small cuts (Markov, Shi 2008).
-/

open Finset Function Classical
open Fintype (card)

/-- The map `j.predAbove` merges `j` and `j + 1` and closes the gap. -/
theorem Fin.val_predAbove {P : ℕ} (j : Fin P) (v : Fin (P + 1)) :
    (j.predAbove v).1 = if v.1 ≤ j then v.1 else v - 1 := by
  grind [Fin.predAbove, Fin.coe_castPred]

namespace PlaneNet

/-! ### Merging parties -/

section Merge
variable {V V' X X' S : Type} [DecidableEq V] {m : Multiset (Sym2 V)} {w : ℕ}
  {T : (V → X) → ℤ}

/-- **Merging parties.** A network stays one if the parties with the same image under `f` are
merged. Chords between them become loops, and each old party `v` gets its input by a function `g v`
from that of the new one. -/
theorem IsNetwork.merge [Fintype V] [Fintype V'] [DecidableEq V'] (h : IsNetwork m T)
    (f : V → V') (g : V → X' → X) : IsNetwork (mapEnds f m) fun x => T fun v => g v (x (f v)) := by
  -- A new party sees all that its old ones saw, and runs all their tests.
  obtain ⟨test, rfl⟩ := h
  let ends (e) := (endsOf m e).map f
  have sees (v z) : bitsAt (endsOf m) v (bitsAt ends (f v) z) = bitsAt (endsOf m) v z :=
    (codesBits_bitsAt ..).2 fun e mem => by grind [bitsAt, Sym2.mem_map]
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf f m)]
  refine ⟨fun u a z => ∀ v, f v = u → test v (g v a) (bitsAt (endsOf m) v z), funext fun x => ?_⟩
  simp [acceptedCount, forall_comm (α := V'), sees]

/-- The number of chords with one end in the set `S` of parties and the other end outside. For a
single party this is its degree without the loops. -/
noncomputable def cutSize (S : Set V) : Multiset (Sym2 V) →+ ℕ :=
  Multiset.countPAddMonoidHom fun e => ¬(e.map (· ∈ S)).IsDiag

omit [DecidableEq V] in
@[simp] theorem cutSize_singleton (S : Set V) (u v : V) :
    cutSize S {s(u, v)} = if u ∈ S ↔ v ∈ S then 0 else 1 := by
  simp [cutSize, ← Multiset.cons_zero, Multiset.countP_cons]

omit [DecidableEq V] in
/-- After a merger of parties, the chords that leave a set are those that left its preimage. -/
theorem cutSize_mapEnds (f : V → V') (S : Set V') :
    cutSize S (mapEnds f m) = cutSize (f ⁻¹' S) m := by
  simp [cutSize, Sym2.map_map, Multiset.countP_eq_card_filter, Multiset.filter_map]

omit [DecidableEq V] in
/-- An inequality between additive functions of multigraphs may be checked chord by chord. -/
theorem apply_le_of_chords {Φ Ψ : Multiset (Sym2 V) →+ ℕ}
    (le : ∀ u v, s(u, v) ∈ m → Φ {s(u, v)} ≤ Ψ {s(u, v)}) : Φ m ≤ Ψ m := by
  rw [← m.sum_map_singleton, map_multiset_sum, map_multiset_sum, m.map_map, m.map_map]
  exact Multiset.sum_map_le_sum_map _ _ (Sym2.ind le)

theorem cutSize_le_degree (v : V) : cutSize {v} m ≤ degree v m :=
  apply_le_of_chords (by simp; grind)

/-- **A narrow cut.** If at most `w` chords join the party `v` to the others, a network factors
at `v` through the *states* in any set `S` with at least `2 ^ w` elements. That is, the
network is an integer matrix `N`, from the inputs of `v` to states, times a network `U` on the
same chords, in which the input of `v` is a state. Inputs are lists of states, as after merging
parties, and a state `s` is put in as the list `[s]`. -/
theorem IsNetwork.exists_eq_sum_mul [Fintype V] [Fintype S] {T : (V → List S) → ℤ}
    (h : IsNetwork m T) (hS : 2 ^ w ≤ card S) {v : V} (few : cutSize {v} m ≤ w) :
    ∃ (N : List S → S → ℤ) (U : _), IsNetwork m U ∧
      ∀ x, T x = ∑ s, N (x v) s * U (update x v [s]) := by
  -- The loops at `v` are a multigraph `m₀` on one party. Move the bits `z` on the other chords `m'`
  -- into the input: what is left is a network `N` on `m₀` times tests at the other parties.
  obtain ⟨m', m₀, rfl, narrow⟩ :
      ∃ m' m₀, m = mapEnds (fun _ : Unit => v) m₀ + m' ∧ degree v m' ≤ w := by
    -- Take one loop on the single party for each copy of `s(v, v)` in `m`.
    let m' := m.filter (· ≠ s(v, v))
    have loopless : cutSize {v} m = degree v m' :=
      (Multiset.countP_congr rfl (Sym2.ind (by simp; grind))).trans (m.countP_filter ..).symm
    refine ⟨m', .replicate (m.count s(v, v)) s((), ()), ?_, loopless.ge.trans few⟩
    simpa [Multiset.filter_eq'] using (m.filter_add_not (· = s(v, v))).symm
  -- The party `v` sees a state that codes its bits of `z`, and the others see their bits.
  obtain ⟨state, knows⟩ := exists_state hS narrow
  let see (u z) := if u = v then Sum.inl (state z) else .inr (bitsAt (endsOf m') u z)
  have coded : CodesBits (endsOf m') see := by grind [codesBits_bitsAt]
  have alone : Injective fun _ : Unit => v := injective_of_subsingleton _
  let View := S ⊕ (m' → Bool)
  obtain ⟨outer, N, T_eq⟩ : ∃ (outer : V → List S × View → Prop) (N : List S → S → ℤ), ∀ x, T x =
      ∑ z, if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0 := by
    obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
    obtain ⟨outer, N, -, rfl⟩ := (isNetwork_mapEnds_iff alone).1 placed
    exact ⟨outer, fun a s => N fun _ => (a, .inl s), by simp [see, comp_def, eq_comm]⟩
  -- To get `U`, replace `N` by the test that the input of `v` is its state, and undo both steps.
  let U (y : V → List S) : ℤ :=
    ∑ z, if y v = [state z] ∧ ∀ u ≠ v, outer u (y u, see u z) then 1 else 0
  have network : IsNetwork (mapEnds (fun _ => v) m₀ + m') U := by
    have test := isNetwork_ite (m := m₀) fun _ ((a, y) : List S × View) => a.map Sum.inl = [y]
    have placed := (isNetwork_mapEnds_iff alone).2 ⟨outer, _, test, rfl⟩
    exact (isNetwork_add_iff coded).2 ⟨_, placed, by simp [U, see, ← ite_and, and_comm]⟩
  refine ⟨N, U, network, fun x => ?_⟩
  -- In the term of `z`, only the state `s = state z` passes.
  have term (z) : (if ∀ u ≠ v, outer u (x u, see u z) then N (x v) (state z) else 0) =
      ∑ s, N (x v) s * if s = state z ∧ ∀ u ≠ v, outer u (x u, see u z) then 1 else 0 := by
    simp [ite_and]
  simp +contextual only [T_eq, term, U, mul_sum, sum_comm (γ := S), update_self, update_of_ne,
    List.cons.injEq, and_true, ne_eq, not_false_eq_true]

end Merge

/-! ### Multigraphs without crossings -/

variable {P q w : ℕ}

/-- No two chords of a multigraph on parties in a row cross, that is, have interlaced ends. So it
can be drawn in a half-plane with the parties on the boundary: a one-page book embedding, which
exactly the outerplanar graphs have (Bernhart, Kainen 1979). -/
def IsNonCrossing (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ u v u' v', u < v → v < u' → u' < v' → s(u, u') ∈ m → s(v, v') ∉ m

namespace IsNonCrossing
variable {m : Multiset (Sym2 (Fin (P + 1)))} (planar : IsNonCrossing m)
include planar

/-- Merging neighbours in the row (`f` is monotone) makes no crossing. -/
protected theorem mapEnds {f : Fin (P + 1) → Fin P} (hf : Monotone f) :
    IsNonCrossing (mapEnds f m) := by
  have lift {u v} (mem : s(u, v) ∈ mapEnds f m) :
      ∃ a b, s(a, b) ∈ m ∧ f a = u ∧ f b = v := by
    obtain ⟨⟨a, b⟩, mem, eq⟩ := Multiset.mem_map.1 mem
    grind [Sym2.eq_swap, Sym2.map_mk]
  intro u v u' v' _ _ _ mem mem'
  obtain ⟨a, a', first, rfl, rfl⟩ := lift mem
  obtain ⟨b, b', second, rfl, rfl⟩ := lift mem'
  refine planar a b a' b' ?_ ?_ ?_ first second <;> exact hf.reflect_lt ‹_›

/-- **Ears.** Take a multigraph `m` on `P + 1 ≥ 3` vertices (parties) `0, …, P` in a row, whose
edges (chords) do not cross. It has an *ear*: three neighbours `i`, `i + 1 = j`, `j + 1` such that
all chords at the middle one end among them. In `Fin (P + 1)` the three are `i.castSucc`,
`i.succ = j.castSucc` and `j.succ`. -/
theorem exists_ear (hP : 2 ≤ P) : ∃ i j : Fin P, i.succ = j.castSucc ∧
    ∀ v, s(i.succ, v) ∈ m → v ∈ Set.Icc i.castSucc j.succ := by
  -- Add a chord from the first party to the last. Take a shortest chord, from `a` to `b`, among
  -- those that pass over a party.
  let length : Fin (P + 1) × Fin (P + 1) → ℕ := fun (a, b) => b - a
  let long := {e | 2 ≤ length e ∧ (s(e.1, e.2) ∈ m ∨ e = (0, .last P))}
  obtain ⟨⟨a, b⟩, chord, least⟩ : ∃ e ∈ long, ∀ e' ∈ long, length e ≤ length e' :=
    long.exists_min_image length long.toFinite ⟨(0, .last P), hP, .inr rfl⟩
  let i : Fin P := ⟨a, by grind⟩
  refine ⟨i, ⟨a + 1, by grind⟩, rfl, fun v mem => ?_⟩
  -- A chord from `a + 1` to `v` would cross this one if `v < a` or `b < v`.
  have left : a ≤ v := by grind [planar v a i.succ b, Sym2.eq_swap]
  have right : v ≤ b := by grind [planar a i.succ b v]
  -- So it is shorter, and passes over no party.
  have short : v.1 ≤ a + 2 := by grind [least (i.succ, v)]
  exact ⟨left, short⟩

/-- Take a multigraph `m` on at least three parties in a row, whose chords do not cross (`planar`),
and let each party have at most `w` chords to the others. Then some neighbours `j` and `j + 1`
together have at most `w` chords to the others. -/
theorem exists_cutSize_pair_le (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, cutSize {j.castSucc, j.succ} m ≤ w := by
  -- Pair the middle of an ear with either neighbour. A chord from it to one neighbour leaves only
  -- the other pair. So the two pairs together have as many chords as the two neighbours.
  obtain ⟨i, j, middle, ear⟩ := planar.exists_ear hP
  have count : (cutSize {i.castSucc, i.succ} + cutSize {j.castSucc, j.succ} :) m ≤
      (cutSize {i.castSucc} + cutSize {j.succ} :) m := apply_le_of_chords fun a b mem => by
    simp
    grind [ear a, ear b, Sym2.eq_swap]
  -- This is at most `2 w`, so one of the pairs has at most `w`.
  grind [AddMonoidHom.add_apply, few i.castSucc, few j.succ]

/-- Take `P + 1 ≥ 3` parties in a row without crossings, each with at most `w` chords to the others
(`cutSize`). Then some neighbours `j` and `j + 1` can be merged so that each of the `P` parties left
has at most `w` chords to the others. The map `j.predAbove : Fin (P + 1) → Fin P` merges them. -/
theorem exists_merge (hP : 2 ≤ P) (few : ∀ v, cutSize {v} m ≤ w) :
    ∃ j : Fin P, ∀ v, cutSize {v} (mapEnds j.predAbove m) ≤ w := by
  obtain ⟨j, pair⟩ := planar.exists_cutSize_pair_le hP few
  refine ⟨j, fun v => ?_⟩
  -- A new party is the pair or a single old party.
  have fibre : j.predAbove ⁻¹' {v} =
      if v = j then {j.castSucc, j.succ} else {j.succ.succAbove v} := by
    grind [Fin.val_predAbove, Fin.succAbove]
  rw [cutSize_mapEnds, fibre]
  split_ifs
  · exact pair
  · exact few _

end IsNonCrossing

/-- **Networks without crossings need no more vertices than legs.** Take a network `T` on `P`
parties in a row, each with at most `w` chords to the others. Read it as a function of `q` data in
`D`, `1 ≤ q ≤ P`, `2 ^ w ≤ card D`: the first `q` parties get a datum each and the others `none`
(`legInputs`). If no two chords have interlaced ends, it is the contraction of tables with arbitrary
integer entries (`.univ`) on a connected plane graph with `q` legs, in order, and at most `q`
vertices of degree at most four (`IsPlanarContraction`). -/
theorem IsNetwork.isPlanarContraction_of_isNonCrossing {D : Type} [Fintype D]
    {m : Multiset (Sym2 (Fin P))} {T : (Fin P → Option D) → ℤ} (h : IsNetwork m T)
    (planar : IsNonCrossing m) (few : ∀ v, cutSize {v} m ≤ w) (hD : 2 ^ w ≤ card D)
    (hq : q ∈ Set.Ioc 0 P) : IsPlanarContraction .univ q q (T ∘ legInputs P) := by
  -- Induct on the number of parties. With at most two of them the network is a single table.
  change IsPlanarContraction _ q q ((fun x : List D => T (x[·.1]?)) ∘ .ofFn)
  induction P generalizing q with | zero => simp at hq | succ P ih =>
  obtain ⟨q_pos, q_le⟩ := hq
  obtain hP | hP := lt_or_ge P 2
  · exact (IsPlanarContraction.single (by omega) fun _ => trivial).mono q_pos
  -- Merge the parties `j` and `j + 1`. An input is now a list, of which `j + 1` reads the second
  -- entry and each other party the first.
  obtain ⟨j, few⟩ := planar.exists_merge hP few
  let read (y : Fin P → List D) (v : Fin (P + 1)) : Option D :=
    if v = j.succ then (y (j.predAbove v))[1]? else (y (j.predAbove v))[0]?
  have merged : IsNetwork (mapEnds j.predAbove m) fun y => T (read y) :=
    h.merge j.predAbove fun v a => if v = j.succ then a[1]? else a[0]?
  -- By induction the claim holds for networks on the merged chords with one datum at a party.
  have tree {U} (network : IsNetwork (mapEnds j.predAbove m) U) {q} (hq : q ∈ Set.Ioc 0 P) :
      IsPlanarContraction .univ q q ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) :=
    ih (network.comp fun _ => Option.toList) (planar.mapEnds j.predAbove_right_monotone) few hq
  obtain short | long := le_or_gt q (j + 1)
  · -- The party `j + 1` has no datum, and nothing is drawn.
    have same (x : List D) (hx : x.length = q) : (x[·.1]?) = read (x[·.1]?.toList) :=
      funext <| by grind [Fin.val_predAbove]
    convert tree merged ⟨q_pos, by omega⟩ using 1
    exact funext fun x => congrArg T (same _ List.length_ofFn)
  · -- Both have a datum. A new vertex with the table `N` joins their legs, and its third edge
    -- carries the state of the merged party.
    obtain ⟨l, rfl⟩ : ∃ l, q = j + 2 + l := ⟨q - (j + 2), by omega⟩
    obtain ⟨N, U, network,
        factor : ∀ y, T (read y) = ∑ d, N (y j) d * U (update y j [d])⟩ :=
      merged.exists_eq_sum_mul hD (few j)
    have joined (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) = ∑ d, N a d * U ((x ++ d :: z)[·.1]?.toList) := by
      -- The merged parties get the inputs `y`: the pair `a` at `j`, and single data elsewhere,
      -- which after `j` move one place down. Both lists are compared at `v < j`, `j` and `v > j`.
      let y := update (fun v : Fin P => (x ++ a.tail ++ z)[v.1]?.toList) j a
      have before : ((x ++ a ++ z)[·.1]?) = read y := funext <| by grind [Fin.val_predAbove]
      have pair : y j = a := update_self ..
      have after (d) : update y j [d] = ((x ++ d :: z)[·.1]?.toList) := funext <| by grind
      simp only [before, factor, pair, after]
    have rest : IsPlanarContraction .univ (j + 1 + l) (j + 1 + l)
        ((fun y : List D => U (y[·.1]?.toList)) ∘ .ofFn) := tree network ⟨by omega, by omega⟩
    -- The table reads the state as a list `d` with one entry.
    let table (a d : List D) := (d.map (N a)).sum
    have vertex (x a z : List D) (hx : x.length = j) (ha : a.length = 2) :
        T ((x ++ a ++ z)[·.1]?) =
          ∑ d : Fin 1 → D, table a (.ofFn d) * U ((x ++ .ofFn d ++ z)[·.1]?.toList) := by
      simp only [joined x a z hx ha]
      simp [← (Equiv.funUnique (Fin 1) D).symm.sum_comp, table]
    exact (rest.step (by omega) (by simp) fun x a z hx ha _ => vertex x a z hx ha).mono (by omega)

end PlaneNet
