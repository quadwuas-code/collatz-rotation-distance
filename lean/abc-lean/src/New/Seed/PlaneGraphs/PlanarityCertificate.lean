import New.Seed.PlaneGraphs.Discs
import Lib.Combinatorics.SurfaceMap.Tour

/-!
# A local certificate of planarity

This file has the main theorems of the folder `PlaneGraphs`: short certificates on edges with which
each vertex of a graph can test planarity. Step 1 (Seed) uses them as short names of edges in
`New.Seed.VertexReduction.PatchReplacement`. A *dart* is a half-edge and its *partner* the other
half. A vertex `v` is the cyclic list `M v` of its darts; edges are *legs* `0, …, e` (open edges,
with an inner and an outer end) or inner edges, named by `A`. Lists *form discs* (`FormsDiscs`) if
every graph glued from them is connected and planar with the legs in order. Main results: lists
whose edges are named by certificates and that pass the test form discs (`formsDiscs_of_passes`),
and each disc glued from lists that form discs has exactly one certificate that passes, a small one
(`FormsDiscs.exists_passes_iff`).

Idea. Walk round a spanning tree, from the *root*, the vertex at the leg `0`. An edge outside the
tree is a *chord*: a pair of brackets, and the graph is planar if and only if these are nested. At
the earlier dart of a chord the walk enters a new face, named by the time (the number of darts
passed); the later dart must be met in this face and leads back to the old one (`IsRun`). A *state*
is a face with its *age*, the time since it was entered. The states on the legs are known
(`certifiedState`). A certificate of an inner edge claims the state before its earlier dart, and the
state after this dart or, on an edge of the tree, after its subtree. If all vertices pass, the
claims are true; and no dart repeats, as the time increases. The tree is fixed too: no chord may
stay open at the end of the subtree in which it was opened (`HasEntry`), as in a depth-first search
that reads the lists backwards.

That planarity has such certificates is known; compare Feuilloley, Fraigniaud, Montealegre,
Rapaport, Rémila, Todinca, Compact distributed certification of planar graphs, 2020, and Esperet,
Lévêque, Local certification of graphs on surfaces, 2021. The form here differs: the rotation system
is given, the labels sit on edges, there are legs but no identifiers, lists may repeat, and the
labelling is unique.
-/

open Finset Classical

namespace PlaneNet

variable {A V : Type} {e : ℕ} {c : Dart A → ℕ × ℕ}

/-! ### Certificates and the local test

A *certificate* `c` gives a state (face, age) to each dart of an inner edge. Example: one leg with
the inner end `0`, and two vertices `[0, c', b']` and `[b, c]`, joined by the tree edge `b` and the
chord `c`. The walk passes `0`, `c'`, `c` and then both darts of `b`, with the states `(1, 0)`,
`(0, 2)`, `(3, 0)`, `(0, 4)`, `(0, 6)`. The certificate has `(0, 2)` at `c'`, `(3, 0)` at `c` and at
`b'`, and `(0, 6)` at `b`. -/

variable (c) in
/-- The local test of planarity for certificates `c` at a vertex with the cyclic list `l`: the
states that are claimed for its darts fit together, one after the other (`IsRun`). The outer end of
the leg `0` must not occur. The vertex with its inner end is the root: read from there, it leads
from the state `(e + 1, 0)` back to the face `0`. Any other vertex is read from the dart by which
the walk enters it, and leads from one state on that edge to the other (`HasEntry`). -/
def PassesPlanarityTest (l : List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  (.inl 0, true) ∉ l ∧
    if (.inl 0, false) ∈ l then
      ∃ x y n, l = x ++ (.inl 0, false) :: y ∧
        IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n)
    else HasEntry (certifiedState c) l

variable {M : V → List (Dart (Fin (e + 1) ⊕ A))}
  {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}
  {l x y : List (Dart (Fin (e + 1) ⊕ A))} {K : Multiset V}

/-- A list with renamed inner edges passes the test if and only if the list itself does, with the
certificates of the new names. -/
theorem passes_map {A' : Type} {w : A → A'} {c : Dart A' → ℕ × ℕ} :
    PassesPlanarityTest c (l.map (renameEdges w)) ↔ PassesPlanarityTest (c ∘ Prod.map w id) l := by
  -- Renaming keeps the states, the partners and the place of the leg `0`. The test reads nothing
  -- else.
  let f := renameEdges (Λ := Fin (e + 1)) w
  have states : certifiedState (c ∘ Prod.map w id) = certifiedState c ∘ f := by
    ext1 ⟨_ | _, _⟩ <;> rfl
  have comm : f.Semiconj Dart.flip Dart.flip := fun _ => rfl
  have leg (d b) : f d = (.inl 0, b) ↔ d = (.inl 0, b) := by obtain ⟨_ | _, _⟩ := d <;> simp [f]
  -- A splitting of the renamed list comes from a splitting of `l`, at an entry as at the leg `0`.
  have entry : HasEntry (certifiedState c) (l.map f) ↔ HasEntry (certifiedState c ∘ f) l := by
    simp [HasEntry, List.map_eq_append_iff, List.map_eq_cons_iff, ← isRun_map comm, comm _,
      -Prod.exists]
  change PassesPlanarityTest c (l.map f) ↔ _
  simp [PassesPlanarityTest, entry, states, ← isRun_map comm, List.map_eq_append_iff,
    List.map_eq_cons_iff, leg, (leg _ _).2 rfl, -Prod.exists]

/-! ### Discs and certificates -/

/-- Let the darts pair up (`ClosesInside`), and let `l` hold the leg `0`, whose outer end does not
occur. Then all vertices pass the local test of planarity if and only if the states are certified
for the whole walk: `l`, read from the leg `0`, leads to the face `0`, where no chord is open. -/
theorem forall_passes_iff (closes : ClosesInside (l ::ₘ k)) (root : l = x ++ (.inl 0, false) :: y)
    (outer : (.inl 0, true) ∉ dartsOf (l ::ₘ k)) :
    (∀ m ∈ l ::ₘ k, PassesPlanarityTest c m) ↔
      ∃ n, IsCertified (certifiedState c) ((.inl 0, false) :: (y ++ x)) k (0, n) [] := by
  -- The inner end of the leg occurs once. So the other lists take the second branch.
  have once : (dartsOf (l ::ₘ k)).count (.inl 0, false) ≤ 1 := by
    grind [closes.leg, excess_flip, Dart.flip, Multiset.count_eq_zero]
  subst root
  obtain ⟨before, after, alone⟩ :
      (.inl 0, false) ∉ x ∧ (.inl 0, false) ∉ y ∧ (.inl 0, false) ∉ dartsOf k := by
    simpa +arith [List.count_eq_zero, and_assoc, -Multiset.mem_bind] using once
  have others (m) (hm : m ∈ k) : PassesPlanarityTest c m ↔ HasEntry (certifiedState c) m := by
    simp_all [PassesPlanarityTest]
  -- The root splits at the leg in one way only.
  have root : PassesPlanarityTest c (x ++ (.inl 0, false) :: y) ↔
      ∃ n, IsRun (certifiedState c) (e + 1, 0) ((.inl 0, false) :: (y ++ x)) (0, n) := by
    simp_all [PassesPlanarityTest, List.append_cons_inj_of_notMem before after]
  rw [Multiset.forall_mem_cons, forall₂_congr others, root]
  have inner : InnerDartsPairUp (((.inl 0, false) :: (y ++ x) ++ []) ::ₘ k) := by
    simpa only [InnerDartsPairUp, dartsOf_rotate (x := x), List.append_nil] using! closes.inner
  exact ⟨fun ⟨⟨n, run⟩, entered⟩ => ⟨n, fun _ _ => rfl, run, rfl, entered, inner⟩,
    fun ⟨n, h⟩ => ⟨⟨n, h.run⟩, h.entered⟩⟩

/-- **Soundness.** If each list `M v` passes the local test of planarity for certificates `c` of the
inner edges, the lists form discs (`FormsDiscs`). -/
theorem formsDiscs_of_passes (passes : ∀ v, PassesPlanarityTest c (M v)) : FormsDiscs M := by
  intro K closes
  replace passes : ∀ m ∈ K.map M, PassesPlanarityTest c m := by simp [passes]
  -- Some list holds the leg `0`. Else all have entries, and they are certified beside an empty
  -- root.
  have root : (.inl 0, false) ∈ dartsOf (K.map M) := by
    by_contra none
    have entered : ∀ m ∈ K.map M, HasEntry (certifiedState c) m := by
      grind [PassesPlanarityTest, Multiset.mem_bind, Multiset.mem_coe]
    have legs : HasLegStates (e := e) (certifiedState c) := fun _ _ => rfl
    have empty : IsCertified (certifiedState c) [] (K.map M) (e + 1, 0) (legDarts A (e + 1)) :=
      ⟨legs, .nil, legs.isStack, entered, by simpa [InnerDartsPairUp] using closes.inner⟩
    exact closes.ne_zero (isCertified_nil.1 empty).1
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) := by
    simpa using fun v hv => (passes _ (K.mem_map_of_mem M hv)).1
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons root
  rw [eq] at closes passes outer ⊢
  obtain ⟨n, certified⟩ := (forall_passes_iff closes rfl outer).1 passes
  exact isMapOfGenus_rotate.2 (by simpa using certified.isDisc_and_notMem.1)

/-- **Existence and uniqueness.** For a disc glued from lists that form discs, there is a
certificate `c₀`, a state (face, age) for each inner dart, such that all lists pass the local test
of planarity exactly for the certificates that agree with `c₀` on the edges that occur. Its states
are small: face plus age (`time`) is at most the number of darts and legs. -/
theorem FormsDiscs.exists_passes_iff (h : FormsDiscs M) (closes : ClosesInside (K.map M)) :
    ∃ c₀ : Dart A → ℕ × ℕ, (∀ d, time (c₀ d) ≤ (dartsOf (K.map M)).card + e + 1) ∧
      ∀ c, (∀ m ∈ K.map M, PassesPlanarityTest c m) ↔
        AgreeOn (dartsOf (K.map M)) (certifiedState c) (certifiedState c₀) := by
  -- Rotate the root to begin with the leg `0`. The other lists `k` are connected to it.
  have disc := h K closes
  obtain ⟨x, y, k, eq⟩ := exists_eq_append_cons (disc.leg_mem 0)
  have connected (S) (part : S ≤ k) (inner : InnerDartsPairUp S) : S = 0 := by
    obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 (eq ▸ disc.nodup)
    have member {l} (mem : l ∈ S) : l ∈ K.map M := by simp [eq, Multiset.mem_of_le part mem]
    have rootless : (.inl 0, false) ∉ dartsOf S := by
      simpa using fun l mem => apart _ (by simp) l (Multiset.mem_of_le part mem)
    exact h.eq_zero (by grind [Multiset.mem_map]) inner rootless
  have outer : (.inl 0, true) ∉ dartsOf (K.map M) :=
    disc.flip_notMem (a := (.inl 0, false)) (by simp [legDarts])
  rw [eq] at closes disc outer ⊢
  -- So there is exactly one certificate `c₀` for the walk, and this ends in the face `0`.
  have walk : HasUniqueCertificate ((.inl 0, false) :: (y ++ x)) k [] :=
    IsMapOfGenus.hasUniqueCertificate (by simpa using isMapOfGenus_rotate.1 disc) .nil (by simp)
      connected
  obtain ⟨c₀, ⟨f, n⟩, small, unique⟩ := walk.exists_time_le
  obtain rfl : f = 0 := ((unique _ _).2 ⟨rfl, fun _ _ _ => rfl⟩).last
  rw [dartsOf_rotate]
  refine ⟨c₀, small, fun c => ?_⟩
  -- The lists pass for `c` if and only if its states are certified for the walk.
  rw [forall_passes_iff closes rfl outer]
  simp [unique, -Multiset.cons_bind]

end PlaneNet
