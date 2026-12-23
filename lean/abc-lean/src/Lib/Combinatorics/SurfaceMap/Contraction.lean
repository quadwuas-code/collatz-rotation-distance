import Lib.Combinatorics.SurfaceMap.Basic

/-!
# Contracting connected parts of a map

This file shows that a connected part of a graph drawn on a surface can be replaced by one vertex
without raising the genus. A *dart* is a half-edge, and its *partner* is the other half of the edge.
A map (a rotation system) has for each vertex the list of its darts in cyclic order,
with no dart twice; its *legs* are the darts whose partner is at no vertex. If the darts have values
in a group, inverse at partners, a list of darts is a word, the product of its values. Genus at most
`γ` (`GenusLE`) is a condition on products of conjugates of the words at the vertices.

If an edge `e` joins two vertices with the lists `l e z` and `x e⁻¹ y`, it may be contracted, which
leaves one vertex with the list `l y x z` (`isMapOfGenus_contract`), and a small loop `e e⁻¹` may be
deleted or put in (`isMapOfGenus_loop`). Absorb one vertex after the other along a spanning tree,
keeping its edges as small loops (`HasConnectedClusters.exists_merged`), and then delete all
loops. So a connected cluster of vertices contracts (`ContractsTo`) to one vertex that lists its
legs in some order (`HasConnectedClusters.exists_contractsTo`). Merging or contracting the parts of
a division into such clusters does not raise the genus (`IsMapOfGenus.contract`). This serves
`Lib.Combinatorics.SurfaceMap.Division`, `Lib.Combinatorics.SurfaceMap.Tour` and
`New.Seed.VertexReduction.Patches`.

Reference: Mullin, On the enumeration of tree-rooted maps, 1967, pp. 175-176 (the planar case);
Bernardi, Chapuy, A bijection for covered maps, arXiv 1001.1592, §2, Prop. 3.1; Lyndon, Schupp,
Combinatorial Group Theory, 1977, II.2.
-/

open Finset

namespace PlaneNet

variable {E V G : Type} [Group G] {M : V → List (Dart E)} {k p : Multiset (List (Dart E))}
  {out l x y z : List (Dart E)} {d : Dart E} {γ : ℕ}

/-! ### Removing one edge -/

theorem mem_dartsOf_cons : d ∈ dartsOf (l ::ₘ k) ↔ d ∈ l ∨ d ∈ dartsOf k := by
  simp [-Multiset.mem_bind]

/-- Two partners do not change the excess. -/
theorem excess_cons_cons_flip {D} : excess Dart.flip (d ::ₘ d.flip ::ₘ D) = excess Dart.flip D := by
  simp [excess_eq_iff, d.flip_flip, Multiset.cons_swap]

/-- Two partners may be added without repetition if and only if their edge is new. -/
theorem nodup_cons_cons_flip {D} :
    (d ::ₘ d.flip ::ₘ D).Nodup ↔ D.Nodup ∧ ∀ a ∈ D, a.1 ≠ d.1 := by
  obtain ⟨e, _ | _⟩ := d <;> simp [Dart.flip] <;> grind

/-- Two neighbours in a list are two more darts. -/
theorem dartsOf_loop {c} :
    dartsOf ((x ++ d :: c :: y) ::ₘ k) = d ::ₘ c ::ₘ dartsOf ((x ++ y) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe]

/-- **Deleting a small loop.** Two partners that stand side by side may be deleted. This keeps maps,
their legs and their genus, and so does putting them back if their edge occurs nowhere else. -/
theorem isMapOfGenus_loop : IsMapOfGenus ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ∧ ∀ a ∈ dartsOf ((x ++ y) ::ₘ k), a.1 ≠ d.1 := by
  -- The words have the same values, and there are two more darts.
  have genus : GenusLE ((x ++ d :: d.flip :: y) ::ₘ k) out γ ↔ GenusLE ((x ++ y) ::ₘ k) out γ :=
    forall₄_congr fun G _ f odd => by simp [odd d]
  simp only [isMapOfGenus_iff_nodup, genus, dartsOf_loop, nodup_cons_cons_flip]
  tauto

/-- Contracting an edge removes just its two darts. -/
theorem dartsOf_contract {c} : dartsOf ((l ++ d :: z) ::ₘ (x ++ c :: y) ::ₘ k) =
    d ::ₘ c ::ₘ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k) := by
  simp [← Multiset.coe_add, ← Multiset.cons_coe, add_assoc, add_comm, add_left_comm]

/-- **Contracting an edge.** The lists `l d z` and `x d⁻¹ y` may be replaced by `l y x z`, and
conversely if the edge of `d` occurs nowhere else. -/
theorem isMapOfGenus_contract : IsMapOfGenus ((l ++ d :: z) ::ₘ (x ++ d.flip :: y) ::ₘ k) out γ ↔
    IsMapOfGenus ((l ++ (y ++ x) ++ z) ::ₘ k) out γ ∧
      ∀ a ∈ dartsOf ((l ++ (y ++ x) ++ z) ::ₘ k), a.1 ≠ d.1 := by
  constructor
  · intro map
    obtain ⟨genus, once, reduced⟩ := isMapOfGenus_iff_nodup.1 map
    rw [dartsOf_contract, nodup_cons_cons_flip] at once
    refine ⟨GenusLE.isMapOfGenus (fun G _ f odd => ?_) once.1 reduced, once.2⟩
    -- Give `d` the value of `y x`. The edge occurs nowhere else, and it is not a leg.
    obtain ⟨g, inverse, edge, same⟩ := exists_semiconj_apply_eq odd d ((y ++ x).map f).prod
    have boundary : out.map g = out.map f :=
      same _ (by simp [← Multiset.mem_coe (l := out), map.eq_filter, d.flip_flip])
    have unchanged (w) (hw : w ∈ [l, x, y, z] ∨ w ∈ k) : w.map g = w.map f :=
      same w (by grind [mem_dartsOf_cons, Multiset.mem_bind, Multiset.mem_coe, Dart.flip])
    -- Then the two words have the value of `l y x z` and the value `1`.
    obtain ⟨value, one⟩ : ((l ++ d :: z).map g).prod = ((l ++ (y ++ x) ++ z).map f).prod ∧
        ((x ++ d.flip :: y).map g).prod = 1 := by
      simp [unchanged, inverse d, edge, mul_assoc]
    have others : (k.map fun w => conjClass (w.map g).prod) =
        k.map fun w => conjClass (w.map f).prod :=
      Multiset.map_congr rfl fun w hw => by rw [unchanged w (.inr hw)]
    simpa only [Multiset.map_cons, Multiset.prod_cons, boundary, value, one, others, conjClass_one,
      one_mul] using genus inverse
  · simp only [isMapOfGenus_iff_nodup, dartsOf_contract, nodup_cons_cons_flip]
    refine fun ⟨⟨genus, once, reduced⟩, absent⟩ => ⟨fun G _ f odd => ?_, ⟨once, absent⟩, reduced⟩
    -- The word `l y x z` arises from `l d z` by inserting `d⁻¹ y x`, a rotation of `x d⁻¹ y`.
    have insert : conjClass ((l ++ (y ++ x) ++ z).map f).prod ≤
        conjClass ((l ++ d :: z).map f).prod * conjClass ((x ++ d.flip :: y).map f).prod := by
      simpa [odd d, conjClass_mul_comm (x.map f).prod, mul_assoc] using conjClass_insert_le
        ((l ++ [d]).map f).prod ((d.flip :: y ++ x).map f).prod (z.map f).prod
    grw [genus odd, Multiset.map_cons, Multiset.prod_cons, insert]
    simp [mul_assoc]

/-- Let a plane map have one vertex, with the list `d l`, and the boundary list `d x`. If no two
partners stand side by side in `l`, then `l = x`: the vertex has no loops. -/
theorem IsMapOfGenus.eq_of_isReduced (map : IsMapOfGenus {d :: l} (d :: x) 0)
    (reduced : FreeGroup.IsReduced l) : l = x := by
  classical
  obtain ⟨genus, once, legs⟩ := isMapOfGenus_iff_nodup.1 map
  -- In the free group, give `d` the value `l⁻¹`. The edge of this leg does not occur again.
  obtain ⟨g, odd, edge, kept⟩ :=
    exists_semiconj_apply_eq (f := (FreeGroup.mk [·])) (fun _ => rfl) d (FreeGroup.mk l)⁻¹
  have vertex : d ∉ l ∧ d.flip ∉ l :=
    ⟨by simp_all, fun mem => map.flip_notMem (.head x) (by simp [mem])⟩
  have rim : d ∉ x ∧ d.flip ∉ x :=
    ⟨(List.nodup_cons.1 map.nodup_boundary).1, fun mem => legs d (.head x) (.tail d mem)⟩
  -- The word at the vertex has the value `1`, and so has its conjugate, the boundary word.
  have one : (FreeGroup.mk l)⁻¹ * FreeGroup.mk x = 1 := by
    simpa [edge, kept l vertex, kept x rim, prod_map_mk, conjClass_le, -FreeGroup.inv_mk] using
      genus odd
  -- The boundary list is reduced too, as it holds no two partners.
  have boundary : FreeGroup.IsReduced x := (isReduced_of_flip_notMem legs).tail
  rw [← reduced.reduce_eq, ← boundary.reduce_eq, FreeGroup.reduce.sound (inv_mul_eq_one.1 one)]

/-! ### Rotating a list -/

/-- A dart of a family lies in the list of some vertex. -/
theorem exists_eq_append_cons (mem : d ∈ dartsOf k) : ∃ x y k', k = (x ++ d :: y) ::ₘ k' := by
  obtain ⟨l, hl, there⟩ := Multiset.mem_bind.1 mem
  obtain ⟨x, y, rfl⟩ := List.append_of_mem there
  exact ⟨x, y, Multiset.exists_cons_of_mem hl⟩

/-- Rotating a list keeps the multiset of darts. -/
theorem dartsOf_rotate : dartsOf ((x ++ y) ::ₘ k) = dartsOf ((y ++ x) ::ₘ k) := by
  simp only [Multiset.cons_bind, ← Multiset.coe_add, add_comm]

/-- Rotating a list keeps maps, their legs and their genus. -/
theorem isMapOfGenus_rotate :
    IsMapOfGenus ((x ++ y) ::ₘ k) out γ ↔ IsMapOfGenus ((y ++ x) ::ₘ k) out γ := by
  simp only [isMapOfGenus_iff, dartsOf_rotate (x := x), GenusLE, Multiset.map_cons, List.map_append,
    List.prod_append, conjClass_mul_comm]

/-! ### Contraction -/

variable (p l) in
/-- The list `l` may *replace* the lists `p`: in any map that contains `p`, putting one vertex with
the list `l` in their place keeps the boundary list and does not raise the genus. -/
def IsReplacedBy : Prop :=
  ∀ k out γ, IsMapOfGenus (p + k) out γ → IsMapOfGenus (l ::ₘ k) out γ

open Classical in
/-- Deleting the loops at a vertex of a map keeps the boundary list and does not raise the genus. -/
theorem IsMapOfGenus.filter_loops (map : IsMapOfGenus (l ::ₘ k) out γ) :
    IsMapOfGenus (l.filter (·.flip ∉ l) ::ₘ k) out γ := by
  -- An edge is a loop at `l` unless it is *open*: one of its darts is missing.
  let Open (d : Dart E) := d ∉ l ∨ d.flip ∉ l
  have closed (d) : Open d → Open d.flip := by grind [d.flip_flip]
  have vertex : l.filter Open = l.filter (·.flip ∉ l) :=
    List.filter_congr (by simp +contextual [Open])
  -- The edges at other vertices and the edges of legs are open, so they are not deleted.
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 map.nodup
  have kept {w : List (Dart E)} (all : ∀ d ∈ w, Open d) : w.filter Open = w :=
    List.filter_eq_self.2 (by simpa using all)
  have others : k.map (·.filter Open) = k.map id :=
    k.map_congr rfl fun w hw => kept fun d hd => .inl (apart d · w hw hd)
  have boundary : out.filter Open = out :=
    kept fun d leg => .inr fun mem => map.flip_notMem leg (by simpa using .inl mem)
  simpa only [Multiset.map_cons, vertex, others, boundary, k.map_id] using map.filter closed

section
variable {N : Type} [Fintype V] [DecidableEq N] {a : V → N}

/-- Let the vertex `v` lie in the cluster `a v`, and let the clusters be connected. All vertices of
the cluster `n` can be merged into one, whose list `w` has all their darts. In any map `w` may take
their place without raising the genus (`IsReplacedBy`). -/
theorem HasConnectedClusters.exists_merged (h : HasConnectedClusters M a) (n) :
    let p := (univ.filter (a · = n)).1.map M
    ∃ w, .ofList w = dartsOf p ∧ IsReplacedBy p w := by
  set S := univ.filter (a · = n)
  obtain empty | ⟨r, hr⟩ := S.eq_empty_or_nonempty
  · exact ⟨[], by simp [empty, IsReplacedBy, isMapOfGenus_iff, GenusLE]⟩
  -- Take a maximal part `K` of the cluster that contains `r` and can be merged.
  let Merges (K : Finset V) :=
    K ⊆ S ∧ ∃ w, .ofList w = dartsOf (K.1.map M) ∧ IsReplacedBy (K.1.map M) w
  obtain ⟨K, root, ⟨part, w, darts, merges⟩, maximal⟩ :=
    Finite.exists_le_maximal (p := Merges) (a := {r}) ⟨by simpa, M r, by simp [IsReplacedBy]⟩
  -- It is the whole cluster. Follow a path from `r`: no edge leads from a vertex `u` of `K` to a
  -- vertex `v` of the cluster outside `K`.
  suffices union : ∀ v, a r = a v → v ∈ K by
    obtain rfl : K = S := part.antisymm fun v hv => union v (by grind)
    exact ⟨w, darts, merges⟩
  refine fun v same => (h r v same).rec (root (by simp)) ?_
  intro u v _ ⟨same, joined⟩ (hu : u ∈ K)
  have member : v ∈ S := by simpa [S, same] using part hu
  by_contra hv
  -- Else write `w = l d z` and `M v = x d⁻¹ y`. Contract the edge, and put it back as a loop.
  obtain ⟨d, near, far⟩ := joined
  have mem : d ∈ Multiset.ofList w := by simpa [darts] using ⟨u, hu, near⟩
  obtain ⟨l, z, rfl⟩ := List.append_of_mem mem
  obtain ⟨x, y, eq⟩ := List.append_of_mem far
  have more : Merges (cons v K hv) := by
    refine ⟨cons_subset.2 ⟨member, part⟩, l ++ (y ++ x) ++ d :: d.flip :: z, ?_,
      fun k out γ map => ?_⟩
    · simpa [← darts, eq, add_comm] using dartsOf_loop.trans (dartsOf_contract (k := 0)).symm
    · exact isMapOfGenus_loop.2 (isMapOfGenus_contract.1 (merges _ out γ (by simpa [eq] using map)))
  exact hv (maximal more (subset_cons hv) (mem_cons_self v K))

variable (p out) in
/-- The map `p` *contracts* to the list `out` of its legs: as a part of a larger map it may be
replaced by one vertex with this list, without raising the genus. For example, two vertices with the
lists `x e` and `e⁻¹ y` contract to `x y`. -/
structure ContractsTo : Prop extends toIsCombinatorialMap : IsCombinatorialMap p out where
  /-- One vertex with the list `out` may replace the lists in `p`. -/
  replaces : IsReplacedBy p out

/-- **Contraction.** If no dart is repeated, each connected cluster contracts to some list of its
legs. -/
theorem HasConnectedClusters.exists_contractsTo (h : HasConnectedClusters M a)
    (once : (dartsOf (univ.1.map M)).Nodup) (n) :
    ∃ out, ContractsTo ((univ.filter (a · = n)).1.map M) out := by
  -- Merge all vertices, then delete the loops. The darts on the other edges remain.
  classical
  obtain ⟨w, darts, merges⟩ := h.exists_merged n
  have part : dartsOf ((univ.filter (a · = n)).1.map M) ≤ dartsOf (univ.1.map M) := by
    simpa only [Multiset.bind_map] using! sum_le_sum_of_subset (subset_univ _)
  refine ⟨w.filter (·.flip ∉ w), ⟨Multiset.nodup_of_le part once, ?_⟩,
    fun k out γ map => (merges k out γ map).filter_loops⟩
  -- The legs of the cluster are the darts in `w` whose partner is not in `w`.
  rw [← darts, Multiset.filter_coe]
  exact congrArg _ (List.filter_congr (by simp))

end

/-- **Contraction does not raise the genus.** Let a map of genus at most `γ` consist of parts `P c`,
and let one vertex with the list `o c` replace each part (`h`). Then the lists `o c` form a map of
genus at most `γ` with the same boundary. -/
theorem IsMapOfGenus.contract {C : Type} {S : Multiset C} {P o}
    (h : ∀ c, IsReplacedBy (P c) (o c))
    (map : IsMapOfGenus (S.bind P) out γ) : IsMapOfGenus (S.map o) out γ := by
  -- Replace one part after the other, beside the lists `k` that have been put in already.
  suffices ∀ k, IsMapOfGenus (S.bind P + k) out γ → IsMapOfGenus (S.map o + k) out γ by
    simpa [map] using this 0
  clear map
  induction S using Multiset.induction with
  | empty => exact fun _ => id
  | cons c S ih =>
    intro k map
    have first : IsMapOfGenus (o c ::ₘ (S.bind P + k)) out γ :=
      h c _ out γ (by simpa [add_assoc] using map)
    simpa using ih (o c ::ₘ k) (by simpa using first)

end PlaneNet
