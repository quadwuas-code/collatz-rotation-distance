import Lib.Combinatorics.SurfaceMap.Defs

/-!
# Maps on surfaces: darts, words and conjugacy classes

This file proves the elementary facts on maps (graphs drawn on surfaces, given as rotation systems)
that `Lib.Combinatorics.SurfaceMap.Tour` and `New.Seed.PlaneGraphs.Discs` use. A *dart* is a
half-edge, and its *partner* is the other half of the edge. A map `k` lists the darts at each vertex
in cyclic order. Its *legs* are the darts whose partner is at no vertex, and `out` lists them. Give
the darts values in a group, inverse ones to partners, and read a list of darts as a word, the
product of its values. The map has genus at most `γ` if the word `out` is always a product of
conjugates of the words at the vertices, each taken once, and of `γ` commutators (`GenusLE`).

In such a family of lists, the number of occurrences of a dart less that of its partner, its
`excess`, is the same at the vertices as in `out` (`GenusLE.excess_eq`): give each dart its own
excess as a value. So if no dart is repeated at the vertices, and `out` contains no dart together
with its partner, the family is a map with the legs `out` (`GenusLE.isMapOfGenus`), as the excess
determines the unpaired elements (`HasBoundary.of_excess_eq`).
The file also has the rules for values of words and for
products of conjugacy classes, the deletion of edges (`IsMapOfGenus.filter`), and the vertex at
which a dart lies (`vertexOf`).
-/

open Finset
open Fintype (card)

namespace PlaneNet

variable {E E' V : Type} {M : V → List (Dart E)} {k : Multiset (List (Dart E))}
  {out : List (Dart E)} {γ : ℕ}

theorem Dart.flip_flip (d : Dart E) : d.flip.flip = d := by simp [Dart.flip]

/-- An edge has only two darts. -/
theorem Dart.eq_or_eq_flip {d d' : Dart E} (h : d'.1 = d.1) : d' = d ∨ d' = d.flip :=
  (Bool.eq_or_eq_not d'.2 d.2).imp (Prod.ext h) (Prod.ext h)

theorem IsAdjacent.symm {u v} (h : IsAdjacent M u v) : IsAdjacent M v u :=
  h.elim fun d ⟨here, there⟩ => ⟨d.flip, there, by rwa [d.flip_flip]⟩

/-! ### The excess of a dart over its partner -/

section Excess
variable {α β : Type} {σ : α → α} {τ : β → β} {f : α → β} {m o : Multiset α} {a : α}

open Classical in
/-- The *excess* of a multiset under an involution `σ`: for each `a`, the number of occurrences of
`a` less that of its partner `σ a`. For darts this is the 1-chain of a multiset of oriented edges.
Two multisets have the same excess if they agree once pairs `{a, σ a}` are cancelled, and the excess
is zero if the elements *pair up*, as in `{a, a, σ a, σ a}`. -/
noncomputable def excess (σ : α → α) : Multiset α →+ α → ℤ where
  toFun m a := m.count a - (m.map σ).count a
  map_zero' := by ext; simp
  map_add' m o := by ext; simp [add_sub_add_comm]

theorem excess_apply [DecidableEq α] (inv : σ.Involutive) (m a) :
    excess σ m a = m.count a - m.count (σ a) := by
  rw [← m.count_map_eq_count' _ inv.injective (σ a), inv]
  simp only [excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  congr!

theorem excess_flip [DecidableEq (Dart E)] (m) (d : Dart E) :
    excess Dart.flip m d = m.count d - m.count d.flip :=
  excess_apply Dart.flip_flip m d

theorem excess_flip_eq_zero [DecidableEq (Dart E)] {m} {d : Dart E} :
    excess Dart.flip m d = 0 ↔ m.count d.flip = m.count d := by
  rw [excess_flip]
  lia

theorem excess_eq_iff : excess σ m = excess σ o ↔ m + o.map σ = o + m.map σ := by
  classical
  simp only [funext_iff, Multiset.ext, excess, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Multiset.count_add, sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, Nat.cast_inj]

/-- Replacing each element by its partner changes the sign of the excess. -/
theorem excess_map_self (inv : σ.Involutive) (m) : excess σ (m.map σ) = -excess σ m := by
  simp [excess, funext_iff, inv _]

/-- A function that takes partners to partners keeps equalities of excesses. -/
theorem excess_map_eq (comm : f.Semiconj σ τ) (h : excess σ m = excess σ o) :
    excess τ (m.map f) = excess τ (o.map f) := by
  simpa [excess_eq_iff, comm _] using congr($(excess_eq_iff.1 h).map f)

/-- For an injective function that takes partners to partners, two multisets have the same excess if
and only if their images have. -/
theorem excess_map_eq_iff (comm : f.Semiconj σ τ) (inj : f.Injective) :
    excess τ (m.map f) = excess τ (o.map f) ↔ excess σ m = excess σ o := by
  rw [excess_eq_iff (σ := σ), ← Multiset.map_eq_map inj]
  simp [excess_eq_iff, comm _]

/-- Unions of multisets with the same excesses have the same excess. -/
theorem excess_bind_congr {C : Type} {S : Multiset C} {m o : C → Multiset α}
    (h : ∀ c, excess σ (m c) = excess σ (o c)) : excess σ (S.bind m) = excess σ (S.bind o) := by
  induction S using Multiset.induction <;> simp [*]

variable (inv : σ.Involutive)
include inv

/-- If `m` has the excess of `o`, an element of `m` has its partner in `m` or lies in `o`. -/
theorem mem_or_mem_of_excess_eq (h : excess σ m = excess σ o) (ha : a ∈ m) : σ a ∈ m ∨ a ∈ o := by
  classical
  have counts := congrFun h a
  simp only [excess_apply inv, ← Multiset.count_pos] at counts ha ⊢
  lia

/-- A multiset has the excess of its boundary. -/
theorem HasBoundary.excess_eq (h : HasBoundary σ m o) : excess σ m = excess σ o := by
  classical
  ext a
  simp only [h.eq_filter, excess_apply inv, Multiset.count_filter,
    Multiset.count_eq_of_nodup h.nodup, inv a]
  by_cases a ∈ m <;> by_cases σ a ∈ m <;> simp [*]

/-- A multiset without a pair `{a, σ a}` that has the excess of `m` is the boundary of `m`, if `m`
has no repetitions. -/
theorem HasBoundary.of_excess_eq (nodup : m.Nodup) (h : excess σ m = excess σ o)
    (reduced : ∀ a ∈ o, σ a ∉ o) : HasBoundary σ m o := by
  classical
  refine ⟨nodup, Multiset.ext.2 fun a => ?_⟩
  have counts := congrFun h a
  simp only [excess_apply inv, Multiset.count_filter, Multiset.count_eq_of_nodup nodup] at counts ⊢
  -- The excess is at most one, and one of `a` and `σ a` does not occur in `o`.
  grind [reduced a, Multiset.count_eq_zero]

omit inv

/-- The boundary consists of the elements that occur while their partner does not. -/
theorem HasBoundary.mem_out (h : HasBoundary σ m o) (a) : a ∈ o ↔ a ∈ m ∧ σ a ∉ m := by
  simp [h.eq_filter]

/-- The partner of a boundary element does not occur: the outer end of a leg lies at no vertex. -/
theorem HasBoundary.flip_notMem (h : HasBoundary σ m o) {a} (ha : a ∈ o) : σ a ∉ m :=
  ((h.mem_out a).1 ha).2

theorem HasBoundary.le (h : HasBoundary σ m o) : o ≤ m := by
  simp [h.eq_filter]

theorem HasBoundary.nodup_boundary (h : HasBoundary σ m o) : o.Nodup :=
  Multiset.nodup_of_le h.le h.nodup

/-- An injective function that takes partners to partners takes boundaries to boundaries. -/
theorem HasBoundary.map (h : HasBoundary σ m o) (comm : f.Semiconj σ τ) (inj : f.Injective) :
    HasBoundary τ (m.map f) (o.map f) := by
  refine ⟨h.nodup.map inj, ?_⟩
  rw [h.eq_filter, Multiset.filter_map]
  congr 2 with a
  rw [Function.comp, ← comm, Multiset.mem_map_of_injective inj]

end Excess

/-! ### Words and conjugacy classes -/

section Words
open FreeGroup
variable {G : Type} [Group G] {f : Dart E → G} {l m : List (Dart E)}

/-- A word that holds no dart together with its partner is reduced. -/
theorem isReduced_of_flip_notMem (loopless : ∀ d ∈ l, d.flip ∉ l) :
    FreeGroup.IsReduced l :=
  (List.pairwise_of_forall_mem_list fun _ ha b hb edge => (Dart.eq_or_eq_flip edge).elim
    (congrArg _) fun eq => absurd (eq ▸ ha) (loopless b hb)).isChain

/-- The value of one dart `d` may be changed to any `t`, and that of its partner to `t⁻¹`. Words
without these two darts are not affected. -/
theorem exists_semiconj_apply_eq (odd : f.Semiconj Dart.flip Inv.inv) (d t) :
    ∃ g : Dart E → G, g.Semiconj Dart.flip Inv.inv ∧ g d = t ∧
      ∀ l : List (Dart E), d ∉ l ∧ d.flip ∉ l → l.map g = l.map f := by
  classical
  let g (a) := if a = d then t else if a = d.flip then t⁻¹ else f a
  have inverse (a) : g a.flip = (g a)⁻¹ := by grind [odd a, inv_inv, Dart.flip, Dart.flip_flip]
  exact ⟨g, inverse, by simp [g], fun l absent => List.map_congr_left (by grind)⟩

/-- In the free group on the edges a word is the product of its letters. -/
theorem prod_map_mk (l : List (Dart E)) : (l.map (mk [·])).prod = mk l := by
  induction l <;> simp [*, one_eq_mk]

/-- A normal subset contains the conjugacy class of `g` if and only if it contains `g`. -/
theorem conjClass_le {g : G} {S : normalSubsets G} : conjClass g ≤ S ↔ g ∈ S.1 :=
  ⟨fun h => h (IsConj.refl g), fun h _ conj => (isConj_iff.1 conj).elim fun a eq => eq ▸ S.2 a g h⟩

@[simp] theorem conjClass_one : conjClass (1 : G) = 1 :=
  Subtype.ext (Set.ext fun _ => isConj_one_right)

/-- A conjugate of `a r b` is a conjugate of `a b` times a conjugate of `r`. -/
theorem conjClass_insert_le (a r b : G) :
    conjClass (a * r * b) ≤ conjClass (a * b) * conjClass r :=
  conjClass_le.2 ⟨_, .refl _, _, isConj_iff.2 ⟨b⁻¹, rfl⟩, by group⟩

theorem conjClass_mul_comm (a b : G) : conjClass (a * b) = conjClass (b * a) :=
  Subtype.ext (isConj_iff.2 ⟨b, by group⟩).conjugatesOf_eq

/-- The genus, read in the free group on the edges: the word `out` is a product of conjugates of the
words at the vertices and of `γ` commutators. -/
theorem GenusLE.conjClass_mk_le (h : GenusLE k out γ) : conjClass (mk out) ≤
    (k.map fun l => conjClass (mk l)).prod * commutators (FreeGroup E) ^ γ := by
  simpa only [prod_map_mk] using h (f := (mk [·])) fun _ => rfl

theorem conjClass_mul_le (g h : G) : conjClass (g * h) ≤ conjClass g * conjClass h := by
  simpa using conjClass_insert_le g h 1

/-- A conjugate of a product is a product of conjugates of the factors. -/
theorem conjClass_prod_le (l : List G) : conjClass l.prod ≤ (l.map conjClass).prod :=
  l.le_prod_of_submultiplicative conjClass conjClass_one.le conjClass_mul_le

/-- A conjugate of `g` times a conjugate of `g⁻¹` is a commutator. -/
theorem conjClass_mul_conjClass_inv_le (g : G) : conjClass g * conjClass g⁻¹ ≤ commutators G := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  obtain ⟨a, rfl⟩ := isConj_iff.1 hx
  obtain ⟨b, rfl⟩ := isConj_iff.1 hy
  exact ⟨a * g * a⁻¹, b * a⁻¹, by simp only [commutatorElement_def]; group⟩

/-- Renaming the darts by a function that takes partners to partners does not raise the genus. -/
theorem GenusLE.map (h : GenusLE k out γ) {f : Dart E → Dart E'}
    (comm : f.Semiconj Dart.flip Dart.flip) : GenusLE (k.map (·.map f)) (out.map f) γ := by
  -- Give each dart the value of its image.
  intro G _ g odd
  simpa only [List.map_map, Multiset.map_map, Function.comp_def] using h (comm.trans odd)

open Pointwise in
/-- Give the darts (half-edges) values in a commutative group, inverse ones to the two darts of an
edge. For lists `k` on a surface of any genus with the rim `out` (`GenusLE`), the product of the
values along `out` is the product of the values of all darts in `k`. -/
theorem GenusLE.prod_map_eq {G : Type} [CommGroup G] (h : GenusLE k out γ) {f : Dart E → G}
    (odd : f.Semiconj Dart.flip Inv.inv) : (out.map f).prod = ((dartsOf k).map f).prod := by
  -- Conjugacy classes are single elements, so they multiply as these do. Commutators are trivial.
  let c : G →* normalSubsets G :=
    ⟨⟨conjClass, conjClass_one⟩, fun g h => by ext; simp [conjClass, conjugatesOf, eq_comm]⟩
  have abelian : commutators G = 1 := by
    ext g
    simp [commutators, commutatorSet, commutatorElement_def, eq_comm]
  have le : c (out.map f).prod ≤ c ((dartsOf k).map f).prod :=
    calc _ ≤ (k.map fun l => c (l.map f).prod).prod * commutators G ^ γ := h odd
      _ = c (k.map fun l => (l.map f).prod).prod := by simp [abelian, map_multiset_prod]
      _ = _ := by simp [Multiset.map_bind]
  exact (isConj_iff_eq.1 (conjClass_le.1 le)).symm

/-- **Counting darts on a surface.** The number of occurrences of a dart less that of its partner is
the same in the lists at the vertices as in the boundary list `out`. -/
theorem GenusLE.excess_eq (h : GenusLE k out γ) :
    excess Dart.flip (dartsOf k) = excess Dart.flip out := by
  -- Give each dart its own excess as a value. Then a product of values is the excess of the darts.
  let f (d : Dart E) := Multiplicative.ofAdd (excess Dart.flip {d})
  have odd (d) : f d.flip = (f d)⁻¹ := excess_map_self Dart.flip_flip {d}
  have value (m : Multiset (Dart E)) : (m.map f).prod = .ofAdd (excess Dart.flip m) := by
    induction m using Multiset.induction <;> simp [f, *, ← Multiset.singleton_add]
  exact (value _).symm.trans ((h.prod_map_eq odd).symm.trans (value out))

end Words

/-! ### Maps -/

/-- The inner darts of the lists `k` *pair up*: the two darts of each edge in `A` occur equally
often. Nothing is asked of the legs, the edges in `Λ`. -/
def InnerDartsPairUp {Λ A : Type} (k : Multiset (List (Dart (Λ ⊕ A)))) : Prop :=
  ∀ a b, excess Dart.flip (dartsOf k) (.inr a, b) = 0

/-- A family of genus at most `γ` that repeats no dart is a map with the boundary list `out`, if no
dart lies in `out` together with its partner. -/
theorem GenusLE.isMapOfGenus (h : GenusLE k out γ) (once : (dartsOf k).Nodup)
    (reduced : ∀ d ∈ out, d.flip ∉ out) : IsMapOfGenus k out γ where
  toIsCombinatorialMap := .of_excess_eq Dart.flip_flip once h.excess_eq reduced
  genusLE := h

/-- So a map of genus at most `γ` is a family of genus at most `γ` that repeats no dart and whose
boundary list holds no two partners. -/
theorem isMapOfGenus_iff_nodup : IsMapOfGenus k out γ ↔
    GenusLE k out γ ∧ (dartsOf k).Nodup ∧ ∀ d ∈ out, d.flip ∉ out :=
  ⟨fun map => ⟨map.genusLE, map.nodup, fun _ leg partner =>
    map.flip_notMem leg (Multiset.mem_of_le map.le partner)⟩,
      fun ⟨h, once, reduced⟩ => h.isMapOfGenus once reduced⟩

/-- A planar family without repeated darts is a disc. -/
theorem GenusLE.isDisc {A : Type} {q} {k} (planar : GenusLE k (legDarts A q) 0)
    (nodup : (dartsOf k).Nodup) : IsDisc k :=
  planar.isMapOfGenus nodup (by simp [legDarts, Dart.flip])

/-- One vertex that holds all legs is a disc. -/
theorem isDisc_legDarts {A : Type} {q} : IsDisc {legDarts A q} :=
  GenusLE.isDisc (by simp [GenusLE]) (by simp [legDarts, List.nodup_ofFn, Function.Injective])

/-- A disc has the inner end of each leg. -/
theorem IsMapOfGenus.leg_mem {A : Type} {q} {k : Multiset (List (Dart (Fin q ⊕ A)))}
    (disc : IsDisc k) (i) : (.inl i, false) ∈ dartsOf k :=
  Multiset.mem_of_le disc.le (List.mem_ofFn.2 ⟨i, rfl⟩)

/-- Let the property `p` of darts pass to partners. Deleting the edges whose darts lack it leaves a
map, and does not raise the genus. -/
theorem IsMapOfGenus.filter (map : IsMapOfGenus k out γ) {p : Dart E → Prop} [DecidablePred p]
    (closed : ∀ d, p d → p d.flip) : IsMapOfGenus (k.map (·.filter p)) (out.filter p) γ := by
  have legs (d) : d ∈ out ↔ d ∈ dartsOf k ∧ d.flip ∉ dartsOf k := map.mem_out d
  refine GenusLE.isMapOfGenus (fun G _ f odd => ?_) ?_ (by grind)
  · -- Give the darts of the deleted edges the value `1`.
    let g (d) := if p d then f d else 1
    have value (l : List (Dart E)) : (l.map g).prod = ((l.filter p).map f).prod := by
      induction l <;> grind [one_mul]
    have inverse (d) : g d.flip = (g d)⁻¹ := by grind [odd d, inv_one, d.flip_flip]
    simpa only [value, Multiset.map_map] using! map.genusLE inverse
  · simpa [Multiset.filter_bind, Multiset.bind_map] using map.nodup.filter p

/-- The darts of a family of lists, vertex by vertex. -/
theorem dartsOf_univ [Fintype V] : dartsOf (univ.1.map M) = ∑ v, .ofList (M v) :=
  Multiset.bind_map ..

/-- If no dart occurs twice in the family `M`, a dart lies at one vertex only. -/
theorem eq_of_nodup_dartsOf [Fintype V] (once : (dartsOf (univ.1.map M)).Nodup) (u v d)
    (hu : d ∈ M u) (hv : d ∈ M v) : u = v := by
  rw [dartsOf_univ] at once
  exact by_contra fun ne => Multiset.disjoint_left.1
    ((Multiset.nodup_bind.1 once).2.forall (mem_univ u) (mem_univ v) ne) hu hv

/-- No dart occurs twice after adding the list `l` if and only if this holds for `l` and for the
other lists, and `l` shares no dart with them. -/
theorem nodup_dartsOf_cons {l} : (dartsOf (l ::ₘ k)).Nodup ↔
    l.Nodup ∧ (dartsOf k).Nodup ∧ ∀ d ∈ l, ∀ m ∈ k, d ∉ m := by
  simp [Multiset.nodup_add, Multiset.disjoint_left, -Prod.forall, -Multiset.nodup_bind]

variable (M) in
/-- A vertex of `M` at which the dart `d` lies, or an arbitrary vertex if there is none. If no dart
is repeated, the vertex is unique (`vertexOf_eq`). -/
noncomputable def vertexOf [Nonempty V] (d : Dart E) : V := Classical.epsilon (d ∈ M ·)

/-- If no dart is repeated and `d` lies at the vertex `v`, then `vertexOf M d = v`. -/
theorem vertexOf_eq [Fintype V] [Nonempty V] {v d} (nodup : (dartsOf (univ.1.map M)).Nodup)
    (hd : d ∈ M v) : vertexOf M d = v :=
  eq_of_nodup_dartsOf nodup _ _ d (Classical.epsilon_spec (p := (d ∈ M ·)) ⟨v, hd⟩) hd

end PlaneNet
