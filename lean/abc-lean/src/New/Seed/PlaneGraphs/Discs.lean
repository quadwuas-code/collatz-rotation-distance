import Lib.Combinatorics.SurfaceMap.Basic

/-!
# Possible vertices whose gluings are discs

The folder `PlaneGraphs` supplies the planarity conditions for step 1 (Seed). There a number is
written as a weighted count of all graphs that can be glued from a given stock of vertices
(`VertexModels`), so the graph is not fixed, and every gluing has to be planar, or of small genus,
before the graphs can be cut up and redrawn with fewer vertices. `Discs` defines the planar property
of a stock. `Substitution`
shows that it is kept when vertices are replaced by plane graphs of degree at most four.
`PlanarityCertificate` has the main theorems: short labels on the edges, tested at each vertex,
enforce the property. Read the files in this order. The smallest picture, with two legs `0`, `1` and
one inner edge `a`, is a stock of three vertices that glue to two discs:
```
  ──0── u ──a── v ──1──        ──0── w ──1──
```

A *dart* is a half-edge, its *partner* is the other half, and a vertex is the cyclic list of its
darts. Edges in `Λ ⊕ A` or `Fin (e + 1) ⊕ A` are *legs* (left) or inner edges (right). The dart
`(inl i, false)` is the inner end of the leg `i`, which lies at a vertex; `legDarts` lists these in
order. A finite family of lists is a *map* (a rotation system, `IsCombinatorialMap`) if no dart
occurs twice, and a *disc* (`IsDisc`) if it is also
planar with the legs in this order. Planarity (`GenusLE` with genus `0`) is an equation, as for
van Kampen diagrams: read a dart and its partner as a group element and its inverse; then the word
of the legs is a product of conjugates of the words at the vertices, one of each. With `x₀`, `x₁`
for the legs, `u` and `v` give `(x₀ a) (a⁻¹ x₁) = x₀ x₁`. Each handle allows one commutator as a
further factor.

A stock of lists is good if every finite family taken from it that satisfies a counting condition is
a graph of the right kind. Families may repeat lists, as local tests only count darts; that no
repeat occurs is part of the conclusion. The lists *form discs* (`FormsDiscs`) if the nonempty
families in which inner darts pair up and the leg `0` is counted at most once (`ClosesInside`) are
discs. These are connected, as a component without the leg `0` would be such a family too. The list
of all legs forms discs (`formsDiscs_legDarts`).
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E H A : Type} {e : ℕ}

/-! ### The darts of a family of lists -/

/-- If all degrees are at most four, there are at most four times as many darts as vertices. -/
theorem card_dartsOf_le {M : H → List (Dart E)} (deg : ∀ h, (M h).length ≤ 4) (m : Multiset H) :
    (dartsOf (m.map M)).card ≤ 4 * m.card := by
  simpa [mul_comm] using! Multiset.sum_le_card_nsmul (m.map (M · |>.length)) 4 (by simp [deg])

/-- A family of nonempty lists that repeats no dart repeats no member. -/
theorem nodup_of_nodup_dartsOf {M : H → List (Dart E)} (ne : ∀ h, M h ≠ []) {m : Multiset H}
    (once : (dartsOf (m.map M)).Nodup) : m.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 fun s rest twice => ?_
  have mem := List.head_mem (ne s)
  rw [twice, Multiset.map_cons] at once
  obtain ⟨-, -, apart⟩ := nodup_dartsOf_cons.1 once
  exact apart _ mem _ (by simp) mem

/-! ### Lists that form discs -/

variable {k : Multiset (List (Dart (Fin (e + 1) ⊕ A)))}

variable (k) in
/-- The counting condition under which lists are glued to one disc. The edges are the legs `0, …, e`
and inner ones. Of the legs only `0` is counted: when discs are joined along the others
(`VertexModels.Gluing`), nothing is known of those beforehand. -/
@[mk_iff] structure ClosesInside : Prop where
  /-- The two darts of each inner edge occur equally often. -/
  inner : InnerDartsPairUp k
  /-- The inner end of the leg `0` occurs at most once more than the outer end. -/
  leg : excess Dart.flip (dartsOf k) (.inl 0, false) ≤ 1
  /-- The family is not empty. -/
  ne_zero : k ≠ 0

/-- The counting condition holds if the inner darts pair up and the leg `0` is counted once. -/
theorem closesInside_of_eq_one (inner : InnerDartsPairUp k)
    (once : excess Dart.flip (dartsOf k) (.inl 0, false) = 1) : ClosesInside k :=
  ⟨inner, once.le, fun empty => by simp [empty] at once⟩

/-- All graphs that can be glued from the lists `M h` are discs with the legs `0, …, e`: a finite
family of the lists, repeats allowed, that satisfies the counting condition (`ClosesInside`) has no
dart twice and is planar with all legs in their order. For example, let `e = 1`, write `0, 1` for
the inner ends of the legs and `a, a'` for the darts of an inner edge. The lists `[0, a]` and
`[a', 1]` form discs. With the list `[a']` added they do not, as `[0, a]` and `[a']` close up
without the leg `1`. -/
def FormsDiscs (M : H → List (Dart (Fin (e + 1) ⊕ A))) : Prop :=
  ∀ m : Multiset H, ClosesInside (m.map M) → IsDisc (m.map M)

/-- **Discs are connected.** Let the lists `M v` form discs. A family `S` of them whose inner darts
pair up, such as a part of a disc that no inner edge leaves, is empty unless it holds the leg
`0`. -/
theorem FormsDiscs.eq_zero {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {S}
    (members : ∀ l ∈ S, l ∈ Set.range M) (inner : InnerDartsPairUp S)
    (rootless : (.inl 0, false) ∉ dartsOf S) : S = 0 := by
  -- Otherwise it is a disc, which holds all legs.
  have leg : excess Dart.flip (dartsOf S) (.inl 0, false) ≤ 1 := by
    rw [excess_flip, Multiset.count_eq_zero.2 rootless]
    lia
  have : CanLift _ H M (· ∈ Set.range M) := ⟨fun _ => id⟩
  lift S to Multiset H using members
  exact by_contra fun ne => rootless ((h S ⟨inner, leg, ne⟩).leg_mem 0)

/-- Lists that form discs are not empty. -/
theorem FormsDiscs.ne_nil {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) (v) :
    M v ≠ [] := fun empty => by
  simpa [InnerDartsPairUp, empty] using h.eq_zero (S := {M v}) (by simp)

/-- Lists taken from lists that form discs form discs. -/
theorem FormsDiscs.comp {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M) {H' : Type} {M'}
    (g : H' → H) (eq : ∀ h, M' h = M (g h)) : FormsDiscs M' := by
  obtain rfl := funext eq
  exact fun m => by simpa using h (m.map g)

/-- The only graph glued from the list of all legs is a single vertex, which is a disc. -/
theorem formsDiscs_legDarts : FormsDiscs fun _ : Unit => legDarts Empty (e + 1) := by
  rintro m ⟨-, once, ne⟩
  -- Each vertex has the leg `0` once, so there is just one vertex.
  have count : excess Dart.flip (dartsOf (m.map fun _ => legDarts Empty (e + 1))) (.inl 0, false) =
      m.card := by
    simp [Multiset.bind, Multiset.join, excess_flip, legDarts, Dart.flip, List.ofFn_succ]
  have some : 0 < m.card := Multiset.card_pos.2 (mt Multiset.map_eq_zero.2 ne)
  have one : m.card = 1 := by lia
  simpa [one] using isDisc_legDarts

end PlaneNet
