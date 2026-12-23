import Lib.Combinatorics.SurfaceMap.Basic

/-!
# A linear bound for the number of edges of a map of small genus

This file shows that a graph on a surface of small genus has few edges, as
`Lib.Combinatorics.SurfaceMap.Division` needs. Let `M` be a map, given by a cyclic list of *darts*
(half-edges) at each vertex, of genus at most `γ` (`IsMapOfGenus`). Among any `n` vertices at most
`12 (n + γ)` ordered pairs of different ones are joined by an edge (`IsMapOfGenus.card_le`).
The layer cake formula turns this into a bound with weights (`IsMapOfGenus.sum_min_le`).

The proof keeps only the edges between different ones of the `n` vertices. It works in the free
group on the edges, where `1` is then a product of conjugates of the words at
the vertices and of `γ` commutators. Colour each dart by its vertex, and let `φ g` be the number of
changes of colour along the reduced word of `g⁻¹`, less that for `g` (`countingQuasimorphism`). Then
`φ` is a quasimorphism (`IsQuasimorphism`), additive up to a bounded error. So its values on the
words at the `n` vertices add up to `O(n + γ)`, and its value at a vertex is at least the number of
neighbours less one.

Reference: Brooks, Some remarks on bounded cohomology, 1981 (counting quasimorphisms; here for a set
of two-letter words); Bavard, Longueur stable des commutateurs, 1991; Calegari, scl, 2009, ch. 2;
Mohar, Thomassen, Graphs on Surfaces, 2001 (a sharper bound on edges, by Euler's formula).
-/

open Finset commutatorElement

namespace PlaneNet

variable {E V C : Type} {M : V → List (Dart E)} {out : List (Dart E)} {γ : ℕ}

/-! ### Quasimorphisms -/

/-- An antisymmetric quasimorphism of defect at most `D`: an odd function on a group that is
additive up to `D`. The bound `φ (g h) ≤ φ g + φ h + D` follows from the two fields by inversion. -/
structure IsQuasimorphism {G : Type} [Group G] (φ : G → ℤ) (D : ℤ) : Prop where
  add_le : ∀ g h, φ g + φ h ≤ φ (g * h) + D
  inv : ∀ g, φ g⁻¹ = -φ g

/-- **Quasimorphisms bound the genus** (the estimate behind the easy half of Bavard's duality). If
`g` is a product of conjugates of the `r i` for `i ∈ s` and of `γ` commutators, then the values
`φ (r i)` add up to at most `φ g + (3 #s + 4 γ) D`. -/
theorem IsQuasimorphism.sum_le {G ι : Type} [Group G] {φ : G → ℤ} {D : ℤ}
    (hφ : IsQuasimorphism φ D) {s : Finset ι} {r : ι → G} {g : G}
    (hg : g ∈ ((∏ i ∈ s, conjClass (r i)) * commutators G ^ γ).1) :
    ∑ i ∈ s, φ (r i) ≤ φ g + (3 * #s + 4 * γ) * D := by
  -- Conjugation changes `φ` by at most `2 D`, as the values at `a` and `a⁻¹` cancel. A commutator
  -- is a conjugate of `b` times `b⁻¹`. Splitting off a factor costs another `D`.
  have conj (a b) : φ b ≤ φ (a * b * a⁻¹) + 2 * D := by
    linear_combination hφ.add_le a b + hφ.add_le (a * b) a⁻¹ - hφ.inv a
  have commutator (a b : G) : 0 ≤ φ ⁅a, b⁆ + 3 * D := by
    rw [commutatorElement_def]
    linear_combination conj a b + hφ.add_le (a * b * a⁻¹) b⁻¹ - hφ.inv b
  have handles (n : ℕ) : ∀ c ∈ (commutators G ^ n).1, 0 ≤ φ c + 4 * n * D := by
    induction n with
    | zero =>
      rintro _ rfl
      grind [hφ.inv 1, inv_one]
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      rintro _ ⟨c, hc, _, ⟨a, b, rfl⟩, rfl⟩
      linear_combination ih c hc + commutator a b + hφ.add_le c ⁅a, b⁆
  induction s using cons_induction generalizing g with
  | empty => simpa using handles γ g (by simpa using hg)
  | cons i s hi ih =>
    rw [prod_cons, mul_assoc] at hg
    obtain ⟨x, hx, y, hy, rfl⟩ := hg
    obtain ⟨a, rfl⟩ := isConj_iff.1 hx
    rw [sum_cons, card_cons, Nat.cast_succ]
    linear_combination conj a (r i) + ih hy + hφ.add_le (a * r i * a⁻¹) y

/-! ### Changes of colour along reduced words -/

section Changes
open FreeGroup
variable [DecidableEq C]

/-- The number of places at which consecutive entries of a list differ. For example, the list
`[a, a, b, a]` with `a ≠ b` has two changes. -/
def changes : List C → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + changes (b :: l)
  | _ => 0

/-- The concatenation of two lists has as many changes as the two lists together, or one more. -/
theorem changes_append (l m : List C) :
    changes l + changes m ≤ changes (l ++ m) ∧ changes (l ++ m) ≤ changes l + changes m + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [changes]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> cases m <;> grind [changes]

/-- The number of distinct entries of a list is at most its number of changes plus one. -/
theorem card_toFinset_le_changes (l : List C) : #l.toFinset ≤ changes l + 1 := by
  fun_induction changes l with
  | case1 a b l ih => grind [List.toFinset_cons, card_insert_le a (b :: l).toFinset]
  | case2 l => rcases l with _ | ⟨_, _ | _⟩ <;> simp_all

theorem changes_eq_zero {l : List C} {a} (same : ∀ b ∈ l, b = a) : changes l = 0 := by
  fun_induction changes l <;> simp_all

/-- Let the words `l⁻¹` and `m` be reduced. What remains of `l⁻¹ m` after cancelling the longest
common beginning `y` of `l` and `m` is reduced. -/
theorem exists_cancel {l m : List (Dart E)} (hl : IsReduced (invRev l)) (hm : IsReduced m) :
    ∃ x y z, l = y ++ x ∧ m = y ++ z ∧ IsReduced (invRev x ++ z) := by
  induction l generalizing m with
  | nil => exact ⟨[], [], m, rfl, rfl, hm⟩
  | cons a l ih =>
    by_cases same : a ∈ m.head?
    · -- Both words begin with `a`.
      obtain ⟨m, rfl⟩ := List.head?_eq_some_iff.1 same
      obtain ⟨x, y, z, rfl, rfl, reduced⟩ :=
        ih (hl.infix ⟨[], _, invRev_cons.symm⟩) (hm.infix (List.suffix_cons ..).isInfix)
      exact ⟨x, a :: y, z, rfl, rfl, reduced⟩
    · -- Nothing cancels at the junction.
      exact ⟨_, [], m, rfl, rfl, List.isChain_append.2 ⟨hl, hm, by simp [invRev]; grind⟩⟩

variable (colour : Dart E → C)

/-- The *counting quasimorphism* of a colouring of the letters (darts): the number of changes of
colour along the inverse of a word, less that along the word. On reduced words it is a quasimorphism
of the kind introduced by Brooks, used to count the neighbours of a vertex. It need not vanish,
since a dart and its partner (the inverse letter) may have different colours. For example, colour
darts by their vertices. If three darts at one vertex lead to `u`, `u`, `v` in this order, with
`u ≠ v`, then their word has no change and its inverse has one, so the value is `1`. -/
def countingQuasimorphism (l : List (Dart E)) : ℤ :=
  changes ((invRev l).map colour) - changes (l.map colour)

/-- **Brooks' counting function is a quasimorphism**: its value on the reduced word of an element
of a free group is odd and additive up to `3`. -/
theorem isQuasimorphism_countingQuasimorphism [DecidableEq E] :
    IsQuasimorphism (fun g : FreeGroup E => countingQuasimorphism colour g.toWord) 3 := by
  -- On words the function is odd, and it is additive up to one at a junction.
  let ψ := countingQuasimorphism colour
  have odd (l) : ψ (invRev l) = -ψ l := by simp [ψ, countingQuasimorphism]
  have junction (l m) : ψ l + ψ m ≤ ψ (l ++ m) + 1 ∧ ψ (l ++ m) ≤ ψ l + ψ m + 1 := by
    have forwards := changes_append (l.map colour) (m.map colour)
    have backwards := changes_append ((invRev m).map colour) ((invRev l).map colour)
    simp only [ψ, countingQuasimorphism, invRev_append, List.map_append]
    lia
  refine ⟨inv_surjective.forall.2 fun g h => ?_, fun g => by simpa only [toWord_inv] using odd _⟩
  -- For a product `g⁻¹ h` write `g = y x` and `h = y z` with `x⁻¹ z` reduced: three junctions.
  obtain ⟨x, y, z, hg, hh, reduced⟩ :=
    exists_cancel (l := g.toWord) (by simp [← toWord_inv, isReduced_toWord]) h.isReduced_toWord
  have product : (g⁻¹ * h).toWord = invRev x ++ z := by
    rw [← reduced.reduce_eq, ← toWord_mk, ← g.mk_toWord, ← h.mk_toWord, hg, hh]
    simp [← mul_mk, ← inv_mk, mul_assoc]
  rw [toWord_inv, hg, hh, product, invRev_append]
  linear_combination
    (junction (invRev x) (invRev y)).2 + (junction y z).2 + (junction (invRev x) z).1 + odd y

/-- If all darts of a word have one colour, then the number of colours of their partners is at most
the value of the counting quasimorphism on the word plus one. -/
theorem card_colours_le_countingQuasimorphism {l : List (Dart E)} {own : C}
    (same : ∀ d ∈ l, colour d = own) :
    #(l.map (colour ·.flip)).toFinset ≤ countingQuasimorphism colour l + 1 := by
  -- The word has no change, and its inverse lists the partners.
  have partners := card_toFinset_le_changes ((invRev l).map colour)
  rw [countingQuasimorphism, changes_eq_zero (l := l.map colour) (List.forall_mem_map.2 same)]
  simpa [invRev, Function.comp_def, Dart.flip, ← Nat.cast_le (α := ℤ)] using partners

end Changes

/-! ### Pairs of neighbours -/

open Classical FreeGroup in
/-- **Few pairs of neighbours.** Let the map `M` have genus at most `γ`; loops and multiple edges
are allowed. Then at most `12 (#U + γ)` ordered pairs of different vertices in a set `U` are joined
by an edge. Here `12 = 4 * 3` is the cost of a commutator in `IsQuasimorphism.sum_le`; a vertex
costs less. Euler's formula would give `6` for a vertex. -/
theorem IsMapOfGenus.card_le [Fintype V] [Nonempty V] (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (U : Finset V) :
    #{p ∈ U ×ˢ U | p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2} ≤ 12 * (#U + γ) := by
  -- Keep only the edges between two different vertices in `U`. The words `W v` remain.
  have once := hγ.nodup
  have apart := eq_of_nodup_dartsOf once
  let Kept (d : Dart E) := ∃ v ∈ U, ∃ u ∈ U, v ≠ u ∧ d ∈ M v ∧ d.flip ∈ M u
  have closed (d) : Kept d → Kept d.flip := by grind [d.flip_flip]
  let W (v) := (M v).filter Kept
  have legs : out.filter Kept = [] := List.filter_eq_nil_iff.2 fun d leg kept => by
    obtain ⟨v, hv, u, hu, ne, here, there⟩ := of_decide_eq_true kept
    exact hγ.flip_notMem leg (by simpa using ⟨u, there⟩)
  have empty (v) (hv : v ∉ U) : W v = [] := List.filter_eq_nil_iff.2 (by grind)
  -- The genus is at most `γ` for these words too, and only those at `U` are not empty.
  have null : 1 ≤ (∏ v ∈ U, conjClass (FreeGroup.mk (W v))) * commutators _ ^ γ := by
    rw [prod_subset U.subset_univ (by simp +contextual [empty, ← one_eq_mk])]
    simpa only [Multiset.map_map, Function.comp, legs, ← one_eq_mk, conjClass_one] using!
      (hγ.filter closed).genusLE.conjClass_mk_le
  -- Colour a dart by its vertex. Each neighbour in `U` is the colour of a partner.
  let φ := countingQuasimorphism (vertexOf M)
  let near (v) := {u ∈ U | v ≠ u ∧ IsAdjacent M v u}
  have seen (v) (hv : v ∈ U) : near v ⊆ ((W v).map (vertexOf M ·.flip)).toFinset := fun u hu => by
    obtain ⟨hu, ne, d, here, there⟩ := mem_filter.1 hu
    have kept : Kept d := ⟨v, hv, u, hu, ne, here, there⟩
    simpa [W, -Prod.exists] using ⟨d, ⟨here, kept⟩, vertexOf_eq once there⟩
  have few (v) (hv : v ∈ U) : #(near v) ≤ φ (W v) + 1 := by
    grw [seen v hv]
    exact card_colours_le_countingQuasimorphism _ fun _ hd => vertexOf_eq once
      (List.mem_of_mem_filter hd)
  -- A kept dart and its partner lie at different vertices. So the words are reduced, and the genus
  -- bounds the sum of the values of the counting quasimorphism on them.
  have loopless (v) : ∀ d ∈ W v, d.flip ∉ W v := by grind
  have reduced (v) : reduce (W v) = W v := (isReduced_of_flip_notMem (loopless v)).reduce_eq
  have total : ∑ v ∈ U, φ (W v) ≤ (3 * #U + 4 * γ) * 3 := by
    simpa [reduced, φ, countingQuasimorphism] using
      (isQuasimorphism_countingQuasimorphism (vertexOf M)).sum_le (null rfl)
  zify
  calc _ = ∑ v ∈ U, (#(near v) : ℤ) := by simp only [near, card_filter, sum_product, Nat.cast_sum]
    _ ≤ ∑ v ∈ U, φ (W v) + #U := by simpa [sum_add_distrib] using sum_le_sum few
    _ ≤ _ := by linarith [total]

/-- The layer cake formula: a sum of natural numbers `f x ≤ B` is the sum over `t < B` of the number
of `x` with `t < f x`. -/
theorem sum_eq_sum_card_lt {α : Type} {S : Finset α} {f : α → ℕ} {B : ℕ} (le : ∀ x, f x ≤ B) :
    ∑ x ∈ S, f x = ∑ t ∈ range B, #{x ∈ S | t < f x} := by
  -- Count the pairs `(x, t)` with `t < f x` in two ways.
  have below (x) : {t ∈ range B | t < f x} = range (f x) := by grind
  simpa [bipartiteAbove, below] using!
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := range B) (f · > ·)

open Classical in
/-- **Few pairs of neighbours, with weights** (compare Chiba, Nishizeki, Arboricity and subgraph
listing algorithms, 1985, Lemma 2). Let the map `M` have genus at most `γ`, and give its vertices
weights `w v ≤ B`. Then the smaller of the two weights, summed over the ordered pairs of different
neighbours, is at most `12 (∑ v, w v + γ B)`. -/
theorem IsMapOfGenus.sum_min_le [Fintype V] [Nonempty V] {w : V → ℕ} {B : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (hB : ∀ v, w v ≤ B) :
    ∑ p : V × V with p.1 ≠ p.2 ∧ IsAdjacent M p.1 p.2, min (w p.1) (w p.2) ≤
      12 * (∑ v, w v + γ * B) := by
  -- For each `t < B` count the pairs of neighbours among the vertices of weight above `t`.
  rw [sum_eq_sum_card_lt hB, sum_eq_sum_card_lt fun _ => inf_le_of_left_le (hB _)]
  calc _ ≤ ∑ t ∈ range B, 12 * (#{v | t < w v} + γ) :=
        sum_le_sum fun t _ => (card_le_card (by grind)).trans (hγ.card_le _)
    _ = _ := by simp [sum_add_distrib, ← mul_sum, mul_comm B]

end PlaneNet
