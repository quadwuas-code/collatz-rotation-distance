import Lib.Circuit.Cost
import New.Seed.Uncrossing.ThinCycles
import New.Seed.Uncrossing.NonCrossing

/-!
# The patch lemma: networks of bounded size are sums of small planar counts

This is the main file of `Uncrossing`, the part of step 1 (Seed) that draws a consequence from
`¬HasNonTreeFunctional K`, the assumption that every functional gives four points the distances of a
tree. The input is a *network* (`IsSmallNetwork`): `P` *parties* test bits on the *chords*
of any multigraph, at most `n` at each, and the first `q` parties read one *datum* each. The
output terms are *planar counts* (`IsPlanarCount`): contractions of 0–1 tensors on plane graphs
with `q` *legs* (open edges) that carry these data.

Main result (`eventually_isSumOfPlanarCounts`): for large `n`, `q ≥ 1` data of `n` to `3 n` bits and
`b = O(n)`, each multiple of the network is modulo `2 ^ b` a sum of at most `2 ^ (100 n)` terms
`(-2) ^ e g`, *main terms* with at most `q` vertices and *error terms* with at most `(2 P + 1) ^ 2`
vertices and `e ≤ 1`. The use: in `VertexReduction.PatchReplacement` the network counts the fillings
of a bounded piece (*patch*) of a plane graph, with on average far fewer legs than vertices. Its
multiples by powers of `-2` give its digits in the base `-2` as exact sums
(`IsPlanarCount.exists_digits`), and in these the error terms are tiny.

Idea: put the parties in a row. Two thick bundles of chords with interlaced ends are the diagonals
of a square; `HasThinApproximation`, where the assumption enters, replaces them by chords on the
sides and an error. This lowers the `potential`. Without crossings `q` vertices suffice
(`NonCrossing`). Read `PlanarContraction` (with the glossary), `Grid`, `Network`, `NonCrossing`,
`ThinCycles` and this file.
-/

open Finset
open Fintype (card)

/-- Expansion in the base `-2`: modulo `2 ^ b` every integer has an expansion with `b` digits, each
`0` or `1`. -/
theorem Int.exists_modEq_sum_neg_two_pow (b : ℕ) (a : ℤ) : ∃ digit : Fin b → ℤ,
    (∀ i, digit i ∈ ({0, 1} : Set ℤ)) ∧ a ≡ ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ b] := by
  -- Split off the last digit.
  induction b generalizing a with
  | zero => simp [Int.modEq_one]
  | succ b ih =>
    obtain ⟨digit, mem, rest⟩ := ih (-(a / 2))
    refine ⟨Fin.cons (a % 2) digit, Fin.cases a.emod_two_eq_zero_or_one mem, ?_⟩
    calc a = a % 2 - 2 * -(a / 2) := by omega
      _ ≡ a % 2 - 2 * ∑ d : Fin b, (-2) ^ d.1 * digit d [ZMOD 2 ^ (b + 1)] :=
          pow_succ' (2 : ℤ) b ▸ rest.mul_left'.sub_left _
      _ = _ := by simp [Fin.sum_univ_succ, pow_succ', mul_sum, mul_assoc, sub_eq_add_neg]

/-- A family of types with at most `n` elements each has at most `n` times as many elements as it
has members. -/
theorem Fintype.card_sigma_le {α : Type*} {β : α → Type*} [Fintype α] [∀ a, Fintype (β a)]
    {n : ℕ} (h : ∀ a, card (β a) ≤ n) : card (Sigma β) ≤ card α * n :=
  Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun a _ => h a)

namespace PlaneNet

variable {P a n q r : ℕ}

/-! ### Counting chords

A multigraph is a multiset of unordered pairs, `degree v` counts the chords at `v`, and `mapEnds c`
places the corners `0, 1, 2, 3` of a square at parties `c 0 < c 1 < c 2 < c 3` in the row.
```
  ┌─────┐                         ┌────────┐
  │  ┌──┼──┐      ┌──┐  ┌──┐      │  ┌──┐  │
  0  1  2  3      0  1  2  3      0  1  2  3
  diagonals       sides 0         sides 1
```
A *thin cycle* (`thinCycles n`) is a sum of at most `n` copies of `sides 0` and `sides 1`. -/

/-- The potential of a multigraph on parties in a row: for each interval of parties count the chords
that leave it (`cutSize`), and add up. The potential drops when the diagonals of a square are
replaced by two opposite sides, which bounds the number of such steps. For `P = 4` it is `12` for
`diagonals`, `8` for `sides 0` and `10` for `sides 1`. -/
noncomputable def potential : Multiset (Sym2 (Fin P)) →+ ℕ :=
  ∑ I : Fin P × Fin P, cutSize (.Icc I.1 I.2)

/-- A multigraph on `P` parties whose chords have multiplicity at most `w` has at most
`(P + 1) ^ 2 w` chords, as there are `(P + 1).choose 2` unordered pairs of parties. -/
theorem card_le_of_count_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (rare : ∀ e, m.count e ≤ w) :
    m.card ≤ (P + 1) ^ 2 * w := by
  grw [← Multiset.sum_count_eq_card fun e _ => mem_univ e, rare, sum_const, card_univ, Sym2.card,
    Nat.choose_le_pow, Fintype.card_fin, smul_eq_mul]

/-- If all degrees are at most `w`, the potential is at most `P ^ 3 w`. -/
theorem potential_le {m : Multiset (Sym2 (Fin P))} {w : ℕ} (few : ∀ v, degree v m ≤ w) :
    potential m ≤ P ^ 3 * w := by
  -- There are `P ^ 2` intervals, and a chord that leaves one ends at one of the `P` parties.
  have leave (S) : cutSize S m ≤ (∑ v, degree v) m := apply_le_of_chords fun u v _ => by
    grw [AddMonoidHom.finsetSum_apply, ← single_le_sum (by simp) (mem_univ u)]
    simp
    grind
  simp only [potential, AddMonoidHom.finsetSum_apply] at leave ⊢
  grw [leave, few]
  simp [pow_succ, mul_assoc]

section Cycle
variable {m₀ : Multiset (Sym2 (Fin 4))} (thin : m₀ ∈ thinCycles n) {c : Fin 4 → Fin P}
  (hc : StrictMono c)
include thin

/-- Let `Φ` be an additive function of multigraphs on the corners of a square whose value on the
diagonals exceeds that on each pair of opposite sides by at least `δ`. Then its value on `n` copies
of the diagonals exceeds that on a sum `m₀` of at most `n` such pairs (`thin`) by at least
`n δ`. -/
theorem apply_add_le_of_mem_thinCycles (Φ : Multiset (Sym2 (Fin 4)) →+ ℕ) {δ : ℕ}
    (gap : ∀ p, Φ (sides p) + δ ≤ Φ diagonals) : Φ m₀ + n * δ ≤ Φ (n • diagonals) := by
  -- Each of the pairs of sides has a value at most `t`, where `Φ diagonals = δ + t`.
  obtain ⟨κ, few : ∑ p, κ p ≤ n, rfl⟩ := thin
  obtain ⟨t, ht⟩ := exists_add_of_le (le_of_add_le_right (gap 0))
  have side (p) : Φ (sides p) ≤ t := by linarith [gap p]
  simp only [map_sum, map_nsmul, smul_eq_mul]
  grw [side, ← sum_mul, few, ht, mul_add, add_comm]

include hc

/-- For corners `c` in increasing order (`hc`), a sum `m₀` of at most `n` pairs of opposite sides
(`thin`) in place of `n` copies of the diagonals does not raise the degree of a party. -/
theorem degree_cycle_le (v) : degree v (mapEnds c m₀) ≤ degree v (mapEnds c (n • diagonals)) := by
  -- Each corner lies on one diagonal and on one of two opposite sides.
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have side (p) : degree v (mapEnds c (sides p)) ≤ degree v (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  exact apply_add_le_of_mem_thinCycles (δ := 0) thin ((degree v).comp (mapEnds c)) side

/-- Place the corners of a square at parties `c 0 < c 1 < c 2 < c 3` (`hc`), and replace `n` copies
of the diagonals by a sum `m₀` of at most `n` pairs of opposite sides (`thin`). The potential falls
by at least `n`. -/
theorem potential_cycle_add_le :
    potential (mapEnds c m₀) + n ≤ potential (mapEnds c (n • diagonals)) := by
  -- It suffices that each pair `p` of opposite sides has a smaller potential than the diagonals.
  -- No interval is left by more of these sides than diagonals. The interval from the corner `p` to
  -- the corner `p + 1` is left by both diagonals and by neither side.
  have order : c 0 < c 1 ∧ c 1 < c 2 ∧ c 2 < c 3 := by simp [hc.lt_iff_lt]
  have le (p u v) :
      cutSize (.Icc u v) (mapEnds c (sides p)) ≤ cutSize (.Icc u v) (mapEnds c diagonals) := by
    fin_cases p <;> simp [-Multiset.singleton_add] <;> grind
  have gap (p : Fin 2) : potential (mapEnds c (sides p)) < potential (mapEnds c diagonals) := by
    simp only [potential, AddMonoidHom.finsetSum_apply]
    let I := (c p.castSucc.castSucc, c p.succ.castSucc)
    refine sum_lt_sum (fun _ _ => le ..) ⟨I, mem_univ _, ?_⟩
    fin_cases p <;> simp [I, hc.le_iff_le, -Multiset.singleton_add]
  simpa only [mul_one] using!
    apply_add_le_of_mem_thinCycles (δ := 1) thin (potential.comp (mapEnds c)) gap

end Cycle

/-- A multigraph on `P` parties in a row has `n` copies of the diagonals of a square whose corners
`c` are in increasing order, or else its chords do not cross (`IsNonCrossing`), except for at most
`(P + 1) ^ 2 n` of them. -/
theorem exists_diagonals_or_isNonCrossing (n : ℕ) (m : Multiset (Sym2 (Fin P))) :
    (∃ c, StrictMono c ∧ ∃ m', m = mapEnds c (n • diagonals) + m') ∨
      ∃ m₁ m₂, m = m₁ + m₂ ∧ IsNonCrossing m₁ ∧ m₂.card ≤ (P + 1) ^ 2 * n := by
  by_cases planar : IsNonCrossing (m.filter (n ≤ m.count ·))
  · -- No two bundles (chords of multiplicity at least `n`) cross, and the other chords are few.
    exact .inr ⟨_, _, (m.filter_add_not _).symm, planar,
      card_le_of_count_le (by grind [Multiset.count_filter])⟩
  -- Two bundles cross. They are the diagonals.
  obtain ⟨u, v, u', v', _, _, _, first, second⟩ : ∃ u v u' v', u < v ∧ v < u' ∧ u' < v' ∧
      n ≤ m.count s(u, u') ∧ n ≤ m.count s(v, v') := by
    grind [IsNonCrossing, Multiset.mem_filter]
  have contained : n • ({s(u, u')} + {s(v, v')}) ≤ m := Multiset.le_iff_count.2 fun e => by
    simp [Multiset.count_singleton, -Multiset.singleton_add]
    grind
  exact .inl ⟨![u, v, u', v'], by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_succ, *],
    le_iff_exists_add.1 (by simpa [Multiset.map_nsmul] using contained)⟩

/-! ### Sums of planar counts -/

variable {D : Type} [Fintype D] {Q : ℤ} {N N' M b k t : ℕ} {F G g : (Fin q → D) → ℤ}

/-- `F` is a short sum of planar counts, each with few vertices or a small coefficient: the function
`F` of `q` data is modulo `Q` (so exactly, if `Q = 0`) a sum of at most `2 ^ N` terms `(-2) ^ e g`.
Here `g` is a planar count with `q` legs (`IsPlanarCount`), and either `e < b` and `g` has at most
`q` vertices (a *main term*), or `e ≤ 1` and `g` has at most `M` (an *error term*: the sum will be
divided by `2 ^ b` and read modulo one, and then its coefficient is tiny). The content lies
in this restriction to two kinds, as `M` is much larger than `q` in use. For `1 ≤ q ≤ 4`,
`Q = 2 ^ b` and `b ≤ 2 ^ N` every `F` has the property: its `b` digits in the base `-2` are 0–1
tables, each at a single vertex. -/
def IsSumOfPlanarCounts (Q : ℤ) (b N M q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (e : J → ℕ) (g : J → (Fin q → D) → ℤ), card J ≤ 2 ^ N ∧
    (∀ ν, e ν < b ∧ IsPlanarCount q q (g ν) ∨ e ν ≤ 1 ∧ IsPlanarCount M q (g ν)) ∧
      ∀ x, F x ≡ ∑ ν, (-2) ^ e ν * g ν x [ZMOD Q]

/-- If `G` is modulo `Q` a sum of at most `2 ^ k` functions, each a sum of `2 ^ N` planar counts,
then it is a sum of `2 ^ (k + N)`. -/
theorem IsSumOfPlanarCounts.sum {ι : Type} [Fintype ι] {F : ι → _}
    (h : ∀ i, IsSumOfPlanarCounts Q b N M q (F i)) (few : card ι ≤ 2 ^ k) (le : k + N ≤ N')
    (eq : ∀ x, G x ≡ ∑ i, F i x [ZMOD Q]) : IsSumOfPlanarCounts Q b N' M q G := by
  choose J _ e g (card_le : ∀ i, card (J i) ≤ 2 ^ N) fills sum_eq using h
  refine ⟨Sigma J, inferInstance, _, _, ?_, fun ν => fills ν.1 ν.2,
    fun x => by grw [eq, sum_eq, Fintype.sum_sigma]⟩
  grw [Fintype.card_sigma_le card_le, few, ← le, pow_add]

/-- A small multiple of a planar count is a short sum of planar counts. Let `g` have at most `M`
vertices. For `|μ| ≤ 2 ^ k` the multiple `μ g` is a sum of at most `2 ^ (k + 2)` error terms `g` and
`-2 g`, modulo any `Q`. -/
theorem IsPlanarCount.isSumOfPlanarCounts (h : IsPlanarCount M q g) {μ : ℤ} (small : |μ| ≤ 2 ^ k)
    (le : k + 2 ≤ N) : IsSumOfPlanarCounts Q b N M q (μ * g ·) := by
  -- Write `μ = a - 2 * 2 ^ k` with `0 ≤ a ≤ 3 * 2 ^ k`. Take `a` terms `g` and `2 ^ k` terms
  -- `-2 g`.
  obtain ⟨a, a_le, rfl⟩ : ∃ a : ℕ, a ≤ 3 * 2 ^ k ∧ μ = a + 2 ^ k * -2 :=
    ⟨(μ + 2 ^ k * 2).toNat, by zify; grind, by grind⟩
  have few : a + 2 ^ k ≤ 2 ^ N := by
    grw [← le]
    grind
  let e : Fin a ⊕ Fin (2 ^ k) → ℕ := Sum.elim 0 1
  have le_one (ν) : e ν ≤ 1 := by cases ν <;> simp [e]
  refine ⟨_, inferInstance, e, fun _ => g, by simpa, (.inr ⟨le_one ·, h⟩), fun x => ?_⟩
  simp [e, add_mul, mul_assoc]

open Classical in
/-- **Digits.** Let `F` be a planar contraction with `q` legs, at most `q` vertices and any integer
entries (`.univ`), and let `b ≤ 2 ^ t`. Expand each entry modulo `2 ^ b` in the base `-2` and
multiply out. So modulo `2 ^ b`, `F` is a sum of at most `2 ^ (t q)` terms `(-2) ^ e g`, as in
`IsSumOfPlanarCounts`, for any bound `M` on the vertices of error terms. The proof gives only main
terms: `e < b`, and `g` is a contraction on the graph of `F` with entries `0` and `1`. -/
theorem IsPlanarContraction.isSumOfPlanarCounts (h : IsPlanarContraction .univ q q F)
    (hb : b ≤ 2 ^ t) : IsSumOfPlanarCounts (2 ^ b) b (t * q) M q F := by
  -- Choose a digit `d u` of the table at each vertex `u`, and let `g d` be the new value.
  obtain ⟨Γ, T, vertices, -, rfl⟩ := h
  choose digit mem expand using Int.exists_modEq_sum_neg_two_pow b
  let T' (d : Γ.Vertex → Fin b) (u l) := digit (T u l) (d u)
  let g (d) := Γ.signature (T' d)
  have filled (d) : IsPlanarCount q q (g d) := ⟨Γ, T' d, vertices, fun _ _ => mem .., rfl⟩
  let e (d : Γ.Vertex → Fin b) := ∑ u, (d u).1
  have few : card {d // e d < b} ≤ 2 ^ (t * q) := by
    grw [Fintype.card_subtype_le, Fintype.card_fun, Fintype.card_fin, hb, vertices, pow_mul]
  refine ⟨_, _, (e ·.1), (g ·.1), few, fun d => .inl ⟨d.2, filled d⟩, fun x => ?_⟩
  -- Multiply out. The terms with `e d ≥ b` vanish modulo `2 ^ b`.
  have vanishes (d : {d // ¬e d < b}) : 2 ^ b ∣ (-2) ^ e d * g d x :=
    .mul_right (pow_dvd_pow_of_dvd_of_le (by simp) (not_lt.1 d.2)) _
  calc Γ.signature T x
    _ ≡ Γ.signature (fun u l => ∑ i : Fin b, (-2) ^ i.1 * digit (T u l) i) x [ZMOD 2 ^ b] :=
        .sum fun _ _ => .prod fun _ _ => expand _
    _ = ∑ d, (-2) ^ e d * g d x := by
        simp [g, T', e, PlaneGraph.signature, prod_univ_sum, prod_mul_distrib, mul_sum,
          prod_pow_eq_pow_sum, sum_comm (γ := Γ.Edge → D)]
    _ ≡ _ [ZMOD 2 ^ b] := by
        grw [← Fintype.sum_subtype_add_sum_subtype (e · < b),
          (dvd_sum fun d _ => vanishes d).modEq_zero_int, add_zero]

/-- A sum of planar counts modulo `Q` is an exact one after adding a multiple of any divisor `Q'`
of `Q`. -/
theorem IsSumOfPlanarCounts.exists_add_mul {Q' : ℤ} (h : IsSumOfPlanarCounts Q b N M q G)
    (dvd : Q' ∣ Q) (le : N ≤ N') :
    ∃ y : _ → ℤ, IsSumOfPlanarCounts 0 b N' M q fun x => Q' * y x + G x := by
  obtain ⟨J, _, e, g, few, kinds, congruent⟩ := h
  choose y (eq : ∀ x, ∑ ν, (-2) ^ e ν * g ν x - G x = Q' * y x) using
    fun x => dvd.trans (congruent x).dvd
  exact ⟨y, J, _, e, g, by grw [few, le], kinds, fun x => by simp [← eq]⟩

/-- **From congruences to digits.** Let `b > 0`.
Let `F` be a planar count with at most `M` vertices, and let
each multiple of `F` be modulo `2 ^ b` a sum of `2 ^ N` planar counts (`IsSumOfPlanarCounts`). Then
`F` has an expansion `∑ j < b, (-2) ^ j z j` with integer functions `z j`, its *digits*, such that
each `(-2) ^ b z j` is exactly a sum of `2 ^ (N + 4)` planar counts. The congruence for the multiple
`-(-2) ^ (b - j) F` gives an integer `y j` such that `(-2) ^ b (y j - F / (-2) ^ j)` is such a sum,
with `y 0 = F` and `y b = 0`, and `z j = y j + 2 y (j + 1)`, in which `F` cancels. So the digits
need not be `0` or `1`. Unlike congruences modulo one, exact expansions can be multiplied over many
patches; the head of `VertexReduction.Defs` has an example. -/
theorem IsPlanarCount.exists_digits (grid : IsPlanarCount M q F) (hb : 0 < b)
    (sums : ∀ μ, IsSumOfPlanarCounts (2 ^ b) b N M q (μ * F ·)) :
    ∃ z : ℕ → _ → ℤ, (∀ j < b, IsSumOfPlanarCounts 0 b (N + 4) M q ((-2) ^ b * z j ·)) ∧
      ∀ x, F x = ∑ j ∈ range b, (-2) ^ j * z j x := by
  -- Round `F / (-2) ^ j` to an integer `y j` such that `(-2) ^ b` times the error is such a sum,
  -- with `y 0 = F` and `y b = 0`; there the sums are `0` and `-F`.
  have round (j : ℕ) : ∃ y : _ → ℤ, (j = 0 → y = F) ∧ (j = b → y = 0) ∧
      IsSumOfPlanarCounts 0 b (N + 2) M q fun x => (-2) ^ b * y x + -(-2) ^ (b - j) * F x := by
    have small (μ) (le : |μ| ≤ 2 ^ 0) : IsSumOfPlanarCounts 0 b (N + 2) M q (μ * F ·) :=
      grid.isSumOfPlanarCounts le le_add_self
    obtain rfl | first := eq_or_ne j 0
    · exact ⟨F, by simpa [hb.ne] using small 0⟩
    obtain rfl | last := eq_or_ne j b
    · exact ⟨0, by simpa [first] using small (-1)⟩
    -- In between use the congruence; the sign of the modulus does not matter.
    obtain ⟨y, exact⟩ := (sums (-(-2) ^ (b - j))).exists_add_mul (Q' := (-2) ^ b)
      (pow_dvd_pow_of_dvd (by simp) b) (N.le_add_right 2)
    exact ⟨y, by omega, by omega, exact⟩
  choose y first last short using round
  let error (j x) := (-2) ^ b * y j x + -(-2) ^ (b - j) * F x
  -- As for the usual digits, take `y j - (-2) y (j + 1)`.
  let z (j x) := y j x + 2 * y (j + 1) x
  refine ⟨z, fun j lt => ?_, fun x => ?_⟩
  · -- The multiples of `F` cancel, which leaves three errors.
    have three (x) : (-2) ^ b * z j x = error j x + error (j + 1) x + error (j + 1) x := by
      simp only [z, error, show b - j = b - (j + 1) + 1 by omega]
      ring
    exact .sum (k := 2) (fun s => short (![j, j + 1, j + 1] s)) (by simp) (by omega)
      fun x => by simp [three, error, Fin.sum_univ_three]
  · -- The sum telescopes.
    calc F x = ∑ j ∈ range b, ((-2) ^ j * y j x - (-2) ^ (j + 1) * y (j + 1) x) := by
          simp [sum_range_sub' fun j : ℕ => (-2) ^ j * y j x, first, last]
      _ = _ := sum_congr rfl fun j _ => by ring

/-! ### Uncrossing

The parameters and standing hypotheses, with their values in the main theorem, where `P` is fixed
first, `n` is large and `L = (P + 1) ^ 2 (P ^ 3 + 1)`.

* `P` parties stand in a row, with at most `n` chords at each. The first `q`, `1 ≤ q ≤ P`
  (`hq`), read a datum and the others `none` (`legInputs`), so inputs lie in `Option D`.
* `wide`: data have at least `n` bits, so a datum holds the bits at a party.
* `inputs`: four corners, each with a datum and `n` bits, have at most `2 ^ k` families of inputs;
  `k = 20 n`, as data have at most `3 n` bits.
* `crossing`: crossings can be removed. Modulo `2 ^ b` and up to an error, `a` chords along each
  diagonal give way to at most `a + r` pairs of sides; `r = n / L` and `a = P ^ 3 r`.
* A *bundle* has `a + r` chords. So that no degree grows, the bits on `r` of them are fixed, which
  deletes them, and only `a` are exchanged.
* `narrow`: bundles are so thin that there are at most `k` chords outside bundles, as they number
  at most `(P + 1) ^ 2 (a + r)`. So the `2 r q` bits for the choice of digits are at most `k` too.
* `J` bounds the number of removals. The potential is at most `P ^ 3 n < (a + r) 2 L`, which is
  the reason for the size of `a`, so `J = 2 L`.
* `2 ^ N` bounds the number of terms. A removal costs `3 r` in `N`, and `3 r J ≤ 6 n`; the errors
  need `4 k + 3`, so the round bound `100 n` suffices. -/

section Uncrossing
variable {m m' : Multiset (Sym2 (Fin P))}

variable (D) in
/-- Modulo `2 ^ b`, every multiple of every network on the multigraph `m`, read as a function of `q`
data at the first parties (`legInputs`), is a sum of at most `2 ^ N` terms `(-2) ^ e g` with planar
counts `g` (`IsSumOfPlanarCounts`). Either `g` has at most `q` vertices and `e < b`, or it has at
most `(2 P + 1) ^ 2`, enough for a grid on `P` parties (`IsSmallNetwork.isPlanarCount`), and
`e ≤ 1`. All multiples are needed, as the removal of a crossing brings in arbitrary coefficients. -/
def NetworksAreSumsOfPlanarCounts (b N q : ℕ) (m : Multiset (Sym2 (Fin P))) : Prop :=
  ∀ T : (Fin P → Option D) → ℤ, IsNetwork m T → ∀ μ : ℤ,
    IsSumOfPlanarCounts (2 ^ b) b N ((2 * P + 1) ^ 2) q fun x => μ * T (legInputs P x)

/-- **Fixing bits.** If the multiples of all networks on `m` are sums of `2 ^ N` planar counts
(`NetworksAreSumsOfPlanarCounts`), those on `m + m'` are sums of `2 ^ (m'.card + N)`: fix the bits
on `m'`. -/
theorem NetworksAreSumsOfPlanarCounts.add (splits : NetworksAreSumsOfPlanarCounts D b N q m)
    (le : m'.card + N ≤ N') :
    NetworksAreSumsOfPlanarCounts D b N' q (m + m') := by
  classical
  intro T h μ
  obtain ⟨U, network, rfl⟩ := (isNetwork_add_iff codesBits_bitsAt).1 h
  -- The network is the sum, over the `2 ^ m'.card` choices `z` of bits on `m'`, of networks on `m`.
  have fixed (z) : IsNetwork m fun x => U fun v => (x v, bitsAt (endsOf m') v z) :=
    network.comp fun v a => (a, bitsAt (endsOf m') v z)
  exact .sum (fun z => splits _ (fixed z) μ) (few := by simp) le (by simp [mul_sum])

variable (hq : q ∈ Set.Ioc 0 P) (wide : 2 ^ n ≤ card D)
  (inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ k) (crossing : HasThinApproximation a r k b)
include hq wide inputs crossing

/-- **Removing one crossing.** The first `q` of `P` parties, `0 < q ≤ P`, read data of at least `n`
bits (`hq`, `wide`). Four corners, each with an input and `n` bits, have at most `2 ^ k` families of
inputs (`inputs`). Modulo `2 ^ b` and up to an error, `a` chords along each diagonal give way to at
most `a + r` pairs of sides (`crossing`). Let a multigraph have `a + r` chords along each diagonal
of a square whose corners `c` are four different parties, in any order, and other chords `m`, at
most `n` at each party. Suppose that whenever the diagonals are replaced by a *thin cycle*, at most
`a + r` pairs of opposite sides (`thinCycles`), all multiples of networks are sums of `2 ^ N` planar
counts (`NetworksAreSumsOfPlanarCounts`). Let `4 k + 3 ≤ N`, as the error has up to `2 ^ k` entries
that take up to `2 ^ (3 k + 3)` terms each. Then on the given multigraph they are sums of `2 ^ N'`
for `N' ≥ 3 r + N`. -/
theorem networksAreSumsOfPlanarCounts_of_thinCycles {c : Fin 4 → Fin P} (hc : c.Injective)
    (few : ∀ v, degree v m ≤ n) (many : 4 * k + 3 ≤ N) (le : 3 * r + N ≤ N')
    (cycles : ∀ m₀ ∈ thinCycles (a + r), NetworksAreSumsOfPlanarCounts D b N q
      (mapEnds c m₀ + m)) :
    NetworksAreSumsOfPlanarCounts D b N' q (mapEnds c ((a + r) • diagonals) + m) := by
  -- Fix the bits on `r` chords of each diagonal, so that `a` remain.
  rw [add_nsmul, map_add, add_right_comm]
  refine .add (N := r + N) ?_ (by simp; lia)
  -- The diagonals carry a network `U` whose input is a datum and `n` bits at each corner. By
  -- `crossing`, its multiple is a combination of fewer than `2 ^ r` networks on thin cycles plus an
  -- error `X`; together these are at most `2 ^ r` summands.
  classical
  intro T h μ
  obtain ⟨Φ, U, crossed, rfl : T = Φ U, plug⟩ := h.exists_exchange few hc
  obtain ⟨ι, _, Y, μ', X, Z, count, thin, small, eq⟩ := crossing crossed inputs μ
  let term : Option ι → (Fin q → D) → ℤ
    | none, x => Φ X (legInputs P x)
    | some i, x => μ' i * Φ (Y i) (legInputs P x)
  -- The error has at most `2 ^ k` entries, each at most `2 ^ (3 k + 1)`. An entry multiplies the
  -- test for one family of inputs, which with the chords `m` is drawn on a grid.
  have rest (y) : IsSmallNetwork P n q (Φ (if y = · then 1 else 0) ∘ legInputs P) :=
    ⟨hq, m, few, _, by simpa [← funext_iff] using plug 0 _ (isNetwork_ite (y · = ·)), rfl⟩
  let M := (2 * P + 1) ^ 2
  have grid (y) : IsPlanarCount M q _ := (rest y).isPlanarCount wide
  have expand : Φ X = ∑ y, X y • Φ (if y = · then 1 else 0) :=
    Φ.toIntLinearMap.pi_apply_eq_sum_univ X
  have error : IsSumOfPlanarCounts (2 ^ b) b N M q (term none) :=
    .sum (fun y => (grid y).isSumOfPlanarCounts (small y) le_rfl) inputs (by lia)
      (by simp [term, expand])
  have cycle (i) : IsSumOfPlanarCounts (2 ^ b) b N M q (term (some i)) := by
    obtain ⟨m₀, thin, network⟩ := thin i
    exact cycles m₀ thin _ (plug m₀ (Y i) network) (μ' i)
  refine .sum (F := term) (k := r) (Option.rec error cycle) (by simpa using count) le_rfl
    fun x => ?_
  -- Apply the additive map `Φ` to the identity for `μ U`.
  have mapped : μ * Φ U (legInputs P x) = ∑ s, term s x + 2 ^ b * Φ Z (legInputs P x) := by
    simpa [term, -zsmul_eq_mul, -nsmul_eq_mul] using congr(Φ $eq (legInputs P x))
  simp [mapped]

/-- **Uncrossing.** Let `q`, `n`, `k`, `a`, `r`, `b` be as in
`networksAreSumsOfPlanarCounts_of_thinCycles` (`hq`, `wide`, `inputs`, `crossing`): `q` data of at
least `n` bits, at most `2 ^ k` families of inputs at four corners, and a rule modulo `2 ^ b` that
replaces `a` chords along each diagonal by at most `a + r` pairs of sides. Let `b ≤ 2 ^ (2 r)`, so
that `2 r` bits name the place of a digit, and `(P + 1) ^ 2 (a + r) ≤ k`, so that at most `k` chords
have a multiplicity below `a + r`. Take a multigraph on `P` parties in a row with at most `n` chords
at each and a `potential` below `(a + r) J`. If `3 r J + 4 k + 3 ≤ N`, then modulo `2 ^ b` each
multiple of a network on it is a sum of `2 ^ N` planar counts (`NetworksAreSumsOfPlanarCounts`).
Each removal of a crossing lowers the potential by `a + r` and costs `3 r` in `N`; the errors of the
rule need `4 k + 3`. -/
theorem networksAreSumsOfPlanarCounts_of_potential_lt (hb : b ≤ 2 ^ (r * 2))
    (narrow : (P + 1) ^ 2 * (a + r) ≤ k) (few : ∀ v, degree v m ≤ n) {J : ℕ}
    (low : potential m < (a + r) * J) (many : 3 * r * J + (4 * k + 3) ≤ N) :
    NetworksAreSumsOfPlanarCounts D b N q m := by
  -- Induct on the number `J` of removals.
  induction J generalizing m N with
  | zero => simp at low
  | succ J ih =>
  obtain ⟨c, hc, m₁, rfl⟩ | ⟨m₁, m₂, rfl, planar, rare⟩ :=
    exists_diagonals_or_isNonCrossing (a + r) m
  · -- Two bundles of `a + r` chords cross, and `m₁` has the other chords. A thin cycle `m₀` in
    -- their place raises no degree and lowers the potential by `a + r`, so induction applies.
    have cycles (m₀) (thin : m₀ ∈ thinCycles (a + r)) :
        NetworksAreSumsOfPlanarCounts D b (3 * r * J + (4 * k + 3)) q (mapEnds c m₀ + m₁) :=
      ih (fun v => by grw [map_add, degree_cycle_le thin hc, ← map_add, few])
        (by grind [potential_cycle_add_le thin hc]) le_rfl
    have others (v) : degree v m₁ ≤ n := by grw [← few v, map_add, ← le_add_self]
    -- This removal costs `3 r` bits.
    exact networksAreSumsOfPlanarCounts_of_thinCycles hq wide inputs crossing hc.injective others
      le_add_self (by lia) cycles
  · -- The chords of `m₁` do not cross. Scale the tree and take the digits of the entries,
    -- each chosen by `2 r` bits (`hb`) at one of `q` vertices. Fix the few bits on `m₂`.
    have leaving (v) : cutSize {v} m₁ ≤ n := by
      grw [cutSize_le_degree, ← few v, map_add, ← le_self_add]
    have trees : NetworksAreSumsOfPlanarCounts D b (r * 2 * q) q m₁ := fun T h μ =>
      have tree := h.isPlanarContraction_of_isNonCrossing planar leaving wide hq
      (tree.const_mul μ).isSumOfPlanarCounts hb
    -- The digits and the chords of `m₂` cost at most `k` bits each (`narrow`).
    have digits : r * 2 * q ≤ k := by
      grw [hq.2, ← narrow]
      lia
    exact trees.add (by lia : m₂.card + r * 2 * q ≤ N)

end Uncrossing

/-- **Patch lemma.** Suppose that every functional over `𝓞 K` gives four points the distances of a
tree (`¬HasNonTreeFunctional K`). Fix `P` and `C`, and let `n` be large. Let `f` be a network with
`P` parties and at most `n` chords at each (`IsSmallNetwork`), as a function of `q ≥ 1` data of
`n` to `3 n` bits. Let `b ≤ C n`. Then modulo `2 ^ b` each multiple of `f` is a sum of at most
`2 ^ (100 n)` terms `(-2) ^ e g`, where `g` is a planar count with `q` legs. Either `g` has at most
`q` vertices and `e < b`, or it has at most `(2 P + 1) ^ 2` vertices and
`e ≤ 1` (`IsSumOfPlanarCounts`). In `PatchReplacement` the network counts the ways to fill a
bounded piece (*patch*) of a plane graph, and a datum, the content of an edge, has at most `2 n + 1`
bits. -/
theorem eventually_isSumOfPlanarCounts {K : Type} [Field K] [NumberField K]
    (h : ¬Tensor.HasNonTreeFunctional K) (P C : ℕ) :
    ∀ᶠ n in Filter.atTop, ∀ (D : Type) [Fintype D],
      card D ∈ Set.Icc (2 ^ n) (2 ^ (3 * n)) → ∀ q (f : (Fin q → D) → ℤ),
        IsSmallNetwork P n q f → ∀ b ≤ C * n, ∀ μ : ℤ,
          IsSumOfPlanarCounts (2 ^ b) b (100 * n) ((2 * P + 1) ^ 2) q (μ * f ·) := by
  -- Uncross bundles of `(P ^ 3 + 1) r` chords, where `r` is the largest number with `L r ≤ n` for
  -- `L = (P + 1) ^ 2 (P ^ 3 + 1)`.
  let L := (P + 1) ^ 2 * (P ^ 3 + 1)
  have L_pos : 0 < L := by positivity
  filter_upwards [(Nat.tendsto_div_const_atTop L_pos.ne').eventually
    ((eventually_hasThinApproximation h ((20 + C) * (2 * L))).and
      (Filter.eventually_gt_atTop (C * (2 * L))))]
    with n ⟨crossings, large⟩
  rintro D _ ⟨wide, short⟩ q f ⟨hq, m, few, T, network, rfl⟩ b hb
  set r := n / L
  have le_n : L * r ≤ n := n.mul_div_le L
  replace large : C * (2 * L) < r := large
  -- So `n` lies between `L r`, the bound for the chords outside bundles, and `2 L r`.
  have narrow : (P + 1) ^ 2 * (P ^ 3 * r + r) ≤ 20 * n := by lia
  have n_le : n ≤ 2 * L * r := by
    grw [show n < L * (r + 1) from Nat.lt_mul_div_succ n L_pos, show r + 1 ≤ 2 * r by omega]
    lia
  -- Four corners, each with a datum and `n` bits, have at most `2 ^ (16 n + 4)` families of inputs.
  have n_pos : 0 < n := (Nat.mul_pos L_pos large.pos).trans_le le_n
  have inputs : card (Fin 4 → Option D × Fin (2 ^ n)) ≤ 2 ^ (20 * n) := by
    simp only [Fintype.card_pi_const, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    log_bound
  -- Inputs and modulus have `O(r)` bits, so crossings can be removed.
  have bits : 20 * n + b ≤ (20 + C) * (2 * L) * r := by grw [hb, mul_assoc, ← n_le, add_mul]
  have crossing : HasThinApproximation (P ^ 3 * r) r (20 * n) b := crossings _ _ _ (by lia) bits
  -- There are at most `r ^ 2` digits. The potential is at most `P ^ 3 n`, so `2 L` removals
  -- suffice.
  have digits := calc b ≤ C * (2 * L) * r := by grw [hb, n_le, mul_assoc C]
    _ ≤ 2 ^ (r * 2) := by grw [large, pow_mul, ← r.lt_two_pow_self, sq]
  have low := calc potential m ≤ P ^ 3 * (2 * L * r) := by grw [potential_le few, n_le]
    _ < (P ^ 3 * r + r) * (2 * L) := by linarith [Nat.mul_pos L_pos large.pos]
  -- The removals cost at most `6 n` bits and the errors `80 n + 3`.
  have many : 3 * r * (2 * L) + (4 * (20 * n) + 3) ≤ 100 * n := by linarith
  exact networksAreSumsOfPlanarCounts_of_potential_lt hq wide inputs crossing digits narrow few low
    many T network

end PlaneNet

