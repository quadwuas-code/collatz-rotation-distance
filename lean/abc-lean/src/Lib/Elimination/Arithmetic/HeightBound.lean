import Lib.Elimination.Root.Basic
import Lib.Height.Roots
import Lib.NumberField.Place.LocalError

/-!
# Absolute values and heights of polynomial expressions of bounded size

This file bounds the absolute values and the heights of values and roots of polynomials of bounded
size. An *element of size `g` over `S`* (`Size.smallPolyValues g S`) is the value at elements of
`S` of an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`; a *root of size
`g`* (`Size.smallPolyRoots`) is a root of a nonzero polynomial in `X` that has size `g` over `S` and
`X`. The height `h(c)` of a tuple is the absolute logarithmic height of the projective point `(1 :
c)`.

If `S` is bounded by `M ≥ 1` at a place, an element of size `g` is at most `M ^ g` there, times
`2 ^ g` at an infinite place. Averaging over the places shows that a tuple of elements of size `g`
over `c` has height at most `g (h(c) + 1)` (`Size.affineAbsLogHeight_le_of_mem_smallPolyValues`).
The same holds for a root, up to a factor two (`Size.absLogHeight₁_le_of_mem_smallPolyRoots`), as
the coefficients of a polynomial bound the heights of its roots. `Lib.Elimination.Arithmetic.Height`
and later height estimates rest on these bounds.

Reference: Krick, Pardo, Sombra, Sharp estimates for the arithmetic Nullstellensatz, 2001, Lemma
1.2.
-/

open Set Height NumberField MvPolynomial

namespace Size

variable {g : ℕ}

/-! ### Absolute values -/

/-- Take an integer polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` at numbers of
absolute value at most `M ≥ 1`. The value has absolute value at most `M ^ g`, times `2 ^ g` if `w`
is archimedean (`w.arch` is `1` then, and `0` if not). -/
theorem abs_le_of_mem_smallPolyValues {K : Type*} [Field K] (w : AbsoluteValue K ℝ) {S : Set K}
    {M : ℝ} (hM : 1 ≤ M) (hS : ∀ c ∈ S, w c ≤ M) {a : K} (ha : a ∈ smallPolyValues g S) :
    w a ≤ (2 ^ g : ℕ) ^ w.arch * M ^ g := by
  -- A sum of `N` signed monomials of degree at most `d` is at most `N ^ w.arch * M ^ d`.
  suffices ∀ {N d a}, IsSignedMonomialSum S N d a → w a ≤ N ^ w.arch * M ^ d from this ha
  intro N d a ha
  induction ha with
  | @intCast N d n hn =>
    calc w n ≤ n.natAbs ^ w.arch := by grw [← w.apply_natAbs_eq, w.natCast_le_pow_arch]
      _ ≤ N ^ w.arch * M ^ d := by grw [hn, ← one_le_pow₀ hM, mul_one]
  | add _ _ ih ih' => simpa using w.add_le_add_pow_mul ih ih'
  | mul_left hx _ ih => grw [map_mul, hS _ hx, ih, pow_succ', mul_left_comm]

open Real in
/-- At numbers of absolute value at most `exp m ≥ 1`, an integer polynomial of degree at most `g`
and `ℓ¹`-norm at most `2 ^ g` has absolute value at most `exp (g (m + w.arch))`, as `2 ≤ e`. -/
theorem abs_le_exp_of_mem_smallPolyValues {K : Type*} [Field K] (w : AbsoluteValue K ℝ)
    {S : Set K} {m : ℝ} (hm : 0 ≤ m) (hS : ∀ c ∈ S, w c ≤ exp m)
    {a : K} (ha : a ∈ smallPolyValues g S) :
    w a ≤ exp (g * (m + w.arch)) := by
  grw [abs_le_of_mem_smallPolyValues w (one_le_exp hm) hS ha, exp_nat_mul, exp_add m,
    ← exp_one_pow, ← exp_one_gt_two]
  simp [mul_pow, mul_comm, ← pow_mul]

/-! ### Heights -/

open Real in
/-- Let the numbers in `S` have absolute value at most `exp (m w)` at each place `w`, for an
effective function `m` of degree at most `B`. The values at `S` of integer polynomials of degree at
most `g` and `ℓ¹`-norm at most `2 ^ g` form a tuple of affine height at most `g (B + 1)`. -/
theorem affineAbsLogHeight_le_of_abs_le_exp {F κ : Type*} [Field F] [NumberField F] [Finite κ]
    {S : Set F} {u : κ → F} (hu : ∀ j, u j ∈ smallPolyValues g S) {B : ℝ} {m : Place F → ℝ}
    (cost : IsEffectiveOfDegreeLE B m) (le : ∀ w, ∀ c ∈ S, w.abs c ≤ exp (m w)) :
    affineAbsLogHeight u ≤ g * (B + 1) := by
  have bound : IsEffectiveOfDegreeLE (g * (B + 1)) fun w ↦ g * (m w + w.arch) :=
    (cost.add isEffectiveOfDegreeLE_arch).const_mul g.cast_nonneg
  have local_le (w : Place F) (j) : w.abs (u j) ≤ exp (g * (m w + w.arch)) :=
    abs_le_exp_of_mem_smallPolyValues w.abs (cost.nonneg w) (le w) (hu j)
  exact (affineAbsLogHeight_le_placeAverage bound.nonneg local_le bound.hasFiniteSupport).trans
    bound.placeAverage_le

section Algebraic

variable {K ι κ : Type*} [Field K] [Finite ι] {c : ι → K} {a : K}

/-- The values at a point `c` over a number field of integer polynomials of degree at most `g` and
`ℓ¹`-norm at most `2 ^ g` form a tuple of affine height at most `g (h(c) + 1)`. -/
theorem affineAbsLogHeight_le_of_mem_smallPolyValues [NumberField K] [Finite κ] {u : κ → K}
    (hu : ∀ j, u j ∈ smallPolyValues g (range c)) :
    affineAbsLogHeight u ≤ g * (affineAbsLogHeight c + 1) := by
  obtain ⟨m, cost, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le c
  exact affineAbsLogHeight_le_of_abs_le_exp hu cost fun w ↦ forall_mem_range.2 (abs_le w)

variable [CharZero K]

open IntermediateField in
/-- Let `c` be an algebraic point and `P(c, X) ≠ 0`, where `P` is an integer polynomial of degree at
most `g` and `ℓ¹`-norm at most `2 ^ g`. Then a root of `P(c, X)` has height at most
`2 g (h(c) + 1)`. -/
theorem absLogHeight₁_le_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g (range c))
    (hc : ∀ i, IsAlgebraic ℚ (c i) := by exact fun _ ↦ Algebra.IsAlgebraic.isAlgebraic _) :
    absLogHeight₁ a ≤ 2 * g * (affineAbsLogHeight c + 1) := by
  -- Work in a number field `F` that contains `a` and the `c i`.
  have algebraic : IsAlgebraic ℚ a :=
    isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (forall_mem_range.2 hc) ha
  obtain ⟨F, _, subset⟩ :
      ∃ F : IntermediateField ℚ K, FiniteDimensional ℚ F ∧ insert a (range c) ⊆ F :=
    ⟨_, finiteDimensional_adjoin (by simp [← isAlgebraic_iff_isIntegral, *]), subset_adjoin ..⟩
  lift a to F using subset (by simp)
  lift c to ι → F using fun i ↦ subset (by simp)
  replace ha : a ∈ smallPolyRoots g (range c) :=
    (map_mem_smallPolyRoots_iff (algebraMap F K).injective).1 (by rwa [← range_comp])
  rw [absLogHeight₁_coe, affineAbsLogHeight_coe]
  -- The coefficients of `P(c, X)` have size `g` over `c`, and they bound the height of a root.
  obtain ⟨P, ne, root, deg, coeff_mem⟩ := exists_polynomial_of_mem_smallPolyRoots ha
  have height_le :
      affineAbsLogHeight (fun i : Fin (g + 1) ↦ P.coeff i) ≤ g * (affineAbsLogHeight c + 1) :=
    affineAbsLogHeight_le_of_mem_smallPolyValues fun i ↦ coeff_mem i
  have log_le : Real.log g ≤ g * (affineAbsLogHeight c + 1) := by
    grw [Real.log_le_self (by positivity), ← affineAbsLogHeight_nonneg c, zero_add, mul_one]
  linarith [Polynomial.absLogHeight₁_le_of_isRoot ne root deg]

/-- A root of size `g` over a set `T` of `n` algebraic numbers of height at most `B ≥ 1` has height
at most `2 g (n + 1) B`. -/
theorem absLogHeight₁_le_card_mul_of_mem_smallPolyRoots [Algebra.IsAlgebraic ℚ K] {T : Finset K}
    (ha : a ∈ smallPolyRoots g (T : Set K)) {B : ℝ} (one_le : 1 ≤ B)
    (low : ∀ c ∈ T, absLogHeight₁ c ≤ B) : absLogHeight₁ a ≤ 2 * g * (T.card + 1) * B := by
  grw [absLogHeight₁_le_of_mem_smallPolyRoots (c := ((↑) : T → K)) (g := g) (by simpa using ha),
    affineAbsLogHeight_le_mul (Fintype.card_coe T).le fun c ↦ low c c.2, one_le, mul_assoc _ _ B,
    add_one_mul]

/-- If at most `a = σ s` numbers have height at most `a J` each, with `J ≥ 1`, then their affine
height is less than `σ (s + 2) * J` by at least one. -/
theorem _root_.GrowthScale.affineAbsLogHeight_add_one_le [Fintype κ] (σ : GrowthScale) {s : ℕ}
    {J : ℝ} (one_le : 1 ≤ J) {y : κ → K} (card : Fintype.card κ ≤ σ s)
    (height_le : ∀ l, absLogHeight₁ (y l) ≤ σ s * J) : affineAbsLogHeight y + 1 ≤ σ (s + 2) * J :=
  calc _ ≤ σ s * (σ s * J) + J := by grw [affineAbsLogHeight_le_mul card height_le, one_le]
    _ = (σ s * σ s + 1) * J := by ring
    _ ≤ _ := by
        gcongr
        exact mod_cast σ.add_le (σ.mul_self_le s) (σ.one_le _)

end Algebraic

end Size
