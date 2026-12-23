import Lib.CommAlg.Generators
import Lib.Valuation.Basic
import Lib.Valuation.Discrete.Basic

/-!
# Orders of vanishing at a discrete valuation ring

This file provides the order of vanishing of a function along a prime divisor, given as a discrete
valuation ring `O` of a field `K`. The integer `ord O f` is the order of `f ≠ 0`. A *uniformiser*
is a function of order one.

For a uniformiser `π`, the function `f` has a pole of order at most `e` if and only if
`π ^ e * f ∈ O` (`zpow_mul_mem_iff`). This comes from comparing the valuation of `O` with its
normalised form, with values in `ℤᵐ⁰`. These notions are used for divisorial valuations and
b-divisors.
-/

/-- For a valuation with archimedean value group, if `v g < 1` then for every `f` the product
`g ^ n * f` is integral for all large `n`. -/
theorem Valuation.eventually_pow_mul_le_one {K Γ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ] [MulArchimedean Γ] (v : Valuation K Γ) {g : K} (lt : v g < 1)
    (f : K) : ∀ᶠ n : ℕ in Filter.atTop, v (g ^ n * f) ≤ 1 := by
  -- A power of the value of `g` is less than that of `1 / f`.
  obtain rfl | ne := eq_or_ne f 0
  · simp
  obtain ⟨N, small⟩ := exists_pow_lt₀ lt (.mk0 (v f⁻¹) (by simpa))
  filter_upwards [Filter.eventually_ge_atTop N] with n le
  grw [map_mul, map_pow, pow_le_pow_right_of_le_one' lt.le le, small]
  simp [ne]

namespace FunctionField

open WithZero

variable {K : Type*} [Field K]

open Classical in
/-- The normalised valuation of a discrete valuation ring, with values in `ℤᵐ⁰`. For any other
valuation ring it is the trivial valuation. -/
noncomputable def _root_.ValuationSubring.discreteValuation (O : ValuationSubring K) :
    Valuation K ℤᵐ⁰ :=
  if _ : IsDiscreteValuationRing O then (IsDiscreteValuationRing.maximalIdeal O).valuation K else 1

/-- The order of vanishing of `f ≠ 0` at a discrete valuation ring `O`, negative at a pole. By
convention it is zero if `f = 0` or `O` is not discrete. The rules for products, quotients and
powers are those of `Valuation.ord`. -/
noncomputable abbrev ord (O : ValuationSubring K) (f : K) : ℤ := O.discreteValuation.ord f

variable {O : ValuationSubring K} {e : ℤ} {f g π : K}

variable (O) in
/-- The normalised valuation of a discrete valuation ring is equivalent to its canonical
valuation. -/
theorem _root_.ValuationSubring.isEquiv_discreteValuation [IsDiscreteValuationRing O] :
    O.discreteValuation.IsEquiv O.valuation := by
  rw [ValuationSubring.discreteValuation, dite_eq_left ‹_›]
  exact IsDiscreteValuationRing.maximalIdeal_valuation_isEquiv O

/-- A discrete valuation ring consists of the functions of normalised value at most one. -/
theorem discreteValuation_le_one_iff [IsDiscreteValuationRing O] :
    O.discreteValuation f ≤ 1 ↔ f ∈ O :=
  O.isEquiv_discreteValuation.le_one_iff_le_one.trans (O.valuation_le_one_iff f)

/-- The members of `O` have normalised value at most one, whether or not `O` is discrete. -/
theorem discreteValuation_le_one (hf : f ∈ O) : O.discreteValuation f ≤ 1 := by
  by_cases discrete : IsDiscreteValuationRing O
  · exact discreteValuation_le_one_iff.2 hf
  · simp [ValuationSubring.discreteValuation, discrete, Valuation.one_apply_le_one]

/-! ### The order -/

variable [IsDiscreteValuationRing O]

/-- A discrete valuation ring consists of the functions without a pole, zero included. -/
theorem ord_nonneg_iff : 0 ≤ ord O f ↔ f ∈ O :=
  (Valuation.ord_nonneg_iff _).trans discreteValuation_le_one_iff

/-- A unit of `O` has order zero. -/
theorem ord_eq_zero (unit : O.valuation f = 1) : ord O f = 0 := by
  simp [ord, Valuation.ord, O.isEquiv_discreteValuation.eq_one_iff_eq_one.2 unit]

/-- A nonzero function has positive order if and only if it lies in the maximal ideal of `O`. -/
theorem ord_pos_iff (hf : f ≠ 0) : 0 < ord O f ↔ O.valuation f < 1 :=
  (Valuation.ord_pos_iff _ hf).trans O.isEquiv_discreteValuation.lt_one_iff_lt_one

/-! ### Uniformisers -/

/-- A uniformiser lies in the maximal ideal. -/
theorem valuation_lt_one_of_ord_eq_one (hπ : ord O π = 1) : O.valuation π < 1 :=
  (ord_pos_iff (Valuation.ne_zero_of_ord_eq_one hπ)).1 (by omega)

variable (O) in
/-- Every integer is the order of a nonzero function; the order one gives a uniformiser. -/
theorem exists_ord_eq (n : ℤ) : ∃ g ≠ 0, ord O g = n := by
  -- The normalised valuation is that of the maximal ideal, which takes every value.
  let 𝔪 := IsDiscreteValuationRing.maximalIdeal O
  have adic : O.discreteValuation = 𝔪.valuation K := dite_eq_left ‹_›
  simp only [ord, adic]
  exact Valuation.exists_ord_eq (𝔪.valuation_surjective K) n

/-- If a valuation with values in `ℤᵐ⁰` gives some element the order one, then its orders are those
at its valuation ring. -/
theorem _root_.Valuation.ord_valuationSubring {v : Valuation K ℤᵐ⁰} (hπ : v.ord π = 1) (f : K) :
    ord v.valuationSubring f = v.ord f := by
  -- As `v` is not trivial, its ring `O` is discrete. The normalised valuation of `O` is equivalent
  -- to `v`, and both have a uniformiser, so they are equal.
  have value : v π = exp (-1) := by
    rw [v.apply_eq_exp_neg_ord (v.ne_zero_of_ord_eq_one hπ), hπ]
  have : v.IsNontrivial := ⟨π, by simp [value]⟩
  set O := v.valuationSubring
  obtain ⟨ϖ, -, hϖ⟩ := exists_ord_eq O 1
  have equiv : O.discreteValuation.IsEquiv v :=
    O.isEquiv_discreteValuation.trans v.isEquiv_valuation_valuationSubring.symm
  rw [ord, equiv.eq_of_ord_eq_one hϖ hπ]

/-- For `g ≠ 0`, the quotient `f / g` lies in `O` if and only if `f` is zero or vanishes to order at
least `ord O g`. -/
theorem div_mem_iff_ord_le (hg : g ≠ 0) : f / g ∈ O ↔ (f ≠ 0 → ord O g ≤ ord O f) := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · simp [← ord_nonneg_iff, Valuation.ord_div, hf, hg]

/-- For `g ≠ 0`, the quotient `f / g` vanishes at `O` if and only if `f` is zero or vanishes to a
higher order than `g`. -/
theorem valuation_div_lt_one_iff (hg : g ≠ 0) :
    O.valuation (f / g) < 1 ↔ (f ≠ 0 → ord O g < ord O f) := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · simp [← ord_pos_iff, Valuation.ord_div, hf, hg, -map_div₀]

/-- For a uniformiser `π`, the product `π ^ e * f` lies in `O` if and only if `f` is zero or has a
pole of order at most `e`. -/
theorem zpow_mul_mem_iff (hπ : ord O π = 1) : π ^ e * f ∈ O ↔ (f ≠ 0 → -ord O f ≤ e) := by
  -- The product is the quotient of `f` by `π ^ (-e)`, which has the order `-e`.
  simpa [hπ, mul_comm, neg_le] using
    div_mem_iff_ord_le (O := O) (f := f) (zpow_ne_zero (-e) (Valuation.ne_zero_of_ord_eq_one hπ))

/-- If `g` lies in the maximal ideal of the discrete valuation ring `O`, then for every `f` the
product `g ^ n * f` lies in `O` for all large `n`. -/
theorem eventually_pow_mul_mem (hg : O.valuation g < 1) (f : K) :
    ∀ᶠ n : ℕ in Filter.atTop, g ^ n * f ∈ O := by
  simpa only [discreteValuation_le_one_iff] using O.discreteValuation.eventually_pow_mul_le_one
    (O.isEquiv_discreteValuation.lt_one_iff_lt_one.2 hg) f

/-- Let `F` be a subfield, and let `f` lie in the discrete valuation ring `O` in case `O` contains
`F`. Then `f` is the product of a member of `F` and a member of `O`. -/
theorem exists_smul_eq_of_isOver_imp {F : Type*} [Field F] [Algebra F K] (hf : O.IsOver F → f ∈ O) :
    ∃ s : F, ∃ c ∈ O, s • c = f := by
  by_cases base : O.IsOver F
  · exact ⟨1, f, hf base, one_smul F f⟩
  -- Take a high power of a member `s` of `F` that has a pole.
  obtain ⟨s, pole⟩ := not_forall.1 base
  have ne : algebraMap F K s ≠ 0 := (ne_of_mem_of_not_mem O.zero_mem pole).symm
  obtain ⟨j, regular⟩ := (eventually_pow_mul_mem (O.inv_mem_nonunits_iff.2 (.inr pole)) f).exists
  exact ⟨s ^ j, _, regular, by simp [Algebra.smul_def, ne]⟩

end FunctionField

