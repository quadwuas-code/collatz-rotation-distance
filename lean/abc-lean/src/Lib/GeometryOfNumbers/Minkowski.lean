import Lib.Group.AbelianIndex
import Lib.LinearAlgebra.PositiveForm.Basic
import Lib.LinearAlgebra.Small.EntryBound

/-!
# Minkowski's theorem for linear and quadratic forms

This file proves Minkowski's theorem on linear forms and bounds the first and the last successive
minimum of a quadratic form. Here `A` is a real `n × n` matrix. If `0 < |det A| < R ^ n`, then `A x`
has sup norm less than `R` for some nonzero `x ∈ ℤ ^ n` (`Matrix.exists_ne_zero_norm_mulVec_lt`).
Hence a positive semidefinite form that is at least `n R` on the nonzero integer vectors has
determinant at least `R ^ n` (Hermite's inequality, `Matrix.PosSemidef.one_le_pow_mul_det`).

The inequality has two consequences. A form and its inverse cannot both be large on the nonzero
integer vectors (`Matrix.PosDef.exists_dotProduct_eq_one_inv_lt`, used in
`Lib.GeometryOfNumbers.Transference`). And if a form is at least `1 / c` on the nonzero integer
vectors, and `C > c`, then those at which it is at most `(C n) ^ n det A / c` generate a subgroup of
finite index (`Matrix.PosSemidef.finite_quotient_span_setOf_mul_dotProduct_le`, used in
`Lib.Height.Regulator`). Otherwise they lie in a hyperplane, and shrinking the form in the
orthogonal direction makes the determinant too small for Hermite's inequality.

Reference: Minkowski, Geometrie der Zahlen, 1896; Cassels, An Introduction to the Geometry of
Numbers, 1959.
-/

open Finset Module

/-- A nonzero integer vector is a nonzero multiple of a primitive vector `m`, one with `m · u = 1`
for some integer vector `u`. -/
theorem Int.exists_eq_smul_dotProduct_eq_one {ι : Type*} [Fintype ι] {a : ι → ℤ} (ne : a ≠ 0) :
    ∃ d ≠ (0 : ℤ), ∃ m u : ι → ℤ, a = d • m ∧ m ⬝ᵥ u = 1 := by
  have := (Function.ne_iff.1 ne).nonempty
  obtain ⟨m, eq, one⟩ := Finset.univ.extract_gcd a Finset.univ_nonempty
  obtain ⟨u, hu⟩ := Finset.univ.gcd_eq_sum_mul m
  exact ⟨_, by simpa [Finset.gcd_eq_zero_iff, funext_iff] using ne, m, u, funext (eq · (by simp)),
    hu.symm.trans one⟩

open Matrix MeasureTheory Submodule in
/-- **Minkowski's theorem on linear forms.** If a real `n × n` matrix has `0 < |det A| < R ^ n` with
`R > 0`, then for some nonzero integer vector `x` all entries of `A x` are less than `R` in absolute
value. -/
theorem Matrix.exists_ne_zero_norm_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (ne : A.det ≠ 0) {R : ℝ} (hR : 0 < R) (lt : |A.det| < R ^ Fintype.card ι) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ ‖A *ᵥ (↑) ∘ x‖ < R := by
  -- Apply the convex body theorem to the preimage of the cube of half side `R`.
  let b := Pi.basisFun ℝ ι
  have volume_lt : volume (ZSpan.fundamentalDomain b) * 2 ^ finrank ℝ (ι → ℝ) <
      volume (A.toLin' ⁻¹' Metric.ball 0 R) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simpa), ZSpan.fundamentalDomain_pi_basisFun,
      Real.volume_pi_Ico, Real.volume_pi_ball _ hR, ← ENNReal.ofReal_mul (abs_nonneg _),
      ENNReal.lt_ofReal_iff_toReal_lt (by simp)]
    simpa [mul_pow, lt_inv_mul_iff₀, ne, mul_comm (2 ^ _ : ℝ)] using lt
  have : Countable (span ℤ (.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (span ℤ (.range b)))
  obtain ⟨⟨y, mem⟩, y_ne, small⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) (by simp [mulVec_neg])
    ((convex_ball 0 R).linear_preimage _) volume_lt
  choose x hx using (b.mem_span_iff_repr_mem ℤ y).1 mem
  obtain rfl : (↑) ∘ x = y := funext hx
  exact ⟨x, fun zero ↦ y_ne (by simp [zero]), mem_ball_zero_iff.1 small⟩

namespace Matrix

open Submodule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}

open Topology in
open scoped MatrixOrder in
/-- **Hermite's inequality**, with the constant `n` from the theorem on linear forms. A positive
semidefinite form in `n > 0` variables that is at least `1 / c` at every nonzero integer vector has
determinant at least `1 / (c n) ^ n`. -/
theorem PosSemidef.one_le_pow_mul_det [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    1 ≤ (c * Fintype.card ι) ^ Fintype.card ι * A.det := by
  -- Otherwise `det A < R ^ n` for `R = 1 / (c n)`. Write `A + ε = Mᵀ M` for a small `ε`. Then
  -- `‖M x‖ < √R` at an integer vector `x ≠ 0`.
  by_contra! lt
  let R := (c * Fintype.card ι)⁻¹
  have hR : 0 < R := by positivity
  rw [← lt_inv_mul_iff₀ (by positivity), mul_one, ← inv_pow] at lt
  have near : ∀ᶠ ε in 𝓝 (0 : ℝ), (A + ε • 1).det < R ^ Fintype.card ι :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  obtain ⟨ε, ε_pos, lt⟩ := near.exists_gt
  have scalar : (ε • 1 : Matrix ι ι ℝ).PosDef := .smul .one ε_pos
  have posDef : (A + ε • 1).PosDef := .posSemidef_add hA scalar
  obtain ⟨M, hM : A + ε • 1 = Mᵀ * M⟩ :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.1 posDef.posSemidef.nonneg
  have det_lt : |M.det| < √R ^ Fintype.card ι :=
    abs_lt_of_sq_lt_sq (by simpa [hM, ← sq, pow_right_comm _ _ 2, hR.le] using lt) (by positivity)
  obtain ⟨x, ne, small⟩ : ∃ x : ι → ℤ, x ≠ 0 ∧ ‖M *ᵥ (↑) ∘ x‖ < √R :=
    exists_ne_zero_norm_mulVec_lt (by simpa [hM] using posDef.det_pos.ne') (by positivity) det_lt
  set y := M *ᵥ (↑) ∘ x
  refine (long x ne).not_gt ((lt_div_iff₀' hc).1 ?_)
  calc _ ≤ (↑) ∘ x ⬝ᵥ (A + ε • 1) *ᵥ (↑) ∘ x := by
        simpa [add_mulVec] using scalar.posSemidef.dotProduct_mulVec_nonneg ((↑) ∘ x)
    _ = y ⬝ᵥ y := by rw [hM, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    _ ≤ Fintype.card ι * ‖y‖ ^ 2 := dotProduct_self_le_card_mul_norm_sq y
    _ < Fintype.card ι * √R ^ 2 := by gcongr
    _ = _ := by simp [R, hc.le, field]

omit [DecidableEq ι] in
/-- A positive semidefinite form is at least as large at a nonzero integer vector `y` as at some
primitive vector `x`, one with `x · u = 1` for an integer vector `u`. -/
theorem PosSemidef.exists_dotProduct_eq_one_le (hA : A.PosSemidef) {y : ι → ℤ} (ne : y ≠ 0) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ (↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x ≤ (↑) ∘ y ⬝ᵥ A *ᵥ (↑) ∘ y := by
  -- Write `y = d x` with `x` primitive. The value at `y` is `d²` times that at `x`.
  obtain ⟨d, d_ne, x, u, rfl, one⟩ := Int.exists_eq_smul_dotProduct_eq_one ne
  have one_le : (1 : ℝ) ≤ d * d := mod_cast Int.add_one_le_of_lt (mul_self_pos.2 d_ne)
  have cast_eq : ((↑) ∘ (d • x) : ι → ℝ) = (d : ℝ) • (↑) ∘ x := funext (by simp)
  refine ⟨x, u, one, ?_⟩
  simpa [cast_eq, mulVec_smul, mul_assoc, -zsmul_eq_mul] using
    le_mul_of_one_le_left (hA.dotProduct_mulVec_nonneg ((↑) ∘ x)) one_le

/-- A positive semidefinite form that is at least `1 / c` at every nonzero integer vector is
definite. -/
theorem PosSemidef.posDef_of_one_le_mul [Nonempty ι] (hA : A.PosSemidef) (hc : 0 < c)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) : A.PosDef :=
  hA.posDef_iff_det_ne_zero.2 <|
    right_ne_zero_of_mul (one_pos.trans_le (hA.one_le_pow_mul_det hc long)).ne'

/-- **Transference for the first minima.** Let a positive definite form in `n > 0` variables be at
least `1 / c` at every nonzero integer vector, and let `c c' n² < 1`. Then the inverse form is less
than `1 / c'` at some integer vector `x` that is primitive: `x · u = 1` for an integer vector
`u`. -/
theorem PosDef.exists_dotProduct_eq_one_inv_lt [Nonempty ι] (hA : A.PosDef) (hc : 0 < c) {c' : ℝ}
    (hc' : 0 < c') (lt : c * Fintype.card ι * (c' * Fintype.card ι) < 1)
    (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    ∃ x u : ι → ℤ, x ⬝ᵥ u = 1 ∧ c' * ((↑) ∘ x ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ x) < 1 := by
  -- Hermite's inequality cannot hold for both forms, as their determinants are inverse.
  have inverse := hA.inv.posSemidef
  obtain ⟨y, ne, short⟩ : ∃ y : ι → ℤ, y ≠ 0 ∧ c' * ((↑) ∘ y ⬝ᵥ A⁻¹ *ᵥ (↑) ∘ y) < 1 := by
    by_contra! inverse_long
    refine (pow_lt_one₀ (by positivity) lt (Fintype.card_ne_zero (α := ι))).not_ge ?_
    set n := Fintype.card ι
    calc 1 ≤ (c * n) ^ n * A.det * ((c' * n) ^ n * A⁻¹.det) :=
          one_le_mul_of_one_le_of_one_le (hA.posSemidef.one_le_pow_mul_det hc long)
            (inverse.one_le_pow_mul_det hc' inverse_long)
      _ = (c * n * (c' * n)) ^ n := by simp [mul_mul_mul_comm _ A.det, ← mul_pow, hA.det_pos.ne']
  -- Pass to a primitive vector.
  obtain ⟨x, u, one, le⟩ := inverse.exists_dotProduct_eq_one_le ne
  exact ⟨x, u, one, by grw [le, short]⟩

/-- **A bound for the last successive minimum** (Minkowski). Let the positive semidefinite form `A`
in `n` variables be at least `1 / c` at every nonzero integer vector, and let `C > c`. Then the
vectors at which `c A` is at most `(C n) ^ n det A` generate a subgroup of finite index in
`ℤ ^ n`. -/
theorem PosSemidef.finite_quotient_span_setOf_mul_dotProduct_le (hA : A.PosSemidef) {C : ℝ}
    (hc : 0 < c) (hC : c < C) (long : ∀ x : ι → ℤ, x ≠ 0 → 1 ≤ c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) :
    Finite ((ι → ℤ) ⧸ span ℤ {x : ι → ℤ | c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) ≤
      (C * Fintype.card ι) ^ Fintype.card ι * A.det}) := by
  -- Otherwise their group `L` lies in the hyperplane orthogonal to a real vector `v ≠ 0`.
  set T := (C * Fintype.card ι) ^ Fintype.card ι * A.det
  set L := span ℤ {x : ι → ℤ | c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x) ≤ T}
  refine L.finiteQuotient_iff.2 (L.finrank_le.eq_of_not_lt fun rank_lt ↦ ?_)
  let products : (ι → ℝ) →ₗ[ℝ] L →ₗ[ℤ] ℝ := .lcomp ℝ ℝ L.subtype ∘ₗ Fintype.bilinearCombination ℤ ℝ
  obtain ⟨v, zero, ne⟩ := exists_mem_ne_zero_of_ne_bot <| products.ker_ne_bot_of_finrank_lt
    (by simpa [finrank_linearMap] using rank_lt)
  have orthogonal (x : L) : (↑) ∘ x.1 ⬝ᵥ v = 0 := by
    simpa [products, Fintype.linearCombination_apply, dotProduct] using congr($zero x)
  -- By Hermite's inequality `A` is definite and `T > 1`.
  have : Nonempty ι := (Function.ne_iff.1 ne).nonempty
  have posDef : A.PosDef := hA.posDef_of_one_le_mul hc long
  have hT : (c * Fintype.card ι) ^ Fintype.card ι * A.det < T :=
    mul_lt_mul_of_pos_right (by gcongr) posDef.det_pos
  have one_lt : 1 < T := (hA.one_le_pow_mul_det hc long).trans_lt hT
  -- Shrink the form by the factor `T` in the direction orthogonal to the hyperplane.
  let N := v ⬝ᵥ A⁻¹ *ᵥ v
  have N_pos : 0 < N := posDef.inv.dotProduct_mulVec_pos ne
  let s := (1 - T⁻¹) / N
  let B := A - s • vecMulVec v v
  have det_eq : B.det = A.det * T⁻¹ := by
    rw [show B = A + vecMulVec (-s • v) v by simp [B, sub_eq_add_neg], vecMulVec_eq Unit,
      det_add_replicateCol_mul_replicateRow posDef.det_pos.ne'.isUnit, Matrix.mul_assoc,
      ← replicateCol_mulVec]
    simp [mulVec_neg, mulVec_smul, s, N, N_pos.ne']
  have value (y) : y ⬝ᵥ B *ᵥ y = y ⬝ᵥ A *ᵥ y - s * (y ⬝ᵥ v) ^ 2 := by
    simp [B, sub_mulVec, smul_mulVec, vecMulVec_mulVec, dotProduct_comm v, sq]
  have lower (y) : T⁻¹ * (y ⬝ᵥ A *ᵥ y) ≤ y ⬝ᵥ B *ᵥ y := by
    grw [value, dotProduct_comm y v, posDef.dotProduct_sq_le_inv_mul]
    · simp [s, N, N_pos.ne', ← mul_assoc, sub_mul]
    · bound
  have hB : B.PosSemidef := .of_dotProduct_mulVec_nonneg (hA.1.sub (by simp [IsHermitian]))
    fun y ↦ (mul_nonneg (by positivity) (hA.dotProduct_mulVec_nonneg y)).trans (lower y)
  -- The new form is still at least `1 / c`: it has not changed at the short vectors.
  have B_long (x : ι → ℤ) (ne : x ≠ 0) : 1 ≤ c * ((↑) ∘ x ⬝ᵥ B *ᵥ (↑) ∘ x) := by
    obtain short | large := le_total (c * ((↑) ∘ x ⬝ᵥ A *ᵥ (↑) ∘ x)) T
    · simpa [value, orthogonal ⟨x, subset_span short⟩] using long x ne
    · grw [← lower, mul_left_comm, ← large, inv_mul_cancel₀ (by positivity)]
  -- This contradicts Hermite's inequality.
  refine (hB.one_le_pow_mul_det hc B_long).not_gt ?_
  rwa [det_eq, ← mul_assoc, mul_inv_lt_iff₀ (by positivity), one_mul]

end Matrix
