import Lib.Approximation.AdelicBox

/-!
# The shortest vector of a box: from small height to bounded height

This file proves one step of the subspace theorem (`New.Corollaries.Subspace.HyperplaneOfGap`).
Let `F` be a number field, and take a box in `n` variables with `q` frames, whose forms have height
at most `η` (`AdelicBox`). Let `Y` be a basis whose log lengths nearly cancel the log volume, as for
a Minkowski basis. Suppose that one member `ω` is shorter than the others by a gap that is large
against `(q + 1) n (h(ω) + ε)`, where `ε` is the error of the box. Then the height of `ω` is bounded
in terms of `n` and `η` alone (`AdelicBox.absLogHeight_le_of_lt`).

By Cramer's rule some `c ≠ 0` of bounded height is killed by all forms that kill `ω`. If
`h(ω) ≤ h(c)`, this is the bound, so let `h(c) ≤ h(ω)`. At the other
forms the quotient of the values at `c` and `ω` has small height, so `c` is nearly as short as `ω`
(`exists_fits_of_vanishes`). Hence the longer members of the basis do not occur in `c`, and `c` is a
multiple of `ω`.

Reference: Evertse, Ferretti, A further improvement of the Quantitative Subspace Theorem, 2013,
§11, Prop 17.5; cf. Schmidt, Norm form equations, 1972.
-/

open Set Real Matrix Module Function NumberField

variable {F ι φ σ : Type} [Field F] [NumberField F]

/-- The coordinatewise inverse of a vector with `N` coordinates has at most `N` times its height. -/
theorem NumberField.absLogHeight_inv_le [Fintype σ] (y : σ → F) :
    absLogHeight (fun s ↦ (y s)⁻¹) ≤ Fintype.card σ * absLogHeight y := by
  -- Scale by a nonzero coordinate. Then each entry is a ratio of two coordinates.
  obtain rfl | hy := eq_or_ne y 0
  · simp [← Pi.zero_def]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  grw [← absLogHeight_const_mul (fun s ↦ (y s)⁻¹) hj, absLogHeight_le_affineAbsLogHeight]
  simpa [div_eq_mul_inv] using
    affineAbsLogHeight_le_mul le_rfl (absLogHeight₁_div_le_absLogHeight y j) (absLogHeight_nonneg y)

namespace Subspace.AdelicBox

variable [Fintype ι] [DecidableEq ι] [Fintype φ] {Λ η : ℝ} {B : AdelicBox F ι φ Λ}

local notation "n" => Fintype.card ι
local notation "q" => Fintype.card φ
local notation "ε" => error B

/-- **A vector with the zeros of a short vector is nearly as short.** Let `ω` have log length at
most `s`, and let every form of the `q` frames that vanishes at `ω` vanish at `c`. Then `c` lies in
the box after dilations whose mean log is at most `s + h(c) + ε + q n (h(ω) + ε)`. -/
theorem exists_fits_of_vanishes {s : ℝ} {ω c : ι → F} (fits : B.Fits (·.arch * s) ω)
    (vanishes : ∀ f i, (B.frame f *ᵥ ω) i = 0 → (B.frame f *ᵥ c) i = 0) :
    ∃ μ : Place F → ℝ, B.Fits μ c ∧ μ.HasFiniteSupport ∧
      placeAverage μ ≤ s + (absLogHeight c + ε + q * n * (absLogHeight ω + ε)) := by
  -- The values of the forms at `c` are those at `ω` times ratios of small height. The rows of `A`
  -- are all the forms.
  let A : Matrix (φ × ι) ι F := of fun (f, i) ↦ B.frame f i
  have one_le := B.one_le
  have A_le : affineAbsLogHeight (fun (k, l) ↦ A k l) ≤ Λ :=
    (affineAbsLogHeight_le_placeAverage (fun w ↦ by positivity)
      fun w ((f, i), l) ↦ B.abs_frame_le w f i l).trans_eq (placeAverage_arch_mul Λ)
  have value_le (v) : absLogHeight (A *ᵥ v) ≤ absLogHeight v + ε := by
    -- The product costs `Λ + log n`.
    grw [absLogHeight_mulVec_le, absLogHeight_le_affineAbsLogHeight, A_le]
    linarith [B.add_log_le_error]
  let ratio (k) := (A *ᵥ c) k * ((A *ᵥ ω) k)⁻¹
  have ratio_le : absLogHeight ratio ≤ absLogHeight c + ε + q * n * (absLogHeight ω + ε) := by
    grw [absLogHeight_mul_le, absLogHeight_inv_le, value_le, value_le]
    simp
  -- At each place the forms at `c` are at most those at `ω` times the largest ratio.
  refine ⟨fun w ↦ w.arch * s + log (⨆ k, w.abs (ratio k)), fun w i ↦ ?_, by fun_prop, ?_⟩
  · calc _ = w.abs (ratio (B.chart w, i)) * w.abs ((B.frame (B.chart w) *ᵥ ω) i) := by
          rw [← map_mul, ← div_mul_cancel_of_imp (vanishes _ i), div_eq_mul_inv]
          rfl
      _ ≤ _ := by grw [w.abs_le_exp_log_iSup ratio, fits w i, ← exp_add, add_comm, add_assoc]
  · grw [placeAverage_add, placeAverage_arch_mul, ← absLogHeight_eq_placeAverage, ratio_le]

/-- **An isolated shortest vector of small height has bounded height.** Take a Minkowski basis `Y`,
with log lengths `t i`, of a box in `n` variables with `q` frames, whose forms have height at most
`η ≥ 1`. If `t j` is below the other `t i` by more than `2 ε + (q + 1) n (h + ε)`, where `h` is the
height of the column `j`, then `h ≤ n ^ 2 η`, a bound free of the sides. -/
theorem absLogHeight_le_of_lt (one_le : 1 ≤ η)
    (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) {Y : Matrix ι ι F} {t : ι → ℝ}
    (basis : B.IsMinkowskiBasis Y t) {j : ι}
    (gap : ∀ i ≠ j, t j + (2 * ε + (q + 1) * n * (absLogHeight (Y.col j) + ε)) < t i) :
    absLogHeight (Y.col j) ≤ n ^ 2 * η := by
  -- By Cramer's rule some `c ≠ 0` of bounded height is killed by all forms that kill `ω`.
  obtain ⟨hY, short, sum_le⟩ := basis
  set ω := Y.col j
  have ω_ne : ω ≠ 0 := fun zero ↦ hY (det_eq_zero_of_column_eq_zero j (congrFun zero))
  let rows := of fun k : {k : φ × ι // (B.frame k.1 *ᵥ ω) k.2 = 0} ↦ B.frame k.1.1 k.1.2
  obtain ⟨c, c_ne, kernel, cramer_le⟩ : ∃ c ≠ 0, rows *ᵥ c = 0 ∧ absLogHeight c ≤ n * (η + log n) :=
    rows.exists_ne_zero_mulVec_eq_zero_absLogHeight_le (by positivity) (fun _ ↦ forms_le ..) ω_ne
      (funext (·.2))
  have card_pos : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos_iff.2 ⟨j⟩
  have c_le : absLogHeight c ≤ n ^ 2 * η := by
    grw [cramer_le, log_le_sub_one_of_pos (by positivity), sq, mul_assoc]
    gcongr
    nlinarith
  -- If `ω` is not higher than `c` we are done.
  obtain le | c_small := le_total (absLogHeight ω) (absLogHeight c)
  · exact le.trans c_le
  -- Otherwise `c` is nearly as short as `ω`, and the other columns of `Y` do not occur in it.
  have add_le : absLogHeight ω + ε ≤ n * (absLogHeight ω + ε) :=
    le_mul_of_one_le_left (add_nonneg (absLogHeight_nonneg ω) B.error_pos.le) card_pos
  obtain ⟨μ, fits, finite, mean_le⟩ := exists_fits_of_vanishes (short j)
    fun f i zero ↦ congrFun kernel ⟨(f, i), zero⟩
  have zero (i) (ne : i ≠ j) : cramer Y c i = 0 :=
    cramer_eq_zero short fits finite (by linarith [gap i ne])
  -- Thus `c` is a multiple of `ω`, and has the same height.
  have multiple : cramer Y c j • ω = Y.det • c := by
    rw [← mulVec_cramer, mulVec_eq_sum, Fintype.sum_eq_single j (by simp +contextual [zero])]
    simp [ω, col]
  have coeff_ne : cramer Y c j ≠ 0 := left_ne_zero_of_smul (multiple ▸ smul_ne_zero hY c_ne)
  calc _ = absLogHeight (cramer Y c j • ω) := (absLogHeight_const_mul ω coeff_ne).symm
    _ = absLogHeight c := multiple ▸ absLogHeight_const_mul c hY
    _ ≤ _ := c_le

end Subspace.AdelicBox
