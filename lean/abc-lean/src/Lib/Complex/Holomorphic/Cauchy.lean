import Mathlib

/-!
# Cauchy estimates

This file bounds the variation and the derivative of a bounded holomorphic map between complex
normed spaces. Let `f` be holomorphic and of norm at most `M` on the open ball of radius `r` about
`c`. Then `‖f z - f c‖ ≤ (2 M / r) ‖z - c‖` on the ball (`norm_sub_le_of_forall_mem_ball_norm_le`),
and the derivative at `c` has norm at most `M / r` (`norm_fderiv_le_of_forall_mem_ball_norm_le`).

Both follow from the Schwarz lemma, and so does equicontinuity (`eventually_norm_sub_lt`).
They are used for the theorems of Montel and Cartwright, for the estimates in
`Lib.Complex.Holomorphic.Bounded`, and to bound how fast a polynomial varies. A holomorphic map
near a linear map `L` on a ball has increments near those of `L` on a smaller ball
(`approximatesLinearOn_ball`); this serves the inverse function theorem and H. Cartan's iteration
argument.
-/

open Complex Filter Metric Set Topology

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {c : E} {r R M : ℝ} {U : Set E} {L : E →L[ℂ] F} {κ : NNReal}

/-- **Schwarz's lemma** for a bounded map. If `f` is holomorphic and at most `M` on the ball of
radius `r` about `c`, then `‖f z - f c‖ ≤ (2 M / r) ‖z - c‖` on this ball. -/
theorem norm_sub_le_of_forall_mem_ball_norm_le (hf : DifferentiableOn ℂ f (ball c r))
    (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) {z : E} (hz : z ∈ ball c r) :
    ‖f z - f c‖ ≤ 2 * M / r * ‖z - c‖ := by
  have maps : MapsTo f (ball c r) (closedBall (f c) (M + M)) := fun y hy ↦ mem_closedBall_iff_norm.2
    (norm_sub_le_of_le (hM y hy) (hM c (mem_ball_self (pos_of_mem_ball hz))))
  simpa [dist_eq_norm, two_mul] using dist_le_div_mul_dist_of_mapsTo_ball hf maps hz

variable (F) in
/-- **Equicontinuity.** Let `U` be a neighbourhood of `c` and `ε > 0`. If `z` is near `c`, then
`‖f z - f c‖ < ε` for all maps `f` that are holomorphic and at most `M` on `U`. -/
theorem eventually_norm_sub_lt (hU : U ∈ 𝓝 c) (M : ℝ) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ z in 𝓝 c,
    ∀ f : E → F, DifferentiableOn ℂ f U → (∀ y ∈ U, ‖f y‖ ≤ M) → ‖f z - f c‖ < ε := by
  obtain ⟨r, hr, subset⟩ := Metric.mem_nhds_iff.1 hU
  have small : ∀ᶠ z in 𝓝 c, 2 * M / r * ‖z - c‖ < ε :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  filter_upwards [small, ball_mem_nhds c hr] with z small hz f hf le
  exact small.trans_le'
    (norm_sub_le_of_forall_mem_ball_norm_le (hf.mono subset) (le · <| subset ·) hz)

/-- **Cauchy's estimate.** If `f` is holomorphic and at most `M` on the ball of radius `r > 0` about
`c`, then its derivative at `c` has norm at most `M / r`. -/
theorem norm_fderiv_le_of_forall_mem_ball_norm_le (hr : 0 < r)
    (hf : DifferentiableOn ℂ f (ball c r)) (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f c‖ ≤ M / r := by
  -- Apply the Schwarz lemma to the odd part of `f`, which has the same derivative at `c`.
  have reflect : MapsTo (fun z ↦ c - (z - c)) (ball c r) (ball c r) := fun z hz ↦ by
    simpa [dist_eq_norm, -neg_sub] using hz
  have derivative := (hf.differentiableAt (ball_mem_nhds c hr)).hasFDerivAt
  have odd : HasFDerivAt (fun z ↦ f z - f (c - (z - c))) ((2 : ℂ) • fderiv ℂ f c) c := by
    simpa [two_smul] using derivative.fun_sub <| HasFDerivAt.comp (g := f) c
      (by simpa using derivative) (((hasFDerivAt_id c).sub_const c).const_sub c)
  have schwarz := norm_fderiv_le_div_of_mapsTo_ball (R₂ := M + M)
    (hf.fun_sub (hf.fun_comp (by fun_prop) reflect))
    (fun z hz ↦ by simpa using norm_sub_le_of_le (hM z hz) (hM _ (reflect hz))) hr
  rw [odd.fderiv, norm_smul, Complex.norm_two, add_div] at schwarz
  linarith

/-- Let `f` be holomorphic and at most `M` on the ball of radius `R` about `c`, and let `r < R`. If
`M ≤ D (R - r)`, then its derivative is at most `D` on the ball of radius `r`. -/
theorem norm_fderiv_le_of_mem_ball (hf : DifferentiableOn ℂ f (ball c R))
    (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) (lt : r < R) {D : ℝ} (le : M ≤ D * (R - r)) :
    ∀ y ∈ ball c r, ‖fderiv ℂ f y‖ ≤ D := fun y hy ↦ by
  have subset : ball y (R - r) ⊆ ball c R := ball_subset_ball' (by linarith [mem_ball.1 hy])
  grw [norm_fderiv_le_of_forall_mem_ball_norm_le (sub_pos.2 lt) (hf.mono subset)
    fun z hz ↦ hM z (subset hz), div_le_iff₀ (sub_pos.2 lt), le]

/-- Let `f` be holomorphic and within `M` of the linear map `L` on the ball of radius `R` about `c`,
and let `r < R`. If `M ≤ κ (R - r)`, then `‖f x - f y - L (x - y)‖ ≤ κ ‖x - y‖` for all `x` and `y`
in the ball of radius `r`. -/
theorem approximatesLinearOn_ball (hf : DifferentiableOn ℂ f (ball c R))
    (near : ∀ z ∈ ball c R, ‖f z - L z‖ ≤ M) (lt : r < R) (le : M ≤ κ * (R - r)) :
    ApproximatesLinearOn f L (ball c r) κ := by
  -- On the smaller ball the derivative of `f - L` is at most `κ`, by Cauchy's estimate.
  have difference : DifferentiableOn ℂ (f - ⇑L) (ball c R) := hf.sub L.differentiableOn
  have lipschitz : LipschitzOnWith κ (f - ⇑L) (ball c r) :=
    (convex_ball c r).lipschitzOnWith_of_nnNorm_fderiv_le (fun y hy ↦ difference.differentiableAt
      (isOpen_ball.mem_nhds (ball_subset_ball lt.le hy)))
      (norm_fderiv_le_of_mem_ball difference near lt le)
  exact lipschitz.approximatesLinearOn

/-- If `f` approximates `L` up to `κ` near `c`, then its derivative at `c` is within `κ` of `L`. -/
theorem _root_.ApproximatesLinearOn.norm_fderiv_sub_le_of_mem_nhds
    (near : ApproximatesLinearOn f L U κ) (hU : U ∈ 𝓝 c) (hf : DifferentiableAt ℂ f c) :
    ‖fderiv ℂ f c - L‖ ≤ κ :=
  (hf.hasFDerivAt.sub L.hasFDerivAt).le_of_lipschitzOn hU near.lipschitzOnWith

/-- If a self-map `f` of a Banach space is differentiable at `c` and approximates the identity up to
`κ < 1` near `c`, then its derivative at `c` is invertible. -/
theorem _root_.ApproximatesLinearOn.isUnit_fderiv [CompleteSpace E] {f : E → E}
    (near : ApproximatesLinearOn f (1 : E →L[ℂ] E) U κ) (hU : U ∈ 𝓝 c) (hf : DifferentiableAt ℂ f c)
    (lt : κ < 1) : IsUnit (fderiv ℂ f c) := by
  simpa using isUnit_one_sub_of_norm_lt_one
    ((norm_sub_rev ..).trans_lt ((near.norm_fderiv_sub_le_of_mem_nhds hU hf).trans_lt lt))

end SeveralVariables
