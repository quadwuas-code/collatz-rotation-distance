import Lib.Complex.Holomorphic.Cauchy

/-!
# Holomorphic maps of several variables are analytic

This file shows that a holomorphic, that is complex differentiable, map on an open set is given by a
convergent power series near each point (`DifferentiableOn.analyticOnNhd_of_finiteDimensional`). The
map `f` goes from a finite-dimensional complex normed space `E` to a Banach space `F`.

By Cauchy's formula on a polydisc (`torusIntegral_inv_prod_sub_smul`), `f w` is an integral against
the kernel `1 / ∏ (z j - w j)`, and this kernel is analytic in `w` as an element of the Banach
algebra of continuous functions on the torus. It follows that the integral of an analytic map along
a path is analytic in the remaining variables (`analyticAt_intervalIntegral`). Many later files on
functions of several complex variables use these facts to pass from differentiable to analytic maps.

Reference: Osgood 1899; Demailly, Complex analytic and differential geometry, 2012, I §3.B.
-/

open Complex Filter MeasureTheory Metric Set Topology
open scoped Real

namespace SeveralVariables

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {f : E → F} {c : E} {U : Set E}

/-- Let `P z` be a continuous function on a compact space that depends analytically on `z` and has
no zeros for `z = c`. Then the integral of `g / P z` is analytic at `c`, for every integrable
`g`. -/
theorem analyticAt_integral_inv_smul {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] {μ : Measure K} {g : K → F} (hg : Integrable g μ)
    {P : E → C(K, ℂ)} (hP : AnalyticAt ℂ P c) (ne : ∀ x, P c x ≠ 0) :
    AnalyticAt ℂ (fun z ↦ ∫ x, (P z x)⁻¹ • g x ∂μ) c := by
  -- Integration against `g` is a bounded linear map on the Banach algebra `C(K, ℂ)`.
  have integrable (k : C(K, ℂ)) : Integrable (fun x ↦ k x • g x) μ :=
    hg.bdd_smul ‖k‖ k.continuous.aestronglyMeasurable (.of_forall k.norm_coe_le_norm)
  have linear : IsBoundedLinearMap ℂ fun k : C(K, ℂ) ↦ ∫ x, k x • g x ∂μ := by
    refine IsLinearMap.with_bound ⟨by simp [add_smul, integral_add, integrable],
      by simp [mul_smul, integral_smul]⟩ (∫ x, ‖g x‖ ∂μ) fun k ↦ ?_
    rw [← integral_mul_const]
    exact norm_integral_le_of_norm_le (hg.norm.mul_const _) <| .of_forall fun x ↦ by
      grw [norm_smul, k.norm_coe_le_norm, mul_comm]
  -- In this algebra inversion is analytic on the open set of units.
  have unit : IsUnit (P c) := (P c).isUnit_iff_forall_ne_zero.2 ne
  refine ((linear.toContinuousLinearMap.analyticAt _).comp
    ((analyticOnNhd_inverse _ unit).comp hP)).congr ?_
  filter_upwards [hP.continuousAt.eventually_mem (Units.isOpen.mem_nhds unit)] with z unit
  have inverse (x) : Ring.inverse (P z) x = (P z x)⁻¹ :=
    eq_inv_of_mul_eq_one_left congr($(Ring.inverse_mul_cancel _ unit) x)
  simp only [← inverse]
  rfl

/-! ### Cauchy's formula on a polydisc -/

omit [NormedSpace ℂ F] in
/-- A map that is continuous at the points of a torus is integrable over it. -/
theorem torusIntegrable_of_continuousAt {n : ℕ} {f : (Fin n → ℂ) → F} {c : Fin n → ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hf : ∀ z, (∀ j, z j ∈ sphere (c j) r) → ContinuousAt f z) :
    TorusIntegrable f c fun _ ↦ r :=
  Continuous.integrableOn_Icc <| continuous_iff_continuousAt.2 fun θ ↦
    (hf _ fun j ↦ circleMap_mem_sphere (c j) hr (θ j)).comp (f := torusMap c _)
      (Continuous.continuousAt (continuous_pi fun j ↦ by fun_prop [torusMap]))

variable [CompleteSpace F]

/-- **Cauchy's integral formula** on a polydisc. Let `f` be holomorphic on the closed polydisc of
radius `r` about `c` in `ℂⁿ`. Its value at an inner point `w` is the integral of
`f z / ∏ (z j - w j)` over the torus where all `|z j - c j| = r`, divided by `(2 π i)ⁿ`. -/
theorem torusIntegral_inv_prod_sub_smul {n : ℕ} {f : (Fin n → ℂ) → F} {c w : Fin n → ℂ} {r : ℝ}
    (hf : ∀ z, (∀ j, z j ∈ closedBall (c j) r) → DifferentiableAt ℂ f z)
    (hw : ∀ j, w j ∈ ball (c j) r) :
    (∯ z in T(c, fun _ ↦ r), (∏ j, (z j - w j))⁻¹ • f z) = (2 * π * I) ^ n • f w := by
  induction n with
  | zero => simp [Subsingleton.elim w c]
  | succ n ih =>
    -- Apply Fubini's theorem, the formula in the last `n` variables, and then in the first.
    have pos := pos_of_mem_ball (hw 0)
    have integrable : TorusIntegrable (fun z ↦ (∏ j, (z j - w j))⁻¹ • f z) c fun _ ↦ r := by
      refine torusIntegrable_of_continuousAt pos.le fun z hz ↦
        .smul (.inv₀ (Continuous.continuousAt (by fun_prop)) ?_) (hf z (hz · |>.le)).continuousAt
      exact Finset.prod_ne_zero_iff.2 fun j _ ↦
        sub_ne_zero.2 (sphere_disjoint_ball.ne_of_mem (hz j) (hw j))
    have inner (x) (hx : x ∈ closedBall (c 0) r) :
        (∯ y in T(c ∘ Fin.succ, fun _ ↦ r), (∏ j, (y j - w j.succ))⁻¹ • f (Fin.cons x y)) =
          (2 * π * I) ^ n • f (Fin.cons x (Fin.tail w)) :=
      ih (fun y hy ↦ (hf _ (Fin.cases hx hy)).comp y (by fun_prop)) fun j ↦ hw j.succ
    have first (x) (hx : x ∈ closedBall (c 0) r) :
        DifferentiableAt ℂ (fun x ↦ f (Fin.cons x (Fin.tail w))) x :=
      (hf _ (Fin.cases hx fun j ↦ ball_subset_closedBall (hw j.succ))).comp x (by fun_prop)
    calc _ = ∮ x in C(c 0, r), (x - w 0)⁻¹ • (2 * π * I) ^ n • f (Fin.cons x (Fin.tail w)) := by
          rw [torusIntegral_succ integrable]
          refine circleIntegral.integral_congr pos.le fun x hx ↦ ?_
          rw [← inner x hx.le, ← torusIntegral_smul]
          simp [Fin.prod_univ_succ, smul_smul, mul_comm, Function.comp_def]
      _ = (2 * π * I) • (2 * π * I) ^ n • f (Fin.cons (w 0) (Fin.tail w)) :=
          DifferentiableOn.circleIntegral_sub_inv_smul
            (fun x hx ↦ (first x hx).differentiableWithinAt.const_smul _) (hw 0)
      _ = _ := by rw [Fin.cons_self_tail, smul_smul, pow_succ']

/-! ### Osgood's lemma -/

/-- A map on `ℂⁿ` that is complex differentiable at all points near `c` is analytic at `c`. -/
theorem analyticAt_pi_of_eventually_differentiableAt {n : ℕ} {f : (Fin n → ℂ) → F}
    {c : Fin n → ℂ} (hf : ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z) : AnalyticAt ℂ f c := by
  obtain ⟨r, pos, polydisc⟩ := nhds_basis_closedBall.eventually_iff.1 hf
  simp only [closedBall_pi c pos.le, mem_univ_pi] at polydisc
  -- The denominator `P w` of Cauchy's kernel is a continuous function on the cube `K` of angles.
  -- It is polynomial in `w`, so Cauchy's integral is analytic in `w`.
  let K := Icc (0 : Fin n → ℝ) fun _ ↦ 2 * π
  let P (w : Fin n → ℂ) : C(K, ℂ) :=
    ∏ j, (.restrict K ⟨fun θ ↦ circleMap (c j) r (θ j), by fun_prop⟩ - w j • 1)
  have kernel : AnalyticAt ℂ P c := Finset.analyticAt_fun_prod _ fun j _ ↦
    analyticAt_const.sub ((analyticAt_pi_iff.1 analyticAt_id j).fun_smul analyticAt_const)
  have integrable : TorusIntegrable f c fun _ ↦ r :=
    torusIntegrable_of_continuousAt pos.le fun z hz ↦ (polydisc (hz · |>.le)).continuousAt
  have integral : AnalyticAt ℂ (fun w ↦ ∯ z in T(c, fun _ ↦ r), (∏ j, (z j - w j))⁻¹ • f z) c := by
    convert analyticAt_integral_inv_smul
      ((integrableOn_iff_comap_subtypeVal measurableSet_Icc).1 integrable.function_integrable)
      kernel (by simp [P, pos.ne', Finset.prod_eq_zero_iff]) using 2 with w
    refine (integral_subtype_comap measurableSet_Icc _).symm.trans ?_
    simp [P, torusMap, circleMap, smul_comm (_⁻¹ : ℂ)]
  -- By Cauchy's formula it is a multiple of `f`.
  have multiple : AnalyticAt ℂ ((2 * π * I) ^ n • f) c :=
    integral.congr <| eventually_of_mem (ball_mem_nhds c pos) fun w hw ↦
      torusIntegral_inv_prod_sub_smul polydisc ((dist_pi_lt_iff pos).1 hw)
  simpa using multiple.const_smul (c := ((2 * π * I) ^ n)⁻¹)

variable [FiniteDimensional ℂ E]

/-- A map on a finite-dimensional complex space is analytic at `c` if and only if it is complex
differentiable at all points near `c`. -/
theorem analyticAt_iff_eventually_differentiableAt :
    AnalyticAt ℂ f c ↔ ∀ᶠ z in 𝓝 c, DifferentiableAt ℂ f z := by
  refine ⟨fun h ↦ h.eventually_analyticAt.mono fun z hz ↦ hz.differentiableAt, fun h ↦ ?_⟩
  -- Choose coordinates `e` on `E`.
  let e := (Module.finBasis ℂ E).equivFunL
  have near : Tendsto e.symm (𝓝 (e c)) (𝓝 c) := e.symm.continuous.tendsto' _ c (by simp)
  have coordinates : AnalyticAt ℂ (f ∘ e.symm) (e c) :=
    analyticAt_pi_of_eventually_differentiableAt <|
      (near.eventually h).mono fun z hz ↦ hz.comp z e.symm.differentiableAt
  simpa [Function.comp_def] using coordinates.comp (e.analyticAt c)

/-- **A weak form of Osgood's lemma**, for maps that are complex differentiable in all variables
jointly. Such a map on an open set of a finite-dimensional complex space is analytic there.
Classically it suffices that the map is continuous and holomorphic in each variable; this is not
proved here. -/
theorem _root_.DifferentiableOn.analyticOnNhd_of_finiteDimensional (hf : DifferentiableOn ℂ f U)
    (hU : IsOpen U) : AnalyticOnNhd ℂ f U := fun _ hc ↦
  analyticAt_iff_eventually_differentiableAt.2 (hf.eventually_differentiableAt (hU.mem_nhds hc))

/-- An entire map on a finite-dimensional complex space is analytic at every point. -/
theorem _root_.Differentiable.analyticAt_of_finiteDimensional (hf : Differentiable ℂ f) (z : E) :
    AnalyticAt ℂ f z :=
  analyticAt_iff_eventually_differentiableAt.2 (.of_forall hf)

/-! ### Integrals -/

/-- Let `γ` be a continuous path in `ℂ`. If `f` is analytic at `(c, γ t)` for every `t` between `a`
and `b`, then the integral of `f (z, γ t)` from `t = a` to `b` is analytic in `z` at `c`. -/
theorem analyticAt_intervalIntegral {γ : ℝ → ℂ} (hγ : Continuous γ) {f : E × ℂ → F} {a b : ℝ}
    (hf : ∀ t ∈ uIcc a b, AnalyticAt ℂ f (c, γ t)) :
    AnalyticAt ℂ (fun z ↦ ∫ t in a..b, f (z, γ t)) c := by
  -- By compactness `f` is analytic on `V × W`, for open sets about `c` and about the path.
  set K := uIcc a b
  obtain ⟨V, W, hV, -, mem, path : γ '' K ⊆ W, analytic : AnalyticOnNhd ℂ f (V ×ˢ W)⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := c)) (isCompact_uIcc.image hγ)
      (isOpen_analyticAt ℂ f) (by simpa [prod_subset_iff])
  -- Over `V` the integrand `g` and its partial derivative are continuous.
  let g (z t) := f (z, γ t)
  have maps := (mapsTo_id V).prodMap (mapsTo_iff_image_subset.2 path)
  have value : ContinuousOn g.uncurry (V ×ˢ K) := analytic.continuousOn.comp (by fun_prop) maps
  have slope : ContinuousOn (fun q : E × ℝ ↦ fderiv ℂ (g · q.2) q.1) (V ×ˢ K) :=
    (analytic.contDiffOn_of_completeSpace.fderiv_left (f := f.curry) hV (n := 0)).continuousOn.comp
      (by fun_prop) maps
  have holomorphic (t) (ht : t ∈ K) : DifferentiableOn ℂ (g · t) V :=
    fun z hz ↦ (analytic (z, γ t) ⟨hz, path ⟨t, ht, rfl⟩⟩).curry_left.differentiableWithinAt
  -- So we may differentiate under the integral sign.
  refine DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun z hz ↦ ?_) hV c (mem rfl)
  exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
    (hV.mem_nhds hz) value holomorphic slope).differentiableAt.differentiableWithinAt

end SeveralVariables
