import Lib.Analysis.Normed.Auerbach
import Lib.Analysis.RealVariable.Supergradient

/-!
# Alexandrov's theorem

This file proves that a convex function is twice differentiable almost everywhere. Let `E` be a real
normed space of finite dimension with a Haar measure, and `f : E → ℝ` a convex function. A
*subgradient* of `f` at `z` is a linear form `g` with `f z + g (x - z) ≤ f x` for all `x`. At almost
every `z` there are a subgradient `g` and a bilinear form `A` with
`f (z + d) = f z + g d + A d d / 2 + o(‖d‖²)` (`ConvexOn.ae_exists_isLittleO`).

For the proof choose a subgradient `p x` at each point `x`. The map `p` from `E` to its dual is
monotone: `(p x - p y) (x - y) ≥ 0`. So `J + p`, with `J` an inner product, has a Lipschitz left
inverse. Sard's theorem for Lipschitz maps, applied to this inverse, shows that `p` is
differentiable at almost every point where it is continuous; and `p` is continuous wherever `f` is
differentiable. The expansion of `f` follows by integrating that of `p` along segments. The theorem
is applied in `Lib.Complex.Plurisubharmonic.Semiconvex`, and to norms on the plane in
`Lib.Convex.SecondOrder`.
-/

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {p : E → E →L[ℝ] ℝ}
  {z : E}

/-! ### Subgradients -/

section Subgradient

variable (hp : ∀ x y, f x + p x (y - x) ≤ f y)
include hp

/-- Let `f` be a continuous function on a space of finite dimension, and `p x` a subgradient of `f`
at each point `x`. Then `p` is continuous at every point where `f` is differentiable. -/
theorem DifferentiableAt.continuousAt_subgradient [FiniteDimensional ℝ E] (hf : Continuous f)
    (hz : DifferentiableAt ℝ f z) : ContinuousAt p z := by
  -- If `b` exceeds the derivative `D v`, it exceeds a difference quotient at `z`, hence at the
  -- points `x` near `z`, and this quotient is at least `p x v`.
  let D := fderiv ℝ f z
  have upper (v b) (lt : D v < b) : ∀ᶠ x in 𝓝 z, p x v < b := by
    obtain ⟨t, quotient : t⁻¹ * (f (z + t • v) - f z) < b, ht : 0 < t⟩ :=
      (((hz.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right.eventually_lt_const lt).and
        self_mem_nhdsWithin).exists
    filter_upwards [ContinuousAt.eventually_lt (f := fun x ↦ t⁻¹ * (f (x + t • v) - f x))
      (by fun_prop) continuousAt_const quotient] with x quotient
    have le : p x v ≤ t⁻¹ * (f (x + t • v) - f x) := by
      simpa [le_inv_mul_iff₀ ht, le_sub_iff_add_le'] using hp x (x + t • v)
    exact le.trans_lt quotient
  -- Apply this to `v` and `-v`.
  have tendsto (v) : Tendsto (p · v) (𝓝 z) (𝓝 (D v)) :=
    tendsto_order.2 ⟨fun b lt ↦ by simpa using upper (-v) (-b) (by simpa), upper v⟩
  exact continuousAt_clm_apply.2 fun v ↦ continuousAt_of_tendsto_nhds (tendsto v)

/-- Let `p x` be a subgradient of `f` at each point `x`. Then `t ↦ p (z + t • d) d` is integrable on
`[0, 1]`, and its integral is the increment `f (z + d) - f z`. -/
theorem integral_subgradient (z d : E) :
    IntervalIntegrable (fun t : ℝ ↦ p (z + t • d) d) volume 0 1 ∧
      ∫ t in (0 : ℝ)..1, p (z + t • d) d = f (z + d) - f z := by
  -- Along the line, `S` is a supergradient of the concave function `g`.
  let g (t : ℝ) := -f (z + t • d)
  let S (t : ℝ) := -p (z + t • d) d
  have support (s t) : g t - g s ≤ (t - s) * S s := by
    simpa [g, S, ← sub_smul, add_comm] using hp (z + s • d) (z + t • d)
  simpa [g, S, intervalIntegrable_iff, neg_add_eq_sub, neg_eq_iff_eq_neg] using
    integral_supergradient zero_le_one fun s _ t _ ↦ support s t

/-- Let `p x` be a subgradient of `f` at each point `x`. If `p` has the derivative `A` at `z`, then
`f (z + d) = f z + p z d + A d d / 2 + o(‖d‖²)` as `d → 0`. -/
theorem HasFDerivAt.isLittleO_of_subgradient {A : E →L[ℝ] E →L[ℝ] ℝ} (hA : HasFDerivAt p A z) :
    (fun d ↦ f (z + d) - (f z + p z d + A d d / 2)) =o[𝓝 0] (‖·‖ ^ 2) := by
  -- Integrate the expansion of `p` along the segment from `z` to `z + d`.
  refine .of_bound fun ε hε ↦ ?_
  obtain ⟨r, hr, near : ∀ d ∈ ball 0 r, ‖p (z + d) - p z - A d‖ ≤ ε * ‖d‖⟩ :=
    eventually_nhds_iff_ball.1 ((hasFDerivAt_iff_isLittleO_nhds_zero.1 hA).def hε)
  filter_upwards [ball_mem_nhds 0 hr] with d hd
  obtain ⟨integrable, increment⟩ := integral_subgradient hp z d
  have polynomial : ∫ t in (0 : ℝ)..1, p z d + t * A d d = p z d + A d d / 2 := by
    simp [div_eq_inv_mul]
  calc _ = ‖∫ t in (0 : ℝ)..1, p (z + t • d) d - (p z d + t * A d d)‖ := by
        rw [intervalIntegral.integral_sub integrable (by simp), increment, polynomial, sub_sub,
          add_assoc]
    _ = ‖∫ t in (0 : ℝ)..1, (p (z + t • d) - p z - A (t • d)) d‖ := by simp [sub_sub]
    _ ≤ ε * ‖d‖ * ‖d‖ * |1 - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        replace ht : t ∈ Icc (0 : ℝ) 1 := by simpa using uIoc_subset_uIcc ht
        grw [ContinuousLinearMap.le_opNorm,
          near _ ((convex_ball ..).smul_mem_of_zero_mem (mem_ball_self hr) hd ht),
          norm_smul_of_nonneg ht.1, ht.2, one_mul]
    _ = _ := by simp [sq, mul_assoc]

end Subgradient

variable [FiniteDimensional ℝ E]

/-- A convex function `f` on a space of finite dimension has a subgradient at each point `z`: a
linear form `g` with `f z + g (x - z) ≤ f x` for all `x`. -/
theorem ConvexOn.exists_subgradient (hf : ConvexOn ℝ univ f) (z : E) :
    ∃ g : E →L[ℝ] ℝ, ∀ x, f z + g (x - z) ≤ f x := by
  -- Separate the point of the graph from the open epigraph by a functional `g x + c t`.
  have isOpen : IsOpen {a : E × ℝ | a.1 ∈ univ ∧ f a.1 < a.2} := by
    simpa using isOpen_lt hf.locallyLipschitz.continuous.fst' continuous_snd
  obtain ⟨ℓ, lt⟩ :=
    geometric_hahn_banach_point_open hf.convex_strict_epigraph isOpen (x := (z, f z)) (by simp)
  obtain ⟨⟨g, c⟩, rfl⟩ := (ContinuousLinearMap.coprodEquiv (S := ℝ)).surjective ℓ
  have linear (t) : c t = t * c 1 := by simpa using c.map_smul t 1
  have above (x t) (ht : f x < t) : g z + f z * c 1 < g x + t * c 1 := by
    simpa [← linear] using lt (x, t) ⟨trivial, ht⟩
  have pos : 0 < c 1 := by simpa [add_mul] using above z _ (lt_add_one _)
  -- Divide by the slope `c 1` and let `t` decrease to `f x`.
  refine ⟨-(c 1)⁻¹ • g, fun x ↦ le_of_forall_gt fun t ht ↦ ?_⟩
  simp [field]
  linarith [above x t ht]

/-! ### Differentiability almost everywhere -/

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Rademacher's theorem.** A locally Lipschitz real function on a space of finite dimension is
differentiable almost everywhere. -/
theorem LocallyLipschitz.ae_differentiableAt (hf : LocallyLipschitz f) :
    ∀ᵐ z ∂μ, DifferentiableAt ℝ f z := by
  -- On each ball of radius `k` the function is Lipschitz.
  choose K lipschitz using fun k : ℕ ↦
    hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall 0 k)
  filter_upwards [ae_all_iff.2 fun k ↦ (lipschitz k).ae_differentiableWithinAt_of_mem] with z within
  obtain ⟨k, lt⟩ := exists_nat_gt (dist z 0)
  exact (within k lt.le).differentiableAt (closedBall_mem_nhds_of_mem lt)

/-- **Sard's theorem for Lipschitz maps.** Let `G : E → E` be Lipschitz. For almost every `z` the
map `G` has an invertible derivative at each preimage of `z`. -/
theorem LipschitzWith.ae_forall_exists_hasFDerivAt {G : E → E} {K : ℝ≥0} (hG : LipschitzWith K G) :
    ∀ᵐ z ∂μ, ∀ y, G y = z → ∃ B : E ≃L[ℝ] E, HasFDerivAt G (B : E →L[ℝ] E) y := by
  -- We may take the Hausdorff measure `ν` for `μ`.
  let ν : Measure E := μH[Module.finrank ℝ E]
  refine (μ.absolutelyContinuous_isAddHaarMeasure ν).ae_le ?_
  -- The complement of the set `D` where `G` has a derivative is null by Rademacher's theorem, and
  -- so is its image. The critical values of `G` form a null set by Sard's theorem.
  let D := {y | DifferentiableAt ℝ G y}
  have rademacher : ν (G '' Dᶜ) = 0 := by
    grw [← nonpos_iff_eq_zero, hG.hausdorffMeasure_image_le (by positivity),
      mem_ae_iff.1 hG.ae_differentiableAt, mul_zero]
  have sard : ν (G '' {y ∈ D | (fderiv ℝ G y).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero ν
      (fun y hy ↦ hy.1.hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ hy.2
  filter_upwards [compl_mem_ae_iff.2 rademacher, compl_mem_ae_iff.2 sard] with z smooth regular y eq
  obtain ⟨mem, ne⟩ : y ∈ D ∧ (fderiv ℝ G y).det ≠ 0 := by grind
  exact ⟨(fderiv ℝ G y).toContinuousLinearEquivOfDetNeZero ne, mem.hasFDerivAt⟩

/-- A map `Y : E → E` with `‖x - y‖ ≤ L * ‖Y x - Y y‖` for all `x`, `y` is differentiable at almost
every point where it is continuous. -/
theorem AntilipschitzWith.ae_differentiableAt {Y : E → E} {L : ℝ≥0} (hY : AntilipschitzWith L Y) :
    ∀ᵐ z ∂μ, ContinuousAt Y z → DifferentiableAt ℝ Y z := by
  -- A left inverse is Lipschitz on the range of `Y`. Extend it from there to a Lipschitz map `G`.
  obtain ⟨G₀, inverse⟩ := hY.injective.hasLeftInverse
  have lipschitz : LipschitzOnWith L G₀ (range Y) := by simpa [LipschitzOnWith, inverse _]
  obtain ⟨G, hG, eq⟩ := lipschitz.extend_finite_dimension
  replace inverse (z) : G (Y z) = z := (eq (mem_range_self z)).symm.trans (inverse z)
  -- For almost every `z` the map `G` has an invertible derivative at `Y z`.
  filter_upwards [hG.ae_forall_exists_hasFDerivAt μ] with z sard hz
  obtain ⟨B, hB⟩ := sard (Y z) (inverse z)
  exact (hB.of_local_left_inverse hz (.of_forall inverse)).differentiableAt

/-- **A form of Mignot's theorem.** A map `p` from `E` to its dual that is monotone,
`(p x - p y) (x - y) ≥ 0` for all `x`, `y`, is differentiable at almost every point where it is
continuous. Classically, `p` is also continuous almost everywhere. -/
theorem ae_differentiableAt_of_monotone (monotone : ∀ x y, 0 ≤ (p x - p y) (x - y)) :
    ∀ᵐ z ∂μ, ContinuousAt p z → DifferentiableAt ℝ p z := by
  -- Minty's map `Y = J + p` is antilipschitz.
  obtain ⟨J, c, coercive : ∀ d, ‖d‖ ^ 2 ≤ c * J d d⟩ := exists_sq_norm_le_mul_apply E
  let Y (x) := J x + p x
  have expands : AntilipschitzWith c Y := .of_le_mul_dist fun x y ↦ by
    have le := calc ‖x - y‖ * ‖x - y‖
      _ ≤ c * (J (x - y) (x - y) + (p x - p y) (x - y)) := by
        grw [← sq, coercive, ← monotone, add_zero]
      _ = c * (Y x - Y y) (x - y) := by simp [Y, add_sub_add_comm]
      _ ≤ c * ‖Y x - Y y‖ * ‖x - y‖ := by
        grw [mul_assoc, ← ContinuousLinearMap.le_opNorm, ← Real.le_norm_self]
    obtain rfl | ne := eq_or_ne x y
    · simp
    · simpa [dist_eq_norm, sub_eq_zero, ne] using le
  filter_upwards [(J.symm.antilipschitzWith.comp expands).ae_differentiableAt μ] with z hY hz
  simpa [Y] using (J.symm.comp_differentiableAt_iff.1 (hY (by fun_prop))).fun_sub J.differentiableAt

/-- **Alexandrov's theorem.** Let `f` be convex on a space of finite dimension. At almost every `z`
there are a subgradient `g` and a bilinear form `A` such that
`f (z + d) = f z + g d + A d d / 2 + o(‖d‖²)` as `d → 0`. -/
theorem ConvexOn.ae_exists_isLittleO (hf : ConvexOn ℝ univ f) :
    ∀ᵐ z ∂μ, ∃ (g : E →L[ℝ] ℝ) (A : E →L[ℝ] E →L[ℝ] ℝ), (∀ x, f z + g (x - z) ≤ f x) ∧
      (fun d ↦ f (z + d) - (f z + g d + A d d / 2)) =o[𝓝 0] (‖·‖ ^ 2) := by
  -- The subgradients `p` are monotone, and continuous where `f` is differentiable.
  choose p hp using hf.exists_subgradient
  have monotone (x y) : 0 ≤ (p x - p y) (x - y) := by
    simp only [sub_apply, map_sub] at hp ⊢
    linarith [hp x y, hp y x]
  have continuous := hf.locallyLipschitz.continuous
  filter_upwards [ae_differentiableAt_of_monotone μ monotone,
    hf.locallyLipschitz.ae_differentiableAt μ] with z slope differentiable
  have hz : DifferentiableAt ℝ p z := slope (differentiable.continuousAt_subgradient hp continuous)
  exact ⟨p z, _, hp z, hz.hasFDerivAt.isLittleO_of_subgradient hp⟩

