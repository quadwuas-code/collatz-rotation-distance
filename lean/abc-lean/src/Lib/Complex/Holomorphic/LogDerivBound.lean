import Mathlib

/-!
# Logarithms and the Borel–Carathéodory theorem

This file bounds the logarithmic derivative of a holomorphic function without zeros by an upper
bound for the function alone. Let `g` be holomorphic without zeros on the disc of radius `R` about
`c`, with `|g| ≤ C |g c|` there and `C > 1`. Then in each smaller disc `|g' / g|` is at most `log C`
times an explicit constant that depends only on the two radii (`Complex.norm_logDeriv_le`). If
`g` is a quotient of two such functions, the derivatives of `g' / g` at `c` obey Cauchy bounds
(`Complex.norm_iteratedDeriv_logDeriv_le`).

Indeed the primitive of `g' / g` that is zero at `c` is a holomorphic logarithm of `g / g c`, the
Borel–Carathéodory theorem bounds it in terms of its real part, and Cauchy's estimate bounds its
derivative. The same theorem gives the upper bound in Harnack's inequality
(`HarmonicOnNhd.harnack_inequality`). The file begins with facts on entire functions and orders of
vanishing, among them that the order of `f` is the residue of `f' / f` (`tendsto_sub_mul_logDeriv`).
The results are used for the zeros of zeta functions, for Artin L-functions and for the growth of
theta coordinates.

Reference: Titchmarsh, The Theory of Functions, 1932, §5.51.
-/

open Filter Metric Topology

/-! ### Entire functions and orders of vanishing -/

theorem Differentiable.meromorphic {f : ℂ → ℂ} (hf : Differentiable ℂ f) : Meromorphic f :=
  fun z => (hf.analyticAt z).meromorphicAt

/-- An entire function has the order zero exactly where it does not vanish. -/
theorem Differentiable.meromorphicOrderAt_eq_zero_iff {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {ρ : ℂ} : meromorphicOrderAt f ρ = 0 ↔ f ρ ≠ 0 :=
  (hf.analyticAt ρ).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff

/-- The difference quotient `(f z - f c) / (z - c)` of an entire function is entire. -/
protected theorem Differentiable.dslope {f : ℂ → ℂ} (hf : Differentiable ℂ f) (c : ℂ) :
    Differentiable ℂ (dslope f c) :=
  fun z => ((hf.analyticAt z).dslope c).differentiableAt

/-- **Removable singularities.** A meromorphic function without poles agrees with an entire function
at each point where it is analytic. -/
theorem Meromorphic.exists_differentiable {f : ℂ → ℂ} (hf : Meromorphic f)
    (nonneg : ∀ ρ, 0 ≤ meromorphicOrderAt f ρ) :
    ∃ g, Differentiable ℂ g ∧ ∀ s, AnalyticAt ℂ f s → g s = f s := by
  refine ⟨toMeromorphicNFOn f .univ, fun ρ => AnalyticAt.differentiableAt ?_, fun s analytic => ?_⟩
  · rw [← (meromorphicNFOn_toMeromorphicNFOn f _ trivial).meromorphicOrderAt_nonneg_iff_analyticAt,
      meromorphicOrderAt_toMeromorphicNFOn hf.meromorphicOn trivial]
    exact nonneg ρ
  · rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hf.meromorphicOn trivial,
      toMeromorphicNFAt_eq_self.2 analytic.meromorphicNFAt]

theorem Complex.sub_one_ne_zero_of_one_lt_re {s : ℂ} (hs : 1 < s.re) : s - 1 ≠ 0 :=
  ne_zero_of_re_pos (by simpa)

/-- **The identity theorem**: two functions that are meromorphic on a connected set `U` and agree
for `re s > 1` agree at each point of `U` where both are analytic. The hypothesis `2 ∈ U` makes `U`
meet the half plane. -/
theorem MeromorphicOn.eq_of_eqOn_one_lt_re {f g : ℂ → ℂ} {U : Set ℂ} (hf : MeromorphicOn f U)
    (hg : MeromorphicOn g U) (hU : IsPreconnected U) (mem : 2 ∈ U)
    (eq : ∀ s : ℂ, 1 < s.re → f s = g s) {ρ : ℂ} (hρ : ρ ∈ U) (left : AnalyticAt ℂ f ρ)
    (right : AnalyticAt ℂ g ρ) : f ρ = g ρ := by
  have near : f =ᶠ[𝓝 2] g :=
    (Complex.continuous_re.continuousAt.eventually_const_lt (by simp)).mono eq
  have top : meromorphicOrderAt (f - g) ρ = ⊤ :=
    (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU mem hρ
      (meromorphicOrderAt_eq_top_iff.2 (mem_nhdsWithin_of_mem_nhds (eventuallyEq_iff_sub.1 near)))
  simpa [top, sub_eq_zero] using
    (left.sub right).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff

/-- A function that is continuous at `ρ` has the residue zero there. -/
theorem ContinuousAt.tendsto_sub_mul_zero {g : ℂ → ℂ} {ρ : ℂ} (hg : ContinuousAt g ρ) (U : Set ℂ) :
    Tendsto (fun s => (s - ρ) * g s) (𝓝[U] ρ) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds <| by simpa using (tendsto_id.sub_const ρ).mul hg

/-- The logarithmic derivative of `(z - ρ) ^ n * g z` is `n / (z - ρ) + g' / g`. -/
theorem logDeriv_sub_zpow_mul {g : ℂ → ℂ} {ρ s : ℂ} (n : ℤ) (apart : s - ρ ≠ 0)
    (hg : DifferentiableAt ℂ g s) (ne : g s ≠ 0) :
    logDeriv (fun z => (z - ρ) ^ n * g z) s = n / (s - ρ) + logDeriv g s := by
  rw [logDeriv_fun_mul (f := fun z => (z - ρ) ^ n) s (zpow_ne_zero n apart) ne
    (by fun_prop (disch := exact .inl apart)) hg, logDeriv_fun_zpow (by fun_prop)]
  simp [logDeriv_apply, div_eq_mul_inv]

/-- The residue of `f' / f` at `ρ` is the order `n` of the meromorphic function `f`: the product
`(s - ρ) f' / f` tends to `n` as `s → ρ`. -/
theorem tendsto_sub_mul_logDeriv {f : ℂ → ℂ} {ρ : ℂ} {n : ℤ}
    (hf : MeromorphicAt f ρ) (order : meromorphicOrderAt f ρ = n) :
    Tendsto (fun s => (s - ρ) * logDeriv f s) (𝓝[≠] ρ) (𝓝 n) := by
  -- Write `f = (s - ρ) ^ n g`, where `g` is holomorphic and not zero at `ρ`.
  obtain ⟨g, hg, ne, eq : f =ᶠ[𝓝[≠] ρ] fun s => (s - ρ) ^ n * g s⟩ :=
    (meromorphicOrderAt_eq_int_iff hf).1 order
  have regular : ContinuousAt (logDeriv g) ρ := (hg.deriv.div hg ne).continuousAt
  refine tendsto_sub_nhds_zero_iff.1 ((regular.tendsto_sub_mul_zero _).congr' ?_)
  filter_upwards [logDeriv_congr_nhdsNE eq, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (hg.eventually_analyticAt.and (hg.continuousAt.eventually_ne ne))] with s eq hs ⟨analytic, ne⟩
  have apart : s - ρ ≠ 0 := sub_ne_zero.2 hs
  rw [eq, logDeriv_sub_zpow_mul n apart analytic.differentiableAt ne]
  field

/-! ### Logarithms and their bounds -/

/-- **Harnack's inequality**, the upper bound: a positive harmonic function on the disc of radius
`R` about `0` exceeds its value at the centre by a factor of at most `(R + |z|) / (R - |z|)`. -/
theorem InnerProductSpace.HarmonicOnNhd.harnack_inequality {u : ℂ → ℝ} {R : ℝ} {z : ℂ}
    (hu : HarmonicOnNhd u (ball 0 R)) (pos : ∀ w ∈ ball 0 R, 0 < u w) (hz : z ∈ ball 0 R) :
    u z ≤ (R + ‖z‖) / (R - ‖z‖) * u 0 := by
  -- Write `u = Re F`. The real part of `F 0 - F` is at most `u 0`, so the Borel–Carathéodory
  -- theorem bounds its modulus.
  obtain ⟨F, hF, re_eq⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hR : 0 < R := pos_of_mem_ball hz
  have centre : 0 ∈ ball (0 : ℂ) R := mem_ball_self hR
  have gap : 0 < R - ‖z‖ := sub_pos.2 (mem_ball_zero_iff.1 hz)
  have borel : ‖F 0 - F z‖ ≤ 2 * u 0 * ‖z‖ / (R - ‖z‖) :=
    Complex.borelCaratheodory_zero (pos 0 centre) (hF.differentiableOn.const_sub _)
      (fun w hw ↦ by simpa [← re_eq hw, ← re_eq centre] using (pos w hw).le) hR hz (sub_self _)
  calc u z = u 0 + (F z - F 0).re := by simp [← re_eq hz, ← re_eq centre]
    _ ≤ u 0 + 2 * u 0 * ‖z‖ / (R - ‖z‖) := by grw [Complex.re_le_norm, norm_sub_rev, borel]
    _ = _ := by field

namespace Complex

/-- Let `g` be holomorphic without zeros on the open disc of radius `R` about `c`, with
`|g| ≤ C |g c|` there and `C > 1`. At a point of the disc at the distance `d` from the boundary,
`|g' / g|` is at most `8 R log C / d²`. -/
theorem norm_logDeriv_le {g : ℂ → ℂ} {c z : ℂ} {R C : ℝ} (hC : 1 < C)
    (hg : DifferentiableOn ℂ g (ball c R)) (ne_zero : ∀ w ∈ ball c R, g w ≠ 0)
    (norm_le : ∀ w ∈ ball c R, ‖g w‖ ≤ C * ‖g c‖) (hz : z ∈ ball c R) :
    ‖logDeriv g z‖ ≤ 8 * Real.log C * R / (R - dist z c) ^ 2 := by
  -- Let `l` be the primitive of `g' / g` with `l c = 0`. As `g` and `exp l` have the same
  -- logarithmic derivative, `g = a exp l` for a constant `a`. So the real part of `l` is at most
  -- `log C`.
  have hR : 0 < R := pos_of_mem_ball hz
  obtain ⟨l, zero, primitive : ∀ w ∈ ball c R, HasDerivAt l (logDeriv g w) w⟩ :=
    ((hg.deriv isOpen_ball).div hg ne_zero).isExactOn_ball.with_val_at c 0
  have hl : DifferentiableOn ℂ l (ball c R) := fun w hw ↦
    (primitive w hw).differentiableAt.differentiableWithinAt
  obtain ⟨a, ne, eq : Set.EqOn g (fun w ↦ a * exp (l w)) _⟩ :=
    (logDeriv_eqOn_iff hg hl.cexp isOpen_ball (convex_ball c R).isPreconnected (by simp) ne_zero).1
      fun w hw ↦ by simp [logDeriv_apply (exp <| l ·), (primitive w hw).cexp.deriv]
  have re_le (w) (hw : w ∈ ball c R) : (l w).re ≤ Real.log C := by
    rw [Real.le_log_iff_exp_le (one_pos.trans hC), ← norm_exp]
    simpa [eq hw, eq (mem_ball_self hR), zero, ne, mul_comm C] using norm_le w hw
  -- The Borel–Carathéodory theorem bounds `l` on the circle of radius `δ = d / 2` about `z`. Apply
  -- Cauchy's estimate.
  set δ := (R - dist z c) / 2 with hδ
  have pos : 0 < δ := by linarith [mem_ball.1 hz]
  have inside : closedBall z δ ⊆ ball c R := closedBall_subset_ball' (by linarith)
  have shift : Set.MapsTo (c + ·) (ball 0 R) (ball c R) := fun w hw ↦ by simpa using hw
  have near (w) (hw : w ∈ sphere z δ) : ‖l w‖ ≤ 2 * Real.log C * R / δ :=
    have far : ‖w - c‖ + δ ≤ R := by
      linarith [dist_eq_norm w c, dist_triangle w z c, mem_sphere.1 hw]
    calc _ ≤ 2 * Real.log C * ‖w - c‖ / (R - ‖w - c‖) := by
          simpa using borelCaratheodory_zero (z := w - c) (Real.log_pos hC)
            (hl.comp (by fun_prop) shift) (fun w hw ↦ re_le _ (shift hw)) hR (by simp; linarith)
            (by simpa)
      _ ≤ _ := by
          have := Real.log_pos hC
          gcongr <;> linarith
  calc _ = ‖deriv l z‖ := by rw [(primitive z hz).deriv]
    _ ≤ 2 * Real.log C * R / δ / δ :=
        norm_deriv_le_of_forall_mem_sphere_norm_le pos (hl.diffContOnCl_ball inside) near
    _ = _ := by field

/-- Let `f` and `g` be holomorphic without zeros on the open disc of radius `R` about `c`. If both
`f` and `f / g` are at most `C > 1` times their values at `c`, then for `0 < r < R` the `k`-th
derivative of `g' / g` at `c` is at most `k! * 16 R log C / (R - r)² / r ^ k`. -/
theorem norm_iteratedDeriv_logDeriv_le {f g : ℂ → ℂ} {c : ℂ} {r R C : ℝ} (hC : 1 < C)
    (hr : r ∈ Set.Ioo 0 R) (hf : DifferentiableOn ℂ f (ball c R))
    (hg : DifferentiableOn ℂ g (ball c R)) (f_ne : ∀ w ∈ ball c R, f w ≠ 0)
    (g_ne : ∀ w ∈ ball c R, g w ≠ 0) (f_le : ∀ w ∈ ball c R, ‖f w‖ ≤ C * ‖f c‖)
    (div_le : ∀ w ∈ ball c R, ‖(f / g) w‖ ≤ C * ‖(f / g) c‖) (k : ℕ) :
    ‖iteratedDeriv k (logDeriv g) c‖ ≤
      k.factorial * (16 * Real.log C * R / (R - r) ^ 2) / r ^ k := by
  -- On the circle of radius `r` subtract the two logarithmic derivatives. Apply Cauchy's estimate.
  have inside : closedBall c r ⊆ ball c R := closedBall_subset_ball hr.2
  refine norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr.1
    (((hg.deriv isOpen_ball).div hg g_ne).diffContOnCl_ball inside) fun z hz => ?_
  have mem : z ∈ ball c R := inside (sphere_subset_closedBall hz)
  have near := isOpen_ball.mem_nhds mem
  calc _ = ‖logDeriv f z - logDeriv (f / g) z‖ := by
        simp [logDeriv_div z (f_ne z mem) (g_ne z mem) (hf.differentiableAt near)
          (hg.differentiableAt near)]
    _ ≤ _ := norm_sub_le_of_le (norm_logDeriv_le hC hf f_ne f_le mem) <|
        norm_logDeriv_le hC (hf.div hg g_ne) (fun w hw => div_ne_zero (f_ne w hw) (g_ne w hw))
          div_le mem
    _ = _ := by
        rw [mem_sphere.1 hz]
        ring

end Complex
