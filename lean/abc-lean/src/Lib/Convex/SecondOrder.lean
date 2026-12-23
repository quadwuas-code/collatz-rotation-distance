import Lib.Convex.Alexandrov

/-!
# Expansions of plane norms

This file describes a norm `ν` on the plane as seen from far away in a suitable direction.

By Alexandrov's theorem a norm on `ℝ × ℝ` has an expansion of the second order at almost every
point `z`. By homogeneity it follows that `ν (w + y z) = g (w + y z) + B w w / (2 y) + o(1 / y)` as
`y → ∞`, with a linear form `g ≤ ν` that agrees with `ν` at `z`
(`Seminorm.ae_exists_tendsto_mul_sub`). For one such point `u`, scaled to norm `1`, and a vector `e`
tangent to the unit circle at `u`, the norm of `x e + y u` is `y + κ x ^ 2 / y + o(1 / y)`
(`Seminorm.exists_tendsto_mul_sub`). To the first order, from far away in such a direction a finite
set looks like a part of one line (`Seminorm.exists_nearly_straight_paths`). These are used in
`New.Model.Geodesic.NormedPlane.Minimal` and `New.Model.Geodesic.ValuedPoints.Segments`.
-/

open Filter Topology Set MeasureTheory

variable (ν : Seminorm ℝ (ℝ × ℝ))

/-- For a seminorm `ν` on the plane and almost every `z` there are a linear form `g ≤ ν` with
`g z = ν z` and a bilinear form `B` such that, for each `w`, the norm of `w + y z` is
`g (w + y z) + B w w / (2 y) + o(1 / y)` as `y → ∞`. -/
theorem Seminorm.ae_exists_tendsto_mul_sub :
    ∀ᵐ z, ∃ (g : ℝ × ℝ →L[ℝ] ℝ) (B : ℝ × ℝ →L[ℝ] ℝ × ℝ →L[ℝ] ℝ), g z = ν z ∧ (∀ x, g x ≤ ν x) ∧
      ∀ w, Tendsto (fun y : ℝ => y * (ν (w + y • z) - g (w + y • z))) atTop (𝓝 (B w w / 2)) := by
  -- By Alexandrov's theorem `ν (z + d) = ν z + g d + B d d / 2 + o(‖d‖ ^ 2)`, where `g` is a
  -- subgradient. Put `d = y⁻¹ w` and multiply by `y ^ 2`.
  filter_upwards [ν.convexOn.ae_exists_isLittleO volume] with z ⟨g, B, support, expansion⟩
  have norming : g z = ν z := le_antisymm
    (by simpa using (support (z + z)).trans (map_add_le_add ..)) (by simpa using support 0)
  refine ⟨g, B, norming, by simpa [norming] using support, fun w => ?_⟩
  let d (y : ℝ) := y⁻¹ • w
  have small : Tendsto d atTop (𝓝 0) := tendsto_inv_atTop_zero.zero_smul_const w
  have error : (fun y => ν (z + d y) - (ν z + g (d y) + B (d y) (d y) / 2)) =o[atTop] (·⁻¹ ^ 2) :=
    (expansion.comp_tendsto small).trans_isBigO
      (.of_bound (‖w‖ ^ 2) (by simp [d, norm_smul, mul_pow, mul_comm]))
  refine tendsto_sub_nhds_zero_iff.1 (error.tendsto_div_nhds_zero.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with y hy
  have scaled : ν (w + y • z) = y * ν (z + d y) := by
    simpa [d, hy.ne', abs_of_pos hy, add_comm] using map_smul_eq_mul ν y (z + d y)
  simp [scaled, d, norming, field]
  ring

/-- For a norm `ν` on the plane there are independent vectors `e`, `u` and a constant `κ` such that
`u` is a unit vector and, for each `x`, the norm of `x e + y u` is `y + κ x ^ 2 / y + o(1 / y)` as
`y → ∞`. So `κ` measures the curvature of the unit circle at `u`, where `e` is tangent to it. For
the Euclidean norm and an orthonormal basis, `κ = 1 / 2`. -/
theorem Seminorm.exists_tendsto_mul_sub (pos : ∀ p ≠ 0, 0 < ν p) :
    ∃ (e u : ℝ × ℝ) (κ : ℝ), LinearIndependent ℝ ![e, u] ∧ ν u = 1 ∧
      ∀ x, Tendsto (fun y => y * (ν (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2)) := by
  -- Take a point `z ≠ 0` with `ν (w + y z) = g (w + y z) + B w w / (2 y) + o(1 / y)`.
  obtain ⟨z, ⟨g, B, norming, -, limit⟩, ne⟩ :=
    (ν.ae_exists_tendsto_mul_sub.and (volume.ae_ne 0)).exists
  set m := ν z
  have hm : 0 < m := pos z ne
  -- The two vectors are some `e` in the kernel of `g` and `z / m`.
  obtain ⟨e, he : g e = 0, e_ne⟩ := (Submodule.ne_bot_iff _).1
    (g.toLinearMap.ker_ne_bot_of_finrank_lt (by simp))
  have independent : LinearIndependent ℝ ![e, m⁻¹ • z] :=
    (LinearIndependent.pair_iff' e_ne).2 fun a eq => by
      simpa [he, norming, hm.ne'] using congrArg g eq
  refine ⟨_, _, m * (B e e / 2), independent, by simp [map_smul_eq_mul, m, hm.ne'], fun x => ?_⟩
  -- Read the expansion for `w = x e` at `y / m`.
  convert ((limit (x • e)).comp (tendsto_id.atTop_div_const hm)).const_mul m using 2 with y
  · simp [he, norming, smul_smul, div_eq_mul_inv]
    field
  · simp
    ring

/-- Seen from far away in a suitable direction near `v`, finitely many points `x` of the plane lie
on one line in the direction `v`: there are points `e` and `e'` such that each broken path through
`e`, `x`, `x + v`, `e'` is at most `η` longer than the segment from `e` to `e'`. -/
theorem Seminorm.exists_nearly_straight_paths (v : ℝ × ℝ) {X : Set (ℝ × ℝ)} (hX : X.Finite)
    {η : ℝ} (pos : 0 < η) :
    ∃ e e', ∀ x ∈ X, ν (x - e) + ν v + ν (e' - (x + v)) ≤ ν (e' - e) + η := by
  -- Take `u` near `v` and `g ≤ ν` with `g u = ν u` and `ν (w + M u) = g (w + M u) + o(1)`.
  have isOpen : IsOpen {u | ν (u - v) < η / 2} :=
    isOpen_lt (ν.convexOn.locallyLipschitz.continuous.comp (by fun_prop)) continuous_const
  obtain ⟨u, ⟨g, B, norming, le, limit⟩, near : ν (u - v) < η / 2⟩ :=
    (volume.dense_of_ae ν.ae_exists_tendsto_mul_sub).exists_mem_open isOpen ⟨v, by simpa⟩
  have linear (w) : Tendsto (fun M : ℝ => ν (w + M • u) - g (w + M • u)) atTop (𝓝 0) :=
    ((limit w).div_atTop tendsto_id).congr'
      ((eventually_ne_atTop 0).mono fun _ => mul_div_cancel_left₀ _)
  -- Since `u` is near `v`, the form `g` nearly gives the length of `v`.
  have gap : ν v - g v < η := by linarith [le_map_add_map_sub' ν v u, le (u - v), g.map_sub u v]
  -- The ends are `- M u` and `M u` for large `M`. The first and last steps of a path have nearly
  -- the lengths that `g` gives, and the values of `g` on the three steps add up to `g (2 M u)`.
  have straight (x) (_ : x ∈ X) : ∀ᶠ M : ℝ in atTop,
      ν (x + M • u) + ν v + ν (-(x + v) + M • u) ≤ ν (M • u + M • u) + η := by
    filter_upwards [((linear x).add (linear (-(x + v)))).eventually_lt_const
      (show _ < η - (ν v - g v) by linarith)] with M far
    have segment : g (M • u + M • u) ≤ ν (M • u + M • u) := le _
    simp only [map_add, map_neg] at far segment
    linarith
  obtain ⟨M, far⟩ := (hX.eventually_all.2 straight).exists
  exact ⟨-(M • u), M • u, by simpa only [sub_neg_eq_add, neg_add_eq_sub] using far⟩
