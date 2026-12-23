import Mathlib

/-!
# Convex functions with an upper bound

A convex function that is bounded above far out on a ray does not increase along it
(`ConvexOn.le_of_eventually_le_on_ray`). So it is monotone on a half line `(-∞, a]` if it is bounded
above near `-∞`, and constant on a real vector space if it is bounded above
(`ConvexOn.eq_of_forall_le`). It follows that a convex function that lies below a linear function
on a line through the origin is affine, with the same slope, on all parallel lines: if
`f (t v) ≤ t c` for all real `t`, then `f (x + v) = f x + c` for every `x`
(`ConvexOn.apply_add_eq_of_le_on_line`). For by convexity `f` obeys such a bound, up to a constant,
on the parallel line through `x`. Read by `New.Model.Geodesic`, `New.Model.Gaussian.LogVolume` and
`New.Curves.SharpMordell.MilnorWood.PoleOrder`.

Reference: Rockafellar, Convex Analysis, 1970, §8.
-/

open Filter Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}

/-- Let `f` be convex on `S` and bounded above far out on the ray from `x ∈ S` through `y`, which
lies in `S`. Then `f y ≤ f x`. -/
theorem ConvexOn.le_of_eventually_le_on_ray {S : Set E} (hf : ConvexOn ℝ S f) {x y : E} (hx : x ∈ S)
    {M : ℝ} (far : ∀ᶠ t : ℝ in atTop, x + t • (y - x) ∈ S ∧ f (x + t • (y - x)) ≤ M) :
    f y ≤ f x := by
  -- The point `y` is a mean of `x` and a far point, which has the weight `s`. Let `s → 0`.
  have limit : Tendsto (fun s : ℝ ↦ (1 - s) * f x + s * M) (𝓝[>] 0) (𝓝 (f x)) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto limit ?_
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually far, Ioo_mem_nhdsGT one_pos]
    with s ⟨mem, le⟩ hs
  calc f y = f ((1 - s) • x + s • (x + s⁻¹ • (y - x))) := by
        simp [hs.1.ne', sub_smul, ← add_assoc]
    _ ≤ (1 - s) * f x + s * f (x + s⁻¹ • (y - x)) :=
        hf.2 hx mem (sub_nonneg.2 hs.2.le) hs.1.le (sub_add_cancel ..)
    _ ≤ _ := by bound [hs.1]

/-- A convex function on a real vector space that is bounded above is constant. -/
theorem ConvexOn.eq_of_forall_le (hf : ConvexOn ℝ Set.univ f) {M : ℝ} (le : ∀ x, f x ≤ M)
    (x y : E) : f x = f y :=
  have all (x y) : f y ≤ f x := hf.le_of_eventually_le_on_ray trivial (M := M) (by simp [le])
  (all y x).antisymm (all x y)

/-- A convex function on `(-∞, a]` that is bounded above near `-∞` is monotone. -/
theorem ConvexOn.monotoneOn_of_eventually_le {m : ℝ → ℝ} {a C : ℝ}
    (hm : ConvexOn ℝ (Set.Iic a) m) (le : ∀ᶠ x in atBot, m x ≤ C) : MonotoneOn m (Set.Iic a) := by
  -- For `y < x` the ray from `x` through `y` tends to `-∞`.
  refine monotoneOn_iff_forall_lt.2 fun y _ x hx lt ↦ ?_
  have ray : Tendsto (fun t : ℝ ↦ x + t • (y - x)) atTop atBot :=
    tendsto_atBot_add_const_left _ _ (tendsto_id.atTop_mul_const_of_neg (sub_neg.2 lt))
  exact hm.le_of_eventually_le_on_ray hx (ray.eventually ((eventually_le_atBot a).and le))

/-- If a convex function `f` on a real vector space has `f (t v) ≤ t c` for all real `t`, then
`f (x + v) = f x + c` for every `x`. -/
theorem ConvexOn.apply_add_eq_of_le_on_line (hf : ConvexOn ℝ Set.univ f) {v : E} {c : ℝ}
    (line : ∀ t : ℝ, f (t • v) ≤ t * c) (x : E) : f (x + v) = f x + c := by
  -- The function `f (x + t v) - t c` of `t` is convex and bounded above, so it is constant.
  have convex : ConvexOn ℝ .univ fun t : ℝ => f (x + t • v) - t * c :=
    ((hf.translate_right x).comp_linearMap (.toSpanSingleton ℝ E v)).sub
      ((LinearMap.toSpanSingleton ℝ ℝ c).concaveOn convex_univ)
  have bounded (t : ℝ) : f (x + t • v) - t * c ≤ f ((2 : ℝ) • x) / 2 := by
    have midpoint : f (x + t • v) ≤ 2⁻¹ * f ((2 : ℝ) • x) + 2⁻¹ * f ((2 * t) • v) := by
      simpa [smul_smul] using hf.2 (Set.mem_univ ((2 : ℝ) • x)) (Set.mem_univ ((2 * t) • v))
        one_half_pos.le one_half_pos.le (add_halves 1)
    linarith [line (2 * t)]
  simpa [sub_eq_iff_eq_add] using convex.eq_of_forall_le bounded 1 0
