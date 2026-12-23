import Lib.CatZero.Basic

/-!
# Strongly convex functions and the projection theorem

This file proves the existence theorem from which the nearest points and the Riesz representation
theorem of this folder are derived. Let `X` be a CAT(0) cone (`CatZeroCone`), in which the points
`a • x ∔ b • y`, `a + b = 1`, form the geodesic from `x` to `y`. A function `φ` is *strongly convex*
if `φ (a • x ∔ b • y) ≤ a φ x + b φ y - a b d(x, y)²` for all such points. The squared distance to a
point has this property, with equality in a Hilbert space.

Main result (`IsConvex.exists_add_dist_sq_le`): if `φ` is continuous, strongly convex and bounded
below on a nonempty closed convex set `K`, then some `p ∈ K` has `φ p + d(p, y)² ≤ φ y` for all
`y ∈ K`. Idea: if `r` is the infimum, then `d(x, y) ≤ √(φ x - r) + √(φ y - r)` on `K`. So a sequence
whose values tend to `r` is Cauchy. For `φ = d(x, ·)²` this is the projection theorem
(`IsConvex.exists_nearest`), used for filtrations in step 5
(`New.Model.Gaussian.Model.ConditionalProjection`, `New.ModP.Family.Lattice`);
`Lib.CatZero.Gradient` takes `φ = ‖·‖² - 2 f`.

Reference: Bačák, *Convex analysis and optimization in Hadamard spaces*, 2014, 2.2.17;
Bridson–Haefliger, *Metric Spaces of Non-Positive Curvature*, 1999, II.2.4.
-/

open Set Filter Topology NNReal

namespace CatZeroCone.IsConvex

variable {X : Type*} [CatZeroCone X] {K : Set X} {φ : X → ℝ}
  (convex : IsConvex K) (closed : IsClosed K) (nonempty : K.Nonempty)
include convex closed nonempty

/-- **Minimum of a strongly convex function.** Let `K` be nonempty, closed and convex. Let `φ` be
continuous, bounded below on `K`, and such that `φ (a • x ∔ b • y) ≤ a φ x + b φ y - a b d(x, y)²`
whenever `a + b = 1`. Then some `p ∈ K` has `φ p + d(p, y)² ≤ φ y` for all `y ∈ K`; so `p` is the
only minimum of `φ` on `K`. -/
theorem exists_add_dist_sq_le (continuous : Continuous φ) (bounded : BddBelow (φ '' K))
    (strong : ∀ x y, ∀ a b : ℝ≥0, a + b = 1 →
      φ (a • x ∔ b • y) ≤ a * φ x + b * φ y - a * b * dist x y ^ 2) :
    ∃ p ∈ K, ∀ y ∈ K, φ p + dist p y ^ 2 ≤ φ y := by
  -- Let `e x ^ 2` be the excess of `φ x` over the infimum `r`. Then `d(x, y) ≤ e x + e y`.
  let r := sInf (φ '' K)
  let e (x) := √(φ x - r)
  have least {x} (hx : x ∈ K) : r ≤ φ x := csInf_le bounded (mem_image_of_mem φ hx)
  have e_sq {x} (hx : x ∈ K) : e x ^ 2 = φ x - r := Real.sq_sqrt (sub_nonneg.2 (least hx))
  have near {x y} (hx : x ∈ K) (hy : y ∈ K) : dist x y ≤ e x + e y := by
    -- Bound `φ` at the point that divides the geodesic in the ratio `t : 1`.
    have cross : (dist x y ^ 2 - e x ^ 2 - e y ^ 2) / 2 ≤ e y * e x := by
      refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
      have sum : (1 + t)⁻¹ + t * (1 + t)⁻¹ = 1 := by field
      have between := (least (convex x hx y hy _ _ sum)).trans (strong x y _ _ sum)
      push_cast at between
      field_simp at between
      rw [mul_pow, e_sq hx, e_sq hy]
      linarith
    exact le_of_sq_le_sq (by linarith) (by positivity)
  -- So points `u k` whose values tend to `r` are Cauchy, and `e` vanishes at their limit.
  obtain ⟨s, -, s_lim, values⟩ := exists_seq_tendsto_sInf (nonempty.image φ) bounded
  choose u u_mem u_eq using values
  have small : Tendsto (e ∘ u) atTop (𝓝 0) := by
    simpa [e, r, Function.comp_def, u_eq] using (s_lim.sub_const r).sqrt
  have cauchy : CauchySeq u := cauchySeq_iff_tendsto_dist_atTop_0.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => near (u_mem _) (u_mem _))
      (by simpa [← prod_atTop_atTop_eq] using (small.comp tendsto_fst).add (small.comp tendsto_snd))
  obtain ⟨p, mem, lim⟩ := cauchySeq_tendsto_of_isComplete closed.isComplete u_mem cauchy
  have value : φ p = r := tendsto_nhds_unique (((continuous.tendsto p).comp lim).congr u_eq) s_lim
  refine ⟨p, mem, fun y hy => ?_⟩
  grw [near mem hy]
  simp [e_sq hy, e, value]

/-- **The projection theorem**: a nonempty closed convex set `K` has a point `p` such that
`d(x, p)² + d(p, y)² ≤ d(x, y)²` for all `y ∈ K`; in particular `p` is nearest to `x`. -/
theorem exists_nearest (x : X) : ∃ p ∈ K, ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  convex.exists_add_dist_sq_le closed nonempty (by fun_prop)
    ⟨0, forall_mem_image.2 fun _ _ => sq_nonneg _⟩ fun y z _ _ sum =>
      dist_combination_sq_le sum x y z

end CatZeroCone.IsConvex
