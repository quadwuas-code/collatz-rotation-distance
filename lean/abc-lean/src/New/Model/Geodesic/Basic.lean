import New.Model.Geodesic.Convexity
import New.Model.Geodesic.Compactness
import Lib.Convex.Bounded

/-!
# Geodesic functionals

This file defines the object that step 2 constructs (plan in `Geodesic.Main`): a rank function of
tensors with legs at points of the plane, whose geometry is that of a normed plane. `K` is a ring
with a non-archimedean absolute value and a seminorm. For a functional `F` (`Tensor.Functional`),
`F.comap y a` is the value of the tensor class `a : TensorClass K V` with each leg `v` placed at `y
v`, and an `m × m` identity matrix with legs at `p`, `q` has the value `m ^ F.dist p q` (wire
metric).

A `GeodesicFunctional` is one on `ℝ²` with `dist p q = ν (q - p)` for a norm `F.norm`, written `ν`
in the comments. So straight segments are geodesics, and by `Convexity` it is log-convex in the
positions of the legs. Along parallel geodesics its values are also bounded, hence constant
(*sliding*, `HasSpeedAlong.comap_add_smul`), so it is invariant under translation
(`comap_add_const`). Step 2 ends with an `F` that is `IsHomogeneous` (dilating by `t` raises values
to the power `t`) and `IsCurved` (`ν (t, 1) = 1 + t² + o(t²)`; the plane is flat, its unit circle is
curved). Main result (`curvature_pos`): if `e ≠ 0` and `ν (x e + y u) = y + κ x² / y + o(1 / y)` for
each `x` as `y → ∞`, then `κ > 0`. For large `y` the points `± e` are approximate midpoints of
`± y u`, so a multiple of `κ` bounds the square of their distance (`uniform_convexity`). Used in
`NormedPlane`, `ValuedPoints` and `Gaussian.Layout.GHZRate`.
-/

open Finset Filter Topology

/-- The plane `ℝ²`, the set of points at which legs of tensors are placed. Mathlib's norm on it is
the sup norm; the distances of a functional come from another norm
(`Tensor.GeodesicFunctional.norm`). -/
abbrev Plane : Type := ℝ × ℝ

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {V : Type}

/-! ### Parallel geodesics -/

namespace Functional

variable {f : Functional K Plane} {v : Plane} {σ : ℝ}

variable (f v σ) in
/-- Every line `s ↦ p + s v` is a geodesic of the speed `σ` for the wire metric. -/
def HasSpeedAlong : Prop := ∀ p (s : ℝ), f.dist p (p + s • v) = |s| * σ

/-- On such a line, the point at the fraction `r` of a segment divides the wire distance of its ends
in the ratio `r : 1 - r`. -/
theorem HasSpeedAlong.isBetween (h : f.HasSpeedAlong v σ) (p) (a b : ℝ) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    f.IsBetween r (p + a • v) (p + ((1 - r) * a + r * b) • v) (p + b • v) := by
  have line (a b : ℝ) : f.dist (p + a • v) (p + b • v) = |b - a| * σ := by
    simpa [add_assoc, ← add_smul] using h (p + a • v) (b - a)
  have first : (1 - r) * a + r * b - a = r * (b - a) := by ring
  have last : b - ((1 - r) * a + r * b) = (1 - r) * (b - a) := by ring
  simp [isBetween_iff, line, first, last, abs_of_nonneg, hr.1, hr.2, mul_assoc]

/-- **Sliding.** Let the lines along `v` be geodesics, and let the distance from `p` to `p + w` have
a bound `b w` that does not depend on `p`. Then translating all legs of a tensor along `v` keeps its
value. -/
theorem HasSpeedAlong.comap_add_smul (h : f.HasSpeedAlong v σ) {b : Plane → ℝ}
    (bounded : ∀ p w, f.dist p (p + w) ≤ b w) (s : ℝ) : f.comap (· + s • v) = f :=
  DFunLike.ext _ _ fun a => by
    -- The value of the translate by `s v` is a convex and bounded function of `s`, so constant.
    have convex : ConvexOn ℝ .univ fun s : ℝ => f.comap (· + s • v) a := by
      refine ⟨convex_univ, fun x _ y _ r' r hr' hr sum => ?_⟩
      obtain rfl : r' = 1 - r := eq_sub_of_add_eq sum
      have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hr'⟩
      exact (f.comap_le_of_isBetween a mem fun p => h.isBetween p x y mem).trans
        (Real.geom_mean_le_arith_mean2_weighted hr' hr (nonneg ..) (nonneg ..) sum)
    obtain ⟨M, le⟩ := exists_apply_le_of_dist_le a 0 b
    have upper (s : ℝ) : f.comap (· + s • v) a ≤ M :=
      le _ fun p => by simpa [add_comm] using bounded (s • v) p
    simpa using convex.eq_of_forall_le upper s 0

end Functional

/-! ### Functionals on a normed plane -/

variable (K) in
/-- A functional on a normed plane: its wire metric comes from a norm on `ℝ²`. So straight segments
are geodesics (`GeodesicFunctional.isBetween`). -/
structure GeodesicFunctional extends Functional K Plane where
  /-- The norm that gives the wire distances. -/
  norm : Seminorm ℝ Plane
  norm_pos : ∀ p ≠ 0, 0 < norm p
  dist_eq_norm_sub (p q) : toFunctional.dist p q = norm (q - p)

namespace GeodesicFunctional

open Functional

/-- `F a` is the value of the underlying functional on the tensor class `a`. -/
noncomputable instance : CoeFun (GeodesicFunctional K) fun _ => TensorClass K Plane → ℝ :=
  ⟨(·.toFunctional)⟩

variable (F : GeodesicFunctional K)

/-- All straight lines are geodesics. -/
theorem hasSpeedAlong (v : Plane) : F.HasSpeedAlong v (F.norm v) := fun p s => by
  simp [F.dist_eq_norm_sub, map_smul_eq_mul]

/-- Straight segments are geodesics: the point `c = (1 - r) p + r q` has `dist p c = r * dist p q`
and `dist c q = (1 - r) * dist p q`. -/
theorem isBetween (p q : Plane) (r : ℝ) (hr : r ∈ Set.Icc 0 1) :
    F.IsBetween r p ((1 - r) • p + r • q) q := by
  convert (F.hasSpeedAlong (q - p)).isBetween p 0 1 hr using 1 <;> module

/-- The value of a tensor class is a log-convex function of the positions of its legs. -/
theorem comap_le_rpow_mul_rpow (a : TensorClass K V) (y y' : V → Plane) {s r : ℝ} (hs : 0 ≤ s)
    (hr : 0 ≤ r) (hsr : s + r = 1) :
    F.comap (s • y + r • y') a ≤ F.comap y a ^ s * F.comap y' a ^ r := by
  obtain rfl : s = 1 - r := eq_sub_of_add_eq hsr
  have r_mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.mp hs⟩
  exact F.comap_le_of_isBetween a r_mem fun v => F.isBetween _ _ r r_mem

/-- **Invariance under translation.** The values of `F` on tensors do not change when all legs are
translated by the same vector. -/
theorem comap_add_const (y : V → Plane) (c : Plane) : F.comap (y · + c) = F.comap y := by
  have slide : F.comap (· + (1 : ℝ) • c) = F.toFunctional :=
    (F.hasSpeedAlong c).comap_add_smul (b := F.norm) (by simp [F.dist_eq_norm_sub]) 1
  simpa using! congrArg (comap · y) slide

/-- Balls of `F.norm` are bounded: it is at least a positive multiple of the sup norm `‖p‖`, as it
has a positive minimum on the unit sphere of the sup norm. -/
theorem exists_mul_norm_le : ∃ c > 0, ∀ p, c * ‖p‖ ≤ F.norm p := by
  obtain ⟨q, hq, least⟩ := (isCompact_sphere (0 : Plane) 1).exists_isMinOn (by simp)
    F.norm.convexOn.locallyLipschitz.continuous.continuousOn
  refine ⟨F.norm q, F.norm_pos q (ne_zero_of_mem_unit_sphere ⟨q, hq⟩), fun p => ?_⟩
  obtain rfl | ne := eq_or_ne p 0
  · simp
  · simpa [map_smul_eq_mul, le_inv_mul_iff₀', ne] using
      least (a := ‖p‖⁻¹ • p) (by simp [norm_smul, ne])

/-- Dilating the positions of the legs by `t > 0` raises the value of every tensor to the power `t`,
not only that of wires. Over the integers of a number field minimal geodesic functionals have this
property (`NormedPlane.Minimal`). It serves in the proof of Liouville's inequality, and in step 3 to
compare a set with its dilates (`Gaussian.Layout.GHZRate`). -/
class IsHomogeneous : Prop where
  comap_smul {V : Type} (y : V → Plane) (a : TensorClass K V) {t : ℝ} (ht : 0 < t) :
    F.comap (t • y) a = F.comap y a ^ t

/-! ### Curvature of the unit circle -/

/-- **The unit circle is curved.** Let `ν = F.norm`. If `e ≠ 0`, `u` is a unit vector and, for each
`x`, `ν (x e + y u) = y + κ x ^ 2 / y + o(1 / y)` as `y → ∞`, then `κ > 0`. In the axes `e`, `u` the
unit circle of `ν` osculates the parabola `y = 1 - κ x ^ 2` at `u`. The Euclidean norm has
`κ = 1 / 2` in an orthonormal basis; the sup norm has `κ = 0` in the standard basis and does not
occur. Every norm has such an expansion for suitable vectors (`Seminorm.exists_tendsto_mul_sub`). -/
theorem curvature_pos {e u : Plane} {κ : ℝ} (ne : e ≠ 0) (unit : F.norm u = 1)
    (expansion : ∀ x, Tendsto (fun y => y * (F.norm (x • e + y • u) - y)) atTop (𝓝 (κ * x ^ 2))) :
    0 < κ := by
  -- The points `± e` are within `d = y + k y / y` of `± y u`, where `k y → κ`. By uniform
  -- convexity the square of their distance is at most a constant times `d (d - y) → κ`.
  let k (y : ℝ) := max (y * (F.norm (e + y • u) - y)) (y * (F.norm (y • u - e) - y))
  have limit : Tendsto k atTop (𝓝 κ) := by
    simpa [neg_add_eq_sub] using (expansion 1).max (expansion (-1))
  have close : ∀ᶠ y in atTop, F.dist (-e) e ^ 2 ≤ 64 ^ 2 * (k y + (k y / y) ^ 2) := by
    filter_upwards [eventually_gt_atTop 0] with y hy
    set d := y + k y / y
    have near : F.norm (e + y • u) ≤ d ∧ F.norm (y • u - e) ≤ d := by
      simp [d, k, ← sub_le_iff_le_add', le_div_iff₀' hy]
    have height : F.dist (-(y • u)) (y • u) = 2 * y := by
      simp [F.dist_eq_norm_sub, ← two_smul ℝ, map_smul_eq_mul, abs_of_pos hy, unit]
    calc _ ≤ 32 ^ 2 * (2 * d) * (2 * d - F.dist (-(y • u)) (y • u)) := by
          apply F.uniform_convexity (r := 1 / 2) <;>
            norm_num [F.dist_eq_norm_sub, neg_add_eq_sub, add_comm _ e, near, ← mul_assoc]
      _ = _ := by
          simp only [height, d]
          field
  have apart : 0 < F.dist (-e) e :=
    F.dist_eq_norm_sub .. ▸ F.norm_pos _ (by simpa [← two_smul ℝ])
  have square : Tendsto (fun y => (k y / y) ^ 2) atTop (𝓝 (0 ^ 2)) :=
    (limit.div_atTop tendsto_id).pow 2
  linarith [ge_of_tendsto ((limit.add square).const_mul _) close, pow_pos apart 2]

/-- The norm `ν = F.norm` is normalised so that `ν (x, y) = y + x ^ 2 / y + o(1 / y)` as `y → ∞`,
like `√(2 x ^ 2 + y ^ 2)`; by homogeneity this says `ν (t, 1) = 1 + t ^ 2 + o(t ^ 2)` as `t → 0`.
Any coefficient `κ > 0` of the square becomes one if the first axis is rescaled by `√κ`. Step 3 uses
the square: for large `r`, `r'` the way from `(0, r)` through `0` to `-(x, r')` is longer than the
distance of its ends by about `x² / r' - x² / (r + r')`, and such terms give the exponent of a
Gaussian (`Gaussian.Rank.Edge`). -/
class IsCurved : Prop where
  /-- The second axis has unit speed. -/
  norm_zero_one : F.norm (0, 1) = 1
  /-- A tall vector `(x, y)` is longer than its height by about `x ^ 2 / y`. -/
  tendsto_mul_norm_sub (x) : Tendsto (fun y => y * (F.norm (x, y) - y)) atTop (𝓝 (x ^ 2))

@[simp] theorem norm_zero_mk [F.IsCurved] (y : ℝ) : F.norm (0, y) = |y| := by
  simpa [IsCurved.norm_zero_one] using map_smul_eq_mul F.norm y (0, 1)

end GeodesicFunctional

end Tensor
