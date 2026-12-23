import Lib.CatZero.FiniteSum
import Lib.CatZero.Gradient
import Lib.CatZero.Opposite

/-!
# Embeddings of CAT(0) cones

This file supplies the nearest-point maps of steps 5 (Digits) and 6 (Lift): the analogue of
conditional expectation for filtrations (`New.Model.Gaussian.Model.ConditionalProjection`), fibres
of limits of filtrations on `ℙ¹` (`New.ModP.ParabolicBundle.LimitBundleFiltration`), and the lift to
a number field nearest to a limit of filtrations modulo large primes
(`New.Lift.FiltrationCone.CenteredPoints`). The model is a linear isometry of Hilbert spaces and its
adjoint. A *cone embedding* `j : Y → X` (`IsConeEmbedding`) is a map that preserves inner products.
It then preserves distances, nonnegative multiples and the sum `∔`, so its image is a closed
subcone (`IsSubcone`). These laws come from a wider class of maps, those that preserve norms and do
not increase distances (`IsNormPreservingContraction`).

Main result (`isGradientOn_nearest`): for `x ∈ X` there is a point `p = nearest x` of `Y` with
`⟪x, j y⟫ ≤ ⟪p, y⟫` for all `y` and equality at `y = p`. It is the gradient (`Lib.CatZero.Gradient`)
of `⟪x, j ·⟫`, a continuous, homogeneous and superadditive function that is at most `‖x‖ ‖·‖`. The
image `j p` is the point of `j Y` nearest to `x` (`dist_sq_add_le`), and `p` is homogeneous and
`1`-Lipschitz in `x`. For the inclusion of a closed subcone, `nearest` is the projection.
`Ultralimit` and `Lib.ValuedLattice.RealFiltration.Map` also read the file.

Reference: Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018, 2.4.4.
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y Z : Type*} [CatZeroCone X] [CatZeroCone Y] [CatZeroCone Z]

/-! ### Contractions -/

/-- A 1-Lipschitz map of CAT(0) cones that preserves the distance to the apex. Such a map commutes
with scaling and does not decrease inner products. Examples are the norm, as a map to the half-line,
and the push-forward of filtrations along a monotone map of lattices that preserves dimension and
`⊤` (`RealFiltration.isNormPreservingContraction_map`). -/
structure IsNormPreservingContraction (f : X → Y) : Prop where
  /-- The map preserves the distance to the apex. -/
  map_norm x : ‖f x‖ = ‖x‖
  /-- The map does not increase distances. -/
  dist_le x y : dist (f x) (f y) ≤ dist x y

namespace IsNormPreservingContraction

variable {f : X → Y} (hf : IsNormPreservingContraction f) (x y : X)
include hf

/-- A norm-preserving contraction does not decrease inner products. -/
theorem inner_le_inner_map : ⟪x, y⟫ ≤ ⟪f x, f y⟫ := by
  grw [inner_def (f x), hf.dist_le, hf.map_norm, hf.map_norm, inner_def]

/-- A norm-preserving contraction commutes with scaling. -/
theorem map_smul (c : ℝ≥0) (x : X) : f (c • x) = c • f x :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [inner_smul_right, ← hf.inner_le_inner_map, inner_smul_left, inner_self, norm_smul,
    hf.map_norm, hf.map_norm, norm_smul]
  linarith

/-- For a norm-preserving contraction `f`, the squared distance between `f (x ∔ y)` and `f x ∔ f y`
is at most twice the amount by which `f` increases the inner product of `x` and `y`. -/
theorem dist_map_coneAdd_sq_le :
    dist (f (x ∔ y)) (f x ∔ f y) ^ 2 ≤ 2 * (⟪f x, f y⟫ - ⟪x, y⟫) := by
  -- The inner product of `f (x ∔ y)` and `f x ∔ f y` is at least `‖x ∔ y‖ ^ 2`.
  have full : ‖x ∔ y‖ ^ 2 ≤ ⟪f (x ∔ y), f x ∔ f y⟫ := by
    grw [norm_coneAdd_sq_eq_inner_add_inner, hf.inner_le_inner_map, hf.inner_le_inner_map _ y,
      inner_add_inner_le]
  simp only [dist_sq_eq, norm_coneAdd_sq, hf.map_norm] at full ⊢
  linarith

variable {x y} in
/-- A norm-preserving contraction that does not increase the inner product of `x` and `y` sends
their sum to the sum of their images. -/
theorem map_coneAdd_of_inner_le (h : ⟪f x, f y⟫ ≤ ⟪x, y⟫) : f (x ∔ y) = f x ∔ f y := by
  have le := hf.dist_map_coneAdd_sq_le x y
  grw [h] at le
  simpa using le

end IsNormPreservingContraction

/-! ### Embeddings -/

/-- A *cone embedding* is a map of CAT(0) cones that preserves inner products, and hence distances,
multiples and sums. An example is a linear isometry between Hilbert spaces. -/
structure IsConeEmbedding (j : Y → X) : Prop where
  /-- The map preserves inner products. -/
  map_inner y y' : ⟪j y, j y'⟫ = ⟪y, y'⟫

namespace IsConeEmbedding

variable {j : Y → X} (hj : IsConeEmbedding j) (c : ℝ≥0) (x : X) (y y' : Y)
include hj

/-- A cone embedding preserves distances. -/
theorem isometry : Isometry j := .of_dist_eq fun y y' => by
  simp only [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, ← inner_self, hj.map_inner]

theorem norm_map : ‖j y‖ = ‖y‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self, ← inner_self, hj.map_inner]

/-- A cone embedding is `1`-Lipschitz and preserves norms (`IsNormPreservingContraction`); this
gives its laws for multiples and sums. -/
theorem isNormPreservingContraction :
    IsNormPreservingContraction j := ⟨hj.norm_map, (hj.isometry.dist_eq · · |>.le)⟩

theorem map_smul : j (c • y) = c • j y := hj.isNormPreservingContraction.map_smul c y

theorem map_zero : j 0 = 0 := by simpa using hj.norm_map 0

/-- A cone embedding preserves sums. -/
theorem map_coneAdd : j (y ∔ y') = j y ∔ j y' :=
  hj.isNormPreservingContraction.map_coneAdd_of_inner_le (hj.map_inner ..).le

/-- A cone embedding sends opposite points (points whose sum is the apex) to opposite points. -/
theorem isOpposite {n n' : Y} (h : IsOpposite n n') : IsOpposite (j n) (j n') := by
  rw [IsOpposite, ← hj.map_coneAdd, h, hj.map_zero]

theorem comp {i : Z → Y} (hi : IsConeEmbedding i) : IsConeEmbedding (j ∘ i) :=
  ⟨fun _ _ => (hj.map_inner ..).trans (hi.map_inner ..)⟩

/-- The image of a cone embedding is closed, as `Y` is complete, contains the apex and is stable
under scaling and sums. -/
theorem isSubcone_range : IsSubcone (range j) where
  isClosed := hj.isometry.isClosedEmbedding.isClosed_range
  zero_mem := ⟨0, hj.map_zero⟩
  smul_mem c := forall_mem_range.2 fun y => ⟨_, hj.map_smul c y⟩
  coneAdd_mem := forall_mem_range.2 fun y => forall_mem_range.2 fun y' => ⟨_, hj.map_coneAdd y y'⟩

/-! ### The nearest point -/

/-- The point of `Y` whose image under the cone embedding `j` is nearest to `x` (`dist_sq_add_le`),
that is, the gradient of `⟪x, j ·⟫`. For Hilbert spaces this is the adjoint of `j` applied to `x`.
-/
noncomputable def nearest (_ : IsConeEmbedding j) (x : X) : Y := gradientOn univ (⟪x, j ·⟫)

/-- **Existence of the adjoint.** The point `p = nearest x` has `⟪x, j y⟫ ≤ ⟪p, y⟫` for all `y` and
`‖p‖ ^ 2 ≤ ⟪x, j p⟫`, hence `‖p‖ ^ 2 = ⟪x, j p⟫`. -/
theorem isGradientOn_nearest : IsGradientOn univ (⟪x, j ·⟫) (hj.nearest x) :=
  isSubcone_univ.isGradientOn_gradientOn (continuous_const.coneInner hj.isometry.continuous)
    (fun y => by grw [inner_le_norm_mul_norm, hj.norm_map])
    (fun _ _ => by rw [hj.map_smul, inner_smul_right])
    fun _ _ => by grw [hj.map_coneAdd, inner_add_inner_le]

/-- The nearest-point map is adjoint to `j` up to an inequality: `⟪x, j y⟫ ≤ ⟪nearest x, y⟫`. -/
theorem inner_le_inner_nearest : ⟪x, j y⟫ ≤ ⟪hj.nearest x, y⟫ :=
  (hj.isGradientOn_nearest x).le_inner y trivial

/-- The inner product of `x` with the nearest point of the image is the squared norm of that
point. -/
theorem inner_apply_nearest : ⟪x, j (hj.nearest x)⟫ = ‖hj.nearest x‖ ^ 2 :=
  (hj.isGradientOn_nearest x).apply_self_eq_norm_sq

variable {x y} in
/-- If `⟪x, j ·⟫` is the inner product with a point `y`, as it always is in Hilbert spaces, then `y`
is the nearest point. -/
theorem nearest_eq_of_inner_eq (eq : ∀ y', ⟪x, j y'⟫ = ⟪y, y'⟫) : hj.nearest x = y :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y' _ := (eq y').le
      norm_sq_le := by rw [eq, inner_self] }

theorem nearest_apply : hj.nearest (j y) = y := hj.nearest_eq_of_inner_eq (hj.map_inner y)

/-- The Pythagorean inequality `d(x, j p)² + d(p, y)² ≤ d(x, j y)²` for `p = nearest x`. -/
theorem dist_sq_add_le :
    dist x (j (hj.nearest x)) ^ 2 + dist (hj.nearest x) y ^ 2 ≤ dist x (j y) ^ 2 := by
  simp only [dist_sq_eq, hj.norm_map, hj.inner_apply_nearest]
  linarith [hj.inner_le_inner_nearest x y]

theorem dist_apply_nearest_le : dist x (j (hj.nearest x)) ≤ dist x (j y) :=
  le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans (hj.dist_sq_add_le x y)) dist_nonneg

variable {x y} in
/-- A point whose image is as near to `x` as that of the nearest point is the nearest point. -/
theorem eq_nearest_of_dist_le (near : dist x (j y) ≤ dist x (j (hj.nearest x))) :
    y = hj.nearest x := by
  have pythagoras := hj.dist_sq_add_le x y
  grw [near] at pythagoras
  simpa [eq_comm] using pythagoras

/-- The nearest-point map does not increase distances. -/
theorem dist_nearest_le (x' : X) : dist (hj.nearest x) (hj.nearest x') ≤ dist x x' := by
  refine (hj.isGradientOn_nearest x).dist_le_of_lipschitz_sub (hj.isGradientOn_nearest x') ?_
    dist_nonneg
  grw [← hj.isometry.dist_eq, ← inner_sub_sub_add_le_dist_mul_dist]
  exact le_of_eq (by ring)

/-- The nearest-point map commutes with scaling. -/
theorem nearest_smul : hj.nearest (c • x) = c • hj.nearest x :=
  IsGradientOn.gradientOn_eq
    { mem := trivial
      le_inner y _ := by grw [inner_smul_left, inner_smul_left, hj.inner_le_inner_nearest]
      norm_sq_le := by
        rw [hj.map_smul, inner_smul_smul, hj.inner_apply_nearest, norm_smul, mul_pow, sq] }

/-- The nearest-point map does not increase norms. -/
theorem norm_nearest_le : ‖hj.nearest x‖ ≤ ‖x‖ := by
  have le := hj.dist_nearest_le x (j 0)
  rwa [hj.nearest_apply, hj.map_zero] at le

variable {x} in
/-- A projection that loses no norm does not move the point. -/
theorem apply_nearest_of_norm_le (le : ‖x‖ ≤ ‖hj.nearest x‖) : j (hj.nearest x) = x :=
  (eq_of_norm_le_of_sq_le_inner le (hj.norm_map _).le (hj.inner_apply_nearest x).ge).symm

variable {x y} in
/-- **Projection formula**, like `𝔼[u + y | Z] = 𝔼[u | Z] + y` for `y` a function of `Z`. If
equality holds in `inner_le_inner_nearest` for `x` and `y`, then the nearest point to `x ∔ j y` is
`nearest x ∔ y`; the hypothesis is the inequality that is not automatic. It always holds for Hilbert
spaces `X`, `Y`. It fails, and so does the conclusion, for the inclusion of the half-line in `ℝ`
with `x = -1`, `y = 1`. -/
theorem nearest_coneAdd (le : ⟪y, hj.nearest x⟫ ≤ ⟪j y, x⟫) :
    hj.nearest (x ∔ j y) = hj.nearest x ∔ y := by
  apply eq_coneAdd_of_dist_le
  · grw [hj.dist_nearest_le, dist_comm, dist_self_coneAdd, hj.norm_map]
  · calc ⟪y, hj.nearest x⟫ + ‖y‖ ^ 2 ≤ ⟪j y, j y ∔ x⟫ := by
          grw [le, inner_self_coneAdd, hj.norm_map, add_comm]
      _ ≤ ⟪y, hj.nearest (x ∔ j y)⟫ := by
          grw [inner_comm, coneAdd_comm, hj.inner_le_inner_nearest, inner_comm]

/-- Let `j' ∘ g = f ∘ j`, where `j` and `j'` are cone embeddings, `f` is isometric and `g` is
surjective. Then `g` maps the nearest point of `x` for `j` to the nearest point of `f x` for the
embedding `j'`. -/
theorem nearest_map {X' Y' : Type*} [CatZeroCone X'] [CatZeroCone Y'] {j' : Y' → X'}
    (hj' : IsConeEmbedding j') {f : X → X'} (hf : Isometry f) {g : Y → Y'} (hg : g.Surjective)
    (comm : ∀ y, j' (g y) = f (j y)) : hj'.nearest (f x) = g (hj.nearest x) := by
  obtain ⟨y, eq⟩ := hg (hj'.nearest (f x))
  refine (hj'.eq_nearest_of_dist_le ?_).symm
  simp only [← eq, comm, hf.dist_eq, hj.dist_apply_nearest_le]

end IsConeEmbedding

/-- An isometric action that commutes with scaling preserves sums. -/
theorem group_smul_coneAdd {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]
    [IsIsometricSMul G X] (g : G) (x y : X) : g • (x ∔ y) = g • x ∔ g • y :=
  IsConeEmbedding.map_coneAdd ⟨inner_group_smul g⟩ x y

end CatZeroCone
