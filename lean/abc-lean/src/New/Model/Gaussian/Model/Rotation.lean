import New.Model.Gaussian.Model.Laws

/-!
# Rotations and independent copies

This file belongs to step 3 of the overview (Gaussian model). It proves that in a Gaussian model `G`
over a field `K` (`Model.Basic`) the filtrations `F(x)` of profiles on different copies of the sites
are orthogonal, as `E (X Y) = 0` for independent centred variables. Filtrations have a sum `∔` and
an inner product, which in a common adapted basis add the weights and take the mean of `aᵢ bᵢ`; in
general `⟪u, w⟫ + ⟪v, w⟫ ≤ ⟪u ∔ v, w⟫`. The profile `c₀ x ⊕ c₁ x` (`rotation c • x`) has `c₀ x` on
the sites with even index and `c₁ x` on the others: the coefficient `1` at `(q, 0)` becomes `c₀` at
`(q, 0)` and `c₁` at `(q, 1)`. For `c₀, c₁ ≥ 0` with `c₀² + c₁² = 1` this map `ψ` is a symmetry, as
are the copies `ι₀ x = x ⊕ 0`, `ι₁ x = 0 ⊕ x`. Symmetries act by isometries, and
`g • F(x) = F(g x)`.

Main result (`inner_copy_filtration`): `B(x, y) = ⟪F(ι₀ x), F(ι₁ y)⟫` vanishes. As
`F(ψ x) = c₀ F(ι₀ x) ∔ c₁ F(ι₁ x)` (`isSelfSimilar_ray`) and `ψ` keeps inner products,
`B(x, y) + B(y, x) ≤ 0` (`IsSelfSimilar.inner_copy_add_inner_copy_nonpos`), as in the expansion of
`E (c₀ X + c₁ X') (c₀ Y + c₁ Y')`. `B` is symmetric, as a local permutation exchanges the two
copies. So `B ≤ 0`. `B` is also invariant under separate local permutations of `x` and `y`, so
let `x`, `y` be the profiles of coefficient vectors `ξ`, `η`. The copies of `η` and
`-η` have opposite coefficients, so `B(ξ, η) + B(ξ, -η) = 0` (`splits_map_neg`), and both terms
vanish. For models mod `p`, step 5 extends the result, by the same bound for cross terms, to the
centered points that depend on independent random variables (`New.ModP.CenteredPoint.Main`). Also
imported by `Adelic.Defs`.
-/

open Discrete Discrete.PartitionProfile CatZeroCone ValuedModule ModP
open Symmetry (rotation)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace GaussianModel

variable {K : Type} [Field K] {G : GaussianModel K}

/-- Equivariance of the filtrations under a symmetry `φ`: `φ F(x) = F(φ x)`. -/
theorem symmetry_smul_filtration (φ : Symmetry) (x) :
    φ • G.filtration x = G.filtration (φ • x) :=
  (G.filtration_smul _ x).symm

/-! In this file `ι i` is the `i`-th copy as a symmetry, `i = 0, 1`; it is not an index type. -/

local notation "ι" => Symmetry.copy

/-- A path `c ↦ x c` of filtrations is self-similar if it scales as `c Y` does for a centred
Gaussian variable `Y`. For `a² + b² = 1` this has the law of `a c Y + b c Y'`, with `Y'` an
independent copy, and its variance is `c²` times that of `Y`. -/
structure IsSelfSimilar (x : ℝ≥0 → G.M.Filtration) : Prop where
  /-- The rotation takes `x c` to the sum of the first copy of `x (a c)` and the second copy of
  `x (b c)`; in the code `a`, `b` are `a 0`, `a 1`. -/
  rotation_smul (a : UnitPair) c : rotation a • x c = ι 0 • x (a 0 * c) ∔ ι 1 • x (a 1 * c)
  /-- The squared norm scales by `c²`. -/
  norm_sq_eq c : ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2

variable (G) in
/-- The rays `c ↦ c F(x)` are self-similar: `F(a x ⊕ b x)` is the sum of the first copy of `F(a x)`
and the second copy of `F(b x)`. -/
theorem isSelfSimilar_ray (x) : IsSelfSimilar (· • G.filtration x) where
  rotation_smul a c := by
    -- After one local permutation `k` all three are profiles of coefficients, on which `F` adds.
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, moved⟩ := exists_smul_rotate g
    have coeffs (b : UnitPair) (s : ℝ≥0) : rotation b • s • G.filtration (g • ofCoeffs ξ) =
        k • G.filtration (ofCoeffs (rotateCoeffs b (s • ξ))) := by
      rw [← G.filtration_nnreal_smul, symmetry_smul_filtration, nnreal_smul_smul_ofCoeffs, ← moved,
        rotate_ofCoeffs, smul_filtration]
    simp only [coeffs]
    simp [rotateCoeffs, G.filtration_ofCoeffs_add, group_smul_coneAdd, mul_smul]
  norm_sq_eq c := by simp [CatZeroCone.norm_smul, mul_pow]

/-- **The sum of the cross terms is not positive.** Let `x`, `y` be self-similar paths
(`IsSelfSimilar`) whose inner product scales by `c²`, and put `u = x 1`, `v = y 1`. For the two
copies `ι 0`, `ι 1` we have `⟪ι 0 • u, ι 1 • v⟫ + ⟪ι 0 • v, ι 1 • u⟫ ≤ 0`. -/
theorem IsSelfSimilar.inner_copy_add_inner_copy_nonpos {x y : ℝ≥0 → G.M.Filtration}
    (hx : IsSelfSimilar x) (hy : IsSelfSimilar y) (scaled : ∀ c, ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫) :
    ⟪ι 0 • x 1, ι 1 • y 1⟫ + ⟪ι 0 • y 1, ι 1 • x 1⟫ ≤ 0 := by
  -- A rotation takes `x √2` and `y √2` to the sums of the two copies of `u` and of `v`, so these
  -- sums have the product `2 ⟪u, v⟫`. The terms on equal copies give this value already.
  obtain ⟨a, left, right⟩ := UnitPair.exists_mul_sqrt_eq 1 1
  have product : ⟪ι 0 • x 1 ∔ ι 1 • x 1, ι 0 • y 1 ∔ ι 1 • y 1⟫ = (1 + 1) * ⟪x 1, y 1⟫ := by
    have rotated := (inner_group_smul (rotation a) ..).trans (scaled (.sqrt (1 + 1)))
    simpa [hx.rotation_smul a, hy.rotation_smul a, left, right] using rotated
  have terms := (le_inner_coneAdd_coneAdd ..).trans_eq product
  rw [inner_group_smul, inner_group_smul, inner_comm (ι 1 • x 1)] at terms
  linarith

variable (G) in
/-- **Orthogonality.** A Gaussian model assigns a filtration `F(x)` to each profile `x`, the name of
a centred Gaussian variable; filtrations have an inner product, as vectors of weights do. The
symmetries `ι 0` and `ι 1` move a profile to the sites with even and with odd index. Then
`ι 0 • F(x)` and `ι 1 • F(y)` are orthogonal, as independent centred Gaussian variables are. -/
theorem inner_copy_filtration (x y : PartitionProfile) :
    ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫ = 0 := by
  -- The product `B x y` is symmetric, as one local permutation exchanges the two copies.
  let B (x y) := ⟪ι 0 • G.filtration x, ι 1 • G.filtration y⟫
  have symm (x y) : B x y = B y x := by
    obtain ⟨k, left, right⟩ : ∃ k : LocalPerm, k • ι 0 • x = ι 1 • x ∧ k • ι 1 • y = ι 0 • y :=
      (exists_smul_copy_eq_copy_rev ![x, y]).imp fun _ => Fin.forall_fin_two.1
    simp only [B, symmetry_smul_filtration]
    rw [← inner_group_smul k, smul_filtration, smul_filtration, left, right, inner_comm]
  -- The two cross terms for the rays through `F(x)` and `F(y)` are equal, so `B ≤ 0`.
  have nonpos (x y) : B x y ≤ 0 := by
    have cross : B x y + B y x ≤ 0 := by
      simpa using (G.isSelfSimilar_ray x).inner_copy_add_inner_copy_nonpos (G.isSelfSimilar_ray y)
        (by simp [CatZeroCone.inner_smul_left, CatZeroCone.inner_smul_right, sq, mul_assoc])
    linarith [symm x y]
  -- It is invariant under separate local permutations of `x` and of `y`.
  have renamed (g g' : LocalPerm) (x y) : B (g • x) (g' • y) = B x y := by
    obtain ⟨k, moved⟩ := exists_smul_copy ![g, g']
    simpa only [B, symmetry_smul_filtration, smul_filtration, moved] using!
      inner_group_smul k (ι 0 • G.filtration x) (ι 1 • G.filtration y)
  -- So let `x` and `y` be profiles of coefficients. The values at `η` and `-η` cancel.
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  obtain ⟨g', η, rfl⟩ := y.exists_eq
  have cancel : B (ofCoeffs ξ) (ofCoeffs (-η)) = -B (ofCoeffs ξ) (ofCoeffs η) := by
    simpa only [B, symmetry_smul_filtration, rotate_ofCoeffs, map_neg] using!
      (splits_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add ..).inner_eq_neg
        (isOpposite_map_neg (G.filtration <| ofCoeffs ·) G.filtration_ofCoeffs_add _)
  linarith [renamed g g' (ofCoeffs ξ) (ofCoeffs η), nonpos (ofCoeffs ξ) (ofCoeffs η),
    nonpos (ofCoeffs ξ) (ofCoeffs (-η))]

end GaussianModel
