import New.ModP.ParabolicBundle.LimitBundleFiltration
import New.Foundations.Sections.LocalDegree

/-!
# The local parabolic degree

This file defines the term of one marked point `s ∈ ℙ¹(K)`, for an infinite field `K`, in the
parabolic degree for real weights. For a weight `z` with integer jumps the term is the *local
degree* (`Sections.LocalDegree`): the order of contact of a subbundle with the flag of `z` at `s`,
capped by the gaps between the jumps. Let `z` have the jump `g` on `K e₂ ⊂ K²` and `0` on the
quotient, and let `u` be a local coordinate at `s`. The line spanned by `e₂ + u ^ m e₁` has the
local degree `min g m / 2`.

For `z = lim z_k` in a cone of weights with scales `q_k → ∞` and a limit bundle filtration
`ξ = lim ξ_k`, the *local parabolic degree* `b_s(z, ξ)` is the limit of the local degree of `ξ_k`
for the weight `q_k z_k`, divided by `q_k`. It obeys these laws, labelled below:

* (C1) `b_s(z, ξ) - b_s(z', ξ) - b_s(z, η) + b_s(z', η) ≤ d(z, z') d(ξ, η)`;
* (C2) `b_s(z, ξ) ≤ ⟪ξ(s), z⟫`, where equality is called *full contact*;
* (C3) `b_s(z, ξ) + ⟪ξ, const z'⟫ ≤ b_s(z ∔ z', ξ)`;
* (C4) `c b_t(z, ξ) ≤ b_s(c z, φ^* ξ)` if `φ` takes `s` to the point `t` with multiplicity at least
  `c`.
-/

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

open WeightCone LimitBundleFiltration BundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] (s : OnePoint K)

/-- The local parabolic degree `b_s(z, ξ)` at `s` of `ξ = lim ξ_k` for the weight `z = lim z_k`: the
limit of the local degrees of `ξ_k` at `s` for the weights `q_k z_k`, divided by `q_k`. It is the
term of `z` at `s` in the parabolic degree of `ξ`. For `ξ = const z'` it is `⟪z, z'⟫`.

The statement to read is `tendsto_localDegree_div_scale`. The limit is written as the value at
`(ξ, const z)` of the pairing `localPairing s` at the scales `q_k` (`FiltrationPairing.atScales`),
so it obeys some inequalities of `⟪ξ, Ξ ∔ const z⟫ - ⟪ξ, Ξ⟫` for a fixed point `Ξ`. These give (C1)
and (C3).

Example: let `z` have the jump `g ≥ 0` on the line `K e₂ ⊂ K²` and `0` on the quotient. Let `ξ_k`
have the jump `1` on the subbundle spanned by `e₂ + u ^ m_k e₁` and `0` on the quotient, where `u`
is a local coordinate at `s`, `m_k ≥ 1` and `m_k / q_k → c`. The value is `min g c / 2`, while
`⟪ξ(s), z⟫ = g / 2`; so the contact is full if and only if `c ≥ g`. -/
@[irreducible] def localParabolicDegree (z : X) (ξ : LimitBundleFiltration X) : ℝ :=
  ((localPairing s).atScales (scale_pos X)).pair ξ (const z)

/-- **The defining limit.** If `z = lim w_k / q_k` and `ξ = lim ζ_k` (`Represents`), then the local
degree of `ζ_k` at `s` for the weight `w_k`, divided by the scale `q_k`, tends to the local
parabolic degree along the ultrafilter. -/
theorem tendsto_localDegree_div_scale {z : X} {ξ : LimitBundleFiltration X} {w : ℕ → M.Filtration}
    {ζ : ℕ → BundleFiltration M} (hw : Represents (fun k => (scale X k)⁻¹ • w k) (toUltralimit z))
    (hζ : Represents ζ ξ) : Tendsto (fun k => (ζ k).localDegree s (w k) / scale X k) (hyperfilter ℕ)
      (𝓝 (localParabolicDegree s z ξ)) := by
  simpa only [localParabolicDegree, localDegree, RealFiltration.map_smul,
    smul_inv_smul₀ (scale_pos X _).ne'] using!
    (localPairing s).tendsto_atScales (scale_pos X) hζ
      (represents_mapUltralimit (Subbundle.const M) hw)

variable (z z' : X) (ξ η : LimitBundleFiltration X)

/-- The local parabolic degree with the weights `0` vanishes. -/
theorem localParabolicDegree_zero_left : localParabolicDegree s (0 : X) ξ = 0 := by
  rw [localParabolicDegree, LimitBundleFiltration.const_zero, BusemannPairing.zero_right]

/-- The local parabolic degree is positively homogeneous in `ξ`. -/
theorem localParabolicDegree_smul_right (c : ℝ≥0) :
    localParabolicDegree s z (c • ξ) = c * localParabolicDegree s z ξ := by
  simp only [localParabolicDegree, BusemannPairing.smul_left]

/-- **(C1) Reshetnyak's inequality** for the local parabolic degree: its mixed difference over two
weights `z`, `z'` and two limit bundle filtrations `ξ`, `η` is at most `dist z z' * dist ξ η`. This
makes the Harder–Narasimhan filtration a Lipschitz function of the weights. -/
theorem localParabolicDegree_sub_sub_le :
    localParabolicDegree s z ξ - localParabolicDegree s z' ξ -
      (localParabolicDegree s z η - localParabolicDegree s z' η) ≤ dist z z' * dist ξ η := by
  unfold localParabolicDegree
  grw [sub_sub_sub_comm, BusemannPairing.sub_sub_le, (isConeEmbedding_const X).isometry.dist_eq,
    one_mul, mul_comm]

/-- The local parabolic degree is `‖z‖`-Lipschitz in `ξ`. -/
theorem localParabolicDegree_sub_le_norm_mul_dist :
    localParabolicDegree s z ξ - localParabolicDegree s z η ≤ ‖z‖ * dist ξ η := by
  simpa only [localParabolicDegree_zero_left, sub_zero, CatZeroCone.norm_def] using
    localParabolicDegree_sub_sub_le s z 0 ξ η

/-- The Cauchy–Schwarz inequality: the local parabolic degree is at most `‖z‖ * ‖ξ‖`. -/
theorem localParabolicDegree_le_norm_mul_norm : localParabolicDegree s z ξ ≤ ‖z‖ * ‖ξ‖ := by
  grw [localParabolicDegree, le_of_abs_le (BusemannPairing.abs_pair_le ..),
    LimitBundleFiltration.norm_const, one_mul]

/-- The local parabolic degree is continuous in `ξ`. -/
@[fun_prop] theorem continuous_localParabolicDegree :
    Continuous (localParabolicDegree s z : LimitBundleFiltration X → ℝ) := by
  unfold localParabolicDegree
  fun_prop

/-- **(C4) Pull-back.** If `c` is at most the multiplicity of `s` in the fibre of `φ` over the point
`t`, then the local parabolic degree at `s` of `φ^* ξ` for `c • z` is at least `c` times that at `t`
of `ξ` for `z`. Ramification multiplies orders of contact; Frobenius does so at every point. -/
theorem mul_localParabolicDegree_le_pullback {φ : RationalMap K} {t : OnePoint K} {c : ℕ}
    (hc : c ≤ φ.multiplicity s t) : c * localParabolicDegree t z ξ ≤
      localParabolicDegree s ((c : ℝ≥0) • z) (ξ.pullback φ) := by
  obtain rfl | pos := eq_zero_or_pos c
  · simp [localParabolicDegree_zero_left]
  obtain rfl := RationalMap.apply_eq_of_le_multiplicity pos.ne' hc
  -- The law holds for integer weights `w k`, whose multiples approximate `c • z`.
  obtain ⟨w, R, model⟩ := exists_isIntegralApproximation z
  have scaled : Represents _ (toUltralimit ((c : ℝ≥0) • z)) :=
    (isConeEmbedding_toUltralimit X).map_smul c z ▸ (model.natCast_smul c).represents
  have stage (k) : c * (localDegree (φ s) (w k) (ξ.out k) / scale X k) ≤
      localDegree s ((c : ℝ≥0) • w k) ((ξ.out k).map (Subbundle.pullback φ)) / scale X k := by
    grw [← mul_div_assoc, mul_localDegree_le _ _ (model.hasIntegerJumps k) hc]
  exact le_of_tendsto_of_tendsto'
    ((tendsto_localDegree_div_scale _ model.represents ξ.represents_out).const_mul _)
    (tendsto_localDegree_div_scale s scaled (represents_mapUltralimit _ ξ.represents_out)) stage

/-- **(C2) The bound by the fibre.** The local parabolic degree is at most `⟪ξ(s), z⟫`, the sum of
the jumps that `z` induces on the fibres. If they are equal, `ξ` has *full contact* with `z` at
`s`. -/
theorem localParabolicDegree_le_inner_fibre : localParabolicDegree s z ξ ≤ ⟪ξ.fibre s, z⟫ := by
  obtain ⟨w, R, integral, hw⟩ := exists_isIntegralApproximation z
  have stage (k) : localDegree s (w k) (ξ.out k) / scale X k ≤
      ⟪BundleFiltration.fibre (ξ.out k) s, (scale X k)⁻¹ • w k⟫ := by
    grw [localDegree_le _ _ (integral k), CatZeroCone.inner_smul_right, NNReal.coe_inv,
      inv_mul_eq_div]
  calc _ ≤ ⟪ξ.limitFibre s, toUltralimit z⟫ :=
        le_of_tendsto_of_tendsto' (tendsto_localDegree_div_scale s hw ξ.represents_out)
          ((represents_mapUltralimit _ ξ.represents_out).tendsto_inner hw) stage
    _ ≤ _ := inner_limitFibre_le ..

variable {s z ξ} in
/-- A test that `ξ` passes through `z` at `s`. If `ξ` is no longer than `z` and the local parabolic
degree is at least `‖z‖ ^ 2`, then `ξ(s) = z`, by (C2) and `‖ξ(s)‖ ≤ ‖ξ‖`. -/
theorem fibre_eq_of_le_localParabolicDegree (short : ‖ξ‖ ≤ ‖z‖)
    (full : ‖z‖ ^ 2 ≤ localParabolicDegree s z ξ) : ξ.fibre s = z :=
  eq_of_norm_le_of_sq_le_inner ((norm_fibre_le ..).trans short) le_rfl
    (full.trans (localParabolicDegree_le_inner_fibre ..))

/-- The local parabolic degree of `const z'` for the weight `z` is `⟪z, z'⟫`. -/
theorem localParabolicDegree_const : localParabolicDegree s z (const z') = ⟪z, z'⟫ := by
  rw [inner_comm]
  refine ((localParabolicDegree_le_inner_fibre s z _).trans_eq (by rw [fibre_const])).antisymm ?_
  grw [localParabolicDegree, ← BusemannPairing.inner_le, inner_const_const, one_mul]

/-- **(C3) Adding a weight.** Adding `z'` to the weight raises the local parabolic degree of `ξ` by
at least `⟪ξ, const z'⟫`. -/
theorem localParabolicDegree_add_inner_le :
    localParabolicDegree s z ξ + ⟪ξ, const z'⟫ ≤ localParabolicDegree s (z ∔ z') ξ := by
  -- On constants the pairing `P` is the inner product, so adding `const z'` is its steepest ascent.
  let P := (localPairing (M := M) s).atScales (scale_pos X)
  have exact : P.pair (const z') (const z) ≤ 1 * ⟪const z', const z⟫ := by
    rw [← localParabolicDegree, localParabolicDegree_const, inner_const_const, inner_comm, one_mul]
  have ascent : P.pair ξ (const z) + 1 * ⟪const z', ξ⟫ ≤ P.pair ξ (const z ∔ const z') :=
    P.pair_add_inner_le_pair_coneAdd_of_pair_le ξ exact
  simpa [localParabolicDegree, const_coneAdd, inner_comm ξ] using ascent

end ParabolicBundle
