import New.ModP.ParabolicBundle.LimitBundleFiltration

/-!
# The degree of a limit bundle filtration

This file defines the global term of the parabolic degree for real weights, the term that
`ParabolicDegree` subtracts from the local terms. `K` is an infinite field, `W` (`M` in the code) a
rank module with `dim W = 1`, and `X` a cone of weights with scales `q_k → ∞` (`WeightCone`). A
filtration `ζ` of `O ⊗ W` on `ℙ¹` has as its *step* `ζ_a` the subbundle of weights `≥ a`, and its
degree is `∫ deg ((O ⊗ W) / ζ_a) da ≥ 0` (`BundleFiltration.quotientDegree`). For the jump `1` on
`O(-d) ⊂ O²` and `0` on the quotient it is `d / 2`, as `dim K² = 1`.

Real weights are multiplied by `q_k` before they are rounded. The filtrations that matter for them
keep bounded jumps, but their degrees have the size `q_k`. So a limit bundle filtration `ξ` has
*degree at most* `d` (`DegreeLE`) if it is the ultralimit of some `ζ_k` with
`deg ζ_k ≤ q_k (d + o(1))`. This says more than `ξ.degree ≤ d`, as `ξ.degree = 0` if there is no
bound.

Main result: the condition is closed in `(ξ, d)` (`isClosed_degreeLE`), so the least bound
`ξ.degree` is attained when some bound exists (`HasFiniteDegree.degreeLE`). Constants have degree
`0`, and pull-back along `φ` multiplies a bound by `deg φ`.
-/

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal

noncomputable section

namespace ParabolicBundle.LimitBundleFiltration

open WeightCone BundleFiltration

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] (ξ : LimitBundleFiltration X)

/-- `ξ` has degree at most `d`: it is the limit of some filtrations `ζ k` whose degrees are at most
`q_k * D k`, where `D k` tends to `d` along the ultrafilter. Each `ζ k` has to have finitely many
steps, and every step has to have finite degree. This is not automatic, as subbundles include limits
of subbundles for the distance given by the rank.

Example, for integer scales: put the jump `1` on the line spanned by `(s ^ m_k, 1)` in `K²` and `0`
on the quotient. For `m_k = q_k` the limit has the degree `1 / 2`; for `m_k = q_k²` it has no finite
degree.

Only one sequence is asked for, as sequences with the same limit can have different degrees: jumps
`ε_k → 0` on `O(-d_k) ⊂ O²` tend to `0`, but the degrees `ε_k d_k / 2` may grow faster than
`q_k`. -/
def DegreeLE (d : ℝ) : Prop := ∃ (ζ : ℕ → BundleFiltration M) (D : ℕ → ℝ),
  Represents ζ ξ ∧ Tendsto D (hyperfilter ℕ) (𝓝 d) ∧
    ∀ k, (ζ k).HasFiniteDegreeSteps ∧ (ζ k).quotientDegree / scale X k ≤ D k

/-- `ξ` has degree at most `d` for some real `d`. -/
def HasFiniteDegree : Prop := ∃ d, ξ.DegreeLE d

/-- The degree of a limit bundle filtration: the infimum of the `d` with `ξ.DegreeLE d`, and `0` by
convention if there is none. As for `BundleFiltration.quotientDegree` it is a degree of quotient
bundles, the negative of the usual degree of the subbundles, and so is nonnegative. -/
def degree : ℝ := sInf {d | ξ.DegreeLE d}

variable {ξ} {d d' : ℝ} (z : X)

/-- `const z` has degree at most `0`, since constant filtrations have degree `0`. -/
theorem degreeLE_const : (const z).DegreeLE 0 :=
  let ⟨_, _, jumps, limit⟩ := exists_isIntegralApproximation z
  ⟨_, 0, represents_mapUltralimit _ limit, tendsto_const_nhds,
    fun k => ⟨.const ((jumps k).isFinite.smul _), by simp [quotientDegree_const]⟩⟩

variable (X) in
/-- **Semicontinuity of the degree.** The condition `ξ.DegreeLE d` is closed in `(ξ, d)`. -/
theorem isClosed_degreeLE : IsClosed {q : LimitBundleFiltration X × ℝ | q.1.DegreeLE q.2} :=
  isClosed_setOf_exists_represents Nat.hyperfilter_le_atTop
    (S := fun k (ζ : BundleFiltration M) D =>
      ζ.HasFiniteDegreeSteps ∧ ζ.quotientDegree / scale X k ≤ D)

namespace DegreeLE

variable (h : ξ.DegreeLE d)
include h

/-- A bound for the degree is nonnegative. -/
theorem nonneg : 0 ≤ d :=
  let ⟨_, _, _, limit, bound⟩ := h
  ge_of_tendsto' limit fun k =>
    (div_nonneg (quotientDegree_nonneg _) (by positivity)).trans (bound k).2

/-- A larger number is again a bound for the degree. -/
theorem mono (le : d ≤ d') : ξ.DegreeLE d' :=
  let ⟨ζ, D, hζ, limit, bound⟩ := h
  ⟨ζ, fun k => max (D k) d', hζ, by simpa [le] using limit.max (tendsto_const_nhds (x := d')),
    fun k => (bound k).imp_right le_max_of_le_left⟩

/-- If `ξ` has degree at most `d`, then `c • ξ` has degree at most `c * d`. -/
theorem smul (c : ℝ≥0) : DegreeLE (c • ξ) (c * d) :=
  let ⟨_, _, hζ, limit, bound⟩ := h
  ⟨_, _, hζ.smul c, limit.const_mul _, fun k =>
    ⟨(bound k).1.smul c, by grw [quotientDegree_smul, mul_div_assoc, (bound k).2]⟩⟩

/-- If `ξ` has degree at most `d`, then `φ^* ξ` has degree at most `deg φ · d`. -/
theorem pullback (φ : RationalMap K) : (ξ.pullback φ).DegreeLE (φ.degree * d) :=
  let ⟨_, _, hζ, limit, bound⟩ := h
  ⟨_, _, represents_mapUltralimit _ hζ, limit.const_mul _,
    fun k => ⟨(bound k).1.pullback
      φ, by grw [(bound k).1.quotientDegree_pullback_le, mul_div_assoc, (bound k).2]⟩⟩

/-- The degree is at most every bound `d`. -/
theorem degree_le : ξ.degree ≤ d := csInf_le ⟨0, fun _ => nonneg⟩ h

end DegreeLE

theorem degree_nonneg (ξ : LimitBundleFiltration X) : 0 ≤ ξ.degree :=
  Real.sInf_nonneg fun _ => DegreeLE.nonneg

theorem hasFiniteDegree_const : (const z).HasFiniteDegree := ⟨0, degreeLE_const z⟩

/-- `const z` has degree `0`. -/
theorem degree_const : (const z).degree = 0 :=
  (degreeLE_const z).degree_le.antisymm (degree_nonneg _)

/-- **The degree is attained.** If `ξ` has finite degree, then `ξ.DegreeLE ξ.degree`. -/
theorem HasFiniteDegree.degreeLE (hξ : ξ.HasFiniteDegree) : ξ.DegreeLE ξ.degree :=
  ((isClosed_degreeLE X).preimage (.prodMk_right ξ)).csInf_mem hξ ⟨0, fun _ => DegreeLE.nonneg⟩

/-- A pull-back of a limit bundle filtration of finite degree has finite degree. -/
theorem HasFiniteDegree.pullback (hξ : ξ.HasFiniteDegree) (φ : RationalMap K) :
    (ξ.pullback φ).HasFiniteDegree :=
  ⟨_, hξ.degreeLE.pullback φ⟩

/-- `ξ.DegreeLE d` says that the degree of `ξ` is finite and at most `d`. -/
theorem degreeLE_iff : ξ.DegreeLE d ↔ ξ.HasFiniteDegree ∧ ξ.degree ≤ d :=
  ⟨fun h => ⟨⟨d, h⟩, h.degree_le⟩, fun h => h.1.degreeLE.mono h.2⟩

end ParabolicBundle.LimitBundleFiltration
