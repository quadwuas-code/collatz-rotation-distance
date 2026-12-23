import Lib.CatZero.Gradient
import New.ModP.ParabolicBundle.LocalParabolicDegree
import New.ModP.ParabolicBundle.Degree
import New.Foundations.Sections.HarderNarasimhan

/-!
# The parabolic degree for real weights

This file passes the variational description of the Harder–Narasimhan (HN) filtration on `ℙ¹` from
integer to real weights, which step 5 of the overview (Digits) needs. `K` is an infinite field and
`W` (`M` in the code) a rank module. For integer weights at marked points, the *parabolic
degree* of a filtration `ζ` by subbundles is `Deg ζ = ∑ local degrees - ζ.quotientDegree`, where
`ζ.quotientDegree ≥ 0` is the degree of the quotients. The HN filtration `h` is its *gradient*
(`IsGradientOn`) on the `ζ` with finitely many steps, each of finite degree: `Deg ζ ≤ ⟪h, ζ⟫` for
all such `ζ`, with equality at `ζ = h`, which determines `h`
(`isGradientOn_harderNarasimhanFiltration`).

Now let the weights `z v` at the points `ν v` lie in a cone `X` with scales `q_k → ∞`
(`WeightCone`), and define `parabolicDegree ν z ξ` by the same formula for limit bundle filtrations
`ξ`. Round `q_k z` to integer weights (`IsIntegralApproximation`), with `Deg_k` and `h_k`.

Main result (`exists_isGradientOn_parabolicDegree`): `η = lim h_k / q_k` is the
gradient of the parabolic degree on the `ξ` of finite degree. The proof takes the limit of
`Deg_k ξ_k / q_k ≤ ⟪h_k / q_k, ξ_k⟫` for suitable `ξ_k → ξ`. `HNFiltration.Basic` calls this `η`
`hnFiltration`; it is `const z` for one marked point and `const (z ∔ z')` for two.
-/

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ParabolicBundle

open WeightCone LimitBundleFiltration

variable {K : Type} [Field K] {M : RankModule K} {X : Type*} [CatZeroCone X] [WeightCone K M X]
    {ι : Type}

local notation "q" => scale X

/-! ### The parabolic degree -/

variable [Infinite K] [Fintype ι]

/-- The parabolic degree of a limit bundle filtration `ξ` for the weights `z v` at the points `ν v`:
the sum of the local parabolic degrees, minus `ξ.degree`. As `ξ.degree` is the degree of the
quotients, this imitates the degree of a subbundle plus the induced parabolic weights. It has this
meaning only if `ξ` has finite degree. -/
def parabolicDegree (ν : ι ↪ OnePoint K) (z : ι → X)
    (ξ : LimitBundleFiltration X) : ℝ :=
  ∑ v, localParabolicDegree (ν v) (z v) ξ - ξ.degree

variable (ν : ι ↪ OnePoint K) (z : ι → X) {ξ : LimitBundleFiltration X}

/-- The parabolic degree of `const y` is the sum of the inner products of the weights with `y`. -/
theorem parabolicDegree_const (y : X) :
    parabolicDegree ν z (.const y) = ∑ v, ⟪z v, y⟫ := by
  simp [parabolicDegree, localParabolicDegree_const, degree_const]

variable {ν} in
/-- **Pull-back.** Let `ξ` have finite degree, let `φ` have multiplicity at least `m v` at
`ν v` over the point `t v`, and put the weight `m v • z v` at `ν v`. In the parabolic degree of
`φ^* ξ` the term of `z v` at `t v` counts at least `m v` times, and the degree at most `deg φ`
times. The `ν v` need not fill the fibres of `φ`. -/
theorem LimitBundleFiltration.HasFiniteDegree.sum_sub_le_parabolicDegree_pullback
    (h : ξ.HasFiniteDegree) {φ : RationalMap K} {t : ι → OnePoint K} {m : ι → ℕ}
    (ramified : ∀ v, m v ≤ φ.multiplicity (ν v) (t v)) :
    ∑ v, m v * localParabolicDegree (t v) (z v) ξ - φ.degree * ξ.degree ≤
      parabolicDegree ν (fun v => (m v : ℝ≥0) • z v) (ξ.pullback φ) :=
  sub_le_sub (Finset.sum_le_sum fun v _ => mul_localParabolicDegree_le_pullback _ _ _ (ramified v))
    (h.degreeLE.pullback φ).degree_le

/-- A lower bound `c` for the parabolic degree is an upper bound for the degree: the sum of the
local terms less `c`. -/
theorem le_parabolicDegree_iff_degreeLE {c : ℝ} : ξ.HasFiniteDegree ∧ c ≤ parabolicDegree ν z ξ ↔
    ξ.DegreeLE (∑ v, localParabolicDegree (ν v) (z v) ξ - c) := by
  rw [parabolicDegree, le_sub_comm, degreeLE_iff]

/-- **Upper semicontinuity.** The condition that `ξ` has finite degree and parabolic degree at least
`c` is closed in `(ξ, c)`. -/
theorem isClosed_le_parabolicDegree : IsClosed {p : LimitBundleFiltration X × ℝ |
    p.1.HasFiniteDegree ∧ p.2 ≤ parabolicDegree ν z p.1} := by
  -- It bounds the degree by the local terms less `c`, a continuous function of `(ξ, c)`.
  have continuous : Continuous fun p : LimitBundleFiltration X × ℝ =>
      (p.1, ∑ v, localParabolicDegree (ν v) (z v) p.1 - p.2) := by fun_prop
  simpa only [le_parabolicDegree_iff_degreeLE] using! (isClosed_degreeLE X).preimage continuous

/-! ### Integral approximations -/

variable {z} {w : ι → ℕ → M.Filtration} {R : ι → ℕ → ℕ}
  (h : ∀ v, RealFiltration.IsIntegralApproximation (scale X) (toUltralimit (z v)) (w v) (R v))
  {c : ℝ}
include h

/-- **Lower bounds are limits of lower bounds for integer weights.** Let the `w v k` be integer
weights with `w v k / q k → z v`, for the scales `q k` of the cone. Then `ξ` has finite degree and
parabolic degree at least `c` if and only if it is the ultralimit of
filtrations `ζ k`, with finitely many steps of finite degree, whose parabolic degrees for the
integer weights `w v k` are at least `q k * C k` for some `C k → c`. -/
theorem le_parabolicDegree_iff_exists_represents :
    ξ.HasFiniteDegree ∧ c ≤ parabolicDegree ν z ξ ↔
    ∃ (ζ : ℕ → BundleFiltration M) (C : ℕ → ℝ), Represents ζ ξ ∧ Tendsto C (hyperfilter ℕ) (𝓝 c) ∧
      ∀ k, (ζ k).HasFiniteDegreeSteps ∧ C k ≤ (ζ k).parabolicDegree ν (w · k) / q k := by
  -- The two degrees add up to the local degrees, which tend to the local parabolic degrees.
  let S (ζ : ℕ → BundleFiltration M) (k) :=
    (ζ k).parabolicDegree ν (w · k) / q k + (ζ k).quotientDegree / q k
  have contacts {ζ} (hζ : Represents ζ ξ) :
      Tendsto (S ζ) (hyperfilter ℕ) (𝓝 (∑ v, localParabolicDegree (ν v) (z v) ξ)) := by
    refine (tendsto_finsetSum .univ fun v _ =>
      tendsto_localDegree_div_scale (ν v) (h v).represents hζ).congr fun k => ?_
    simp [S, BundleFiltration.parabolicDegree, ← add_div, Finset.sum_div]
  -- So a bound `B` for one degree gives the bound `S - B` for the other.
  rw [le_parabolicDegree_iff_degreeLE]
  constructor <;> rintro ⟨ζ, B, hζ, limit, bound⟩
  · refine ⟨ζ, S ζ - B, hζ, by simpa using! (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, ← (bound k).2, add_sub_cancel_right]
  · refine ⟨ζ, S ζ - B, hζ, (contacts hζ).sub limit, fun k => ⟨(bound k).1, ?_⟩⟩
    grw [Pi.sub_apply, (bound k).2, add_sub_cancel_left]

/-- **The gradient of the parabolic degree.** Let the `w v k` be integer weights with jumps in
`[-R v k, R v k]` and `w v k / q k → z v`. Their Harder–Narasimhan filtrations have integer jumps
bounded by `∑ R v k`, and divided by `q k` they have an ultralimit `η` of finite degree. Its
parabolic degree is at least `‖η‖²`, and that of every `ξ` of finite degree is at most `⟪η, ξ⟫`. -/
theorem exists_isGradientOn_parabolicDegree :
    ∃ η, IsIntegralApproximation q η (fun k => harderNarasimhanFiltration ν (w · k)) (∑ v, R v ·) ∧
      IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) η := by
  -- The terms `β k` are no longer than the weights together, so they have a limit `η`.
  have jumps (k v) := (h v).hasIntegerJumps k
  let β (k) := (q k)⁻¹ • harderNarasimhanFiltration ν (w · k)
  have bounded : IsBoundedUnder (· ≤ ·) (hyperfilter ℕ) (‖β ·‖) := by
    refine (isBoundedUnder_le_sum .univ fun v _ => (h v).represents.bounded).mono_le
      (.of_forall fun k => ?_)
    simp only [β, Finset.sum_apply, CatZeroCone.norm_smul, ← Finset.mul_sum]
    grw [norm_harderNarasimhanFiltration_le (jumps k)]
  let η : LimitBundleFiltration X := ofFamily _ β
  have hη : Represents β η := ⟨bounded, rfl⟩
  -- For each `k` the term `β k` is the gradient of the parabolic degree divided by `q k`.
  have stage (k) : IsGradientOn {ζ | ζ.HasFiniteDegreeSteps}
      (fun ζ => ζ.parabolicDegree ν (w · k) / q k) (β k) := by
    have gradient := isGradientOn_harderNarasimhanFiltration (ν := ν) (jumps k)
    refine ⟨gradient.mem.smul _, fun ζ mem => ?_, ?_⟩
    · grw [gradient.le_inner ζ mem, CatZeroCone.inner_smul_left, NNReal.coe_inv, inv_mul_eq_div]
    · simp [β, parabolicDegree_smul, gradient.apply_self_eq_norm_sq, CatZeroCone.norm_smul, field]
  -- Both laws of a gradient pass to the limit.
  have attained : η.HasFiniteDegree ∧ ‖η‖ ^ 2 ≤ parabolicDegree ν z η :=
    (le_parabolicDegree_iff_exists_represents ν h).2 ⟨β, _, hη, hη.tendsto_norm.pow 2,
      fun k => ⟨(stage k).mem, (stage k).norm_sq_le⟩⟩
  have le_inner (ξ) (hξ : HasFiniteDegree ξ) : parabolicDegree ν z ξ ≤ ⟪η, ξ⟫ := by
    obtain ⟨ζ, C, hζ, limit, ge⟩ := (le_parabolicDegree_iff_exists_represents ν h).1 ⟨hξ, le_rfl⟩
    exact le_of_tendsto_of_tendsto' limit (hη.tendsto_inner hζ) fun k =>
      (ge k).2.trans ((stage k).le_inner _ (ge k).1)
  exact ⟨η, ⟨(hasIntegerJumps_harderNarasimhanFiltration <| jumps ·), hη⟩, attained.1,
    le_inner, attained.2⟩

end ParabolicBundle
