import Lib.Field.PrimeFieldClosure
import New.ModP.ParabolicBundle.HNFiltration.Basic

/-!
# The Harder–Narasimhan filtration under Frobenius

This file gives the form of the Harder–Narasimhan (HN) filtration that step 5 of the overview
(Digits) uses: over `K = 𝔽̄_p`, statements on its fibres for real weights reduce to integer weights.
Let `W` (`M` in the code) be a rank module over `K`, and `z v` filtrations of `W` (the weights) at
distinct marked points `ν v` of `ℙ¹`. An instance below makes these filtrations a cone of weights
with the scales `q k = p ^ k!`. Write `h = hnFiltration ν z` and `h(s) = h.fibre s`.

For large `k` the map `s ↦ s ^ q k` fixes any given point, and pull-back along it multiplies weights
and fibres by `q k`. So for integer weights `h(s)` is the fibre of the usual HN filtration
(`fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration`). Main result
(`induction_on_hasIntegerJumps`): a closed condition on the weights that is stable under division by
`q k`, for large `k`, needs proof for integer weights only. For example `h(s)` is monotone in the
weights: spaces of sections grow with integer weights, and an inequality between fibres is closed
and stable under scaling. Further results: `‖h(s)‖ = ‖h‖`; values of sections lie in the steps of
`h(s)`; and Griffiths transversality (`jet_mem_step_fibre_hnFiltration`), which `FullContact` and
`New.ModP.Plane.Inequality` use.
-/

open Polynomial Filter Topology RankModule MetricLattice CatZeroCone
  CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

/-! ### The filtrations of `W` as a cone of weights -/

namespace ParabolicBundle

open LimitBundleFiltration WeightCone OnePoint

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι : Type}

theorem tendsto_pow_factorial : Tendsto (fun k : ℕ => (p ^ k.factorial : ℝ≥0)) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (mod_cast (Fact.out : p.Prime).one_lt)).comp
    factorial_tendsto_atTop

/-- The cone of weights over the algebraic closure of `𝔽_p`: the filtrations of `W` themselves,
embedded in the ultralimit as constant sequences, with the scales `p ^ k!`. These scales are chosen
so that `s ↦ s ^ p ^ k!` fixes any given point for large `k`. -/
noncomputable instance : WeightCone 𝔽̄_[p] M M.Filtration where
  scale k := p ^ k.factorial
  scale_pos _ := NeZero.pos _
  tendsto_scale := tendsto_pow_factorial
  toUltralimit := ofConst _
  isConeEmbedding_toUltralimit := isConeEmbedding_ofConst

local notation "q" k:max => (p : ℝ≥0) ^ Nat.factorial k

/-- A sequence of filtrations of `W` has the class of the constant sequence `y` in the ultralimit if
and only if it tends to `y` along the ultrafilter. -/
theorem represents_toUltralimit_iff_tendsto {x : ℕ → M.Filtration} {y : M.Filtration} :
    Represents x (toUltralimit y) ↔ Tendsto x (hyperfilter ℕ) (𝓝 y) := by
  have constant : Represents (fun _ => y) (toUltralimit y) := .const y
  rw [tendsto_iff_dist_tendsto_zero]
  exact ⟨fun h => by simpa using h.tendsto_dist constant,
    constant.congr_dist (.of_forall fun _ => (dist_comm ..).le)⟩

variable [Fintype ι] (ν : ι ↪ OnePoint 𝔽̄_[p]) (z z' : ι → M.Filtration) (s : OnePoint 𝔽̄_[p])

/-! ### The sum of the jumps, and translates -/

/-- The mean of a fibre (the sum of its jumps, weighted by dimension) is the sum of the means of the
weights. -/
theorem mean_fibre_hnFiltration : ((hnFiltration ν z).fibre s).mean = ∑ v, (z v).mean := by
  -- Take inner products with the filtrations that have a single jump, at `c = ±1`.
  have mul_le (c : ℝ) : c * ∑ v, (z v).mean ≤ c * ((hnFiltration ν z).fibre s).mean := by
    simpa only [inner_const_right, Finset.mul_sum] using
      sum_inner_le_inner_fibre_hnFiltration ν z s (RealFiltration.const c)
  linarith [mul_le 1, mul_le (-1)]

variable {z} in
/-- Moving all jumps of the weight `z v` by the real number `c v` moves all jumps of each fibre by
`∑ c v`. -/
theorem fibre_hnFiltration_shift (c : ι → ℝ) :
    (hnFiltration ν fun v => (z v).shift (c v)).fibre s =
      ((hnFiltration ν z).fibre s).shift (∑ v, c v) := by
  -- Apply the shift law to the constants `ε = ±1`, with the positive and negative parts of `c`.
  have shift (z : ι → M.Filtration) (ε : ℝ) (a : ι → ℝ≥0) :
      (hnFiltration ν fun v => (z v).shift (a v * ε)).fibre s =
        ((hnFiltration ν z).fibre s).shift (∑ v, a v * ε) := by
    simpa [RealFiltration.smul_const, coneAdd_const, Finset.sum_mul] using
      fibre_hnFiltration_coneAdd_smul_of_inner_le ν s (z := z) (n := .const ε)
        (by simp [inner_const_right, mean_fibre_hnFiltration, Finset.mul_sum]) a
  have split (v) : c v = (c v).toNNReal * 1 + (-c v).toNNReal * -1 := by simp [← sub_eq_add_neg]
  rw [funext split]
  simp only [Finset.sum_add_distrib, ← RealFiltration.shift_shift, shift]

/-! ### Frobenius scaling and integer weights -/

/-- For large `k` the `p ^ k!`-th power fixes `s` and the marked points, and it has only `ν v` over
`ν v`, with multiplicity at least `p ^ k!`. -/
theorem eventually_hasFibres_pow_factorial : ∀ᶠ k : ℕ in atTop,
    (RationalMap.pow 𝔽̄_[p] (p ^ k.factorial)).HasFibres ν ν id (fun _ => p ^ k.factorial) ∧
      RationalMap.pow 𝔽̄_[p] (p ^ k.factorial) s = s := by
  filter_upwards [eventually_all.2 (eventually_map_pow_factorial_eq_self <| ν ·),
    eventually_map_pow_factorial_eq_self s] with k nodes fixed
  exact ⟨RationalMap.hasFibres_pow_char nodes, (RationalMap.pow_apply ..).trans fixed⟩

/-- **Frobenius scaling.** For large `k`, dividing all weights by `q k = p ^ k!` divides the fibre
at `s` by `q k`: pull back along the `q k`-th power, which fixes `s` and the marked points. How
large `k` has to be does not depend on the module or the weights. -/
theorem eventually_fibre_hnFiltration_inv_smul :
    ∀ᶠ k in atTop, ∀ {M : RankModule 𝔽̄_[p]} (z : ι → M.Filtration),
      (hnFiltration ν ((q k)⁻¹ • z ·)).fibre s = (q k)⁻¹ • (hnFiltration ν z).fibre s := by
  filter_upwards [eventually_hasFibres_pow_factorial ν s] with k ⟨cover, fixed⟩ M z
  simpa [eq_inv_smul_iff₀, fixed, NeZero.ne p] using
    (fibre_hnFiltration_pullback ((q k)⁻¹ • z ·) s cover).symm

/-- **Reduction to integer weights.** A closed property of families of weights that survives
division by `q k = p ^ k!`, for large `k`, is always true if it is true for integer jumps. -/
@[elab_as_elim]
theorem induction_on_hasIntegerJumps {motive : (ι → M.Filtration) → Prop} (z : ι → M.Filtration)
    (integer : ∀ w (R : ℕ), (∀ v, (w v).HasIntegerJumps R) → motive w)
    (scale : ∀ᶠ k in atTop, ∀ w, motive w → motive ((q k)⁻¹ • w ·))
    (closed : IsClosed {z | motive z}) : motive z := by
  -- Each `z v` is the limit of filtrations `w v k` with integer jumps, divided by `q k`.
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  refine closed.mem_of_tendsto
    (tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (model v).represents) ?_
  filter_upwards [Nat.hyperfilter_le_atTop scale] with k divide
  exact divide _ (integer _ (⨆ v, R v k)
    fun v => ((model v).hasIntegerJumps k).mono (Finite.le_ciSup (R · k) v))

variable {z} in
/-- **Fibres as limits.** Let the weights `w · k` have integer jumps and, divided by `q k`, the
limit `z` (`IsIntegralApproximation`). If the fibres at `s` of their Harder–Narasimhan filtrations,
divided by `q k`, tend to a filtration `y`, then the limit fibre for `z` is the class of the
constant sequence `y`: the rescaled fibres represent both points. -/
theorem limitFibre_hnFiltration_of_tendsto {w R : ι → _} {y}
    (model : ∀ v, IsIntegralApproximation (scale M.Filtration) (toUltralimit (z v)) (w v) (R v))
    (fibres : Tendsto (fun k => (q k)⁻¹ • (harderNarasimhanFiltration ν (w · k)).fibre s)
      (hyperfilter ℕ) (𝓝 y)) : (hnFiltration ν z).limitFibre s = toUltralimit y :=
  (isIntegralApproximation_limitFibre ν s model).represents.unique
    (represents_toUltralimit_iff_tendsto.2 fibres) fun _ => rfl

section Integer

variable {z} {R : ι → ℕ} (hz : ∀ v, (z v).HasIntegerJumps (R v))
include hz

/-- **Integer weights.** For integer weights there are two filtrations: the usual filtration by
slopes (`harderNarasimhanFiltration`), and the one for real weights (`hnFiltration`), a rescaled
limit of the former over growing multiples of the weights. They have the same fibre at `s`.

Example: put the jump `1` on three distinct lines of `K²` at `0, 1, ∞`. The sections that may have a
simple pole at these points, with residue in the given line, form the bundle `O(2) ⊕ O(1)`. The
fibre at `s` has the jump `2` on the line `L s` and `1` on the quotient, where `L` is the Möbius map
`ℙ¹ → ℙ(K²)` through the three lines. For the weights times `q = p ^ j` the bundle is the pull-back
`O(2 q) ⊕ O(q)` along Frobenius, so after division by `q` the jumps are again `2` and `1`. -/
theorem fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration :
    (hnFiltration ν z).fibre s = (harderNarasimhanFiltration ν z).fibre s := by
  -- The multiples `q k • z` are an integral approximation: divided by `q k` they are `z`.
  have model (v) : IsIntegralApproximation (scale M.Filtration) (toUltralimit (z v)) (q · • z v)
      (p ^ ·.factorial * R v) :=
    { hasIntegerJumps k := mod_cast (hz v).natCast_smul (p ^ k.factorial)
      represents := represents_toUltralimit_iff_tendsto.2 (by simp [scale, NeZero.ne p]) }
  -- For large `k` they are the pull-backs along the `q k`-th power, which fixes `s` and the marked
  -- points. So their fibres, divided by `q k`, are the fibre `y` for `z`.
  let y := (harderNarasimhanFiltration ν z).fibre s
  have constant : ∀ᶠ k in atTop,
      (q k)⁻¹ • (harderNarasimhanFiltration ν (q k • z ·)).fibre s = y := by
    filter_upwards [eventually_hasFibres_pow_factorial ν s] with k ⟨cover, fixed⟩
    simpa [y, inv_smul_eq_iff₀, fixed, NeZero.ne p] using!
      fibre_harderNarasimhanFiltration_naturality hz s 1 cover
  have limit : (hnFiltration ν z).limitFibre s = toUltralimit y :=
    limitFibre_hnFiltration_of_tendsto ν s model
      (tendsto_nhds_of_eventually_eq (Nat.hyperfilter_le_atTop constant))
  exact fibre_eq_of_limitFibre_eq limit

/-- For weights with integer jumps in `[-R v, R v]` the fibres have integer jumps, at most the sum
of the `R v` in size. -/
theorem hasIntegerJumps_fibre_hnFiltration :
    ((hnFiltration ν z).fibre s).HasIntegerJumps (∑ v, R v) :=
  fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s hz ▸
    hasIntegerJumps_fibre_harderNarasimhanFiltration hz s

end Integer

/-! ### The fibres converge -/

/-- The limit fibre of `h = hnFiltration ν z` at `s` is the class of the constant sequence `h(s)`.
That is, for integer weights `z_k` with `z_k / q k → z`, where `q k = p ^ k!`, the fibres at `s` of
their Harder–Narasimhan filtrations, divided by `q k`, tend to `h(s)` among the filtrations of `W`,
along the ultrafilter on `k` (`isIntegralApproximation_limitFibre`). -/
theorem limitFibre_hnFiltration :
    (hnFiltration ν z).limitFibre s = toUltralimit ((hnFiltration ν z).fibre s) := by
  -- The weights `w · k` of an integral approximation, divided by `q k`, tend to `z`.
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  have weights : Tendsto (fun k v => (q k)⁻¹ • w v k) (hyperfilter ℕ) (𝓝 z) :=
    tendsto_pi_nhds.2 fun v => represents_toUltralimit_iff_tendsto.1 (model v).represents
  -- For large `k` its fibres, divided by `q k`, are the fibres for these quotients.
  have fibres : ∀ᶠ k in atTop,
      (hnFiltration ν ((q k)⁻¹ • w · k)).fibre s =
        (q k)⁻¹ • (harderNarasimhanFiltration ν (w · k)).fibre s := by
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s] with k scaled
    rw [scaled, fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s fun v =>
      (model v).hasIntegerJumps k]
  refine limitFibre_hnFiltration_of_tendsto ν s model ?_
  exact ((((continuous_hnFiltration ν).fibre s).tendsto z).comp weights).congr'
    (Nat.hyperfilter_le_atTop fibres)

/-- **All fibres have the norm of the filtration**, also those at marked points. -/
theorem norm_fibre_hnFiltration : ‖(hnFiltration ν z).fibre s‖ = ‖hnFiltration ν z‖ := by
  rw [← (isConeEmbedding_toUltralimit _).norm_map, ← limitFibre_hnFiltration, norm_limitFibre]

/-- The inner product of a limit bundle filtration with the Harder–Narasimhan filtration is at most
the inner product of their fibres at any point. -/
theorem inner_hnFiltration_le_inner_fibre (ξ : LimitBundleFiltration M.Filtration) :
    ⟪ξ, hnFiltration ν z⟫ ≤ ⟪ξ.fibre s, (hnFiltration ν z).fibre s⟫ :=
  ξ.inner_le_inner_fibre (limitFibre_hnFiltration ν z s)

/-! ### Order and sections

The step `a` of a filtration consists of the vectors of weight at least `a`, so steps decrease. A
section of `O(e) ⊗ W` is a polynomial of degree at most `e` with coefficients in `W`. Its `j`-th
Taylor coefficient at `∞` is the coefficient of degree `e - j`, so its value there is the one of
degree `e`. For a space `A` of sections, `A.valuesAt s` is the subspace of `W` formed by
their values at `s`. -/

-- The fibre at `s` of the Harder–Narasimhan filtration for given weights at the marked points `ν`.
local notation "h" z:max => LimitBundleFiltration.fibre (hnFiltration ν z) s

variable {z z'} in
/-- The fibres are monotone in the weights, for the order of filtrations step by step. -/
theorem fibre_hnFiltration_mono (le : ∀ v, z v ≤ z' v) : h z ≤ h z' := by
  -- For a pair of weights, `h (z ⊓ z') ≤ h z'` is a closed law that survives division by `q k`.
  suffices meet : ∀ w : ι ⊕ ι → M.Filtration,
      (h fun v => w (.inl v) ⊓ w (.inr v)) ≤ h fun v => w (.inr v) by
    simpa [inf_eq_left.2 (le _)] using meet (Sum.elim z z')
  intro w
  induction w using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    have meet (v) := (jumps (.inl v)).inf (jumps (.inr v))
    have right (v) := jumps (.inr v)
    rw [fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s meet,
      fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s right]
    exact fibre_harderNarasimhanFiltration_mono meet s right fun _ => inf_le_right
  | scale =>
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s] with k scaled w le
    simpa only [← RealFiltration.smul_inf, scaled] using smul_le_smul_of_le _ le
  | closed => exact isClosed_le (by fun_prop) (by fun_prop)

/-- **Values of sections lie in the Harder–Narasimhan filtration.** Place filtrations `z v` of `W`
at points `ν v` of `ℙ¹`, and fix real numbers `r v`. Take the `W`-valued polynomials of degree at
most `e` (with `e + 1` coefficients) whose `j`-th Taylor coefficient at `ν v` lies in the step
`r v - j` of `z v`, for all `v` and `j` (`parabolicSections`). Their values at any point `s`
(`valuesAt`) lie in the step `∑ r v - e` of the fibre at `s`. -/
theorem map_parabolicSections_le_step_fibre_hnFiltration (r : ι → ℝ) (e : ℕ) :
    (parabolicSections ν z r (e + 1)).valuesAt s ≤ (h z).step (∑ v, r v - e) := by
  -- The claim is closed, so `h z` may be replaced by the fibres for `z` cut off at `± R`.
  have fibres : Tendsto (fun R : ℕ => h fun v => (z v).truncate R) atTop (𝓝 (h z)) :=
    (((continuous_hnFiltration _).fibre _).tendsto z).comp <|
      tendsto_pi_nhds.2 fun v => (z v).tendsto_truncate
  refine (isClosed_setOf_le_step _ _).mem_of_tendsto fibres ?_
  filter_upwards [eventually_all.2 fun v => tendsto_natCast_atTop_atTop.eventually_ge_atTop (r v)]
    with R large
  -- Move the `r v` to `R`, cut off at `± R` and round down. These integer weights `w` keep all the
  -- sections.
  have bounded (v) : (((z v).shift (R - r v)).truncate R).IsBounded R := isBounded_truncate _ _
  choose w jumps step_eq _ using fun v => (bounded v).exists_rounding (↑) (by simp)
  have step_le (v) (j : ℕ) : (z v).step (r v - j) ≤ (w v).step (R - j) := by
    -- The right side is the left side, or `⊤` if `R - j ≤ -R`.
    simp only [step_eq, step_truncate, step_shift]
    split_ifs <;> simp_all
  have weight_le (v) : w v ≤ ((z v).truncate R).shift (R - r v) := fun a => by
    -- Before rounding, the left step is `⊥` for `a > R`, and the right step is `⊤` for `a ≤ -r v`.
    -- They agree in between, since `r v ≤ R`.
    grw [step_eq, antitone_step _ (Int.le_ceil a)]
    simp only [step_truncate, step_shift]
    grind [le_top, bot_le, NNReal.coe_natCast]
  calc _ ≤ (parabolicSections ν w (fun _ => R) (e + 1)).valuesAt s :=
        ValuedModule.Sub.map_mono _ (parabolicSections_mono step_le)
    _ ≤ (h w).step ((∑ _ : ι, R : ℕ) - e) := by
        rw [fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s jumps,
          step_fibre_harderNarasimhanFiltration jumps]
        exact Subbundle.valuesAt_le_fibre le_rfl
    _ ≤ (h fun v => ((z v).truncate R).shift (R - r v)).step ((∑ _ : ι, R : ℕ) - e) :=
        fibre_hnFiltration_mono ν s weight_le _
    _ = (h fun v => (z v).truncate R).step (∑ v, r v - e) := by
        -- The fibre moves by the sum of the `R - r v`.
        simp [fibre_hnFiltration_shift, step_shift]

open MvPolynomial (polar) in
variable {ν z s} in
/-- **Griffiths transversality**, in the form for sections: a derivative lowers the step of the
Harder–Narasimhan filtration by at most `N - 1`, as for a connection with simple poles at the `N`
finite marked points and at `∞`.

Let `s` not be a marked point. Take a section of degree at most `n = e + k + j` whose `i`-th
Taylor coefficient (`moduleJet`) at each `ν v` lies in the step `r v - i` of `z v`, and which
vanishes to the order `j` at `s`. Then its coefficient of order `k + j` at `s` lies in the step
`∑ r v - k N - e` of the fibre at `s`.

For `j = 0` and `k = 1` the value lies in the step `a = ∑ r v - (e + 1)` and the derivative in the
step `a - (N - 1)`: differentiating lowers the degree by one, and the order of vanishing at each
finite point by at most one. In the example of three lines at `0, 1, ∞` one has `N = 2`; a section
of degree `1` that spans `L` has its values in the step `2`, and its derivative lies in the step
`1`. -/
theorem jet_mem_step_fibre_hnFiltration (off : s ∉ Set.range ν) {r : ι → ℝ} {e j k n : ℕ} {x}
    (degree : e + k + j = n) (hx : x ∈ parabolicSections ν z r (n + 1))
    (vanish : ∀ i < j, moduleJet s x i = 0) :
    moduleJet s x (k + j) ∈
      ((h z).step (∑ v, r v - k * {v | ν v ≠ .infty}.ncard - e)).toSubmodule := by
  -- Divide by the zero at `s`.
  classical
  subst degree
  let A := parabolicSections ν z r (e + k + 1)
  obtain ⟨y, hy, shift⟩ : ∃ y ∈ A, ∀ i, moduleJet s x (i + j) = moduleJet s y i :=
    (isSaturatedAt_parabolicSections off).exists_moduleJet_add_eq hx vanish
  -- The jet is the value of the `k`-th polar `D` along the direction of the chart of `s`. Let `T`
  -- be the matrix of `D`.
  let D := polar (frame s · 0) k
  let T := formMatrix D (e + k + 1) (e + 1)
  have value : jetRow s (e + 1) 0 * T = jetRow s (e + k + 1) k := by
    have taylor (F) : (localExpansion s (D F)).coeff 0 = (localExpansion s F).coeff k :=
      (coeff_zero_localExpansion s).trans (MvPolynomial.aeval_polar _)
    exact (formRows_mul_formMatrix _ fun _ => .polar).trans (Matrix.ext fun _ _ => taylor _)
  -- It lowers the degree by `k`, and the orders of vanishing by `k` at the finite marked points.
  let loss (v) := if ν v ≠ .infty then k else 0
  have order (v) (i : ℕ) (F) :
      localParameter (ν v) ^ (i - loss v) ∣ D (localParameter (ν v) ^ i * F) := by
    by_cases infinite : ν v = .infty
    · -- Here `s ≠ ∞`, so the polar commutes with the local parameter.
      have ne : s ≠ .infty := fun eq => off ⟨v, infinite.trans eq.symm⟩
      simp [D, loss, infinite, polar_localParameter_infty_pow_mul ne]
    · simpa [loss, infinite] using MvPolynomial.pow_sub_dvd_polar i
  -- So at each marked point it lowers the level from `r v` to `r v - loss v`.
  have level (v) : ((jetFiltration (ν v) _ (z v)).step (r v)).map T ≤
      (jetFiltration (ν v) _ (z v)).step (r v - loss v) := by
    refine map_formMatrix_step_jetFiltration_le (f := (· - loss v)) (fun _ => .polar)
      (fun i F => ?order) fun i => antitone_step _ ?steps
    case order => simpa using map_dvd (localExpansion (ν v)) (order v i F)
    case steps => grw [sub_sub, ← Nat.cast_add, ← le_add_tsub]
  let B := parabolicSections ν z (fun v => r v - loss v) (e + 1)
  have lowers : A.map T ≤ B :=
    le_iInf fun v => (ValuedModule.Sub.map_mono _ (iInf_le _ v)).trans (level v)
  -- The values of these sections lie in the required step.
  have jets := calc A.map (jetRow s (e + k + 1) k)
    _ = (A.map T).valuesAt s := by rw [← value, ← ValuedModule.Sub.map_map]
    _ ≤ B.valuesAt s := ValuedModule.Sub.map_mono _ lowers
    _ ≤ (h z).step (∑ v, (r v - loss v) - e) := map_parabolicSections_le_step_fibre_hnFiltration ..
    _ = (h z).step (∑ v, r v - k * {v | ν v ≠ .infty}.ncard - e) := by
        simp [loss, Finset.sum_ite, Set.ncard_eq_toFinset_card', mul_comm]
  rw [shift k]
  exact ValuedModule.Sub.map_le_iff_forall_onTuples_mem.1 jets y hy

end ParabolicBundle

