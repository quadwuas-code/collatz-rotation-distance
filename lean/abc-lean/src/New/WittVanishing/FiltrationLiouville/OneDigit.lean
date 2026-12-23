import New.WittVanishing.JetDuality.Main
import New.WittVanishing.FiltrationLiouville.ReductionWithNoise

/-!
# One digit is often negative

This file supplies the hypothesis `HasStandardDigit` of jet duality in step 8, for use in
`ModPrimes`. Jet duality holds on a region of values of the digit filtrations that has positive
probability, and to find it `JetDuality.Cell` needs residues whose lowest digit is well below its
mean. A filtration `w` is read as a random variable: its step at `a` is the event `{w ≥ a}` and
dimension is probability, so `relVal ⊤ (w.step (-c))` is `ℙ(w < -c)` and the mean of `w ⊓ 0` is
`-𝔼 w⁻`, for the negative part `w⁻`. Let `w` be the filtration modulo the prime `p` of a stage
(glossary in `Main`) that weighs one base-`p` digit of a uniform residue by the band; it has mean
zero. Main result (`eventually_hasStandardDigit`): at almost all stages `w` has variance one and
`ℙ(w < -1 / 2 ^ 27) ≥ 2 ^ (-46)`.

The digit point `T` over `F` of one digit of a small random integer stands for the family of the `w`
(`ReducesWithNoise`, which keeps distances and truncations), and `T` has thin tails
(`HasFullNorm.dist_truncate_le`). So the truncation `w'` of `w` at `± 2 ^ 20` is within `1 / 2` of
`w`, and `1 / 2 ≤ ⟪w', w⟫ ≤ 2 ^ 21 𝔼 w⁻` by Hölder's inequality. As in the Paley–Zygmund inequality,
`𝔼 w⁻ ≤ 1 / 2 ^ 27 + √η` for the probability `η` above. Hence
`√η ≥ 1 / 2 ^ 22 - 1 / 2 ^ 27 ≥ 1 / 2 ^ 23`.
-/

open NumberField Discrete CatZeroCone RealFiltration MetricLattice
  CompleteMetricLattice ModP FiltrationCone DigitHeight.DigitWeight
open scoped NNReal RealInnerProductSpace

/-- **An inequality of Paley–Zygmund type.** In a lattice of mass one let `η` be the probability
that the random variable `s` is below `-c ≤ 0`. Then the mean of `s` is at least `-c - √η ‖s‖`, by
the Cauchy–Schwarz inequality on this event. Classically, `s = -Z` for `Z ≥ 0` and `c = θ 𝔼 Z`,
`0 ≤ θ ≤ 1`, give `ℙ(Z > θ 𝔼 Z) ≥ (1 - θ)² (𝔼 Z)² / 𝔼 Z²`. -/
theorem RealFiltration.neg_le_mean_add {L : Type*} [CompleteMetricLattice L]
    (unit : val (⊤ : L) = 1) (s : RealFiltration L) {c : ℝ} (hc : 0 ≤ c) :
    -c ≤ s.mean + √(relVal ⊤ (s.step (-c))) * ‖s‖ := by
  set S := s.step (-c)
  calc -c ≤ -c * val S := by grw [neg_mul, val_le_val_top, unit, mul_one]
    _ ≤ ⟪indicator S, s⟫ := mul_val_le_inner_indicator le_rfl
    _ ≤ ⟪indicator ⊤, s⟫ + √(relVal ⊤ S) * ‖s‖ := inner_le_inner_add_of_dist_le
        (by simp [dist_indicator_indicator, relVal_eq_dist, dist_comm]) _
    _ = _ := by rw [inner_indicator_top]

/-- Let `w` have mean zero and variance one, and lie within `1 / 2` of its truncation at `± 2 ^ 20`.
Then `w` is below `-1 / 2 ^ 27` with probability (`relVal ⊤` of the step there) at least
`2 ^ (-46)`. The head of the file explains the constants. -/
theorem RealFiltration.le_relVal_step_of_dist_truncate_le {L : Type*} [CompleteMetricLattice L]
    (top_eq : val (⊤ : L) = 1) {w : RealFiltration L} (centred : w.mean = 0) (unit : ‖w‖ = 1)
    (near : dist w (w.truncate (2 ^ 20)) ≤ 2⁻¹) :
    (2 ^ 46)⁻¹ ≤ relVal ⊤ (w.step (-(1 / 2 ^ 27))) := by
  -- The mean of the negative part `w⁻ = -(w ⊓ 0)` is small if low values are rare.
  set η := relVal ⊤ (w.step (-(1 / 2 ^ 27)))
  have spread : -(1 / 2 ^ 27) ≤ (w ⊓ 0).mean + √η := by
    -- Below `0` the steps of `w ⊓ 0` are those of `w`, and `‖w ⊓ 0‖ ≤ ‖w‖ = 1`.
    grw [neg_le_mean_add top_eq (w ⊓ 0) (by positivity), norm_inf_le]
    simp [η, unit, step_inf, step_zero]
  -- It is also large. The truncation `w'` is near `w`, so `1 / 2 ≤ ⟪w', w⟫`.
  set w' := w.truncate (2 ^ 20)
  have correlated := calc (1 : ℝ)
    _ = ⟪w, w⟫ := by rw [inner_self, unit, one_pow]
    _ ≤ ⟪w', w⟫ + 2⁻¹ * ‖w‖ := inner_le_inner_add_of_dist_le ((dist_comm ..).trans_le near) w
    _ = ⟪w', w⟫ + 2⁻¹ := by rw [unit, mul_one]
  -- By Hölder's inequality `⟪w', w⟫ ≤ 2 ^ 20 (𝔼 w⁺ + 𝔼 w⁻)`, and `𝔼 w⁺ = 𝔼 w⁻` as `𝔼 w = 0`.
  have hölder : ⟪w', w⟫ ≤ 2 ^ 20 * (relVal w 0 + relVal 0 w) := by
    simpa [CatZeroCone.inner_zero_right] using! (w.isBounded_truncate _).inner_sub_inner_le w 0
  have positive : relVal w 0 = -(w ⊓ 0).mean := by simp [relVal, val_eq_mean, centred]
  have negative : relVal 0 w = -(w ⊓ 0).mean := by simp [relVal, val_eq_mean, mean_zero, inf_comm]
  -- So `1 / 2 ^ 22 ≤ 𝔼 w⁻ ≤ 1 / 2 ^ 27 + √η`.
  have root : (2 ^ 23)⁻¹ ≤ √η := by linarith [spread, correlated, hölder, positive, negative]
  linarith [(Real.le_sqrt' (by positivity)).1 root]

variable {F : Type} [Field F] [NumberField F] {n : ℕ} {S : DigitHeight.HeightScales F n}

/-- Let `T` be the digit point over `F` of the lowest digit, in base a large prime, of a
digit-uniform random integer `G` (`DigitUniformTuple`). Read as a random variable of variance one,
`T` has thin tails: cutting its values at `± 2 ^ 20` moves it by less than `1 / 2` in `L²`. -/
theorem DigitHeight.HeightScales.DigitUniformTuple.dist_truncate_lt (G : S.DigitUniformTuple Unit) :
    letI T := G.point fun _ => low n 1
    dist T (T.truncate (2 ^ 20)) < 2⁻¹ :=
  calc _ ≤ 2 * (2 : ℝ≥0) * Real.exp (-8) :=
        -- The cut `2 ^ 20` exceeds `2 (2 ^ 18 + 5 + 2 · 8)`.
        (G.hasFullNorm_weight _).dist_truncate_le (fun _ => low_le_smul_window) 8 (by norm_num)
    _ < 2⁻¹ := by
        grw [Real.exp_neg, ← Real.add_one_le_exp]
        norm_num

variable (S) in
/-- **One digit is often negative.** At almost all stages the filtration `w` that weighs a uniform
digit by the band has variance one, and it is below `-1 / 2 ^ 27` with probability at least
`2 ^ (-46)`. This is `HasStandardDigit` for the standard deviation `1`. -/
theorem DigitHeight.HeightScales.eventually_hasStandardDigit :
    ∀ᶠ k in stageUltrafilter F, (S.spectralMeasure k).HasStandardDigit band 1 := by
  -- The point `T` of one digit of a small integer reduces with noise to the filtrations `ξ k` of a
  -- uniform digit. So these inherit its thin tails, and are often negative.
  obtain ⟨G, -⟩ := S.exists_independent Unit (DependsOnFinite.const ())
  let A (_ : Unit) := low n 1
  let T := G.point A
  let E (k) := G.noise.uniformModel k
  let ξ (k) := S.digitFiltrationModP k (A ·) (E k)
  have le (α) : A α ≤ (S.U : ℝ≥0) • low n n := low_le_smul (mod_cast S.U_pos)
  have reduces : G.ReducesWithNoise ξ T := by
    -- This is `reducesWithNoise_point` for the identity map.
    simpa [Stage.linearMap] using! G.reducesWithNoise_point (g := .id) (det := by simp) le
  -- Reduction keeps joins and meets with constants, hence truncations, and it keeps distances.
  have truncated : G.ReducesWithNoise (fun k => (ξ k).truncate (2 ^ 20)) (T.truncate (2 ^ 20)) :=
    (reduces.inf (.const _)).sup (.const _)
  have tails : ∀ᶠ k in stageUltrafilter F, dist (ξ k) ((ξ k).truncate (2 ^ 20)) ≤ 2⁻¹ :=
    (reduces.tendsto_dist truncated).eventually_le_const G.dist_truncate_lt
  filter_upwards [tails, S.eventually_norm_sum_eq (isCompactlySupported A),
    eventually_le_depth F 1] with k near norm_eq deep
  -- At such a stage `ξ k` also has mean zero and variance one, so it is often negative.
  set σ := S.spectralMeasure k
  have hE : Uniform (E k) := G.noise.uniform_uniformModel k
  have centred : (ξ k).mean = 0 :=
    ((S.digitFiltrationModP k (A ·)).dependsOnVar hE).mean_eq_zero hE.dependsOnFinite
  have unit := calc ‖ξ k‖
    _ = profileNorm fun α => (A α : DigitProfile) := by simpa [ξ] using norm_eq
    _ = 1 := by simp [profileInner, A, logInner_low S.depth_pos]
  have negative : (2 ^ 46)⁻¹ ≤ relVal ⊤ ((ξ k).step (-(1 / 2 ^ 27))) :=
    le_relVal_step_of_dist_truncate_le (RankModule.val_top_unit _) centred unit near
  -- Only the lowest digit has a weight, so `ξ k` is a value of the family `y` of one digit.
  let y := σ.filtration 1 (.onAllDigits band)
  have digit := calc ξ k
    _ = σ.filtration k.1 (.onLowDigits 1 band) (E k · ()) :=
        (σ.piFiltration_eq_filtration () (by simp) hE).trans (by simp [A, coe_low S.depth_pos])
    _ = y (ZMod.cast ∘ (E k · ())) := σ.filtration_onLowDigits_apply deep _ (hE.apply _)
  -- All values of `y` are permutations of one filtration. So they have the norm of `y`, and their
  -- steps have the same dimensions.
  have moved (Z c) : relVal ⊤ ((ξ k).step c) = relVal ⊤ ((y Z).step c) := by
    simp [digit, relVal, CenteredFamily.toFun, GaussianModel.dim_step_smul]
  exact
    { norm_eq := by simpa [digit] using unit
      le_relVal Z := negative.trans_eq (moved Z _) }
