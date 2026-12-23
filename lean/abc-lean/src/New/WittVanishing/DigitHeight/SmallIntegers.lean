import New.WittVanishing.DigitHeight.DigitUniformTuple
import New.WittVanishing.DigitHeight.OneMoreDigit

/-!
# Small integers have small height

This is the main file of the folder `DigitHeight` (reading order in `DivisorPairing`), the first
half of step 6(b) (Lift) of the overview. Small integers play the constants of a function field,
which have height zero; `FractionHeight` interpolates from them to fractions. Let `S` be the setting
`HeightScales`, with `U ≪ J` and `J` the unit of the height `ht`. For a digit-uniform tuple `E` the
point `E.point A` is the digit point `S.digitPoint` that weighs the digit `l` of the entry `α` by a
number `A α l` times the function `μ` on `(1 / 2, 3 / 2]`, the band (`DigitUniformTuple`). Main
result (`hasNegligibleHeight_point`): for at most `U` entries, weights at most `U` and rational
integers of absolute value at most `exp (U³)` (`logHouseBall ⊥ U³`, where `⊥` is `ℤ`) the height is
at most `J / U ^ 24`.

The parameter `μ`. By step 5 (`ModP.SpectralMeasure.Defs`) the entropy `log p` of one base-`p` digit
of a uniform residue is spread over an interval of ratio `p` with the measure `dμ / μ`, and any
weight function of `μ` gives a filtration. A small `V` is not expanded in digits: the digit `l`
stands for characters `χ` of order `p ^ (l + 1)`, and weight one on whole digits records the `χ(V)`
(`Lift.DigitPoint.DigitFiltration`). The weight one on `j` digits over `(l, 3 l]` has the squared
norm `j log 3`, that of a uniform residue modulo `3 ^ j`. For `V` uniform in `{0, 1, 2}` and `j = 1`
the digit point is the information point of `V`, of height zero. Here `V` ranges over a far larger
box, whose entropy these weights cannot hold, so the height needs a proof.

For the weight one on `j` digits over `(l, 3 l]` and `V` of full norm the height is at most
`4 ^ j J / U ^ 32 ≤ J / U ^ 29` (`OneMoreDigit`). The indicator of `(l, 3 / 2]` is the part above
the value one of the sum of those of `(1 / 2, 3 / 2]` and `(l, 3 l]`, and taking this part does not
raise the height (`lipschitzHeight_coneAdd_le_of_cut`). The band is
`1_(1/2, 3/2] / 2 + ∫ 1_(l, 3/2] dl`
with `1 / 2 < l < 3 / 2`. As the height is subadditive, homogeneous and Lipschitz, this gives
`J / U ^ 28` for one integer (`ht_point_low_le_of_small`); `U` entries of weight `U` cost two more
powers of `U`.
-/

open NumberField Discrete CatZeroCone Finset DigitHeight.DigitWeight MeasureTheory
  ParabolicBundle FiltrationCone Subring ModP
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F σ : Type} [Field F] [NumberField F] [Fintype σ] {n j : ℕ}
  (S : HeightScales F n)

/-- **Windows of ratio three have small height**; this is `OneMoreDigit` in the scales `U ≪ J`. Let
`V` be a random rational integer of absolute value at most `exp (4 U³)`, which leaves room for added
noise. Filter by its `j ≤ n` low digits in a large prime base, with the weight one where the
parameter `μ` of a digit lies in `(l, 3 l]`, `1 / 2 ≤ l ≤ 3 / 2`. If this filtration (the *digit
point*) is as long as the weight (`HasFullNorm`), its height is at most `J / U ^ 29`. -/
theorem ht_digitPoint_window_le {l : ℝ} (hl : l ∈ Set.Icc 2⁻¹ (3 / 2)) (hj : j ≤ n)
    {V : SampleSpace → Unit → 𝓞 F} (full : S.HasFullNorm (fun _ => .window j l (3 * l)) V)
    (small : ∀ ω, V ω () ∈ logHouseBall ⊥ (4 * S.U ^ 3)) :
    S.ht (S.digitPoint (fun _ => .window j l (3 * l)) V) ≤ S.J / S.U ^ 29 := by
  lift l to ℝ≥0 using hl.1.trans' (by norm_num)
  choose k k_le eq using fun ω => exists_intCast_eq (small ω)
  obtain rfl : V = algebraMap ℤ (Unit → 𝓞 F) ∘ k := funext₂ fun ω _ => (eq ω).symm
  -- The integers are at most `exp (U³) ^ 4 ≤ sideRatio ^ 4`, as `OneMoreDigit` asks.
  have short (ω) : |k ω| ≤ (S.sideRatio ^ 4 : ℕ) := by
    rify
    grw [k_le, ← S.exp_le_sideRatio, ← Real.exp_nat_mul, Nat.cast_ofNat]
  -- The error of one digit is `J / U ^ 32`, and `4 ^ j ≤ W ≤ U`.
  calc _ ≤ 4 ^ j * (S.J / S.U ^ 32) :=
        ht_digitPoint_window_le_pow hl hj (fun ω _ => by simpa using short ω) full
    _ ≤ S.W * (S.J / S.U ^ 32) := by
        have J_pos := S.J_pos
        grw [pow_le_pow_right₀ (by norm_num) hj, S.pow_le_W S.scales.le_monomial]
    _ ≤ S.J / S.U ^ 29 := S.scales.le_monomial

open DigitProfile in
/-- **Windows that end at `3 / 2` have small height**; they are the superlevel sets of the band. Let
`X` be a digit-uniform random rational integer of absolute value at most `exp (U³)`. Filter by its
`j ≤ n` low digits, with the weight one where the parameter `μ` of a digit lies in `(l, 3 / 2]`,
`1 / 2 ≤ l ≤ 3 / 2`. This filtration (`digitPoint`) has height at most `2 J / U ^ 29`. -/
theorem ht_digitPoint_window_three_halves_le {l : ℝ} (hl : l ∈ Set.Icc 2⁻¹ (3 / 2)) (hj : j ≤ n)
    (X : S.DigitUniformTuple Unit) (small : ∀ ω, X ω () ∈ logHouseBall ⊥ (S.U ^ 3)) :
    S.ht (S.digitPoint (fun _ => .window j l (3 / 2)) X) ≤ 2 * (S.J / S.U ^ 29) := by
  -- The interval is where the windows `(1 / 2, 3 / 2]` and `(l, 3 l]` overlap: it is the part of
  -- their sum above the level one. Read this sum at `X + T`, for an independent small integer `T`.
  obtain ⟨T, indep, noise, T_small⟩ := S.exists_independent Unit X.dependsOnFinite
  have small_sum (ω) : X ω () + T ω () ∈ logHouseBall ⊥ (4 * S.U ^ 3) :=
    logHouseBall_mono _ S.scales.le_monomial <| add_mem_logHouseBall (small ω)
      (logHouseBall_mono _ S.scales.le_monomial (T_small ω _))
  let w (lo hi : ℝ) : Unit → DigitProfile := fun _ => window j lo hi
  have inside {lo hi hi'} (left : 2⁻¹ ≤ lo) (right : hi ≤ hi') (k) :
      (w lo hi k).IsSupportedIn (window n 2⁻¹ hi') := (isSupportedIn_window ..).mono hj left right
  have end_mem : 3 * l ∈ Set.Icc (3 / 2) (9 / 2) := ⟨by linarith [hl.1], by linarith [hl.2]⟩
  -- The weights `a` at `X`, `b` at `T` and `b + a` at `X + T` lie in windows of full norm.
  let a := w l (3 / 2)
  let b := w 2⁻¹ (3 * l)
  have full_X : S.HasFullNorm a X := X.hasFullNorm.of_isSupportedIn (inside hl.1 le_rfl)
  have full_T : S.HasFullNorm b T := noise.of_isSupportedIn (inside le_rfl end_mem.2)
  have noisy : S.HasFullNorm (fun _ => window n 2⁻¹ (9 / 2)) (⇑X + ⇑T) :=
    add_comm (⇑T) X ▸ noise.add_of_independent indep
  have both : S.HasFullNorm (b + a) (X + T) := noisy.of_isSupportedIn fun k =>
    (inside le_rfl end_mem.2 k).add (inside hl.1 (by norm_num) k)
  have level (k) : b k = (b k + a k) ⊓ (1 : ℝ≥0) • 1 := window_eq_add_inf hl.1 end_mem.1
  calc S.ht (S.digitPoint a X)
    _ = S.ht (condProj X (S.digitPoint b T ∔ S.digitPoint a X)) := by
        -- The projection to the functions of `X` drops the point of `T`.
        rw [indep.condProj_coneAdd_eq_right dependsOnVar_digitPoint dependsOnVar_digitPoint]
    _ ≤ S.ht (S.digitPoint b T ∔ S.digitPoint a X) := lipschitzHeight_condProj_le _
    _ ≤ S.ht (S.digitPoint (b + a) (X + T)) :=
        full_X.lipschitzHeight_coneAdd_le_of_cut full_T both level indep.symm
    _ ≤ 2 * (S.J / S.U ^ 29) := by
        -- The sum consists of two windows of ratio `3`.
        have periods : b + a = w 2⁻¹ (3 * 2⁻¹) + w l (3 * l) :=
          funext fun _ => window_add_window hl.1 hl.2 end_mem.1
        rw [periods] at both ⊢
        grw [both.digitPoint_add, ht, lipschitzHeight_coneAdd_le, two_mul]
        exact add_le_add
          (S.ht_digitPoint_window_le (by norm_num) hj (both.of_le (by simp [w])) small_sum)
          (S.ht_digitPoint_window_le hl hj (both.of_le (by simp [w])) small_sum)

open DigitProfile in
/-- The superlevel set `{μ > t}` meets the band `(1 / 2, 3 / 2]` in `(l, 3 / 2]`, for the point `l`
of `[1 / 2, 3 / 2]` nearest to `t`. Here `ramp 2 μ = min μ⁺ 2`, which is `μ` on the band. -/
theorem indicator_lt_ramp_smul_window (t : ℝ≥0) :
    (Profile.indicator 1 {μ | t < Profile.ramp 2 μ} : Profile) • window j 2⁻¹ (3 / 2) =
      window j (max 2⁻¹ (min t (3 / 2))) (3 / 2) := by
  have on_band {μ : ℝ} (band : μ ∈ Set.Ioc 2⁻¹ (3 / 2)) : (Profile.ramp 2 μ : ℝ) = μ := by
    simp [Profile.ramp]
    grind
  -- On the band, `t < μ` if and only if `l < μ`.
  have meet (μ : ℝ) : μ ∈ Set.Ioc 2⁻¹ (3 / 2) ∧ t < Profile.ramp 2 μ ↔
      μ ∈ Set.Ioc (max 2⁻¹ (min (t : ℝ) (3 / 2))) (3 / 2) := by
    rw [← NNReal.coe_lt_coe]
    grind
  -- A product of indicators is the indicator of the intersection.
  ext d μ
  simp [window_apply, Set.indicator_apply, ← meet, ← ite_and, and_assoc, -Set.mem_Ioc]

open DigitProfile in
/-- **The low digits of one small integer have small height.** Let `X` be a digit-uniform random
rational integer of absolute value at most `exp (U³)`. Filter by its `j ≤ n` low digits, each
weighed by the band, the function `μ` on `(1 / 2, 3 / 2]` (this weight is `low n j`). The filtration
(`X.point`) has height at most `J / U ^ 28`. -/
theorem ht_point_low_le_of_small (hj : j ≤ n) (X : S.DigitUniformTuple Unit)
    (small : ∀ ω, X ω () ∈ logHouseBall ⊥ (S.U ^ 3)) :
    S.ht (X.point fun _ => low n j) ≤ S.J / S.U ^ 28 := by
  -- Put a weight `γ` on `j` digits over the band. The height `p γ` of the point is sublinear.
  let a (γ : MeasureTheory.Profile) := γ • fun _ : Unit => window j 2⁻¹ (3 / 2)
  let p (γ) := S.ht (S.digitPoint (a γ) X)
  have full (γ) : S.HasFullNorm (a γ) X :=
    X.hasFullNorm.of_isSupportedIn fun _ => isSupportedIn_smul_window hj γ
  have add (γ δ) : p (γ + δ) ≤ p γ + p δ := by
    have sum : S.HasFullNorm (a γ + a δ) X := add_smul γ δ (_ : Unit → DigitProfile) ▸ full _
    simpa only [p, a, add_smul, sum.digitPoint_add] using lipschitzHeight_coneAdd_le
  have smul (c : ℝ≥0) (γ) : p (c • γ) = c * p γ := by
    simp only [p, a, ht, smul_assoc, digitPoint_smul, lipschitzHeight_smul]
  have bounded (δ) (le : δ ≤ 1) := calc p δ
    _ ≤ S.Λ * ‖S.digitPoint (a δ) X‖ := by
        simpa [lipschitzHeight_zero, norm_def] using
          lipschitzHeight_le_add_dist (Λ := S.Λ) (y := (0 : S.toFiltrationCone)) (T := 0)
    _ ≤ S.Λ * profileNorm (a 1) := by
        have mono : a δ ≤ a 1 := smul_le_smul_of_nonneg_right le zero_le
        grw [S.norm_digitPoint_le (full δ).isCompactlySupported, profileNorm,
          profileInner_mono (full 1).isCompactlySupported mono mono]
  -- The superlevel sets of the parameter `μ` meet the band in the intervals `(l, 3 / 2]`.
  have level (t : ℝ≥0) : p (.indicator 1 {μ | t < Profile.ramp 2 μ}) ≤ 2 * (S.J / S.U ^ 29) := by
    have weight : a (.indicator 1 {μ | t < Profile.ramp 2 μ}) =
        fun _ => window j (max 2⁻¹ (min t (3 / 2))) (3 / 2) :=
      funext fun _ => indicator_lt_ramp_smul_window t
    simpa only [p, weight] using S.ht_digitPoint_window_three_halves_le (by norm_num) hj X small
  have ramp_le (μ) : Profile.ramp 2 μ ≤ (2 : ℕ) := by simp [Profile.ramp]
  calc S.ht (X.point fun _ => low n j)
    _ = p (.ramp 2) := by
        -- The band is the ramp `μ ↦ min μ⁺ 2` cut off to `(1 / 2, 3 / 2]`.
        simp only [p, DigitUniformTuple.point, coe_low hj, onLowDigits_band]
        rfl
    _ ≤ (2 : ℕ) * (2 * (S.J / S.U ^ 29)) :=
        -- The ramp is the integral over `0 < t < 2` of the indicators of its level sets.
        Profile.le_mul_of_superlevel add smul bounded ramp_le level
    _ ≤ S.J / S.U ^ 28 := S.scales.le_monomial

variable {S} in
/-- **Small integers have small height.** Let the digit-uniform tuple `E` have at most `U` entries,
with weights `A` at most `U` times the band on each digit (`IsModerate`). If the entries are
rational integers of absolute value at most `exp (U³)`, the point of `E` has height at most
`J / U ^ 24` and norm at most `U²`. Here `J` is the unit of all heights and `U` is large. -/
theorem hasNegligibleHeight_point {E : S.DigitUniformTuple σ} {A} (h : S.IsModerate A)
    (small : ∀ α ω, E ω α ∈ logHouseBall ⊥ (S.U ^ 3)) : HasNegligibleHeight (E.point A) := by
  classical
  refine ⟨?_, E.norm_point_le h⟩
  -- The height `p` is sublinear in the weights. So for a weight `a` on one entry it is at most
  -- `J / U ^ 28` times the weight `a 0 1` of the lowest digit at `μ = 1`, which is at most `U`.
  let p (A) := S.ht (E.point A)
  have zero : p 0 = 0 := by simp [p, E.point_zero, lipschitzHeight_zero]
  have add (A B) : p (A + B) ≤ p A + p B := by
    simpa only [p, E.point_add] using lipschitzHeight_coneAdd_le
  have lowest {j} (pos : 0 < j) (hj : j ≤ n) : (low n j).1 0 1 = 1 := by
    norm_num [coe_low hj, pos, ← NNReal.coe_inj, band_apply]
  have linear (α) (a : DigitWeight n) :
      p (Pi.single α a) ≤ a.1 0 1 * (S.J / S.U ^ 28) := by
    induction a using induction with
    | low j hj =>
      obtain rfl | pos := j.eq_zero_or_pos
      · simp [zero]
      · simpa [p, E.point_single, lowest pos hj] using
          S.ht_point_low_le_of_small hj _ (small α)
    | add a b ha hb =>
      grw [Pi.single_add, add, ha, hb]
      simp [add_mul]
    | smul t a ha =>
      simpa [p, Pi.single_smul, E.point_smul, lipschitzHeight_smul, mul_assoc] using
        mul_le_mul_of_nonneg_left ha t.coe_nonneg
  have J_pos := S.J_pos
  have entry (α) : p (Pi.single α (A α)) ≤ S.U * (S.J / S.U ^ 28) := by
    have le : (A α).1 0 1 ≤ S.U := by simpa [lowest S.depth_pos] using h.le α 0 1
    grw [linear, le, NNReal.coe_natCast]
  calc p A ≤ ∑ _α : σ, S.U * (S.J / S.U ^ 28) := by
        grw [← univ_sum_single A, le_sum_of_subadditive p zero.le add, entry]
    _ ≤ S.J / S.U ^ 24 := by
        grw [sum_const, card_univ, nsmul_eq_mul, h.card_le]
        exact S.scales.le_monomial

end DigitHeight.HeightScales

