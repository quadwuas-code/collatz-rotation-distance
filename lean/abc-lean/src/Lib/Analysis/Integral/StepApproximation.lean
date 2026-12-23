import Lib.Analysis.Integral.Profile
import Lib.Analysis.TensorPowerTrick

/-!
# Approximation of bounded measurable functions by step functions and by level sets

A profile (`Profile`) is a bounded measurable function `ℝ → ℝ≥0`. A profile `γ ≤ C` is nearly a
sum of thin layers over the sets `{γ > t}`, of total height `C`; this bounds sublinear functions of
`γ` that are bounded above on the profiles `≤ 1` (`Profile.le_mul_of_superlevel`). Replace `γ` on
each cell of a fine grid by a mean; by Lebesgue's differentiation theorem these step functions
converge almost everywhere. So a property preserved by sums, multiples and bounded limits holds for
all finite families of profiles once it holds for the indicators of intervals `(s, t]`
(`Profile.induction_on_Ioc`). The first result is used for a height bound in
`New.WittVanishing.DigitHeight.SmallIntegers`, the second in `New.Lift.FullNorm.Main` and
`New.Zeta.FixedPrime.Orbits`.
-/

open MeasureTheory Set NNReal Filter Topology Metric

namespace MeasureTheory.Profile

/-- **Layer cake bound.** Let `p` be subadditive, homogeneous, and bounded on the profiles with
values at most one. If `γ ≤ C` for a natural number `C`, and `p` is at most `x` at the indicators of
all sets `{γ > t}`, then `p γ ≤ C x`. -/
theorem le_mul_of_superlevel {p : Profile → ℝ} (add : ∀ γ δ, p (γ + δ) ≤ p γ + p δ)
    (smul : ∀ (c : ℝ≥0) γ, p (c • γ) = c * p γ) {K : ℝ} (bounded : ∀ δ ≤ 1, p δ ≤ K)
    {γ : Profile} {C : ℕ} (le : ∀ μ, γ μ ≤ C) {x : ℝ}
    (level : ∀ t : ℝ≥0, p (indicator 1 {μ | t < γ μ}) ≤ x) : p γ ≤ C * x := by
  -- Write `N γ = s + r`, where `s` is a sum of `C N` such indicators and `r ≤ 1`. So
  -- `N p γ ≤ N C x + K` for all `N > 0`.
  have zero : p 0 = 0 := by simpa using smul 0 0
  refine le_of_frequently_mul_le_add (c := K) tendsto_natCast_atTop_atTop
    ((eventually_gt_atTop 0).frequently.mono fun N pos => ?_)
  let s := ∑ i ∈ .range (C * N), indicator 1 {μ | ((i + 1) / N : ℝ≥0) < γ μ}
  -- The value of `s` is the number of `i` with `i + 1 < N γ`, all of which are below `C N`.
  have value (μ) : s μ = ⌈N * γ μ⌉₊ - 1 := by
    set y := ⌈N * γ μ⌉₊
    have few : y ≤ C * N := Nat.ceil_le.2 (by grw [le, Nat.cast_mul, mul_comm])
    have count : {i ∈ Finset.range (C * N) | i + 1 < y} = .range (y - 1) := by grind
    simpa [s, y, indicator_apply, div_lt_iff₀', pos, Nat.lt_ceil] using
      congr((Finset.card $count : ℝ≥0))
  let r := (N : ℝ≥0) • γ - s
  have split : (N : ℝ≥0) • γ = s + r := ext fun μ => .symm <| add_tsub_cancel_of_le <| by
    simpa [value] using (Nat.ceil_lt_add_one zero_le).le
  have rest : r ≤ 1 := fun μ => by
    simpa [r, value] using (Nat.le_ceil _).trans le_add_tsub
  calc N * p γ ≤ p s + p r := by grw [← add, ← split, smul, NNReal.coe_natCast]
    _ ≤ N * (C * x) + K := by
        grw [bounded r rest, Finset.le_sum_of_subadditive p zero.le add, level]
        simp [mul_comm C, mul_assoc]

/-- **Approximation by step functions.** Let a property of finite families of profiles hold for zero
and for the indicators of intervals `(s, t]` placed at one index. Let it be preserved by sums, by
nonnegative multiples and by limits of bounded sequences that converge almost everywhere. Then it
holds for all families. -/
theorem induction_on_Ioc {κ : Type} [Fintype κ] [DecidableEq κ] {P : (κ → Profile) → Prop}
    (zero : P 0) (interval : ∀ k s t, P (Pi.single k (indicator 1 (Ioc s t))))
    (add : ∀ γ δ, P γ → P δ → P (γ + δ)) (smul : ∀ (c : ℝ≥0) γ, P γ → P (c • γ))
    (limit : ∀ {γ} {δ : ℕ → κ → Profile} {C : ℝ≥0}, (∀ n, P (δ n)) →
      (∀ n, δ n ≤ C • 1) → γ ≤ C • 1 →
      (∀ᵐ μ, ∀ k, Tendsto (δ · k μ) atTop (𝓝 (γ k μ))) → P γ)
    (γ : κ → Profile) : P γ := by
  -- On the cell `((z - 1) r, z r]` of a grid of mesh `r → 0` replace `γ k` by its mean around
  -- `z r`.
  obtain ⟨C, le⟩ := exists_uniform_bound_of_finite γ
  obtain ⟨r, -, pos, fine⟩ := exists_seq_strictAnti_tendsto_nhdsWithin (0 : ℝ)
  let mean (k n) (z : ℤ) := min C (⨍ x in closedBall (z * r n) (r n), (γ k x : ℝ)).toNNReal
  -- The point `μ` lies in the cell number `index n μ`. Use the cells that meet `[-n, n]`.
  let index (n) (μ : ℝ) := ⌈μ / r n⌉
  let cells (n : ℕ) := Finset.Icc (index n (-n)) (index n n)
  let δ (n) : κ → Profile :=
    ∑ k, ∑ z ∈ cells n, mean k n z • Pi.single k (indicator 1 (Ioc ((z - 1) * r n) (z * r n)))
  have cell {n μ} (z : ℤ) : μ ∈ Ioc ((z - 1) * r n) (z * r n) ↔ index n μ = z := by
    rw [Int.ceil_eq_iff, lt_div_iff₀ (pos n), div_le_iff₀ (pos n), mem_Ioc]
  have value (n k μ) : δ n k μ = if index n μ ∈ cells n then mean k n (index n μ) else 0 := by
    simp [δ, Pi.single_apply, indicator_apply, cell, -mem_Ioc]
  have steps (n) : P (δ n) := Finset.sum_induction _ P add zero fun k _ =>
    Finset.sum_induction _ P add zero fun z _ => smul _ _ (interval ..)
  refine limit (C := C) steps (fun n k μ => by simp [value, apply_ite (· ≤ C), mean])
    (fun k μ => by simp [le]) (ae_all_iff.2 fun k => ?_)
  -- At a Lebesgue point `μ` of `γ k` the means converge to `γ k μ`.
  have integrable : LocallyIntegrable (γ k · : ℝ → ℝ) :=
    (memLp_top_of_bound (by fun_prop) C (.of_forall (by simp [le]))).locallyIntegrable le_top
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average volume integrable 1] with μ lebesgue
  have near (n) : μ ∈ closedBall (index n μ * r n) (1 * r n) := by
    grind [Real.closedBall_eq_Icc, (cell (index n μ)).2 rfl]
  have means : Tendsto (fun n => mean k n (index n μ)) atTop (𝓝 (γ k μ)) := by
    simpa [le] using tendsto_const_nhds (x := C).min
      (tendsto_real_toNNReal (lebesgue _ r fine (.of_forall near)))
  -- The cell of `μ` is in use as soon as `n ≥ |μ|`.
  refine means.congr' ((eventually_ge_atTop ⌈|μ|⌉₊).mono fun n large => ?_)
  obtain ⟨lower, upper⟩ : -(n : ℝ) ≤ μ ∧ μ ≤ n := abs_le.1 (Nat.ceil_le.1 large)
  have mono : Monotone (index n) := Int.ceil_mono.comp (monotone_id.div_const (pos n).le)
  have mem : index n μ ∈ cells n := Finset.mem_Icc.2 ⟨mono lower, mono upper⟩
  simp [value, mem]

end MeasureTheory.Profile
