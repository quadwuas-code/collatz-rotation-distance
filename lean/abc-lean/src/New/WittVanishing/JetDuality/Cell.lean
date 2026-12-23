import New.WittVanishing.JetDuality.Distributive
import New.WittVanishing.JetDuality.DistributionModel

/-!
# A cell of positive probability

Jet duality shows that vectors of order zero at `0` which annihilate a polynomial with nonzero value
there lie in a fixed subspace `highSpan`. This says something only if the vectors of order zero are
large modulo `highSpan`. This file finds a region of values where that holds; `JetDuality.Main` puts
the corner there. Digit filtrations (`ModP.SpectralMeasure`) are read as random variables: the step
`{x ≥ a}` is an event, and `relVal A J`, the dimension of `A` modulo `J`, is the probability of `A`
without `J`. Constants (`Margins`): `σ²` is the variance of a digit, `ρ` is large, `N = σ / 2 ^ 30`,
`Δ = σ / ρ`, and there are `b` blocks.

A block is a uniform pair `X`, `V` modulo `p ^ n`. Let `x` and `l` be given by the `m + 1` lowest
digits of `X` and `X + p ^ m V` (minus the orders at `0` and at `p ^ m`), and `y` by all digits of
`V` (the weight). For the corner `(a, a')`, order zero is `x ≥ a`, `y ≥ a'`, and `highSpan` is
spanned by a large `x + y`, by `l ≥ a - N` and by a huge `y`, which is rare. The *cell* is the
event that all blocks have `x ≥ a`, `y ≥ a'`, `x + y < a + a' + Δ / 8` and `l < a - 2 N`; up to the
rare event it avoids `highSpan` (`cellProbability_le_relVal_highSpan`). If a digit is below `-8 N`
with probability at least `2 ^ (-46)` (`HasStandardDigit`), some cell has probability at least
`2 ρ ^ (-10 b)` (`exists_le_cellProbability`).

Idea: `x + l = x + h + w`, with `h` given by the `m` lowest digits of `X` and `w` by the lowest
digit of `V` (`prod_zero_add_shear_pow`). Give each `X` a pool of `ρ` independent residues, and all
`V` one more. Sums over a pool are mostly below `ρ N` in size (Chebyshev); then some member has
`h < x + 2 N + Δ / 16`. Often the last pool has `b` members with `w < -8 N` (Markov's inequality
for the number of the other members). With
`a ≤ x < a + Δ / 16` this gives `x + l < 2 a - 2 N`, so `l < a - 2 N` by a distributive law
(`relVal_le_cellProbability`). One of the few choices of members and grid values is likely enough.
-/

open Finset Fintype Function Discrete LocalComparison MetricLattice CompleteMetricLattice
  MeasureTheory CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace RealFiltration

variable {L ι : Type*} [CompleteMetricLattice L] {V J : L}

/-- The mean of a sum is the sum of the means. -/
theorem mean_coneSum (s : Finset ι) (u : ι → RealFiltration L) :
    (coneSum s u).mean = ∑ i ∈ s, (u i).mean :=
  coneSum_induction_on s mean_zero fun _ _ _ _ _ ih => by rw [mean_coneAdd, ih, sum_cons]

variable [Fintype ι]

/-- **Averaging.** If the sum of the random variables `h i` is not much above that of the `x i`,
then some `h i` is not much above `x i`. Precisely, take a nonempty event `V ∖ J` on which each
`x i < a i` and `h i ≥ c i`. If on it the sum of the `x i` is at least `s`, and that of the `h i` is
below `t ≤ s + card ι * r`, then `c i < a i + r` for some `i`. -/
theorem exists_lt_add_of_coneSum {x h : ι → RealFiltration L} {a c : ι → ℝ} {r s t : ℝ}
    (ne : ¬V ≤ J) (x_lt : ∀ i, (x i).step (a i) ≤ J) (le_h : ∀ i, V ≤ (h i).step (c i))
    (le_sum : V ≤ (coneSum univ x).step s) (sum_lt : (coneSum univ h).step t ≤ J)
    (le : t ≤ s + card ι * r) : ∃ i, c i < a i + r := by
  -- On a nonempty event lower bounds are below upper bounds.
  have lt {u : RealFiltration L} {a b} (le : V ≤ u.step a) (ge : u.step b ≤ J) : a < b :=
    lt_of_not_ge fun b_le => ne (le.trans ((u.antitone_step b_le).trans ge))
  have lower : ∑ i, c i < t := lt (le_step_coneSum le_h) sum_lt
  have upper : s ≤ ∑ i, a i := le_of_forall_gt fun b gt => lt le_sum <|
    step_coneSum_le (fun i _ lt => ((x i).antitone_step lt.le).trans (x_lt i)) b gt
  suffices ∑ i, c i < ∑ i, (a i + r) by simpa using exists_lt_of_sum_lt this
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  linarith

/-- The event that all but at most `m` of the events `C i` hold. -/
noncomputable def allButAtMost [DecidableEq ι] (m : ℕ) (C : ι → L) : L :=
  ⨆ s ∈ {s : Finset ι | #s ≤ m}, sᶜ.inf C

/-- A sublattice that contains `⊤` and the events `C i` contains `allButAtMost m C`. -/
theorem allButAtMost_mem [DecidableEq ι] {D : Sublattice L} (top : ⊤ ∈ D) {C : ι → L}
    (mem : ∀ i, C i ∈ D) (m : ℕ) : allButAtMost m C ∈ D :=
  D.supClosed.biSup_mem_of_nonempty (Set.toFinite _) ⟨∅, by simp⟩
    fun _ _ => inf_mem _ top D.infClosed _ _ fun i _ => mem i

/-- **Often many events fail.** In a lattice of mass one let each of the events `C i` fail with
probability at least `η`. Then more than `m` of them fail with probability at least
`η - m / card ι`. -/
theorem le_relVal_allButAtMost_add [Nonempty ι] [DecidableEq ι] (unit : val (⊤ : L) = 1) {C : ι → L}
    {η : ℝ} (fails : ∀ i, η ≤ relVal ⊤ (C i)) (m : ℕ) :
    η ≤ relVal ⊤ (allButAtMost m C) + m / card ι := by
  -- Markov's inequality for the number `u` of events that hold, of mean at most `card ι (1 - η)`.
  set H := allButAtMost m C
  let u := coneSum univ fun i => indicator (C i)
  have holds (i) : val (C i) ≤ 1 - η := by simpa [relVal, unit, le_sub_comm] using fails i
  have mean_le := calc u.mean
    _ = ∑ i, val (C i) := by simp only [u, mean_coneSum, mean_indicator]
    _ ≤ card ι * (1 - η) := by grw [holds, sum_const, card_univ, nsmul_eq_mul]
  have count (s : Finset ι) : s.inf C ≤ u.step #s := by
    simpa using le_step_coneSum (s := univ) (c := (if · ∈ s then 1 else 0)) fun i => by
      by_cases mem : i ∈ s <;> simp [step_indicator, mem, inf_le, zero_lt_one.not_ge]
  have many : H ≤ u.step (card ι - m) := iSup₂_le fun s (le : #s ≤ m) =>
    (count sᶜ).trans (u.antitone_step (by grw [← le, card_compl, Nat.cast_sub s.card_le_univ]))
  -- As `u ≥ card ι - m` on `H` and `u ≥ 0` everywhere, `H` has a small dimension.
  have markov := calc (card ι - m) * val H
    _ ≤ ⟪indicator H, u⟫ := mul_val_le_inner_indicator many
    _ ≤ ⟪indicator ⊤, u⟫ := monotone_inner_indicator (by simpa using count ∅) le_top
    _ = u.mean := inner_indicator_top u
  -- So `(card ι - m) val H ≤ card ι (1 - η)`, and `val H ≤ 1`.
  have le_one : m * val H ≤ m * 1 := by grw [val_le_val_top, unit]
  rw [relVal, unit, top_inf_eq, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
  linarith

end RealFiltration

variable {p n : ℕ} {ι : Type} [Fintype ι]

local notation "B" => WittJet.WittIndex ι n
local notation "b" => Fintype.card B

/-- The error budget of `exists_le_cellProbability`, for `b` blocks of `n` digits of variance
`σ²` and pools of `ρ` residues: three small probabilities add up to less than `2 ^ (-46)`, the lower
bound for the probability that one digit is below `-8 N = -σ / 2 ^ 27`. The first is Chebyshev's
bound for a value outside `[-ρ N, ρ N)`. The second is `2 ρ ^ (-10 b)` (twice `relLowerBound`) times
the number of ways to choose one of `ρ` residues and one of `ρ²` intervals for each of `2 b`
variables. The third, `b / ρ`, is the price of asking for `b` such digits in a pool
(`le_relVal_allButAtMost_add`). -/
theorem LocalComparison.Margins.chebyshev_add_unionBound_lt [NeZero p] (P : Margins p ι n) :
    2 * (8 * b * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 +
      P.ρ ^ (6 * b) * (2 * P.relLowerBound) + b / P.ρ < (2 ^ 46)⁻¹ := by
  -- All three terms are `O(A / ρ)` for `A = 2 ^ 60 b n`.
  have := P.nonempty
  have σ_pos := P.σ_pos
  have one_le_ρ : (1 : ℝ) ≤ P.ρ := by linarith [P.le_ρ]
  let A : ℝ := 2 ^ 60 * (b * n)
  have b_le : b ≤ A := by
    unfold A
    grw [← P.one_le_n, ← one_le_pow₀ one_le_two, one_mul, mul_one]
  have large : 2 ^ 53 * A ≤ P.ρ := by
    rw [← mul_assoc, ← pow_add]
    exact_mod_cast P.mul_le_ρ
  have chebyshev : 2 * (8 * b * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 = 16 * A / P.ρ := by
    -- The variance cancels, as `N = σ / 2 ^ 30`.
    unfold N A
    field
  have unionBound : P.ρ ^ (6 * b) * (2 * P.relLowerBound) ≤ 2 / P.ρ :=
    calc _ = (2 / P.ρ ^ (4 * b) : ℝ) := by
          unfold relLowerBound
          field
      _ ≤ _ := by grw [← le_self_pow₀ one_le_ρ (by positivity)]
  clear_value A
  -- The numerators add up to at most `19 A`, and `19 < 2 ^ 7`.
  have budget : 16 * A + 2 + b < (2 ^ 46)⁻¹ * P.ρ := by linarith [P.one_le_b]
  grw [chebyshev, unionBound, ← add_div, ← add_div]
  exact (div_lt_iff₀ (by positivity)).2 budget

open RealFiltration in
/-- **Choice of columns**, the step that puts an outcome into a cell. Read filtrations as random
variables, `∔` as their sum and steps as events; `Δ ≤ N` are the constants of `P`.
Take a table of random variables `f t i`, with rows `t : R` and `ρ` columns `i`; among the rows are
`x β` and `h β` for each block `β`, and `y` and `w`. Take a nonempty event `V ∖ J` on which each
entry `f t i` lies in `[c t i, c t i + Δ / 16)` (`above`, `below`), each row has its sum in
`[-ρ N, ρ N)` (`le_sum`, `sum_lt`), and it is false that at most `b` entries of `w` are below `-8 N`
(`low`). A lower bound on the event is a step above `V`, an upper bound a step below `J`. Then there
are columns `i β` for `x` and `h`, and distinct columns `j β` for `y` and `w`, with
`x + h + w < 2 a - 2 N` and `x + y < a + a' + Δ / 8` on the event, where `a` and `a'` are the lower
bounds of `x` and `y`. -/
theorem LocalComparison.Margins.exists_step_coneAdd_le [NeZero p] (P : Margins p ι n)
    {L R : Type*} [CompleteMetricLattice L] {f : R → Fin P.ρ → RealFiltration L}
    {c : R → Fin P.ρ → ℝ} {V J : L} (x h : B → R) (y w : R) (ne : ¬V ≤ J)
    (above : ∀ t i, V ≤ (f t i).step (c t i))
    (below : ∀ t i, (f t i).step (c t i + P.Δ / 16) ≤ J)
    (le_sum : ∀ t, V ≤ (coneSum univ (f t)).step (-(P.ρ * P.N)))
    (sum_lt : ∀ t, (coneSum univ (f t)).step (P.ρ * P.N) ≤ J)
    (low : allButAtMost b (f w · |>.step (-(8 * P.N))) ≤ J) :
    ∃ (i : B → Fin P.ρ) (j : B ↪ Fin P.ρ), ∀ β,
      let a := c (x β) (i β)
      let a' := c y (j β)
      (f (x β) (i β) ∔ f (h β) (i β) ∔ f w (j β)).step (a + (a - 2 * P.N)) ≤ J ∧
        (f (x β) (i β) ∔ f y (j β)).step (a + a' + P.Δ / 8) ≤ J := by
  -- The sums of the rows `x β`, `h β` are small, so in some column `h β` is not far above `x β`.
  have near (β) : ∃ i, c (h β) i < c (x β) i + P.Δ / 16 + 2 * P.N :=
    exists_lt_add_of_coneSum ne (below (x β)) (above (h β)) (le_sum (x β)) (sum_lt (h β))
      (by rw [Fintype.card_fin]; linarith)
  choose i near using near
  -- The row `w` has `b` low entries, in distinct columns `j β`.
  obtain ⟨j, small⟩ : ∃ j : B ↪ Fin P.ρ, ∀ β, c w (j β) < -(8 * P.N) := by
    let s : Finset (Fin P.ρ) := {j | c w j < -(8 * P.N)}
    have high : V ≤ sᶜ.inf (f w · |>.step (-(8 * P.N))) := Finset.le_inf fun j mem =>
      (above w j).trans (antitone_step _ (by simpa [s] using mem))
    have many : b ≤ #s := le_of_not_ge fun few => ne (high.trans (iSup₂_le_iff.1 low s few))
    simpa [s, Set.range_subset_iff] using Embedding.exists_of_card_le_finset many
  -- Add the upper bounds.
  refine ⟨i, j, fun β => ⟨?_, step_coneAdd_le (below _ _) (below _ _) (by linarith)⟩⟩
  refine step_coneAdd_le (step_coneAdd_le (below _ _) (below _ _) le_rfl) (below _ _) ?_
  linarith [near β, small β, P.N_pos, P.Δ_le_N]

/-! ### The cell -/

namespace ModP.SpectralMeasure

open DigitProfile RealFiltration WittJet

variable [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0} (S : SpectralMeasure W 𝔥)
  (γ : Profile) (P : Margins p ι n)

/-- Let `w` be the filtration that `S` attaches to a uniform residue modulo `p` for the weight
function `γ`. Read it as a random variable of mean zero, with dimension as probability. The property
says that `w / σ` resembles a standard Gaussian variable: it has variance one and is often
well below zero. For the band it holds at almost all stages (`eventually_hasStandardDigit`). -/
structure HasStandardDigit (σ : ℝ) : Prop where
  /-- The variance of `w` is `σ²`. -/
  norm_eq : ‖S.filtration 1 (onAllDigits γ)‖ = σ
  /-- It is below `-σ / 2 ^ 27` with probability at least `2 ^ (-46)`. These crude constants come
  from the tails of `w`. -/
  le_relVal Z : (2 ^ 46)⁻¹ ≤ relVal ⊤ ((S.filtration 1 (onAllDigits γ) Z).step (-(σ / 2 ^ 27)))

-- The filtration `(ζ j) Z` by the `j` lowest digits of a residue `Z` modulo `p ^ n`, for `γ`.
local notation "ζ" j:max => S.filtration n (onLowDigits j γ)

section

variable (E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ n))

-- The filtrations `x`, `y`, `l` of the head, for the residues `X = E (inl β)` and `V = E (inr β)`.
local notation "x" => fun β => (ζ (blockDepth β)) (E · (Sum.inl β))
local notation "y" => fun β => (ζ n) (E · (Sum.inr β))
local notation "l" => fun β =>
  (ζ (blockDepth β)) fun ω => E ω (Sum.inl β) + p ^ Fin.val (Sigma.snd β) * E ω (Sum.inr β)

/-- The probability of the *cell* with the corner `a`. Each block `β` has two residues,
`X = E (inl β)` and `V = E (inr β)`, and two values `c = a (inl β)` and `c' = a (inr β)`. For a
block of depth `m + 1` let `x` and `l` be the filtrations by the `m + 1` lowest digits of `X` and of
`X + p ^ m V`, and `y` that by all digits of `V`, for the weight function `γ`. The cell is the event
that all blocks have `x ≥ c`, `y ≥ c'`, `x + y < c + c' + Δ / 8` and `l < c - 2 N`. So `(x, y)` lies
in a small triangle with the corner `(c, c')`, and `l` is well below `x`. -/
noncomputable def cellProbability (a : B ⊕ B → ℝ) : ℝ :=
  relVal (⨅ β, (x β).step (a (.inl β)) ⊓ (y β).step (a (.inr β)))
    (⨆ β, (l β).step (a (.inl β) - 2 * P.N) ⊔
      (x β ∔ y β).step (a (.inl β) + a (.inr β) + P.Δ / 8))

variable {S γ P E}

/-- The filtration by the `j ≤ n` lowest digits of a residue has variance at most `n σ²`. -/
theorem HasStandardDigit.norm_sq_le {σ : ℝ} (digit : S.HasStandardDigit γ σ) {j : ℕ} (le : j ≤ n) :
    ‖ζ j‖ ^ 2 ≤ n * σ ^ 2 := by
  grw [← inner_self, S.inner_filtration_onLowDigits le_rfl le, digit.norm_eq, le]

open DistributionModel in
/-- **A likely cell makes the vectors of order zero large modulo `highSpan`.** Let one digit be
standard, of variance `σ²` (`HasStandardDigit`), and let a `DistributionModel` have the
filtrations `x` at `0`, `l` at `p ^ m` and `y` at infinity. Count orders and weights from values
`a ≥ -ρ N` (the corner, `atCorner`). Then the subspace of order zero at `0`, modulo the `highSpan`
for the values `a - Δ / 8`, has dimension at least `cellProbability` less `ρ ^ (-10 b)`. This gives
the hypothesis `large` of `DistributionModel.jetDuality`. -/
theorem cellProbability_le_relVal_highSpan (digit : S.HasStandardDigit γ P.σ)
    {H : DistributionModel W.M P} (x_eq : ∀ β, H.x β 0 = x β)
    (l_eq : ∀ β, H.x β (lastPoint p β) = l β) (y_eq : ∀ β, H.y β = y β) {a : B ⊕ B → ℝ}
    (le : ∀ α, -(P.ρ * P.N) ≤ a α) : S.cellProbability γ P E a ≤
      relVal ((H.atCorner a).distributionsAt univ 0 0) (H.atCorner (a · - P.Δ / 8)).highSpan +
        P.relLowerBound := by
  -- The vectors of order zero form `V`. The three parts of `highSpan` are steps of `y`, `l` and
  -- `x + y` at higher values than those in `Y` and `J`.
  let V := ⨅ β, (x β).step (a (.inl β)) ⊓ (y β).step (a (.inr β))
  let Y := ⨆ β, (y β).step (p ^ (P.a + 1) / 2)
  let J := ⨆ β, (l β).step (a (.inl β) - 2 * P.N) ⊔
    (x β ∔ y β).step (a (.inl β) + a (.inr β) + P.Δ / 8)
  have corner : (H.atCorner a).distributionsAt univ 0 0 = V := by
    simp [V, distributionsAt, x_eq, y_eq, step_shift, iInf_inf_eq, inf_univ_eq_iInf,
      inf_comm]
  have span : (H.atCorner (a · - P.Δ / 8)).highSpan ≤ Y ⊔ J := by
    simp only [highSpan, total, atCorner, x_eq, l_eq, y_eq, shift_coneAdd_shift,
      step_shift, Y, J, ← iSup_sup_eq]
    refine iSup_mono fun β => sup_le_sup (antitone_step _ ?_)
      (sup_le_sup (antitone_step _ ?_) (antitone_step _ ?_)) <;>
      linarith [P.mul_add_le_pow_div_two, P.Δ_le_N, P.Δ_pos, le (.inr β)]
  -- Few vectors have a very high `y β`, as it reads `n` digits, each of variance `σ²`.
  have rare : val Y ≤ P.relLowerBound := P.val_iSup_step_le fun β => by
    simpa using digit.norm_sq_le le_rfl
  calc S.cellProbability γ P E a = relVal V J := rfl
    _ ≤ relVal V (Y ⊔ J) + val Y := relVal_le_relVal_sup_add_val ..
    _ ≤ _ := by grw [corner, relVal_mono le_rfl span, rare]

/-- **The cell in terms of independent digits.** For a block with the values `c`, `c'` (see
`cellProbability`) let `h` and `w` be the filtrations by the `m` lowest digits of `X` and by the
lowest digit of `V`, so that `x + l = x + h + w`. For uniform `E` the cell is at least as likely as
the event with `x + h + w < 2 c - 2 N` in place of `l < c - 2 N`. The latter reads each residue
alone, so its probability can be bounded below by counting (`exists_le_cellProbability`). -/
theorem relVal_le_cellProbability (hE : Uniform E) (a : B ⊕ B → ℝ) :
    relVal (⨅ β, (x β).step (a (.inl β)) ⊓ (y β).step (a (.inr β)))
      (⨆ β : B, (x β ∔ (ζ β.2) (E · (.inl β)) ∔ (ζ 1) (E · (.inr β))).step
          (a (.inl β) + (a (.inl β) - 2 * P.N)) ⊔
        (x β ∔ y β).step (a (.inl β) + a (.inr β) + P.Δ / 8)) ≤ S.cellProbability γ P E a := by
  -- It suffices that where all `x ≥ c`, a high `l` or `x + y` gives a high `x + h + w` or `x + y`.
  apply relVal_le_of_inf_le
  grw [iInf_mono fun _ => inf_le_left]
  -- This is the distributive law for independent blocks: at the pair of `β` the families of
  -- `inner_coneAdd_pow_mul` have the values `x β`, `l β` and `x β ∔ y β`.
  simpa only [S.prod_zero_add_shear_pow γ (Fin.isLt _), CenteredFamily.prod_pair,
    CenteredFamily.shear_pair, CenteredFamily.add_apply, hE.blocks.apply,
    CenteredFamily.zero_apply, coneAdd_zero] using!
    iInf_step_inf_iSup_step_le hE.blocks (fun β => S.inner_coneAdd_pow_mul γ β.2.isLt) ..

open CenteredFamily in
/-- The probability of a cell is the same for all jointly uniform residues. -/
theorem cellProbability_congr {E'} (hE : Uniform E) (hE' : Uniform E') :
    S.cellProbability γ P E = S.cellProbability γ P E' := by
  -- A permutation `g` of the sample space takes `E` to `E'`.
  obtain ⟨g, rfl⟩ := hE.exists_smul_eq hE'
  -- It takes the filtrations of the uniform variables `X`, `V` and `X + c V` to those for `E'`.
  have plain (j α) : g • (ζ j) (E · α) = (ζ j) ((g • E) · α) :=
    smul_apply_eq_apply_smul _ g (hE.apply α)
  have sheared (j c β) : g • (ζ j) (fun ω => E ω (.inl β) + c * E ω (.inr β)) =
      (ζ j) fun ω => (g • E) ω (.inl β) + c * (g • E) ω (.inr β) :=
    smul_apply_eq_apply_smul _ g ((hE.comp_equiv (Discrete.shear fun _ => c)).apply (.inl β))
  -- On subspaces it is an order automorphism `φ` that keeps dimensions and commutes with steps.
  let φ : W.M.Sub Unit ≃o W.M.Sub Unit :=
    (MulAction.toPerm g).toOrderIso (W.action _).isLax.monotone (W.action _).isLax.monotone
  have dims (U) : val (φ U) = val U := (W.action _).dim_app U
  have kept (V J) : relVal (φ V) (φ J) = relVal V J := by simp only [relVal, ← map_inf, dims]
  have steps (u : W.M.Filtration) (c) : φ (u.step c) = (g • u).step c := rfl
  -- So it takes the two subspaces that define one cell to those of the other.
  ext a
  rw [cellProbability, cellProbability, ← kept]
  congr 1
  · -- The meet of the steps of `x` and `y`.
    simp only [map_iInf, map_inf, steps, plain]
  · -- The join of the steps of `l` and `x + y`.
    simp only [map_iSup, map_sup, steps, group_smul_coneAdd, plain, sheared]

end

variable {S γ P}

/-- If a digit is standard (`HasStandardDigit`), the lowest digit of a uniform residue is often
*low*, that is, below `-8 N = -σ / 2 ^ 27`. -/
theorem HasStandardDigit.le_relVal_step_lowestDigit (digit : S.HasStandardDigit γ P.σ)
    {Z : SampleSpace → ZMod (p ^ n)} (hZ : Uniform Z) :
    (2 ^ 46)⁻¹ ≤ relVal ⊤ (((ζ 1) Z).step (-(8 * P.N))) := by
  have level : 8 * P.N = P.σ / 2 ^ 27 := by
    rw [Margins.N]
    ring
  rw [S.filtration_onLowDigits_apply P.n_pos γ hZ, level]
  exact digit.le_relVal _

open scoped Classical in
/-- **The cells cover.** Take jointly uniform residues in pools of `ρ`: a pool `Q (some β, ·)` of
candidates for the residue `X` of each block, and one pool `Q (none, ·)` for all residues `V` (see
`cellProbability`). The left side, a relative dimension, is read as the
probability that more than `b` members of the last pool have a low digit: the filtration `ζ 1` by
the lowest digit is below `-8 N`. It is at most Chebyshev's bound for a value outside `[-ρ N, ρ N)`,
with `8 b n ρ σ²` for the total variance, plus the probabilities of the cells, one for each choice
of members `i β` for the `X`, distinct members `j β` for the `V` and grid values `k` for the corner.
These are written for any jointly uniform residues `E`, so they depend on `k` alone
(`cellProbability_congr`). -/
theorem relVal_le_add_sum_cellProbability (digit : S.HasStandardDigit γ P.σ)
    {Q : SampleSpace → Option B × Fin P.ρ → ZMod (p ^ n)} (hQ : Uniform Q)
    {E : SampleSpace → B ⊕ B → ZMod (p ^ n)} (hE : Uniform E) :
    relVal ⊤ (allButAtMost b fun i => ((ζ 1) (Q · (none, i))).step (-(8 * P.N))) ≤
      2 * (8 * b * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 +
        ∑ ⟨_i, _j, k⟩ : (B → Fin P.ρ) × (B ↪ Fin P.ρ) × (B ⊕ B → Fin (P.ρ ^ 2)),
          S.cellProbability γ P E fun α => gridValue P.ρ (k α) * P.Δ := by
  have := P.nonempty
  -- Each pool gives two rows of filtrations, which read `d` lowest digits: `x` and `h` for an `X`,
  -- and `y` and `w` for the `V`. Let `u` list their entries and, at `none`, their sums.
  let x (β) : Option B × Bool := (some β, true)
  let h (β) : Option B × Bool := (some β, false)
  let y : Option B × Bool := (none, true)
  let w : Option B × Bool := (none, false)
  let d : Option B × Bool → ℕ
    | (some β, true) => blockDepth β
    | (some β, false) => β.2
    | (none, true) => n
    | (none, false) => 1
  let f (t i) := (ζ (d t)) (Q · (t.1, i))
  let u (q : _ × Option (Fin P.ρ)) := q.2.elim (coneSum univ (f q.1)) (f q.1)
  -- The entries of a row are independent, so the variance of their sum is the sum of the variances.
  have row (t) : ∑ i, ‖u (t, i)‖ ^ 2 = 2 * P.ρ * ‖ζ (d t)‖ ^ 2 := by
    have pool := hQ.subfamily (Prod.mk_right_injective t.1)
    have sum : ‖coneSum univ (f t)‖ ^ 2 = ∑ _i : Fin P.ρ, ‖ζ (d t)‖ ^ 2 := by
      simpa only [← inner_self] using! CenteredFamily.inner_coneSum_apply pool _ _
    simp [u, sum, f, two_mul, add_mul]
  -- There are `2 (b + 1) ≤ 4 b` rows.
  have variance : ∑ q, ‖u q‖ ^ 2 ≤ 8 * b * n * P.ρ * P.σ ^ 2 := by
    have le (t) : d t ≤ n := by grind [P.n_pos, blockDepth_le]
    grw [sum_prod_type, sum_congr rfl fun t _ => row t, digit.norm_sq_le (le _)]
    simp only [sum_const, card_univ, card_prod, card_option, card_bool]
    grw [Nat.add_le_add_left (Fintype.card_pos (α := B))]
    exact le_of_eq (by ring)
  -- All their steps are events of a distributive lattice `D`, and so is the event `H` on the left.
  let H := allButAtMost b (f w · |>.step (-(8 * P.N)))
  obtain ⟨D, distrib, flat, steps⟩ := (S.isFlat_range_piFiltration Q).exists_isDistributive
  have mem (t i) : (f t i).StepsIn D := by
    -- The entry is the filtration of `Q` for weights on the coordinate `(t.1, i)` alone.
    refine steps _ ⟨Pi.single (t.1, i) (onLowDigits (d t) γ), ?_⟩
    exact (S.piFiltration_eq_filtration (t.1, i) (by simp +contextual) hQ).trans (by simp [f])
  have u_mem : ∀ q, (u q).StepsIn D
    | (t, none) => coneSum_induction_on (P := fun _ (x : W.M.Filtration) => x.StepsIn D) _
        flat.zero_mem fun i _ _ _ _ => flat.coneAdd_mem (mem t i)
    | (t, some i) => mem t i
  have top_mem : ⊤ ∈ D := by simpa [step_zero] using flat.zero_mem 0
  have H_mem : H ∈ D := allButAtMost_mem top_mem (mem w · _) b
  -- Cut `[-ρ N, ρ N)` at the grid points `e k`.
  let e (k : ℕ) := gridValue P.ρ k * P.Δ
  have ⟨first, last⟩ : e 0 = -(P.ρ * P.N) ∧ e (P.ρ ^ 2) = P.ρ * P.N := by
    simp only [e, gridValue, Margins.N, P.coe_σ]
    push_cast
    constructor <;> ring
  have next (k) : e (k + 1) ≤ e k + P.Δ / 16 := by
    simp only [e, gridValue, Nat.cast_succ]
    linarith [P.Δ_pos]
  have bounded (k : Fin (P.ρ ^ 2)) : -(P.ρ * P.N) ≤ e k ∧ e (k + 1) ≤ P.ρ * P.N :=
    ⟨neg_le_of_abs_le (P.abs_gridValue_mul_le k.is_le'),
      le_of_abs_le (P.abs_gridValue_mul_le k.isLt)⟩
  -- For a choice `(i, j, k)` let `A ∖ C` be its cell on the chosen members, in the form with
  -- `x + h + w`.
  let T := (B → Fin P.ρ) × (B ↪ Fin P.ρ) × (B ⊕ B → Fin (P.ρ ^ 2))
  let A : T → _ := fun (i, j, k) =>
    ⨅ β, (f (x β) (i β)).step (e (k (.inl β))) ⊓ (f y (j β)).step (e (k (.inr β)))
  let C : T → _ := fun (i, j, k) => ⨆ β,
    (f (x β) (i β) ∔ f (h β) (i β) ∔ f w (j β)).step
        (e (k (.inl β)) + (e (k (.inl β)) - 2 * P.N)) ⊔
      (f (x β) (i β) ∔ f y (j β)).step (e (k (.inl β)) + e (k (.inr β)) + P.Δ / 8)
  have cell (t : T) : relVal (A t) (C t) ≤ S.cellProbability γ P E (e <| t.2.2 ·) := by
    let member := Sum.elim (fun β => (some β, t.1 β)) fun β => (none, t.2.1 β)
    have members : Uniform fun ω α => Q ω (member α) :=
      hQ.subfamily (by simp +contextual [member, Injective])
    rw [cellProbability_congr hE members]
    grw [← relVal_le_cellProbability members]
    rfl
  -- There is such a cell around each nonempty event `V ∖ J` on which `H` fails and each entry or
  -- sum `u q` lies between two neighbouring grid points.
  have cover (V J) (k : _ → Fin (P.ρ ^ 2)) (ne : ¬V ≤ J) (low : H ≤ J)
      (above : ∀ q, V ≤ (u q).step (e (k q))) (below : ∀ q, (u q).step (e (k q + 1)) ≤ J) :
      ∃ t, V ≤ A t ∧ C t ≤ J := by
    -- The choice of columns bounds the two sums in `C`, for the lower bounds of the chosen `x`
    -- and `y` as the corner.
    obtain ⟨i, j, sums⟩ := P.exists_step_coneAdd_le (f := f) (c := fun t i => e (k (t, i)))
      x h y w ne (above := fun t i => above (t, i))
      (below := fun t i => (antitone_step _ (next _)).trans (below (t, i)))
      (le_sum := fun t => (above (t, none)).trans (antitone_step _ (bounded _).1))
      (sum_lt := fun t => (antitone_step _ (bounded _).2).trans (below (t, none))) low
    let corner := Sum.elim (fun β => k (x β, i β)) fun β => k (y, j β)
    exact ⟨(i, j, corner), le_iInf fun β => le_inf (above (x β, i β)) (above (y, j β)),
      iSup_le fun β => sup_le (sums β).1 (sums β).2⟩
  -- Chebyshev's inequality outside the grid, and the union bound inside.
  calc relVal ⊤ H ≤ 2 * (∑ q, ‖u q‖ ^ 2) / (P.ρ * P.N) ^ 2 + ∑ t, relVal (A t) (C t) :=
        relVal_le_add_sum_of_cover (by positivity [P.N_pos, P.le_ρ]) distrib u_mem H_mem
          first last cover
    _ ≤ _ := by grw [variance, cell]

/-- **A likely cell.** Let the filtration by one digit have variance `σ²` and be below
`-8 N = -σ / 2 ^ 27` with probability at least `2 ^ (-46)` (`HasStandardDigit`). Then one can choose
for each variable (an `X` or a `V`) one of the `ρ²` equally spaced values `Δ · gridValue` in
`[-ρ N, ρ N)` so that, for all jointly uniform residues `E`, the cell with these values as its
corner (`cellProbability`) has probability at least `2 ρ ^ (-10 b)`. -/
theorem exists_le_cellProbability (digit : S.HasStandardDigit γ P.σ) :
    ∃ k : B ⊕ B → Fin (P.ρ ^ 2), ∀ E, Uniform E →
      2 * P.relLowerBound ≤ S.cellProbability γ P E fun α => gridValue P.ρ (k α) * P.Δ := by
  -- Take pools `Q` of jointly uniform residues. Often more than `b` members of the last pool have a
  -- low digit, that is, the event `H` fails.
  classical
  have : NeZero P.ρ := ⟨Nat.cast_ne_zero.1 (by positivity [P.le_ρ] : (P.ρ : ℝ) ≠ 0)⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : SampleSpace → Option B × Fin P.ρ → ZMod (p ^ n), Uniform Q :=
    ⟨_, uniform_uniformVariable _⟩
  let H := allButAtMost b fun i => ((ζ 1) (Q · (none, i))).step (-(8 * P.N))
  have often : (2 ^ 46)⁻¹ ≤ relVal ⊤ H + b / P.ρ := by
    simpa only [Fintype.card_fin] using le_relVal_allButAtMost_add W.M.val_top_unit
      (fun i => digit.le_relVal_step_lowestDigit (hQ.apply (none, i))) b
  -- The outcomes where `H` fails are covered by the cells of few choices `t`.
  let T := (B → Fin P.ρ) × (B ↪ Fin P.ρ) × (B ⊕ B → Fin (P.ρ ^ 2))
  have choices : card T ≤ P.ρ ^ (6 * b) := by
    simp only [T, card_prod, card_embedding_eq, card_fun, card_sum, Fintype.card_fin]
    grw [Nat.descFactorial_le_pow]
    exact le_of_eq (by ring)
  have hE₀ := uniform_uniformVariable (B ⊕ B → ZMod (p ^ n))
  let cell (t : T) :=
    S.cellProbability γ P (uniformVariable _) fun α => gridValue P.ρ (t.2.2 α) * P.Δ
  have cover : relVal ⊤ H ≤ 2 * (8 * b * n * P.ρ * P.σ ^ 2) / (P.ρ * P.N) ^ 2 + ∑ t, cell t :=
    relVal_le_add_sum_cellProbability digit hQ hE₀
  -- If all cells were rare, this would contradict the error budget.
  obtain ⟨t, likely⟩ : ∃ t, 2 * P.relLowerBound ≤ cell t := by
    by_contra! rare
    have sum_le : ∑ t, cell t ≤ P.ρ ^ (6 * b) * (2 * P.relLowerBound) := by
      have := P.relLowerBound_pos
      grw [(rare _).le, sum_const, card_univ, choices, nsmul_eq_mul, Nat.cast_pow]
    linarith [P.chebyshev_add_unionBound_lt]
  exact ⟨t.2.2, fun E hE => cellProbability_congr hE₀ hE ▸ likely⟩

end ModP.SpectralMeasure
