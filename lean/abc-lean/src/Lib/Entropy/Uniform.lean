import Lib.Probability.Uniform

/-!
# Entropy for the uniform law on a finite set

The folder `Lib.Entropy` has the elementary information theory of the proof. This file treats
entropy on a finite set `s` with the uniform law. `Basic` carries it to the sample space of steps 5
and 7 of the overview; `MethodOfTypes` is independent of both.

Write `s.prob E` for the proportion of the points of `s` that satisfy `E` (`0` if `s` is empty), and
`s.fibre Y ω` for the set of points of `s` where `Y` has the same value as at `ω`. The entropy
`H(X)` is the mean of the surprisal `-log P(X = X ω)`, and `H(X | Y)` is the mean of the surprisal
within the fibres of `Y`. An event is read as a variable with two values. By Gibbs' inequality
(`gibbs_inequality`, from Jensen's inequality for `exp`), `H(X)` is at most the mean of `ℓ (X)`
plus `log ∑ exp (-ℓ a)`. On the fibres of `Y` it bounds `H(X | Y)` (`condEntropy_le_expect`). This
gives `H(X | Y) ≤ H(X)` (`condEntropy_le_entropy`) and a bound like Fano's inequality. From `Y` one
either gives up (the event `T`) or guesses whether an event `E` holds. If every guess is right
outside an event `D`, then `H(E | Y) ≤ P(T) + 1 / r + P(D) log r` for all `r ≥ 1`
(`condEntropy_le_prob_add_of_guess`). The sum–product theorem uses this in
`New.Corollaries.SumProduct.EntropyBounds`.

Reference: Cover, Thomas, Elements of Information Theory, 2nd ed., 2006, ch. 2.
-/

open Real
open scoped BigOperators

namespace Finset

variable {Ω α β : Type*} (s : Finset Ω)

/-- The surprisal `-log P(X = a)` of the value `a`. -/
noncomputable def surprisal (X : Ω → α) (a : α) : ℝ := -log (s.prob (X · = a))

/-- The entropy `H(X)` for the uniform law on `s`. -/
protected noncomputable def entropy (X : Ω → α) : ℝ := 𝔼 ω ∈ s, s.surprisal X (X ω)

/-- The conditional information, or surprisal, `-log P(X = X ω | Y = Y ω)` of `X` given `Y` at the
point `ω`, for the uniform law on `s`. -/
noncomputable abbrev condSurprisal (X : Ω → α) (Y : Ω → β) (ω : Ω) : ℝ :=
  (s.fibre Y ω).surprisal X (X ω)

/-- The conditional entropy `H(X | Y)` for the uniform law on `s`: the mean of `condSurprisal`. -/
noncomputable def condEntropy (X : Ω → α) (Y : Ω → β) : ℝ := 𝔼 ω ∈ s, s.condSurprisal X Y ω

variable {s} {X : Ω → α} {Y : Ω → β} {E : Ω → Prop} {ω : Ω}

theorem surprisal_nonneg (a : α) : 0 ≤ s.surprisal X a :=
  neg_nonneg.2 (log_nonpos prob_nonneg prob_le_one)

@[simp] theorem surprisal_const (a : α) : s.surprisal (fun _ ↦ a) a = 0 := by simp [surprisal, prob]

/-- The surprisal is the drop in the logarithm of the size. -/
theorem surprisal_eq_log_sub (hω : ω ∈ s) : s.surprisal X (X ω) = log #s - log #(s.fibre X ω) := by
  rw [surprisal, prob, ← fibre, log_div, neg_sub]
  · exact mod_cast (fibre_nonempty hω).card_ne_zero
  · exact mod_cast card_ne_zero_of_mem hω

/-- A point of `s` has surprisal `log #s`. -/
theorem surprisal_id (hω : ω ∈ s) : s.surprisal id (id ω) = log #s := by
  rw [surprisal_eq_log_sub hω, show s.fibre id ω = {ω} by ext; grind [mem_fibre]]
  simp

/-- If the value of `X` at `ω` determines that of `Y`, then the value of `Y` is at least as likely,
so at most as surprising. -/
theorem surprisal_le_surprisal (hω : ω ∈ s) (h : ∀ χ ∈ s, X χ = X ω → Y χ = Y ω) :
    s.surprisal Y (Y ω) ≤ s.surprisal X (X ω) :=
  neg_le_neg (log_le_log (prob_pos hω rfl) (prob_mono h))

/-- A function `Y` of `X` has at most the entropy of `X`. -/
theorem entropy_le_of_factorsThrough (h : Y.FactorsThrough X) : s.entropy Y ≤ s.entropy X :=
  expect_le_expect fun _ hω ↦ surprisal_le_surprisal hω fun _ _ ↦ (h ·)

/-- The probabilities of the values add up to one. -/
theorem sum_prob_eq_one (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    ∑ a ∈ t, s.prob (X · = a) = 1 := by
  simpa [hs] using (expect_comp_eq_sum ht 1).symm

/-- **Gibbs' inequality**. Let `X` take its values in `t`, and let `ℓ` be any cost of the values.
Then `H(X)` is at most the mean of `ℓ ∘ X` plus `log Z`, where `Z = ∑ a ∈ t, exp (-ℓ a)` is the
total weight. -/
theorem gibbs_inequality (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) (ℓ : α → ℝ) :
    s.entropy X ≤ 𝔼 ω ∈ s, ℓ (X ω) + log (∑ a ∈ t, exp (-ℓ a)) := by
  -- Jensen's inequality for `exp`, with the law `p` of `X` as weights.
  let p (a : α) := s.prob (X · = a)
  have exp_le := calc exp (s.entropy X - 𝔼 ω ∈ s, ℓ (X ω))
    _ = exp (∑ a ∈ t, p a * (s.surprisal X a - ℓ a)) := by
        rw [← expect_comp_eq_sum ht, expect_sub_distrib, Finset.entropy]
    _ ≤ ∑ a ∈ t, p a * exp (s.surprisal X a - ℓ a) :=
        convexOn_exp.map_sum_le (fun _ _ ↦ prob_nonneg) (sum_prob_eq_one hs ht) (by simp)
    _ ≤ ∑ a ∈ t, exp (-ℓ a) := sum_le_sum fun a _ ↦ by
        -- `p a ≤ exp (log (p a))`, also for `p a = 0`, and `log (p a)` cancels the surprisal.
        grw [le_exp_log (p a), ← exp_add]
        grind [surprisal]
  rwa [← sub_le_iff_le_add', le_log_iff_exp_le ((exp_pos _).trans_le exp_le)]

/-- A variable with values in `t` has entropy at most `log #t`. -/
theorem entropy_le_log_card (hs : s.Nonempty) {t : Finset α} (ht : ∀ ω ∈ s, X ω ∈ t) :
    s.entropy X ≤ log #t := by
  simpa using gibbs_inequality hs ht 0

/-- **Gibbs' inequality, conditional form**. The cost may depend on the value `b` of `Y`. Let `X`
take its values in `t b` where `Y = b`. Then `H(X | Y)` is at most the mean of `ℓ Y X + log Z`,
where `Z` is the total weight for the value of `Y`. -/
theorem condEntropy_le_expect {t : β → Finset α} (ht : ∀ ω ∈ s, X ω ∈ t (Y ω)) (ℓ : β → α → ℝ) :
    s.condEntropy X Y ≤ 𝔼 ω ∈ s, (ℓ (Y ω) (X ω) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
  -- Apply Gibbs' inequality on each fibre of `Y`.
  calc s.condEntropy X Y = 𝔼 ω ∈ s, (s.fibre Y ω).entropy X :=
        (expect_expect_fibre_self Y fun t χ ↦ t.surprisal X (X χ)).symm
    _ ≤ 𝔼 ω ∈ s, (𝔼 χ ∈ s.fibre Y ω, ℓ (Y ω) (X χ) + log (∑ a ∈ t (Y ω), exp (-ℓ (Y ω) a))) :=
        expect_le_expect fun ω hω ↦ gibbs_inequality (fibre_nonempty hω) (by grind [mem_fibre]) _
    _ = _ := by
        rw [expect_add_distrib, expect_add_distrib, ← expect_expect_fibre Y fun ω ↦ ℓ (Y ω) (X ω)]
        congr! 4 with ω _ χ hχ
        exact (mem_fibre.1 hχ).2.symm

/-- **The chain rule**: `H(X, Y) = H(X) + H(Y | X)`. -/
theorem entropy_prod_eq : s.entropy (fun ω ↦ (X ω, Y ω)) = s.entropy X + s.condEntropy Y X := by
  -- At each point the drops in `log` of the size, to the fibre of `X` and then of `Y`, add up.
  refine (expect_congr rfl fun ω hω ↦ ?_).trans (expect_add_distrib ..)
  calc _ = log #s - log #((s.fibre X ω).fibre Y ω) := by
        rw [← fibre_prod, ← surprisal_eq_log_sub hω]
    _ = s.surprisal X (X ω) + s.condSurprisal Y X ω := by simp [surprisal_eq_log_sub, hω]

/-- **Conditioning reduces entropy**: `H(X | Y) ≤ H(X)`. -/
theorem condEntropy_le_entropy : s.condEntropy X Y ≤ s.entropy X := by
  -- Charge every value of `X` its surprisal. Then its weight is its probability.
  classical
  have weight : ∀ a ∈ s.image X, exp (-s.surprisal X a) = s.prob (X · = a) :=
    forall_mem_image.2 fun ω hω ↦ by rw [surprisal, neg_neg, exp_log (prob_pos hω (by rfl))]
  grw [condEntropy_le_expect (t := fun _ ↦ s.image X) (fun _ ↦ mem_image_of_mem X)
    fun _ ↦ s.surprisal X, sum_congr rfl weight]
  exact expect_le_expect fun ω hω ↦ by simp [sum_prob_eq_one ⟨ω, hω⟩ fun _ ↦ mem_image_of_mem X]

/-- **A bound of Fano type.** From the value of `Y` one either gives up (`T`) or makes a guess `g`
whether `E` holds. On the nonempty set `s`, let every guess be right outside the event `D`. Then
`H(E | Y) ≤ P(T) + 1 / r + P(D) log r` for every `r ≥ 1`. For example, if one never gives up and
`P(D) = δ > 0`, the choice `r = 1 / δ` gives `H(E | Y) ≤ δ (1 + log (1 / δ))`. -/
theorem condEntropy_le_prob_add_of_guess (hs : s.Nonempty) (T g : β → Prop) {D : Ω → Prop}
    (right : ∀ ω ∈ s, ¬T (Y ω) → ¬D ω → (E ω ↔ g (Y ω))) {r : ℝ} (hr : 1 ≤ r) :
    s.condEntropy E Y ≤ s.prob (T <| Y ·) + (r⁻¹ + log r * s.prob D) := by
  -- Use Gibbs' inequality: give the value that was not guessed the odds `1 / ρ`, where `ρ` is `r`,
  -- or `1` on giving up.
  classical
  let ρ (b : β) : ℝ := if T b then 1 else r
  let ℓ (b : β) (a : Prop) : ℝ := if a = g b then 0 else log (ρ b)
  have total (b : β) : log (∑ a ∈ {g b, ¬g b}, exp (-ℓ b a)) ≤ (ρ b)⁻¹ := by
    grw [log_le_sub_one_of_pos (by positivity)]
    simp [ℓ, exp_neg, exp_log (by grind : 0 < ρ b)]
  have log_nonneg : 0 ≤ log r := log_nonneg hr
  have inv_nonneg : 0 ≤ r⁻¹ := by positivity
  calc s.condEntropy E Y ≤ 𝔼 ω ∈ s, (ℓ (Y ω) (E ω) + (ρ (Y ω))⁻¹) := by
        grw [condEntropy_le_expect (t := fun b ↦ {g b, ¬g b}) (by grind) ℓ, total]
    _ ≤ 𝔼 ω ∈ s, ((if T (Y ω) then 1 else 0) + (r⁻¹ + log r * if D ω then 1 else 0)) :=
        expect_le_expect fun ω hω ↦ by
          split_ifs <;> grind [log_one]
    _ = _ := by simp only [expect_add_distrib, expect_const hs, ← mul_expect, prob_eq_expect]

end Finset
