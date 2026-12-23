import Lib.Growth.Logarithm

/-!
# The uniform law on a finite set

This file is general background: elementary probability on a finite set `s` with the uniform law. A
random variable is any function `X` on `s`, an event is a predicate, and its probability `s.prob E`
is the proportion of the points that satisfy it. The mean `𝔼 ω ∈ s` is Mathlib's `Finset.expect`; it
is `0` for empty `s`. To condition on `X` is to replace `s` by a fibre of `X` (`fibre`). A local
variable on `SampleSpace` (`Lib.Probability.SampleSpace`) is a function on a finite set of patterns,
and `Lib.Entropy.Basic` applies these notions to it there.

The main facts are the law of total expectation (`expect_expect_fibre`), the independence of the two
factors of a product (`prob_product_and`) and Markov's inequality (`mul_prob_le_expect`) with
its reverse (`one_lt_mul_prob_nonneg`). The file is used in `Lib.Entropy.Uniform`,
`Lib.Probability.Quantile` and `New.Corollaries.SumProduct`.
-/

open Real
open scoped BigOperators

namespace Finset

variable {Ω Ω' α β : Type*} (s : Finset Ω)

open Classical in
/-- The fibre of `X` through `ω`: the points of `s` at which `X` takes the same value as at `ω`. -/
noncomputable def fibre (X : Ω → α) (ω : Ω) : Finset Ω := {ω' ∈ s | X ω' = X ω}

open Classical in
/-- The probability of the event `E` for the uniform law on `s`: the proportion of the points of `s`
that satisfy `E`. It is `0` if `s` is empty. -/
noncomputable def prob (E : Ω → Prop) : ℝ := #{ω ∈ s | E ω} / #s

variable {s} {X : Ω → α} {Y : Ω → β} {E F : Ω → Prop}

/-! ### Two auxiliary facts on subsets, for `New.Corollaries.SumProduct` -/

/-- A local gain shows in the mean. Let `f` exceed `g` by at least `d` on a subset `t` of `s`, and
let `g ≤ f` on the rest of `s`. If the mean of `f` over `s` is at most that of `g`, then the mean of
`d` over `t` is at most `0`. -/
theorem expect_nonpos_of_subset {t : Finset Ω} {f g d : Ω → ℝ} (subset : t ⊆ s)
    (inside : ∀ ω ∈ t, g ω + d ω ≤ f ω) (outside : ∀ ω ∈ s, ω ∉ t → g ω ≤ f ω)
    (le : 𝔼 ω ∈ s, f ω ≤ 𝔼 ω ∈ s, g ω) : 𝔼 ω ∈ t, d ω ≤ 0 := by
  have sum_le := calc ∑ ω ∈ t, d ω
    _ ≤ ∑ ω ∈ t, (f ω - g ω) := sum_le_sum (by simpa only [le_sub_iff_add_le'])
    _ ≤ ∑ ω ∈ s, (f ω - g ω) := sum_le_sum_of_subset_of_nonneg subset (by simpa)
    _ ≤ 0 := by grw [← card_mul_expect, expect_sub_distrib, le, sub_self, mul_zero]
  grw [expect_eq_sum_div_card, sum_le, zero_div]

/-- The logarithm of the size of a set is monotone. This includes the empty set, as `log 0 = 0`. -/
theorem log_card_le_log_card {t : Finset Ω} (subset : t ⊆ s) : log #t ≤ log #s :=
  log_natCast_le_log_natCast (card_le_card subset)

/-! ### Fibres -/

@[simp] theorem mem_fibre {ω ω' : Ω} : ω' ∈ s.fibre X ω ↔ ω' ∈ s ∧ X ω' = X ω := by
  simp [fibre]

theorem fibre_subset (ω : Ω) : s.fibre X ω ⊆ s := fun _ h ↦ (mem_fibre.1 h).1

theorem fibre_nonempty {ω : Ω} (hω : ω ∈ s) : (s.fibre X ω).Nonempty := ⟨ω, by simp [hω]⟩

theorem fibre_congr {ω ω' : Ω} (h : X ω = X ω') : s.fibre X ω = s.fibre X ω' := by
  rw [fibre, fibre, h]

/-- A fibre of the pair `(X, Y)` is a fibre of `Y` inside a fibre of `X`. -/
theorem fibre_prod (ω : Ω) : s.fibre (fun ω ↦ (X ω, Y ω)) ω = (s.fibre X ω).fibre Y ω := by
  ext
  simp [and_assoc]

/-- One part of a partition can be cut by the values of a function `Y`: the part of `ω₀` splits
into the fibres of `Y`, and the other parts stay. -/
theorem _root_.Finpartition.exists_split [DecidableEq Ω] (P : Finpartition s) (ω₀ : Ω) (Y : Ω → α) :
    ∃ P' : Finpartition s, ∀ ω ∈ s, ∀ ω' ∈ s,
      P'.part ω = P'.part ω' ↔ P.part ω = P.part ω' ∧ (P.part ω = P.part ω₀ → Y ω = Y ω') := by
  -- Take the fibres of a label: the old part, with the value of `Y` inside the part of `ω₀`.
  classical
  let label (ω : Ω) := (P.part ω, if P.part ω = P.part ω₀ then some (Y ω) else none)
  refine ⟨.ofSetSetoid (.ker label) s, fun ω hω ω' hω' ↦ ?_⟩
  rw [← Finpartition.mem_part_iff_part_eq_part _ hω hω', Finpartition.mem_part_ofSetSetoid_iff_rel,
    Setoid.ker_def]
  -- Compare the labels inside and outside the part of `ω₀`.
  grind

/-! ### Probabilities -/

theorem prob_nonneg : 0 ≤ s.prob E := by
  unfold prob
  positivity

theorem prob_le_one : s.prob E ≤ 1 := by
  grw [prob, card_filter_le, div_self_le_one]

/-- The probability of an event is the mean of its indicator. -/
theorem prob_eq_expect [DecidablePred E] : s.prob E = 𝔼 ω ∈ s, if E ω then (1 : ℝ) else 0 := by
  rw [prob, expect_eq_sum_div_card, sum_boole]
  congr!

/-- The mean of a function of `X` is a sum over the values of `X`. -/
theorem expect_comp_eq_sum {t : Finset α} (maps : ∀ ω ∈ s, X ω ∈ t) (f : α → ℝ) :
    𝔼 ω ∈ s, f (X ω) = ∑ a ∈ t, s.prob (X · = a) * f a := by
  classical
  simp only [prob_eq_expect, expect_mul, ← expect_sum_comm]
  exact expect_congr rfl (by simp +contextual [maps])

/-- The law of total expectation for a quantity `f t ω` that depends not only on a point `ω` but
also on its fibre `t`. -/
theorem expect_expect_fibre_self (Y : Ω → β) (f : Finset Ω → Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f (s.fibre Y ω) ω' = 𝔼 ω ∈ s, f (s.fibre Y ω) ω := by
  -- Exchange the two sums, which run over the pairs of points in one fibre `t ω = t ω'`.
  set t := s.fibre Y
  simp only [expect_eq_sum_div_card, sum_div (t _)]
  congr 1
  calc _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω) ω' / #(t ω) := sum_comm' (by grind [mem_fibre])
    _ = ∑ ω' ∈ s, ∑ ω ∈ t ω', f (t ω') ω' / #(t ω') := by
        congr! 2 with _ _ _ mem
        rw [show t _ = t _ from fibre_congr (mem_fibre.1 mem).2]
    _ = _ := sum_congr rfl fun _ mem ↦ by simp [t, mul_div_cancel₀, (fibre_nonempty mem).ne_empty]

/-- **Law of total expectation.** The mean of `f` over `s` is the mean of its means over the fibres
of `Y`. -/
theorem expect_expect_fibre (Y : Ω → β) (f : Ω → ℝ) :
    𝔼 ω ∈ s, 𝔼 ω' ∈ s.fibre Y ω, f ω' = 𝔼 ω ∈ s, f ω :=
  expect_expect_fibre_self Y fun _ ↦ f

/-- **Law of total probability**, for an event `E t` that may depend on the fibre `t` of the
point. -/
theorem expect_prob_fibre (Y : Ω → β) (E : Finset Ω → Ω → Prop) :
    𝔼 ω ∈ s, (s.fibre Y ω).prob (E (s.fibre Y ω)) = s.prob fun ω ↦ E (s.fibre Y ω) ω := by
  classical simpa only [prob_eq_expect] using
    expect_expect_fibre_self Y fun t ω ↦ if E t ω then 1 else 0

theorem prob_mono (h : ∀ ω ∈ s, E ω → F ω) : s.prob E ≤ s.prob F := by
  classical
  simp only [prob_eq_expect]
  exact expect_le_expect (by grind)

theorem prob_congr (h : ∀ ω ∈ s, E ω ↔ F ω) : s.prob E = s.prob F :=
  (prob_mono fun ω hω ↦ (h ω hω).mp).antisymm (prob_mono fun ω hω ↦ (h ω hω).mpr)

theorem prob_eq_zero_iff : s.prob E = 0 ↔ ∀ ω ∈ s, ¬ E ω := by
  simp +contextual [prob, eq_empty_iff_forall_notMem]

theorem prob_pos {ω : Ω} (hω : ω ∈ s) (hE : E ω) : 0 < s.prob E :=
  prob_nonneg.lt_of_ne' fun zero ↦ prob_eq_zero_iff.1 zero ω hω hE

theorem prob_eq_one (hs : s.Nonempty) (h : ∀ ω ∈ s, E ω) : s.prob E = 1 := by
  classical simp [prob, filter_true_of_mem h, hs.ne_empty]

theorem prob_not (hs : s.Nonempty) : s.prob (fun ω ↦ ¬ E ω) = 1 - s.prob E := by
  classical
  rw [← expect_const hs 1, prob_eq_expect, prob_eq_expect, ← expect_sub_distrib]
  exact expect_congr rfl (by grind)

/-- The union bound for two events. -/
theorem prob_or_le : s.prob (fun ω ↦ E ω ∨ F ω) ≤ s.prob E + s.prob F := by
  classical
  simp only [prob_eq_expect, ← expect_add_distrib]
  exact expect_le_expect (by grind)

/-! ### Products -/

/-- **Product formula.** The uniform law on a product is the product of the uniform laws. -/
theorem prob_product (s : Finset Ω) (t : Finset Ω') (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = s.prob E * t.prob G := by
  classical
  simp only [prob, div_mul_div_comm, ← Nat.cast_mul, ← card_product, ← filter_product]

/-- The first marginal of the uniform law on a product, with a nonempty second factor, is
uniform. -/
theorem prob_product_fst {t : Finset Ω'} (ht : t.Nonempty) (E : Ω → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1) = s.prob E := by
  simpa [prob_eq_one ht] using prob_product s t E fun _ ↦ True

/-- The second marginal of the uniform law on a product, with a nonempty first factor, is
uniform. -/
theorem prob_product_snd (hs : s.Nonempty) {t : Finset Ω'} (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ G ω.2) = t.prob G := by
  simpa [prob_eq_one hs] using prob_product s t (fun _ ↦ True) G

/-- **Independence of the factors.** On a product, an event that depends on the first coordinate and
an event that depends on the second are independent. Unlike in `prob_product`, all three
probabilities are taken on the product. -/
theorem prob_product_and {t : Finset Ω'} (E : Ω → Prop) (G : Ω' → Prop) :
    (s ×ˢ t).prob (fun ω ↦ E ω.1 ∧ G ω.2) = (s ×ˢ t).prob (E ·.1) * (s ×ˢ t).prob (G ·.2) := by
  obtain empty | nonempty := (s ×ˢ t).eq_empty_or_nonempty
  · simp [empty, prob]
  · rw [prob_product, prob_product_fst nonempty.snd, prob_product_snd nonempty.fst]

/-! ### Markov's inequality -/

/-- **Markov's inequality.** If `f` is nonnegative on `s` and at least `L` on the event `E`, then
`L` times the probability of `E` is at most the mean of `f`. -/
theorem mul_prob_le_expect {f : Ω → ℝ} {L : ℝ} (hf : ∀ ω ∈ s, 0 ≤ f ω)
    (hE : ∀ ω ∈ s, E ω → L ≤ f ω) : L * s.prob E ≤ 𝔼 ω ∈ s, f ω := by
  classical
  rw [prob_eq_expect, mul_expect]
  exact expect_le_expect (by grind)

/-- **Reverse Markov inequality.** Let `s` be nonempty, `u > 1` and `L ≥ 0`. A variable on `s` that
is at most `u L` and has a mean of at least `L` is nonnegative with probability above `1 / u`. -/
theorem one_lt_mul_prob_nonneg {f : Ω → ℝ} {L u : ℝ} (hs : s.Nonempty) (hu : 1 < u) (hL : 0 ≤ L)
    (le : ∀ ω ∈ s, f ω ≤ u * L) (le_mean : L ≤ 𝔼 ω ∈ s, f ω) :
    1 < u * s.prob (0 ≤ f ·) := by
  by_cases! all : ∀ ω ∈ s, 0 ≤ f ω
  · rwa [prob_eq_one hs all, mul_one]
  obtain ⟨ω₀, hω₀, neg⟩ := all
  have lt := calc L ≤ 𝔼 ω ∈ s, f ω := le_mean
    _ < 𝔼 ω ∈ s, L * (u * if 0 ≤ f ω then 1 else 0) :=
        expect_lt_expect (fun ω hω ↦ by split_ifs <;> linarith [le ω hω])
          ⟨ω₀, hω₀, by simpa [neg.not_ge]⟩
    _ = L * (u * s.prob (0 ≤ f ·)) := by simp only [← mul_expect, prob_eq_expect]
  exact lt_of_mul_lt_mul_left (by rwa [mul_one]) hL

end Finset
