import Lib.Analysis.SumBounds
import Lib.Entropy.Uniform
import Lib.Probability.Independent

/-!
# Shannon entropy

This file defines the Shannon entropy `H(X) = -∑ P(X = a) log P(X = a)` and proves its basic
inequalities. In step 5 of the overview the filtration of a random variable has `H` as its squared
norm, and step 7 estimates heights by entropies. All variables live on one space, `SampleSpace`
(`Lib.Probability.SampleSpace`), a countable product of rings `ℤ / q` with independent uniform
coordinates; so there is always room for further independent variables. A *pattern* `w : Pattern I`
is a tuple of values for the coordinates in a finite set `I`. A variable is *local*
(`DependsOnFinite`) if it is a function of a pattern, and `Uniform` if it also takes all values in a
finite set equally often. So every local variable is a function `κ ∘ T` of a uniform `T`, and
`Discrete.entropy` of it is `Finset.entropy` of `κ` (`Uniform.entropy_comp`); no measure is needed.

A function of a local variable `X` has at most the entropy of `X` (`entropy_le_of_factorsThrough`),
and `H(X, Y) ≤ H(X) + H(Y)` (`entropy_pair_le`), with equality for independent variables on a
product (`entropy_prodMap`). Gibbs' inequality (`Finset.gibbs_inequality`) bounds the entropy of
integer vectors by their mean absolute value (`entropy_le_of_expect_abs_le`) or their mean square
(`entropy_le_of_expect_sq_le`).

Reference: Cover, Thomas, Elements of Information Theory, 2nd ed., 2006, ch. 2.
-/

open Function Filter Real Finset
open scoped BigOperators

namespace Discrete

variable {Γ Δ α β : Type} [Fintype Γ] [Fintype Δ]

/-!
### Means and entropy under a balanced map

These lemmas show that the entropy does not depend on the set of coordinates on which it is
computed.
-/

/-- If `f` is balanced, that is, all its fibres have the same size, then `φ ∘ f` has the same mean
as `φ`. -/
theorem IsBalanced.expect_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (φ : Δ → ℝ) :
    𝔼 x, φ (f x) = 𝔼 y, φ y := by
  -- `f` is the first coordinate of a bijection of `Γ` with `Δ × γ`; average over `γ` first.
  obtain ⟨γ, r, bijective⟩ := hf
  have : Nonempty Δ := .map f ‹_›
  have : Nonempty γ := .map r ‹_›
  have := Finite.of_surjective r (Prod.snd_surjective.comp bijective.2)
  have := Fintype.ofFinite γ
  calc 𝔼 x, φ (f x) = 𝔼 p : Δ × γ, φ p.1 := Fintype.expect_bijective _ bijective _ _ fun _ ↦ rfl
    _ = 𝔼 y, φ y := by simp [← univ_product_univ, expect_product]

/-- The preimage of an event under a balanced map has the same probability as the event. -/
theorem IsBalanced.prob_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (p : Δ → Prop) :
    univ.prob (p <| f ·) = univ.prob p := by
  classical simpa only [prob_eq_expect] using hf.expect_comp (if p · then 1 else 0)

/-- If `f` is balanced, then `κ ∘ f` has the same entropy as `κ`. -/
theorem IsBalanced.entropy_comp [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) (κ : Δ → α) :
    univ.entropy (κ ∘ f) = univ.entropy κ := by
  simp only [Finset.entropy, surprisal, ← hf.expect_comp, ← hf.prob_comp, comp_apply]

/-- A balanced map takes all values in `Δ` equally often, so its entropy is `log |Δ|`. -/
theorem IsBalanced.entropy_eq [Nonempty Γ] {f : Γ → Δ} (hf : IsBalanced f) :
    univ.entropy f = log (Fintype.card Δ) := by
  have := Nonempty.map f ‹_›
  refine (hf.entropy_comp id).trans ?_
  classical simp [Finset.entropy, surprisal, prob_eq_expect, expect_eq_sum_div_card]

/-! ### Independent variables and short integer vectors -/

/-- **Additivity of entropy for independent variables.** On `Γ × Δ`, the joint entropy of a function
of the first member and a function of the second member is the sum of their entropies. -/
theorem entropy_prodMap (f : Γ → α) (g : Δ → β) : univ.entropy (Prod.map f g) =
    univ.entropy (fun p : Γ × Δ => f p.1) + univ.entropy (fun p : Γ × Δ => g p.2) := by
  -- The probabilities multiply, so the surprisals add.
  refine (expect_congr rfl fun x mem ↦ ?_).trans (expect_add_distrib ..)
  have independent : univ.prob (Prod.map f g · = Prod.map f g x) =
      univ.prob (fun p : Γ × Δ ↦ f p.1 = f x.1) * univ.prob fun p : Γ × Δ ↦ g p.2 = g x.2 := by
    simpa [Prod.ext_iff] using prob_product_and (s := univ) (t := univ) (f · = f x.1) (g · = g x.2)
  simp only [surprisal, independent]
  rw [log_mul (prob_pos mem (by rfl)).ne' (prob_pos mem (by rfl)).ne', neg_add]

/-- Let `κ` be a random integer vector whose coordinates are indexed by `Δ` and each have mean
absolute value at most `b`. Then its entropy is at most `|Δ| (log (1 + 2 / s) + s b)` for every
`s > 0`. The choice `s = 1 / b` gives `|Δ| (log (1 + 2 b) + 1)`. -/
theorem entropy_le_of_expect_abs_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {b s : ℝ} (pos : 0 < s)
    (le : ∀ i, 𝔼 x, |(κ x i : ℝ)| ≤ b) :
    univ.entropy κ ≤ Fintype.card Δ * (log (1 + 2 / s) + s * b) := by
  -- Let `t` consist of `0` and all values of the coordinates. The weights `exp (-s |z|)` of its
  -- members add up to at most `1 + 2 / s`.
  classical
  let ℓ (z : ℤ) := s * |(z : ℝ)|
  let t := insert 0 (univ.image (uncurry κ))
  have total : ∑ z ∈ t, exp (-ℓ z) ≤ 1 + 2 / s := by
    simpa [ℓ, ← exp_nat_mul, mul_comm] using sum_exp_neg_pow_natAbs_le pos t
  -- Apply Gibbs' inequality to the products of the weights.
  calc univ.entropy κ ≤ 𝔼 x, ∑ i, ℓ (κ x i) + log (∏ _ : Δ, ∑ z ∈ t, exp (-ℓ z)) := by
        grw [gibbs_inequality univ_nonempty (t := Fintype.piFinset fun _ => t)
          (by simp [t]) fun a => ∑ i, ℓ (a i)]
        simp only [← sum_neg_distrib, exp_sum, prod_univ_sum, le_rfl]
    _ = ∑ i, (log (∑ z ∈ t, exp (-ℓ z)) + s * 𝔼 x, |(κ x i : ℝ)|) := by
        simp [ℓ, expect_sum_comm, mul_expect, sum_add_distrib, add_comm]
    _ ≤ _ := by grw [le, total, sum_const, card_univ, nsmul_eq_mul]

/-- **Entropy is bounded by the second moment.** Let `κ` be a random integer vector whose
coordinates are indexed by the finite type `Δ`, and let every coordinate have mean square at most
`v ≥ 1`. Then the entropy of the whole vector is at most `|Δ| (log v / 2 + 4)`. The constant `4` is
crude; for large `v` the best one tends to the Gaussian value `log (2 π e) / 2`, about `1.42`. -/
theorem entropy_le_of_expect_sq_le [Nonempty Γ] {κ : Γ → Δ → ℤ} {v : ℝ} (hv : 1 ≤ v)
    (le : ∀ i, 𝔼 x, (κ x i : ℝ) ^ 2 ≤ v) :
    univ.entropy κ ≤ Fintype.card Δ * (log v / 2 + 4) := by
  -- By Cauchy–Schwarz the mean absolute value is at most `√v`.
  have mean (i) : 𝔼 x, |(κ x i : ℝ)| ≤ √v := by
    grw [← le i, ← le_sqrt_of_sq_le]
    simpa using expect_mul_sq_le_sq_mul_sq univ (fun x => |(κ x i : ℝ)|) fun _ => 1
  have le_three_mul : 1 + 2 / (√v)⁻¹ ≤ 3 * √v := by
    rw [div_inv_eq_mul]
    linarith [one_le_sqrt.2 hv]
  grw [entropy_le_of_expect_abs_le (s := (√v)⁻¹) (by positivity) mean, le_three_mul,
    log_mul three_ne_zero (by positivity), log_le_self (x := 3) zero_le_three,
    log_sqrt (by positivity)]
  exact le_of_eq (by field)

/-! ### Entropy on the sample space -/

/-- The Shannon entropy `H(X) = -∑ P(X = a) log P(X = a)` of a random variable `X` on `SampleSpace`,
a countable product of finite rings with independent uniform coordinates. The outcome
`ofPattern I w` has the pattern `w` on the finite set `I` and is zero elsewhere. In this way
`X` becomes a variable on the finite set of the patterns on `I`, and `H(X)` is the limit of its
entropy as `I` grows. If `X` depends on only finitely many coordinates, the limit exists: the
entropy is constant as soon as `I` contains them. Where there is no limit, the value is
unspecified. -/
noncomputable def entropy (X : SampleSpace → α) : ℝ :=
  limUnder atTop fun I => univ.entropy (X ∘ ofPattern I)

variable {X : SampleSpace → α} {Y : SampleSpace → β} {T : SampleSpace → Γ}

/-- For a variable `T` that is uniform on `Γ`, the entropy of `κ ∘ T` is that of `κ` on `Γ`. -/
theorem Uniform.entropy_comp (hT : Uniform T) (κ : Γ → α) : entropy (κ ∘ T) = univ.entropy κ := by
  refine (tendsto_const_nhds.congr' (hT.eventually_exists_eq_comp_pattern.mono ?_)).limUnder_eq
  rintro I ⟨f, hf, rfl⟩
  simp only [← hf.entropy_comp κ, comp_def, ofPattern, pattern_updateFinset]

/-- A constant has entropy zero. -/
theorem entropy_const (a : α) : entropy (fun _ => a) = 0 :=
  ((uniform_pattern ∅).entropy_comp fun _ => a).trans (by simp [Finset.entropy])

/-- A function `Y` of a local variable `X` has at most the entropy of `X`. -/
theorem entropy_le_of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    entropy Y ≤ entropy X := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and (hX.of_factorsThrough h)
  simp only [(uniform_pattern I).entropy_comp]
  exact Finset.entropy_le_of_factorsThrough ((pattern_surjective I).forall₂.2 h)

/-- **Subadditivity**: `H(X, Y) ≤ H(X) + H(Y)` for local variables. -/
theorem entropy_pair_le (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    entropy (pair X Y) ≤ entropy X + entropy Y := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  calc _ = univ.entropy fun w => (f w, g w) := (uniform_pattern I).entropy_comp fun w => (f w, g w)
    _ ≤ univ.entropy f + univ.entropy g := by grw [entropy_prod_eq, condEntropy_le_entropy]
    _ = _ := by simp only [(uniform_pattern I).entropy_comp]

-- Unification must not look inside the limit.
attribute [irreducible] entropy

end Discrete
