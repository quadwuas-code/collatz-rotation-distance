import Theorems.Subspace

open Height NumberField Module

-- Match the archived effective theorem by direct type checking.
example :
    ∀ {K : Type} [Field K] [NumberField K] {d n R : ℕ},
    finrank ℚ K = d →
    ∀ (forms : Finset (Fin n → K)), forms.card = R →
    ∀ {η : ℝ},
    (∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n+1) → K) / d ≤ η) →
    ∀ (S : Finset (FinitePlace K))
      (L : InfinitePlace K → Fin n → Fin n → K)
      (M : FinitePlace K → Fin n → Fin n → K),
    (∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms) →
    (∀ v ∈ S, ∀ i, M v i ∈ forms) →
    (∀ w : InfinitePlace K, LinearIndependent K (L w)) →
    (∀ v ∈ S, LinearIndependent K (M v)) →
    ∀ (t : ℕ) {x : Fin n → K}, x ≠ 0 →
    ∀ {H : ℝ}, mulHeight x ≤ H →
    (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      (∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j)) ≤ H ^ (-(n + 1 / (t+1)) : ℝ) →
    2 ^ ((16 * (n+R+1)) ^ (3*n+37) * (t+1)^4 *
      (Nat.log 2 ((d+1)*(t+1)) + 1)^3) *
      (1 + η + Real.log |(discr K : ℝ)| +
       (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d) ≤ Real.log H / d →
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4^n * (n+1)^2 * (1+η) :=
  @Theorems.schmidt_subspace_effective

#check @Theorems.schmidt_subspace_effective
#print axioms Theorems.schmidt_subspace_effective
