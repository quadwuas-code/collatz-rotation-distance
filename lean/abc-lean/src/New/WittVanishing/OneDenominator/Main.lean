import New.WittVanishing.OneDenominator.Rounds

/-!
# The Witt vanishing theorem for one denominator

This is the main file of the folder: it proves the case of one chart (`HasVanishing`, explained in
`OneDenominator.Defs`) of step 8 of the overview, the Witt vanishing theorem; `WittVanishing.Range`
reads it. Let `y` be integers of a number field `F` that solve equations `ρ`, with `y_l` at most
about `t ^ c_l`, where `t ∈ ℕ` is the value of one variable `u`. Let `M`, prime to `t`, be a common
denominator of some fractions in `y`. Classically, let `G` be a polynomial in these, so that the
denominator of `G(y)` is a power of `M`. If `t ^ k G(y) = P(y)` for a polynomial `P` of weighted
degree `k - 1` with small coefficients, then `P(y)` has house at most about `t ^ (k - 1)` and is
divisible by `t ^ k`; so `G(y) = 0`. In the analogue `G` is a polynomial over `𝔽̄_p` in Witt
coordinates, and `u ^ k` need only clear its poles where `ρ` and the `G` of earlier rounds are
small, as measured by valuations.

Main result: `hasVanishing_of_smallInterpolants`. It chooses `t` and `errorRatio`, and
`ScaledSolution.hasVanishingChain` (in `Rounds`) the prime `p`. There the solution maps to `ℤ_p`,
`OneDenominator.ReductionToForms` passes from the `G` to forms, and `OneDenominator.Rounds` shows
that these vanish.
-/

open NumberField WittJet

namespace WittVanishing

/-- If `k` is large against the number `w ≥ n` of Witt coordinates, then `k ^ (4 s + 11)` is as
large against `w n` as an error ratio has to be (`JetScales.mul_le_errorRatio`). -/
private theorem mul_le_pow_of_mul_le {s n w k : ℕ} (w_pos : 0 < w) (n_le : n ≤ w)
    (hk : 2 ^ 12 * w ≤ k) : 2 ^ 113 * (w * n) ≤ k ^ (4 * s + 11) := calc
  _ ≤ 2 ^ 113 * w ^ 2 := by grw [n_le, sq]
  _ ≤ 2 ^ (12 * 11) * w ^ 11 := Nat.mul_le_mul (Nat.pow_le_pow_right two_pos (by omega))
      (Nat.pow_le_pow_right w_pos (by omega))
  _ ≤ k ^ 11 := by grw [pow_mul, ← mul_pow, hk]
  _ ≤ _ := Nat.pow_le_pow_right (by omega) le_add_self

/-- **Witt vanishing theorem for one denominator.** Let the subring `R` of `𝓞 F` have small
interpolants for the scales `S` of heights (`HeightScales`), with unit `J` and degree bound `W`. Let
`k`, `e ∈ ℕ` and `Λ` obey the four inequalities explained at the end. Let `θ = e J`, and let
`0 ≠ M ∈ R` have size at most `k θ - 1` (house at most `exp (k θ - 1)`). Then some `t ∈ ℕ` with
`θ ≤ log t ≤ 2 θ` has this property (`HasVanishing`). Take a system in at most `a` variables with
weights `c_l ≥ 1`, a denominator `d` of weight at most `k - c_l`, relations of degree at most `k`
and `ℓ¹`-norm at most `2 ^ k` in the entries and in elements of `R` of size at most `Λ`, inverted
polynomials bounded alike, and a solution `y` in `R` with `y_l` of size at most `c_l log t + 1`,
`d(y) = M` and `y_u = t` (`IsSolution`).
For arbitrarily large `p` there is a vanishing chain of `s` rounds in Witt vectors of length `n`
(`HasVanishingChain`): sets `Tᵢ` of valuations at which the relations are small, and a point `π`. If
`G` has degree at most `k` in the Witt coordinates and `ū ^ k G` is bounded on `Tᵢ` like a
polynomial of degree `k` and weighted degree `k - 1` for the weights `c_l + n` (`atlas`), then `G`
is small on `Tᵢ₊₁`, and `π G = 0` if `i < s`.

Small interpolants (`SmallInterpolants`) are a point `ξ` over `𝓞 F` of size at most `W² J`, with few
coordinates, and `m ≠ 0` such that for each `x ∈ R` some polynomial over `ℤ` agrees with the
constant `m x` to order `n` at `ξ`, has total degree at most `S.L ^ 4` and has `houseNorm` (a sum
over its terms at `ξ`) at most `exp J * house x + exp (W² J)`. For `R = ℤ` constants will do. They
serve to show that the filtrations by digits of a fraction of house at most about one have their
height, up to a small error, at the primes of its denominator (`residualHeight_linePoint_le`), which
gives the Liouville inequality for filtrations.

The constants, in the order `k ≪ errorRatio ≪ e`: `b = 2 (s + 3) a n` bounds the number of Witt
coordinates of `s + 2` tuples of `a + 1` variables, and `2 ^ 12 b ≤ k` (`hk`) lets
`k ^ (4 s + 11)` serve as `errorRatio`. Then `e` is at least
`k ^ (80 (s + 3) b) ≥ errorRatio ^ (20 b)` (`le_e`). The largest denominator `t ^ k³` has
logarithm about `k³ e J`, where `k³ e ≤ W`, and the constants are small against the unit:
`k³ e Λ ≤ J`. The proof takes `t = t₀ ^ (e W⁴)`, so the field `ScaledSolution.e` is `e W⁴`. -/
theorem hasVanishing_of_smallInterpolants {F : Type} [Field F] [NumberField F]
    {R : Subring (𝓞 F)} {a s n k e : ℕ} {Λ : ℝ} {S : DigitHeight.HeightScales F n}
    (interpolants : S.SmallInterpolants R) (hk : 2 ^ 13 * (s + 3) * a * n ≤ k)
    (le_e : k ^ (160 * ((s + 3) ^ 2 * a * n)) ≤ e) (le_W : k ^ 3 * e ≤ S.W)
    (Λ_le : Λ ≤ S.J / (k ^ 3 * e : ℕ))
    {M : 𝓞 F} (M_mem : M ∈ R.logHouseBall (k * (e * S.J) - 1)) (ne_zero : M ≠ 0) :
    ∃ t : ℕ, Real.log t ∈ Set.Icc (e * S.J) (2 * (e * S.J)) ∧ HasVanishing R a s n k Λ M t := by
  -- Take `t = t₀ ^ (e W⁴)` for a natural number `t₀` prime to `M` with `W⁴ log t₀ ≈ J`.
  have J_pos := S.J_pos
  have size_le := calc k * (e * S.J) - 1
    _ ≤ (k * e : ℕ) * S.J := by simp [mul_assoc]
    _ ≤ S.W * S.J := by grw [Nat.le_self_pow three_ne_zero k, le_W]
    _ ≤ S.J ^ 2 := S.scales.le_monomial
  obtain ⟨t₀, coprime, log_mem⟩ :
      ∃ t₀ : ℕ, IsCoprime (t₀ : 𝓞 F) M ∧ S.W ^ 4 * Real.log t₀ ∈ Set.Icc S.J (2 * S.J) :=
    S.exists_isCoprime_mul_log_mem_Icc ne_zero (R.logHouseBall_mono size_le M_mem).2
  let t := t₀ ^ (e * S.W ^ 4)
  have log_eq : Real.log t = e * (S.W ^ 4 * Real.log t₀) := by simp [t, mul_assoc]
  have le_log : e * S.J ≤ Real.log t := by grw [log_eq, log_mem.1]
  refine ⟨t, ⟨le_log, by grw [log_eq, log_mem.2, mul_left_comm]⟩, ?_⟩
  -- Let `y` be a solution of a system `D`.
  intro ι _ D variables_le y z (solution : D.IsSolution R t Λ M y z)
  -- The number `w` of Witt coordinates is at most `b`, as `(s + 2) (a + 1) ≤ 2 (s + 3) a`.
  let w := Fintype.card (WittIndex D.Coordinate n)
  have a_pos : 0 < a := (Fintype.card_pos_iff.2 ⟨D.u⟩).trans_le variables_le
  have w_le : w ≤ 2 * (s + 3) * a * n := by
    grw [show w = _ from D.card_wittIndex, Fintype.card_option, variables_le]
    exact Nat.mul_le_mul_right _ (by nlinarith only [a_pos])
  have mul_card_le : 2 ^ 12 * w ≤ k := by linarith
  have w_pos : 0 < w := S.depth_pos.trans_le D.n_le_card_wittIndex
  have k_pos : 0 < k := D.k_pos
  -- So `ε` can serve as the error ratio, as `ε ^ (20 w) ≤ k³ e`.
  let ε := k ^ (4 * s + 11)
  have ε_pos : 0 < ε := pow_pos k_pos _
  have pow_le : ε ^ (20 * w) ≤ k ^ 3 * e := calc
    _ ≤ k ^ (160 * ((s + 3) ^ 2 * a * n)) := by
      -- Here `4 s + 11 ≤ 4 (s + 3)` and `4 · 20 · 2 = 160`.
      grw [← pow_mul, w_le]
      exact Nat.pow_le_pow_right k_pos (by lia)
    _ ≤ e := le_e
    _ ≤ k ^ 3 * e := Nat.le_mul_of_pos_left e (pow_pos k_pos 3)
  -- Add to the scales `S` the error ratio and the largest denominator `t ^ k³`, a power of `t₀`.
  let X : JetScales R n D.Coordinate :=
    { S with
      interpolants, t₀, log_mem
      maxExponent := k ^ 3 * e * S.W ^ 4
      maxExponent_le := by grw [le_W, ← pow_succ']
      errorRatio := ε
      nonempty_wittIndex := Fintype.card_pos_iff.1 w_pos
      mul_le_errorRatio := mul_le_pow_of_mul_le w_pos D.n_le_card_wittIndex mul_card_le
      pow_le := by grw [pow_le] }
  -- The solution fits these scales, so it has vanishing chains.
  have M_mem' : M ∈ R.logHouseBall (k * Real.log t - 1) :=
    R.logHouseBall_mono (by grw [le_log]) M_mem
  have Λ_le' : Λ ≤ S.J / ε := by grw [Λ_le, ← pow_le, ← Nat.le_self_pow (by omega)]
  let scaled : D.ScaledSolution R :=
    { X with
      e := e * S.W ^ 4, exponent_eq := mul_assoc ..
      mul_card_le, le_errorRatio := le_rfl
      y, z, isSolution := solution.mono Λ_le'
      denValue := M, ne_zero, coprime, denValue_mem := M_mem' }
  exact scaled.hasVanishingChain

end WittVanishing
