import New.Seed.VertexReduction.Defs

/-!
# Truncation: dropping the tiny terms

This file is the last part of a reduction step in step 1 (Seed): after the pieces of the graphs are
replaced, the power of `1 / 2` is capped, and the error modulo one is bounded. A *weight* is a real
Laurent polynomial, and its *reading* (`Weight.read`) adds modulo one the coefficients at exponents
within given *caps*; norms are distances to the nearest integer. Take fewer than `V` copies of a
disc model (`DiscModel`) of size `t ≥ 2`, and put `n = t ^ 4`. An entry has the coefficient
`(-2) ^ (-q)` and the first exponents `q, χ`, with `q + χ ≥ 2 n`.

Main result (`DiscModel.norm_valueModOne_sub_le`, for `VertexReduction.Main`): if `χ` has the cap
`n V`, the same cap on `q` changes the reading by at most `2 ^ (-V - 1)`. Idea: a product of `k`
entries that is dropped has `χ ≤ n V < q`, so `q > n k` too. Its coefficient is then far below
`δ ^ k / 8 ^ V` for `δ = 2 ^ (-n / 4)`. With `1 / δ` sites, `δ ^ k` sums to at most `4` over the
sets of sites of one copy (`sum_pow_card_le`).
-/

open Finset Circuit
open Fintype (card piFinset)
open Matrix (vecCons vecTail)

namespace PlaneNet

open Weight

variable {I e c t V : ℕ}

/-- **Sum over all subsets.** Let `S` have at most `N` elements. The sum of `N ^ (-#K)` over all
subsets `K` of `S` is at most `4`. It is used for the set of sites, with `N = 2 ^ (t ^ 4 / 4)`. -/
theorem sum_pow_card_le {S : Type} [Fintype S] {N : ℕ} (h : card S ≤ N) :
    ∑ K : Finset S, (N : ℝ)⁻¹ ^ #K ≤ 4 :=
  calc _ = ((N : ℝ)⁻¹ + 1) ^ card S := by simp [← Fintype.sum_pow_mul_eq_add_pow]
    _ ≤ 4 := by
        grw [h, add_comm, Real.one_add_inv_pow_le_exp, Real.exp_one_lt_three]
        · norm_num
        · simp

/-- **Truncation.** Let `𝒟` have a size `t ≥ 2`, and take `I < V` copies, with the bits `x i` on the
legs of the copy `i`. Read the product of their values modulo one (`read`) with the caps `t ^ 4 V`
on the credit `χ` and `cap` on the `c` further exponents, in two ways: with the cap `t ^ 4 V` on the
power `q` of `-1 / 2` too (`valueModOne`), and with no cap on `q`, its variable put to `1`
(`forget`). The difference is within `2 ^ (-V - 1)` of an integer. -/
theorem DiscModel.norm_valueModOne_sub_le (𝒟 : DiscModel e t c) (ht : 2 ≤ t)
    (copies : I < V) (cap : Fin c → ℕ) (x : Fin I → _) :
    ‖𝒟.valueModOne cap V x - read (vecCons (t ^ 4 * V) cap) (forget (∏ i, 𝒟.value (x i)))‖ ≤
      (2 ^ (V + 1))⁻¹ := by
  -- The product has a term for each family `K` of configurations, with the exponents `τ K`.
  classical
  let τ (K : Fin I → _) := ∑ s ∈ univ.sigma K, 𝒟.exponent s.2
  let n := t ^ 4
  let cap' := vecCons (n * V) cap
  -- The cap changes the reading of a family of `k` sites by at most `2 ^ (-m)`, where
  -- `m = n k / 4 + 2 I + V + 1`.
  let δ : ℝ := (2 ^ (n / 4) : ℕ)⁻¹
  let ε : ℝ := (2 ^ (2 * I + (V + 1)))⁻¹
  have tiny (K) : ‖read (vecCons (n * V) cap') (term (τ K)) - read cap' (forget (term (τ K)))‖ ≤
      (∏ i, δ ^ #(K i)) * ε := by
    rw [forget_dyadic]
    by_cases! kept : (∀ i, vecTail (τ K) i ≤ cap' i) → τ K 0 ≤ ↑(n * V)
    · rw [read_cons_dyadic kept, sub_self, norm_zero]
      positivity
    -- A term that is dropped has `χ ≤ n V < q`. As `2 n k ≤ q + χ`, also `n k < q`.
    obtain ⟨within, high⟩ := kept
    let k := #(univ.sigma K)
    have credit : τ K 1 ≤ ↑(n * V) := within 0
    have sites : 2 * n * k ≤ τ K 0 + τ K 1 := mod_cast 𝒟.mul_card_le_sum_exponent ..
    let m := n / 4 * k + (2 * I + (V + 1))
    have room : m ≤ τ K 0 := by
      have few : 4 * (n / 4 * k) ≤ n * k := by grw [← mul_assoc, Nat.mul_div_le]
      have wide : 2 ^ 4 * V ≤ n * V := by grw [ht]
      lia
    calc _ ≤ ‖(((-2) ^ (-τ K 0) : ℝ) : UnitAddCircle)‖ := by
          simp only [read_dyadic]
          split_ifs <;> simp
      _ ≤ (2 ^ τ K 0)⁻¹ := QuotientAddGroup.norm_mk_le_norm.trans_eq (by simp)
      _ ≤ (2 ^ m)⁻¹ := by
          grw [← room, zpow_natCast]
          exact one_le_two
      _ = _ := by simp [δ, ε, m, k, pow_add, pow_mul, mul_comm, prod_pow_eq_pow_sum]
  -- The sum over all families is a product over the copies. Bound each factor by `4`.
  calc _ ≤ ∑ K ∈ piFinset (𝒟.configurations <| x ·), (∏ i, δ ^ #(K i)) * ε := by
        simp only [valueModOne, 𝒟.prod_value, map_sum, ← sum_sub_distrib]
        exact norm_sum_le_of_le _ fun K _ => tiny K
    _ = (∏ i, ∑ K ∈ 𝒟.configurations (x i), δ ^ #K) * ε := by rw [← sum_mul, prod_univ_sum]
    _ ≤ (∏ _ : Fin I, 4) * ε := by
        gcongr
        grw [subset_univ (𝒟.configurations _), sum_pow_card_le 𝒟.card_site]
    _ = _ := by norm_num [ε, pow_add, pow_mul, field]

end PlaneNet
