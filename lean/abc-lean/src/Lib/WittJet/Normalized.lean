import Lib.WittJet.Hasse

/-!
# Normalised weights of Witt coordinates

This file defines the weights in which the proof of the Witt vanishing theorem measures degrees and
orders of vanishing. Let `p` be a prime and `K` a commutative ring. `JetRing K ι n` is the ring of
jet polynomials: polynomials over `K` in the coordinates `(l, j)` of Witt vectors, where `j` stays
below the depth `n`.

Witt arithmetic is homogeneous when the `j`-th coordinate has weight `p ^ j`. These weights grow
with `p`, so we divide by that of the last and heaviest coordinate; then bounds on degrees need not
depend on `p`. The *normalised weight* of `(l, j)` is `p ^ j / p ^ (n - 1)`; in depth three the
weights are `1 / p ^ 2`, `1 / p` and `1`. Given real numbers `ω l`, the *normalised `ω`-weight* of
`(l, j)` is `ω l` times that (`normalizedWeight p ω`). It is the `coordWeight` for the weights
`ω l / p ^ (n - 1)` of the vectors. If `ω = 1`, the bound `k` means the bound `k * p ^ (n - 1)` for
the weights `p ^ j` (`weightLE_normalizedWeight_one`).
-/

open MvPolynomial

noncomputable section

namespace WittJet

variable {ι : Type*} (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)

variable {n} in
/-- The normalised `ω`-weight `ω l * p ^ j / p ^ (n - 1)` of the Witt coordinate `(l, j)`. For
`ω = 1` the last coordinate of each vector has weight one, the one before it `1 / p`, and so on. -/
abbrev normalizedWeight (ω : ι → ℝ) : WittIndex ι n → ℝ :=
  coordWeight p n (ω / (p : ι → ℝ) ^ (n - 1))

variable {n} in
/-- The normalised weight of a monomial is its weighted degree for the weights `p ^ j`, divided by
`p ^ (n - 1)`. -/
theorem weight_normalizedWeight (a : WittIndex ι n →₀ ℕ) :
    a.weight (normalizedWeight p 1) = monomialWeight p a / p ^ (n - 1) :=
  (weight_coordWeight_const (1 / p ^ (n - 1) : ℝ) a).trans (by ring)

/-- A jet polynomial has normalised weight at most `k` if and only if its weighted degree for the
weights `p ^ j` is at most `k * p ^ (n - 1)`. -/
theorem weightLE_normalizedWeight_one [NeZero p] (k : ℕ) :
    weightLE K (normalizedWeight p (1 : ι → ℝ)) k = totalWeightLE p K n (k * p ^ (n - 1)) := by
  ext F
  have pos : (0 : ℝ) < p ^ (n - 1) := mod_cast Nat.pos_of_neZero _
  simp_rw [mem_weightLE, weight_normalizedWeight, div_le_iff₀ pos]
  norm_cast

variable {p K n} {ω : ι → ℝ} {c : ℝ}

/-- Translation does not raise the normalised `ω`-weight, for `ω ≥ 0`. -/
theorem translate_mem_weightLE_normalizedWeight [Fact p.Prime] (hω : 0 ≤ ω) (y : ι → WittVector p K)
    {F : JetRing K ι n} (hF : F ∈ weightLE K (normalizedWeight p ω) c) :
    translate n y F ∈ weightLE K (normalizedWeight p ω) c :=
  translate_mem_weightLE (fun l => div_nonneg (hω l) (by simp)) y hF

/-- Let `𝒜` be a multiplicative family of submodules, such as the functions with a pole of order at
most `c` or a zero of order at least `c`, and let `j < n`. If `y` lies in
`𝒜 (p ^ j * c / p ^ (n - 1))`, as a `j`-th Witt coordinate in depth `n` does, then
`y ^ (p ^ (n - 1 - j))` lies in `𝒜 c`, as the last coordinate does. -/
theorem pow_prime_pow_mem_graded [NeZero p] {S : Type*} [CommRing S] [Algebra K S]
    {𝒜 : ℝ → Submodule K S} [SetLike.GradedMonoid 𝒜] {y : S} {n j : ℕ} (hj : j < n)
    (hy : y ∈ 𝒜 (p ^ j • (c / p ^ (n - 1)))) :
    y ^ p ^ (n - 1 - j) ∈ 𝒜 c := by
  have power := SetLike.pow_mem_graded (p ^ (n - 1 - j)) hy
  rw [smul_smul, pow_sub_mul_pow p (Nat.le_sub_one_of_lt hj)] at power
  simpa [mul_div_cancel₀, NeZero.ne p] using power

end WittJet
