import Mathlib

/-!
# A measure that integrates by parts

This file builds a substitute for the apolar form on polynomials in one variable that exists in
characteristic `p`; `JetDuality.Pairing` applies it to one Witt coordinate after another. Let `K` be
an infinite field and `k`, `D` natural numbers. A *finite measure* `ν` on `K × K` is a finite
`K`-linear combination of points `(s, t)`; it pairs polynomials `G` and `V` by `∫ G(s) V(t) dν`. The
model is the apolar form of degree `k`, which pairs `s ^ c` with `t ^ e` to `(-1) ^ c / k.choose c`
if `c + e = k` and to zero otherwise. For `G`, `V` of degree at most `k` it satisfies
`∫ (G' V + G V') = 0` (integration by parts), so it is invariant under translating both by `x`. It
is not defined if `p` divides some `k.choose c`, so we integrate by parts for one order `D` only:
the coefficient of `x ^ D` in `G(x + s) V(x + t)` shall have the integral zero.

Main result (`exists_moment_eq_zero_pow`): let `j.choose D ≠ 0` in `K` for `D ≤ j ≤ k`. There is a
`ν` such that, for `c + D ≤ k` and `e ≤ k`, the *moment* `∫ (x + s) ^ c (x + t) ^ e dν`, a
polynomial in `x`, is zero unless `|c + e - k| ≤ D`, and `∫ s ^ c t ^ e dν = 0 ^ c` if `e > k - D`,
as for the Dirac mass at `(0, 1)`.
Idea: the integrals of the `s ^ c t ^ e` can be prescribed (Vandermonde).
Those with `e > k - D` are chosen; for `e ≤ k - D` the power `t ^ e` is a `D`-th Hasse derivative,
and integration by parts moves degree from `s` to `t` (`momentByParts`). Each moment then has the
`D`-th Hasse derivative zero, hence a degree below `D`, and this bounds `c + e - k`.
-/

open Polynomial Finset

variable {K : Type*} [Field K] {k D c e : ℕ}

theorem Nat.le_of_cast_choose_ne_zero (ne : (c.choose e : K) ≠ 0) : e ≤ c :=
  le_of_not_gt fun lt => by simp [Nat.choose_eq_zero_of_lt lt] at ne

/-! ### Moments -/

/-- The moments of a finite measure `ν` on pairs `(s, t)` (a finitely supported function
`K × K →₀ K` of masses), about a variable point of the diagonal: the integral of
`(X + s) ^ c (X + t) ^ e`, a polynomial in `X` that is linear in `ν`. Its constant term is the
integral of `s ^ c t ^ e`. It is a constant if the pairing of `s ^ c` with `t ^ e` is invariant
under translation. -/
noncomputable def Finsupp.moment (c e : ℕ) : (K × K →₀ K) →ₗ[K] K[X] :=
  linearCombination K fun a => (X + C a.1) ^ c * (X + C a.2) ^ e

variable [Infinite K]

/-- Leibniz's rule for moments: the `j`-th Hasse derivative (`∂ ^ j / j!`) of the moment of
exponents `c`, `e` is the sum over `i₁ + i₂ = j` of `e.choose i₁ * c.choose i₂` times the moment of
exponents `c - i₂`, `e - i₁`. -/
theorem Finsupp.hasseDeriv_moment (ν : K × K →₀ K) (c e j : ℕ) : hasseDeriv j (ν.moment c e) =
    ∑ i ∈ antidiagonal j, (e.choose i.1 * c.choose i.2 : K) • ν.moment (c - i.2) (e - i.1) := by
  -- The value of a derivative at `y` is a coefficient of the expansion about `y`.
  have power (s : K) (n i) :
      hasseDeriv i ((X + C s) ^ n) = (n.choose i : K) • (X + C s) ^ (n - i) := by
    refine Polynomial.funext fun y => ?_
    have expansion : taylor y ((X + C s) ^ n) = (X + C (y + s)) ^ n := by simp [add_assoc]
    rw [← taylor_coeff, expansion, coeff_X_add_C_pow]
    simp [mul_comm]
  -- Leibniz's rule for a product gives the claim for the Dirac mass at `(s, t)`.
  have dirac (s t : K) : hasseDeriv j ((X + C s) ^ c * (X + C t) ^ e) = ∑ i ∈ antidiagonal j,
      (e.choose i.1 * c.choose i.2 : K) • ((X + C s) ^ (c - i.2) * (X + C t) ^ (e - i.1)) := by
    simp [mul_comm ((X + C s) ^ _), hasseDeriv_mul, power, smul_smul, mul_comm (c.choose _ : K)]
  -- Integrate, and exchange the integral and the sum over `i`.
  simp [moment, linearCombination_apply, Finsupp.sum, dirac, Finset.smul_sum,
    Finset.sum_comm (s := ν.support), smul_smul, mul_comm]

/-- Over an infinite field, any values `b c e` for `c, e ≤ k` are the integrals of the
`s ^ c t ^ e` for some finite measure. -/
theorem exists_coeff_zero_moment_eq (b : ℕ → ℕ → K) (k : ℕ) :
    ∃ ν : K × K →₀ K, ∀ c ≤ k, ∀ e ≤ k, (ν.moment c e).coeff 0 = b c e := by
  -- Masses `N s t` at the points `(a s, a t)` have the moments `Vᵀ N V`, where the Vandermonde
  -- matrix `V` of the distinct `a i` has an inverse `W`.
  let a (i : Fin (k + 1)) := Infinite.natEmbedding K i
  let V := Matrix.vandermonde a
  have distinct : a.Injective := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  obtain ⟨W, inverse⟩ : ∃ W, W * V = 1 :=
    ⟨_, V.nonsing_inv_mul (Matrix.det_vandermonde_ne_zero_iff.2 distinct).isUnit⟩
  let N := W.transpose * .of (b · ·) * W
  have moments : V.transpose * N * V = .of (b · ·) := by
    simp [N, ← mul_assoc, ← Matrix.transpose_mul, mul_assoc _ W, inverse]
  refine ⟨∑ t, ∑ s, .single (a s, a t) (N s t), fun c hc e he => ?_⟩
  simpa [V, Finsupp.moment, Matrix.mul_apply, sum_mul, coeff_zero_eq_eval_zero, eval_finsetSum,
    mul_left_comm, mul_assoc] using congr($moments ⟨c, by lia⟩ ⟨e, by lia⟩)

/-! ### Integration by parts -/

omit [Infinite K]

variable (K k D) in
/-- The value `b c e` that we prescribe for the integral of `s ^ c t ^ e`, where `k` bounds the
exponent `e` and `D` is the order of a derivative. For `e > k - D` it is `0 ^ c`, the value of
`s ^ c t ^ e` at `(0, 1)`. For `e ≤ k - D` it is found by integration by parts: the coefficient of
`X ^ D` in `(X + s) ^ c (X + t) ^ (e + D)` shall have the integral zero (`sum_momentByParts`), and
we solve this equation for its term `(e + D).choose D * s ^ c t ^ e`; the other terms have a larger
exponent of `t`. For `D = 1` the equation is `(e + 1) b c e + c b (c - 1) (e + 1) = 0`, so in
characteristic zero `b c (k - c) = (-1) ^ c / k.choose c`, as for the apolar form. -/
noncomputable def momentByParts (c e : ℕ) : K :=
  if e + D ≤ k then
    -(∑ i : Fin D, (e + D).choose i * c.choose (D - i) * momentByParts (c - (D - i)) (e + D - i)) /
      (e + D).choose D
  else 0 ^ c
termination_by k + 1 - e

local notation "b" => momentByParts K k D

/-- Integration by parts of order `D`: if `b c' e'` is put for the integral of `s ^ c' t ^ e'`, the
coefficient of `X ^ D` in `(X + s) ^ c (X + t) ^ e` has the integral zero, provided `D ≤ e ≤ k` and
`e.choose D ≠ 0` in `K`. -/
theorem sum_momentByParts (mem : e ∈ Set.Icc D k) (unit : (e.choose D : K) ≠ 0) :
    ∑ i ∈ antidiagonal D, e.choose i.1 * c.choose i.2 * b (c - i.2) (e - i.1) = 0 := by
  have last : e.choose D * b c (e - D) =
      -∑ i : Fin D, e.choose i * c.choose (D - i) * b (c - (D - i)) (e - i) := by
    rw [momentByParts, Nat.sub_add_cancel mem.1, ite_eq_left mem.2, mul_div_cancel₀ _ unit]
  simp [Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range, last]

/-- For `e ≤ k` the value `b c e` is zero unless `k - D < c + e ≤ k`: integration by parts does not
change `c + e`, and a nonzero value comes from a power `t ^ e'` with `k - D < e' ≤ k`. -/
theorem lt_and_le_of_momentByParts_ne_zero (he : e ≤ k) (ne : b c e ≠ 0) :
    k < c + e + D ∧ c + e ≤ k := by
  fun_induction b c e with
  | case1 c e light ih =>
    -- If `e + D ≤ k`, some term of the sum is not zero, and it has the same total degree.
    obtain ⟨i, -, term⟩ := exists_ne_zero_of_sum_ne_zero (neg_ne_zero.1 (div_ne_zero_iff.1 ne).1)
    simp only [mul_ne_zero_iff] at term
    have same : c - (D - i) + (e + D - i) = c + e := by
      lia [Nat.le_of_cast_choose_ne_zero term.1.2]
    exact same ▸ ih i (by lia) term.2
  | case2 c e heavy =>
    -- If `e + D > k`, the value is `0 ^ c`.
    obtain rfl : c = 0 := by simpa using ne
    lia

/-- Let `K` be an infinite field in which `j.choose D ≠ 0` for `D ≤ j ≤ k`. There is a finite
measure `ν` on pairs `(s, t)` that imitates the apolar form of degree `k` up to the error `D`: for
`c + D ≤ k` and `e ≤ k`, the integral of `(X + s) ^ c (X + t) ^ e` is the zero polynomial unless
`|c + e - k| ≤ D`; and if `e > k - D`, the integral of `s ^ c t ^ e` is `0 ^ c`, as for the Dirac
mass at `(0, 1)`. -/
theorem exists_moment_eq_zero_pow [Infinite K] (unit : ∀ j ∈ Set.Icc D k, (j.choose D : K) ≠ 0) :
    ∃ ν : K × K →₀ K, ∀ c e : ℕ, c + D ≤ k → e ≤ k →
      (ν.moment c e ≠ 0 → k ≤ c + e + D ∧ c + e ≤ k + D) ∧
        (¬e + D ≤ k → (ν.moment c e).coeff 0 = 0 ^ c) := by
  -- Take a measure with the prescribed values. The coefficient of `X ^ j` in a moment is a
  -- combination of the values of total degree `c + e - j`. It remains to show that the moments have
  -- degree below `D`.
  obtain ⟨ν, value⟩ := exists_coeff_zero_moment_eq b k
  have expansion {c e} (hc : c + D ≤ k) (he : e ≤ k) (j) : (ν.moment c e).coeff j =
      ∑ i ∈ antidiagonal j, e.choose i.1 * c.choose i.2 * b (c - i.2) (e - i.1) := by
    simpa [hasseDeriv_coeff, value, he.trans, (le_self_add.trans hc).trans] using
      congr(($(ν.hasseDeriv_moment c e j)).coeff 0)
  have total {c e j} (hc : c + D ≤ k) (he : e ≤ k) (ne : (ν.moment c e).coeff j ≠ 0) :
      k + j < c + e + D ∧ c + e ≤ k + j := by
    obtain ⟨i, mem, term⟩ := exists_ne_zero_of_sum_ne_zero (expansion hc he j ▸ ne)
    simp only [mul_ne_zero_iff] at term
    have degree : c - i.2 + (e - i.1) + j = c + e := by
      lia [mem_antidiagonal.1 mem, term.1.imp Nat.le_of_cast_choose_ne_zero
        Nat.le_of_cast_choose_ne_zero]
    lia [lt_and_le_of_momentByParts_ne_zero (by lia) term.2]
  -- The coefficient of `X ^ D` is zero; for `e < D` the total degree `c + e - D` is too small.
  have parts {c e} (hc : c + D ≤ k) (he : e ≤ k) : (ν.moment c e).coeff D = 0 := by
    by_contra ne
    have le : D ≤ e := by lia [total hc he ne]
    exact ne (expansion hc he D ▸ sum_momentByParts ⟨le, he⟩ (unit e ⟨le, he⟩))
  refine ⟨ν, fun c e hc he => ⟨fun ne => ?_, fun heavy => ?_⟩⟩
  · -- The derivatives of a moment are combinations of moments. So its `D`-th derivative is zero.
    have derivative (j) : (D + j).choose D * (ν.moment c e).coeff (D + j) = 0 := by
      rw [Nat.choose_symm_add, ← hasseDeriv_coeff, ν.hasseDeriv_moment, finsetSum_coeff]
      exact sum_eq_zero fun i _ => smul_eq_zero_of_right _ (parts (by lia) (by lia))
    obtain ⟨j, ne⟩ : ∃ j, (ν.moment c e).coeff j ≠ 0 := ⟨_, leadingCoeff_ne_zero.2 ne⟩
    obtain ⟨lower, upper⟩ : k + j < c + e + D ∧ c + e ≤ k + j := total hc he ne
    have small : j < D := lt_of_not_ge fun le =>
      mul_ne_zero (unit j ⟨le, by lia⟩) ne (Nat.add_sub_cancel' le ▸ derivative (j - D))
    lia
  · rw [value c (by lia) e he, momentByParts, ite_eq_right heavy]
