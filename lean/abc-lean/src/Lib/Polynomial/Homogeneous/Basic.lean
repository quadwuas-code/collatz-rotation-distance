import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Homogeneous and weighted homogeneous polynomials

This file describes how polynomials and their homogeneous components behave under scaling of the
variables. The polynomials have coefficients in a commutative semiring `R`, and the variable `i` has
weight `w i`. A form is a homogeneous polynomial, and a form of weight `d` is a weighted homogeneous
one. The orbit of a point `x` consists of the points `(t ^ w i * x i)` (`weightedSMul`).

A form of weight `d` is multiplied by `t ^ d` along an orbit
(`IsWeightedHomogeneous.aeval_weightedSMul`). So on the orbit of `x` any polynomial is a polynomial
in `t` (`eval_aeval_monomial`) whose coefficients are the values at `x` of its weighted homogeneous
components (`coeff_aeval_monomial`). Hence, over an infinite domain, a polynomial vanishes on the
orbit if and only if its components vanish at `x` (`aeval_weightedSMul_eq_zero_iff`). The file also
has the dimension of the space of forms and determinants of forms. It is used throughout projective
geometry and elimination theory.
-/

section WeightedSMul

variable {σ M : Type*} [CommMonoid M] {w : σ → ℕ} {x : σ → M}

/-- The weighted scaling by `t`, which multiplies the coordinate `i` by `t ^ w i`. A *weighted cone*
is a set that is stable under it for `t ≠ 0`. As a function of `t` it is a *monomial curve*. -/
def weightedSMul (w : σ → ℕ) (t : M) (x : σ → M) (i : σ) : M := t ^ w i * x i

@[simp] theorem weightedSMul_one : weightedSMul w 1 x = x :=
  funext fun _ ↦ by simp [weightedSMul]

@[simp] theorem weightedSMul_weight_one (t : M) : weightedSMul 1 t x = t • x :=
  funext fun _ ↦ by simp [weightedSMul]

@[simp] theorem weightedSMul_weightedSMul (s t : M) :
    weightedSMul w s (weightedSMul w t x) = weightedSMul w (s * t) x :=
  funext fun _ ↦ by simp [weightedSMul, mul_pow, mul_assoc]

/-- The weighted scaling of a pair of vectors scales both vectors. -/
theorem weightedSMul_sumElim {τ : Type*} (w' : τ → ℕ) (t : M) (x' : τ → M) :
    weightedSMul (Sum.elim w w') t (Sum.elim x x') =
      Sum.elim (weightedSMul w t x) (weightedSMul w' t x') :=
  funext (by simp [weightedSMul])

end WeightedSMul

namespace MvPolynomial

variable {σ τ ι R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Fintype ι]
  {w : σ → ℕ} {d : ℕ} {P : MvPolynomial σ R}

/-! ### Dimension -/

/-- The module of forms of degree `e` in `n + 1` variables over a nonzero ring has rank
`(e + n).choose n`. -/
theorem finrank_homogeneousSubmodule {K : Type*} [CommRing K] [Nontrivial K] {n e : ℕ}
    (card_eq : Fintype.card ι = n + 1) :
    Module.finrank K (homogeneousSubmodule ι K e) = (e + n).choose n := by
  -- The monomials of degree `e` form a basis. They are the multisets of `e` variables.
  classical
  rw [homogeneousSubmodule_eq_finsupp_supported]
  calc _ = Nat.card {d : ι →₀ ℕ | d.degree = e} :=
        Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)
    _ = Nat.card (Sym ι e) := Nat.card_congr (Sym.equivNatSum ι e).symm
    _ = (n + e).choose e := by simp [Sym.card_sym_eq_choose, card_eq, add_right_comm n 1]
    _ = (e + n).choose n := by rw [add_comm, Nat.choose_symm_add]

/-! ### Scaling -/

/-- A form of weight `d` is multiplied by `t ^ d` when each variable is multiplied by the power of
`t` given by its weight. -/
theorem IsWeightedHomogeneous.aeval_weightedSMul (hP : P.IsWeightedHomogeneous w d) (t : A)
    (y : σ → A) : aeval (weightedSMul w t y) P = t ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [← hP (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, mul_pow,
    weightedSMul, ← pow_mul', Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

/-- Multiplying the arguments of a form of degree `d` by `t` multiplies its value by `t ^ d`. -/
theorem IsHomogeneous.aeval_smul_eq_pow_mul (hP : P.IsHomogeneous d) (t : A) (x : σ → A) :
    MvPolynomial.aeval (t • x) P = t ^ d * MvPolynomial.aeval x P := by
  simpa using IsWeightedHomogeneous.aeval_weightedSMul hP t x

/-- Dividing the arguments of a form of degree `d` by `t` divides its value by `t ^ d`. -/
theorem IsHomogeneous.aeval_div {K : Type*} [Field K] [Algebra R K] (hP : P.IsHomogeneous d)
    (x : σ → K) (t : K) :
    MvPolynomial.aeval (fun i => x i / t) P = MvPolynomial.aeval x P / t ^ d := by
  simpa only [Pi.smul_def, smul_eq_mul, inv_pow, div_eq_inv_mul] using
    hP.aeval_smul_eq_pow_mul t⁻¹ x

/-! ### A polynomial along an orbit of the scaling -/

/-- Substituting `x i * T ^ w i` for the variables of a form `P` of weight `d` gives the monomial
`P(x) * T ^ d`. -/
theorem IsWeightedHomogeneous.aeval_monomial_eq (hP : P.IsWeightedHomogeneous w d) (x : σ → A) :
    aeval (fun i => Polynomial.monomial (w i) (x i)) P = Polynomial.monomial d (aeval x P) := by
  simp only [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm (Polynomial.C _)]
  exact (hP.aeval_weightedSMul ..).trans (congrArg _ (aeval_algebraMap_apply (Polynomial A) x P))

/-- Substitute `x i * T ^ w i` for the variables of `P`. The coefficient of `T ^ e` in the result is
the value at `x` of the weighted homogeneous component of `P` of weight `e`. -/
theorem coeff_aeval_monomial (w : σ → ℕ) (x : σ → A) (P : MvPolynomial σ R) (e : ℕ) :
    (aeval (fun i => Polynomial.monomial (w i) (x i)) P).coeff e =
      aeval x (weightedHomogeneousComponent w e P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
    have form := isWeightedHomogeneous_monomial w m a rfl
    rw [form.aeval_monomial_eq, Polynomial.coeff_monomial, weightedHomogeneousComponent_of_mem form]
    split_ifs <;> simp_all
  | add P Q hP hQ => simp only [map_add, Polynomial.coeff_add, hP, hQ]

/-- Substitute `x i * T ^ w i` for the variables of `P`. The value of the result at `T = t` is the
value of `P` at the weighted scaling of `x` by `t`. -/
theorem eval_aeval_monomial {x : σ → A} {t : A} :
    (aeval (fun i => Polynomial.monomial (w i) (x i)) P).eval t = aeval (weightedSMul w t x) P := by
  simpa [mul_comm (x _)] using! comp_aeval_apply
    (f := fun i => Polynomial.monomial (w i) (x i)) ((Polynomial.aeval t).restrictScalars R) P

section Domain

variable {K : Type*} [CommRing K] [IsDomain K] [Infinite K] [Algebra R K] {x : σ → K}

/-- Over an infinite domain, `P` vanishes at the weighted scalings of `x` by all `t ≠ 0` if and only
if all weighted homogeneous components of `P` vanish at `x`. -/
theorem aeval_weightedSMul_eq_zero_iff : (∀ t ≠ 0, aeval (weightedSMul w t x) P = 0) ↔
    ∀ e, aeval x (weightedHomogeneousComponent w e P) = 0 := by
  -- On the orbit `P` is a polynomial `Q` in `t`. Both sides say that `Q = 0`: the left side gives
  -- infinitely many roots, the right side gives the coefficients.
  simp only [← eval_aeval_monomial, ← coeff_aeval_monomial]
  generalize aeval (fun i => Polynomial.monomial (w i) (x i)) P = Q
  refine ⟨fun roots ↦ ?_, fun coeffs ↦ ?_⟩
  · obtain rfl : Q = 0 := Q.eq_zero_of_infinite_isRoot
      ((Set.finite_singleton 0).infinite_compl.mono fun t ↦ roots t)
    simp
  · obtain rfl : Q = 0 := by
      ext
      simp [coeffs]
    simp

/-- If a polynomial over an infinite domain vanishes at `t • y` for all `t ≠ 0`, then all its
homogeneous components vanish at `y`. -/
theorem eval_homogeneousComponent_eq_zero_of_smul {f : MvPolynomial σ K} {y : σ → K}
    (vanish : ∀ t : K, t ≠ 0 → eval (t • y) f = 0) (e : ℕ) :
    eval y (homogeneousComponent e f) = 0 :=
  (aeval_weightedSMul_eq_zero_iff (w := 1)).1 (by simpa using vanish) e

end Domain

/-! ### Determinants of forms -/

section Determinant

variable {S : Type*} [CommRing S] [DecidableEq ι] {m : ι → ℕ} {N : Matrix ι ι (MvPolynomial σ S)}

/-- If the entries of row `i` of a square matrix are forms of degree `m i`, then its determinant is
a form of degree `∑ i, m i`. -/
theorem isHomogeneous_det_of_rows (hN : ∀ i j, (N i j).IsHomogeneous (m i)) :
    N.det.IsHomogeneous (∑ i, m i) := by
  simpa using Matrix.det_mem_graded_sum_add_sum (homogeneousSubmodule σ S) (r := m) (c := 0) hN

/-- If the entries of a square matrix are linear forms, the entries of its `k`-th power are forms of
degree `k`. -/
theorem isHomogeneous_pow_apply (hN : ∀ i j, (N i j).IsHomogeneous 1) (k : ℕ) (i j) :
    ((N ^ k) i j).IsHomogeneous k := by
  induction k generalizing j with
  | zero => by_cases eq : i = j <;> simp [eq, isHomogeneous_one, isHomogeneous_zero]
  | succ k ih => exact pow_succ N k ▸ .sum _ _ _ fun l _ ↦ (ih l).mul (hN l j)

end Determinant

end MvPolynomial
