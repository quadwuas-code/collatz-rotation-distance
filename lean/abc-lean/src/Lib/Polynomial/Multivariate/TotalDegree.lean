import Lib.LinearAlgebra.Determinant.Bounds
import Lib.WittJet.Weight

/-!
# The total degree of polynomials in several variables

This file collects elementary bounds that involve the total degree of polynomials in several
variables over a commutative semiring `R`. A polynomial of total degree at most `D` in `n` variables
has at most `(D + 1) ^ n` monomials, as each exponent is at most `D`
(`card_support_le_pow_of_totalDegree_le`). Substituting polynomials of degree at most `n` multiplies
the degree by at most `n` (`totalDegree_aeval_le_mul`), and a nonzero partial derivative lowers it
(`totalDegree_pderiv_lt`). Over a ring, the degree of a determinant is at most its order times a
bound for the degrees of its entries (`totalDegree_det_le`). These bounds are used throughout the
library, for instance in effective elimination (`Lib.Elimination`).
-/

namespace MvPolynomial

section Semiring

variable {R σ τ : Type*} [CommSemiring R]

open Classical in
/-- All exponents that occur in a polynomial of total degree at most `D` are at most `D`. -/
theorem support_subset_finsupp_range [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support ⊆ Finset.univ.finsupp fun _ ↦ Finset.range (D + 1) :=
  fun _ ha ↦ Finset.mem_finsupp_iff.2 ⟨Finset.subset_univ _, fun i _ ↦
    Finset.mem_range_succ_iff.2 <|
      (p.monomial_le_degreeOf i ha).trans ((p.degreeOf_le_totalDegree i).trans hD)⟩

/-- A polynomial of degree at most `D` in `n` variables has at most `(D + 1) ^ n` monomials. -/
theorem card_support_le_pow_of_totalDegree_le [Fintype σ] {p : MvPolynomial σ R} {D : ℕ}
    (hD : p.totalDegree ≤ D) : p.support.card ≤ (D + 1) ^ Fintype.card σ := by
  simpa using Finset.card_le_card (support_subset_finsupp_range hD)

/-- The polynomials in `n` variables of total degree at most `κ` with all coefficients in the finite
set `C` lie in a set of at most `|C| ^ ((κ + 1) ^ n)` elements. -/
theorem exists_finset_card_le_of_totalDegree_le [Fintype σ] (C : Finset R) (κ : ℕ) :
    ∃ T : Finset (MvPolynomial σ R), T.card ≤ C.card ^ (κ + 1) ^ Fintype.card σ ∧
      ∀ f : MvPolynomial σ R, f.totalDegree ≤ κ → (∀ α, f.coeff α ∈ C) → f ∈ T := by
  classical
  let exponents : Finset (σ →₀ ℕ) := Finset.univ.finsupp fun _ => Finset.range (κ + 1)
  refine ⟨(exponents.finsupp fun _ => C).image AddMonoidAlgebra.ofCoeff,
    Finset.card_image_le.trans (by simp [exponents]), fun f degree_le coeff_mem => ?_⟩
  exact Finset.mem_image.2 ⟨f.coeff, Finset.mem_finsupp_iff.2
    ⟨support_subset_finsupp_range degree_le, fun α _ => coeff_mem α⟩, rfl⟩

/-- Substituting polynomials of degree at most `n` multiplies the degree by at most `n`. -/
theorem totalDegree_aeval_le_mul {S : Type*} [CommSemiring S] [Algebra R S]
    {f : σ → MvPolynomial τ S} {n : ℕ} (hf : ∀ i, (f i).totalDegree ≤ n) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * n := by
  -- Give each variable the weight `n`. The bounds on the total degree are multiplicative.
  have weighted : p ∈ weightLE R (fun _ ↦ n) (p.totalDegree * n) :=
    mem_weightLE_of_totalDegree_le n.zero_le le_rfl
  simp only [← mem_weightLE_one_iff_totalDegree_le] at hf ⊢
  exact eval₂_mem_of_mem_weightLE _ weightLE_mono
    (fun _ ↦ SetLike.algebraMap_mem_graded ..) hf weighted

/-- A polynomial in two variables has total degree at most `n` if and only if the two exponents of
each of its monomials have sum at most `n`. -/
theorem totalDegree_le_iff_fin_two {f : MvPolynomial (Fin 2) R} {n : ℕ} :
    f.totalDegree ≤ n ↔ ∀ e ∈ f.support, e 0 + e 1 ≤ n := by
  simp [totalDegree, Finsupp.sum_fintype]

/-- A change of the coefficients does not raise the total degree. -/
theorem totalDegree_map_le {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial σ R) :
    (p.map φ).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

/-- A nonzero partial derivative of a polynomial has smaller total degree than the polynomial. -/
theorem totalDegree_pderiv_lt {i : σ} {p : MvPolynomial σ R} (hp : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  obtain ⟨m, hm, top⟩ : ∃ m ∈ (pderiv i p).support, (pderiv i p).totalDegree = m.degree :=
    Finset.exists_mem_eq_sup _ (support_nonempty.2 hp) _
  rw [mem_support_iff, coeff_pderiv] at hm
  have le : (m + .single i 1).degree ≤ p.totalDegree :=
    le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul hm))
  simpa [top] using le

/-- A partial derivative does not raise the total degree. -/
theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  obtain zero | ne := eq_or_ne (pderiv i p) 0
  · simp [zero]
  · exact (totalDegree_pderiv_lt ne).le

end Semiring

variable {R σ ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι (MvPolynomial σ R)} {D : ℕ}

/-- If the entries of an `n × n` matrix of polynomials have total degree at most `D`, then the
determinant has total degree at most `D n`. -/
theorem totalDegree_det_le (hA : ∀ i j, (A i j).totalDegree ≤ D) :
    A.det.totalDegree ≤ D * Fintype.card ι := by
  simpa [mem_weightLE_one_iff_totalDegree_le, mul_comm] using Matrix.det_mem_graded_sum_add_sum
    (weightLE R 1) (r := fun _ ↦ D) (c := 0) (by simpa [mem_weightLE_one_iff_totalDegree_le])

end MvPolynomial
