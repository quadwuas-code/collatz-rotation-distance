import Lib.Valuation.Extension.Basic

/-!
# Gauss norms

This file extends a valuation `u` of a commutative ring `R` to a monoid algebra over `R`, such as a
ring of polynomials. Values are written multiplicatively. Given a character `χ` on the exponents,
the value of a term is that of its coefficient times `χ` of its exponent. The Gauss valuation
(`monoidGauss`) is the largest value of a term. The trivial character gives the Gauss norm.

The main result is Gauss's lemma: if the monoid has unique sums, the largest value of a term is
multiplicative (`supTerms_mul`), because some term of the product of the leading parts is a product
of two terms. Over a field, every polynomial is a constant times a primitive one
(`ValuationSubring.exists_mvPolynomial_eq_C_mul_residue_ne_zero`), and so attains its Gauss norm at
the integral points that reduce to points off a hypersurface (`ValuationSubring.maximum_principle`).
Tested at all valuation rings, Gauss's lemma gives Kronecker's theorem on the coefficients of
factors (`AddMonoidAlgebra.isIntegral_coeff_mul_coeff`), and from it Prüfer's theorem on integral
closures of Bézout domains (`IsAlgebraic.mem_localAt_integralClosure`). These results are used for
Gauss families, the reduction of curves and the `p`-adic Schwarz lemma.

Reference: Gabber, Ramero, Almost Ring Theory, 2003, Example 6.1.4(iii), (iv) and Lemma 6.1.8;
Coquand, Persson, Valuations and Dedekind's Prague theorem, 2001; Bourbaki, Commutative Algebra,
1972, VI §8.6; Kaplansky, Commutative Rings, 1974, Theorem 101.
-/

namespace Valuation

variable {R Γ : Type*} [CommRing R] [LinearOrderedCommGroupWithZero Γ]

/-- A valuation with trivial support extends to the fraction field. -/
theorem exists_comap_eq_of_isFractionRing [IsDomain R] (K : Type*) [Field K] [Algebra R K]
    [IsFractionRing R K] (u : Valuation R Γ) (hu : u.supp = ⊥) :
    ∃ w : Valuation K Γ, w.comap (algebraMap R K) = u := by
  have le : nonZeroDivisors R ≤ u.supp.primeCompl := fun a ha ↦ by
    simpa [Ideal.primeCompl, hu] using nonZeroDivisors.ne_zero ha
  exact ⟨u.extendToLocalization le K, Valuation.ext (u.extendToLocalization_apply_map_apply le K)⟩

/-! ### Monoid algebras -/

section MonoidAlgebra

open AddMonoidAlgebra Finset

variable {M : Type*} [AddCommMonoid M] (u : Valuation R Γ) (χ : AddChar M Γ)

/-- The largest of the values `u (P.coeff d) * χ d` of the terms of `P`, where `u` gives the values
of the coefficients and the character `χ` those of the monomials. It is the function underlying the
Gauss valuation `monoidGauss`. -/
noncomputable def supTerms (P : R[M]) : Γ := P.coeff.support.sup fun d ↦ u (P.coeff d) * χ d

theorem supTerms_le_iff {P : R[M]} {γ : Γ} :
    u.supTerms χ P ≤ γ ↔ ∀ d, u (P.coeff d) * χ d ≤ γ :=
  Finset.sup_le_iff.trans <| forall_congr' fun d ↦ by by_cases P.coeff d = 0 <;> simp [*]

theorem le_supTerms (P : R[M]) (d : M) : u (P.coeff d) * χ d ≤ u.supTerms χ P :=
  (u.supTerms_le_iff χ).1 le_rfl d

theorem supTerms_single (d : M) (a : R) : u.supTerms χ (single d a) = u a * χ d := by
  obtain rfl | ne := eq_or_ne a 0 <;> simp [supTerms, bot_eq_zero, *]

theorem supTerms_add_le (P Q : R[M]) :
    u.supTerms χ (P + Q) ≤ max (u.supTerms χ P) (u.supTerms χ Q) :=
  Finset.sup_le fun d _ ↦ by
    grw [coeff_add, Finsupp.add_apply, u.map_add, ← max_mul_mul_right, le_supTerms, le_supTerms]

theorem supTerms_mul_le (P Q : R[M]) : u.supTerms χ (P * Q) ≤ u.supTerms χ P * u.supTerms χ Q := by
  -- The product is a sum of products of terms.
  simp only [AddMonoidAlgebra.mul_def, Finsupp.sum, ← sum_product']
  refine sum_induction _ (u.supTerms χ · ≤ _)
    (fun F G hF hG ↦ (u.supTerms_add_le χ F G).trans (max_le hF hG)) bot_le fun (a, b) _ ↦ ?_
  grw [supTerms_single, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, le_supTerms, le_supTerms]

/-- **The leading part.** If some term of `P` has a nonzero value, then adding a smaller element
`P'` leaves only terms of the largest value, and at least one. -/
theorem exists_supTerms_lt_and_forall_eq {P : R[M]} (ne : u.supTerms χ P ≠ 0) :
    ∃ P', u.supTerms χ P' < u.supTerms χ P ∧ (P + P').coeff.support.Nonempty ∧
      ∀ d ∈ (P + P').coeff.support, u ((P + P').coeff d) * χ d = u.supTerms χ P := by
  -- Let `P'` be minus the sum of the smaller terms. A largest term, at `d`, stays.
  classical
  have pos : ⊥ < u.supTerms χ P := bot_eq_zero.trans_lt (zero_lt_iff.2 ne)
  obtain ⟨d, mem, largest⟩ := (Finset.le_sup_iff pos).1 le_rfl
  let P' : R[M] := .ofCoeff (-P.coeff.filter fun d ↦ u (P.coeff d) * χ d < u.supTerms χ P)
  refine ⟨P', (Finset.sup_lt_iff pos).2 (by simp +contextual [P']),
    ⟨d, by simpa [P', largest.not_gt] using mem⟩, fun e ↦ ?_⟩
  obtain large | small := (u.le_supTerms χ P e).eq_or_lt
  · simp [P', large]
  · simp [P', small]

variable [UniqueSums M]

/-- **Gauss's lemma.** The largest value of a term is multiplicative. The monoid of exponents has
unique sums, as `ℕ ^ n` and `ℤ ^ n` do. -/
theorem supTerms_mul (P Q : R[M]) : u.supTerms χ (P * Q) = u.supTerms χ P * u.supTerms χ Q := by
  -- Otherwise the product of the leading parts `P + P'` and `Q + Q'` is smaller than `N P * N Q`.
  set N := u.supTerms χ
  refine (u.supTerms_mul_le χ P Q).eq_of_not_lt fun lt : N (P * Q) < N P * N Q ↦ ?_
  obtain ⟨P', P_lt : N P' < N P, P_ne, P_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (left_ne_zero_of_mul lt.ne_zero)
  obtain ⟨Q', Q_lt : N Q' < N Q, Q_ne, Q_eq⟩ :=
    u.exists_supTerms_lt_and_forall_eq χ (right_ne_zero_of_mul lt.ne_zero)
  have small := calc N ((P + P') * (Q + Q'))
    _ ≤ max (max (N (P * Q)) (N P * N Q')) (max (N P' * N Q) (N P' * N Q')) := by
      grw [add_mul, mul_add, mul_add, ← supTerms_mul_le, ← supTerms_mul_le, ← supTerms_mul_le,
        ← supTerms_add_le, ← supTerms_add_le, ← supTerms_add_le]
    _ < N P * N Q := by simp [lt, P_lt, Q_lt, P_lt.pos, Q_lt.pos, mul_lt_mul'']
  -- But at a sum `a + b` of exponents that occurs only once, its term is a product of two terms.
  obtain ⟨a, ha, b, hb, unique⟩ := UniqueSums.uniqueAdd_of_nonempty P_ne Q_ne
  refine small.not_ge (le_of_eq_of_le ?_ (u.le_supTerms χ _ (a + b)))
  rw [coeff_mul_add_of_uniqueAdd unique, map_mul, χ.map_add_eq_mul, mul_mul_mul_comm, P_eq a ha,
    Q_eq b hb]

/-- The Gauss valuation of the monoid algebra `R[M]`: the largest value `u (P.coeff d) * χ d` of a
term (`supTerms`). The monoid `M` has unique sums. -/
noncomputable def monoidGauss : Valuation R[M] Γ where
  toFun := u.supTerms χ
  map_zero' := bot_eq_zero
  map_one' := by simp [one_def, supTerms_single]
  map_mul' := u.supTerms_mul χ
  map_add_le_max' := u.supTerms_add_le χ

end MonoidAlgebra

end Valuation

/-! ### Primitive polynomials -/

open MvPolynomial in
/-- A polynomial in several variables is a constant times a polynomial over the valuation ring `O`
with nonzero reduction. -/
theorem ValuationSubring.exists_mvPolynomial_eq_C_mul_residue_ne_zero {K : Type*} [Field K]
    (O : ValuationSubring K) {τ : Type*} (P : MvPolynomial τ K) :
    ∃ (c : K) (Q : MvPolynomial τ O), Q.map (IsLocalRing.residue O) ≠ 0 ∧
      P = .C c * Q.map (algebraMap O K) := by
  -- Divide by a largest coefficient.
  obtain rfl | hP := eq_or_ne P 0
  · exact ⟨0, 1, by simp⟩
  obtain ⟨m, hm, largest⟩ :=
    P.support.exists_max_image (O.valuation <| P.coeff ·) (support_nonempty.2 hP)
  have ne : P.coeff m ≠ 0 := mem_support_iff.1 hm
  obtain ⟨Q, hQ⟩ : (P.coeff m)⁻¹ • P ∈ Set.range (MvPolynomial.map (algebraMap O K)) := by
    refine mem_range_map_iff_coeffs_subset.2 fun c hc ↦ ?_
    obtain ⟨d, hd, rfl⟩ := mem_coeffs_iff.1 hc
    exact ⟨⟨_, O.div_mem_of_valuation_le (largest d (support_smul hd))⟩, div_eq_inv_mul ..⟩
  have one : Q.coeff m = 1 := Subtype.ext (by simpa [coeff_map, ne] using congr(($hQ).coeff m))
  exact ⟨P.coeff m, Q, fun zero ↦ by simpa [coeff_map, one] using congr(($zero).coeff m),
    by rw [hQ, ← smul_eq_C_mul, smul_inv_smul₀ ne]⟩

open MvPolynomial IsLocalRing in
/-- An equation over the field `K` can be scaled to one over the valuation ring `O` that has the
same monomials and a nonzero reduction. -/
theorem ValuationSubring.exists_map_residue_ne_zero_and_aeval_eq_zero {K A τ : Type*} [Field K]
    (O : ValuationSubring K) [CommRing A] [Algebra K A] [Algebra O A] [IsScalarTower O K A]
    {P : MvPolynomial τ K} (ne : P ≠ 0) {y : τ → A} (root : aeval y P = 0) :
    ∃ Q : MvPolynomial τ O, Q.map (residue O) ≠ 0 ∧ Q.support = P.support ∧ aeval y Q = 0 := by
  obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  have c_ne : c ≠ 0 := by simpa using left_ne_zero_of_mul ne
  exact ⟨Q, primitive, Finset.ext (by simp [coeff_map, c_ne]),
    by simpa [c_ne, aeval_map_algebraMap, ← Algebra.smul_def] using root⟩

open MvPolynomial IsLocalRing in
/-- **The maximum principle on the unit polydisc.** For every polynomial `P` over a valued field
there is a nonzero polynomial `R` over the residue field, of no larger degree, such that `P` is at
least as large as each of its coefficients at every integral point whose residue is not a zero of
`R`. So at these points `P` attains its Gauss norm. If there is such a point, as for an infinite
residue field, the Gauss norm is the maximum of `P` on the polydisc. -/
theorem ValuationSubring.maximum_principle {K τ : Type*} [Field K] (O : ValuationSubring K)
    (P : MvPolynomial τ K) :
    ∃ R : MvPolynomial τ (ResidueField O), R ≠ 0 ∧ R.totalDegree ≤ P.totalDegree ∧
      ∀ h : τ → O, eval (residue O ∘ h) R ≠ 0 →
        ∀ m, O.valuation (P.coeff m) ≤ O.valuation (eval (Subtype.val ∘ h) P) := by
  -- Write `P = c Q` with `Q` primitive, and let `R` be the reduction of `Q`.
  obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain rfl | c_ne := eq_or_ne c 0
  · exact ⟨1, by simp⟩
  refine ⟨Q.map (residue O), primitive, Finset.sup_mono ?support, fun h off m ↦ ?large⟩
  case support => exact (support_map_subset _ Q).trans fun m ↦ by simp [coeff_map, c_ne]
  have unit : O.valuation (eval h Q).1 = 1 := by
    rwa [← O.valuation_eq_one_iff, ← residue_ne_zero_iff_isUnit, map_eval]
  have value : eval (Subtype.val ∘ h) (Q.map (algebraMap O K)) = eval h Q :=
    (map_eval (algebraMap O K) ..).symm
  calc _ = O.valuation c * O.valuation (Q.coeff m).1 := by simp [coeff_map]
    _ ≤ O.valuation c * O.valuation (eval h Q).1 := by grw [unit, O.valuation_le_one (Q.coeff m)]
    _ = _ := by rw [map_mul, eval_C, value, map_mul]

/-! ### The theorems of Kronecker and Prüfer -/

section Integral

open Polynomial

variable {A L : Type*} [CommRing A] [Field L] [Algebra A L] {O : ValuationSubring L} {x : L}

/-- **Kronecker's theorem.** If the coefficients of `P * Q` are integral, so is the product of a
coefficient of `P` and a coefficient of `Q`. It is stated for the algebra over a field of a monoid
with unique sums, such as the polynomials in one or several variables. -/
theorem AddMonoidAlgebra.isIntegral_coeff_mul_coeff {M : Type*} [AddCommMonoid M] [UniqueSums M]
    {P Q : AddMonoidAlgebra L M} (integral : ∀ d, IsIntegral A ((P * Q).coeff d)) (a b : M) :
    IsIntegral A (P.coeff a * Q.coeff b) := by
  -- By Gauss's lemma the largest value of a coefficient is multiplicative, for every valuation.
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun V hV ↦ V.mem_of_valuation_le_one _ ?_
  let norm := V.valuation.monoidGauss (1 : AddChar M _)
  have coeff_le (F d) : V.valuation (F.coeff d) ≤ norm F := by
    simpa using! V.valuation.le_supTerms 1 F d
  calc V.valuation (P.coeff a * Q.coeff b) ≤ norm P * norm Q := by grw [map_mul, coeff_le, coeff_le]
    _ = norm (P * Q) := (map_mul ..).symm
    _ ≤ 1 := Finset.sup_le fun d _ ↦ by simpa using hV.mem_of_isIntegral (integral d)

/-- **Prüfer's theorem.** Let `O` contain the Bézout domain `A` and an element `x` that is algebraic
over `A`. Then `x` lies in the local ring of the integral closure of `A` at the centre of `O`: for
some unit `b` of `O` both `b` and `b x` are integral over `A`. Thus, in an algebraic extension,
these local rings are valuation rings. -/
theorem IsAlgebraic.mem_localAt_integralClosure [IsDomain A] [IsBezout A] [FaithfulSMul A L]
    (algebraic : IsAlgebraic A x) (hA : O.IsOver A) (hx : x ∈ O) :
    x ∈ FunctionField.localAt (integralClosure A L) O := by
  -- Factor a primitive equation over `O` as `P = (X - x) Q`.
  obtain ⟨P₀, ne, root⟩ := algebraic
  obtain ⟨_⟩ : Nonempty (NormalizedGCDMonoid A) := inferInstance
  set P := P₀.primPart
  lift x to O using hx
  algebraize [(algebraMap A L).codRestrict O hA]
  have : IsScalarTower A O L := .of_algebraMap_eq' rfl
  replace root : aeval x P = 0 :=
    (aeval_algebraMap_eq_zero_iff ..).1 (aeval_primPart_eq_zero ne root)
  obtain ⟨Q, eq⟩ : X - C x ∣ P.map (algebraMap A O) :=
    dvd_iff_isRoot.2 ((eval_map_algebraMap ..).trans root)
  -- The coefficients of `P` generate the unit ideal, so those of `Q` do, and one of them is a unit.
  have top : Q.contentIdeal = ⊤ := contentIdeal_eq_top_of_contentIdeal_mul_eq_top <| by
    rw [mul_comm, ← eq, contentIdeal_map_eq_map_contentIdeal,
      (isPrimitive_iff_contentIdeal_eq_top _).1 P₀.isPrimitive_primPart, Ideal.map_top]
  obtain ⟨_, mem, unit⟩ : ∃ a ∈ Q.coeffs, O.valuation a = 1 :=
    O.valuation.exists_eq_one_of_mem_span O.valuation_le_one (top.ge (x := 1) trivial) (by simp)
  obtain ⟨n, -, rfl⟩ := mem_coeffs_iff.1 mem
  -- Its products with the coefficients `1` and `-x` of `X - x` are integral, by Kronecker's
  -- theorem.
  let j := O.subtype
  have product (d) : IsIntegral A (((X - C x).map j * Q.map j).coeff d) := by
    rw [← Polynomial.map_mul, ← eq]
    simpa using! isIntegral_algebraMap
  have kronecker (i) : IsIntegral A (((X - C x).map j).coeff i * (Q.map j).coeff n) :=
    AddMonoidAlgebra.isIntegral_coeff_mul_coeff product i n
  exact ⟨Q.coeff n, by simpa [coeff_C] using! kronecker 1, unit,
    by simpa [mul_comm] using! (kronecker 0).neg⟩

end Integral
