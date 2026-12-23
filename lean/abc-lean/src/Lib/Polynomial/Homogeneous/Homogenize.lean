import Lib.CommAlg.Localization.Specialization
import Lib.Field.Adjoin
import Lib.Polynomial.Homogeneous.Basic
import Lib.Polynomial.Multivariate.TotalDegree

/-!
# Homogenization and dehomogenization

This file passes between polynomials on an affine chart and forms (homogeneous polynomials) in
projective coordinates. Let `f` be a polynomial of degree at most `e` over a commutative ring `R`,
with homogeneous components `fᵢ`. Choose a projective coordinate `X b` for the chart, and one,
`X (T l)`, for each variable `l` of `f`. The homogenization `homogenize b T e f` is the form
`X b ^ e * f (X (T l) / X b) = ∑ X b ^ (e - i) * fᵢ (X (T l))`.

At a point with coordinates `y b = t` and `y (T l) = x l * t` it has the value `t ^ e * f(x)`
(`aeval_homogenize`), because `fᵢ (t x) = t ^ i * fᵢ(x)`. Conversely `dehomogenize` sets the
variable `none` to `1`, which turns a form into a polynomial with the same coefficients
(`IsHomogeneous.coeff_dehomogenize`); the forms of degree `d` give all polynomials of degree at most
`d` (`map_dehomogenize_homogeneousSubmodule`), and ratios of coordinates are algebraically
independent exactly if no nonzero form vanishes at the point (`algebraicIndependent_div_iff`).
Homogenizing equations shows that a projective specialization is an affine one in each chart
(`SpecializesOver.div_of_forall_isHomogeneous`). The file is used to clear denominators and to
change between charts and cones, as in
`Lib.Elimination.Polynomial.Ball` and `Lib.Valuation.ZariskiRiemann.Chart`.
-/

namespace MvPolynomial

/-- A polynomial whose monomials all occur in a weighted homogeneous one is weighted homogeneous of
the same degree. -/
theorem IsWeightedHomogeneous.of_support_subset {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    {w : σ → ℕ} {d : ℕ} {f : MvPolynomial σ R} {g : MvPolynomial σ S}
    (hf : f.IsWeightedHomogeneous w d) (subset : g.support ⊆ f.support) :
    g.IsWeightedHomogeneous w d :=
  fun _ ne => hf (mem_support_iff.1 (subset (mem_support_iff.2 ne)))

/-- A weighted homogeneous polynomial stays so, of the same degree, under a renaming of the
variables that preserves their weights. -/
theorem IsWeightedHomogeneous.rename {σ τ R : Type*} [CommSemiring R] {w : τ → ℕ}
    {e : σ → τ} {P : MvPolynomial σ R} {d} (hP : P.IsWeightedHomogeneous (w ∘ e) d) :
    (rename e P).IsWeightedHomogeneous w d := fun m ne ↦ by
  obtain ⟨u, rfl, hu⟩ := coeff_rename_ne_zero _ _ _ ne
  exact (Finsupp.linearCombination_mapDomain ..).trans (hP hu)

/-- A form stays a form if all weights are multiplied by a constant. -/
theorem IsWeightedHomogeneous.smul_const {σ R M : Type*} [CommSemiring R]
    [AddCommMonoid M] {w : σ → ℕ} {e} {f : MvPolynomial σ R} (hf : f.IsWeightedHomogeneous w e)
    (a : M) : f.IsWeightedHomogeneous (w · • a) (e • a) :=
  fun _ ne ↦ by simp [← hf ne, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, mul_smul]

variable {R A ι τ : Type*} [CommRing R] [CommRing A]

/-! ### Homogenization -/

/-- The homogenization `X b ^ e * f (X (T l) / X b)` in degree `e` of a polynomial `f` on the affine
chart where the coordinate `b` is `1`. The map `T` assigns a homogeneous coordinate to each variable
of `f`; to add a new variable take `b = none` and `T = some`. It is meant for `f` of degree at most
`e`: components of higher degree are dropped. -/
noncomputable def homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    MvPolynomial ι R :=
  ∑ i ∈ Finset.range (e + 1), X b ^ (e - i) * rename T (homogeneousComponent i f)

/-- The homogenization in degree `e` is a form of degree `e`. -/
theorem isHomogeneous_homogenize (b : ι) (T : τ → ι) (e : ℕ) (f : MvPolynomial τ R) :
    (homogenize b T e f).IsHomogeneous e := by
  refine IsHomogeneous.sum _ _ _ fun i hi ↦ ?_
  simpa [Nat.sub_add_cancel (Finset.mem_range_succ_iff.1 hi)] using
    (isHomogeneous_X_pow b (e - i)).mul
      ((homogeneousComponent_isHomogeneous i f).rename_isHomogeneous (f := T))

section Value

variable {b : ι} {T : τ → ι} {e : ℕ} {f : MvPolynomial τ R} {y : ι → A} {x : τ → A}

/-- Let `f` have degree at most `e`. At a point `y` with `y (T l) = x l * y b`, its homogenization
has the value `y b ^ e * f(x)`. -/
theorem aeval_homogenize [Algebra R A] (degree_le : f.totalDegree ≤ e)
    (hy : ∀ l, y (T l) = x l * y b) : aeval y (homogenize b T e f) = y b ^ e * aeval x f := by
  have scaled : y ∘ T = y b • x := by simp [_root_.funext_iff, hy, mul_comm]
  have components : ∑ i ∈ Finset.range (e + 1), homogeneousComponent i f = f := by
    rw [Finset.eventually_constant_sum (fun i ↦ homogeneousComponent_eq_zero i f)
      (Nat.succ_le_succ degree_le), sum_homogeneousComponent]
  calc aeval y (homogenize b T e f)
      = ∑ i ∈ Finset.range (e + 1), y b ^ e * aeval x (homogeneousComponent i f) := by
        rw [homogenize, map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [aeval_rename, scaled, (homogeneousComponent_isHomogeneous i f).aeval_smul_eq_pow_mul,
          ← mul_assoc, pow_sub_mul_pow _ (Finset.mem_range_succ_iff.1 hi)]
    _ = y b ^ e * aeval x f := by rw [← Finset.mul_sum, ← map_sum, components]

/-- The same as `aeval_homogenize`, with the coefficients mapped by a ring homomorphism `φ`. -/
theorem eval₂_homogenize (degree_le : f.totalDegree ≤ e) (φ : R →+* A)
    (hy : ∀ l, y (T l) = x l * y b) : eval₂ φ y (homogenize b T e f) = y b ^ e * eval₂ φ x f :=
  let := φ.toAlgebra
  aeval_homogenize degree_le hy

variable {K L : Type*} [Field K] [Field L] [Algebra R K] [Algebra R L]

/-- Let `f` have degree at most `e`. At a point `y` over a field with `y b ≠ 0`, its homogenization
has the value `y b ^ e * f (y (T l) / y b)`. -/
theorem aeval_homogenize_of_ne_zero (degree_le : f.totalDegree ≤ e) {y : ι → K} (hy : y b ≠ 0) :
    aeval y (homogenize b T e f) = y b ^ e * aeval (fun l ↦ y (T l) / y b) f :=
  aeval_homogenize degree_le fun _ ↦ (div_mul_cancel₀ _ hy).symm

/-- Let `f` have degree at most `e`. Its homogenization times `X b` cuts out the hyperplane at
infinity, `y b = 0`, together with the zeros of `f` in the affine chart. -/
theorem aeval_X_mul_homogenize_eq_zero_iff (degree_le : f.totalDegree ≤ e) (y : ι → K) :
    aeval y (X b * homogenize b T e f) = 0 ↔ y b = 0 ∨ aeval (fun l ↦ y (T l) / y b) f = 0 := by
  by_cases hy : y b = 0 <;> simp [aeval_homogenize_of_ne_zero degree_le, hy]

/-- Let `f` have degree at most `e`. Some form of degree `1 + e` cuts out the hyperplane at
infinity, `y b = 0`, together with the zeros of `f` in the affine chart. -/
theorem exists_isHomogeneous_aeval_eq_zero_iff (b : ι) (T : τ → ι) (degree_le : f.totalDegree ≤ e) :
    ∃ H : MvPolynomial ι R, H.IsHomogeneous (1 + e) ∧ ∀ {K : Type} [Field K] [Algebra R K]
      (y : ι → K), aeval y H = 0 ↔ y b = 0 ∨ aeval (fun l ↦ y (T l) / y b) f = 0 :=
  ⟨_, (isHomogeneous_X ..).mul (isHomogeneous_homogenize ..),
    aeval_X_mul_homogenize_eq_zero_iff degree_le⟩

/-- **A projective specialization is an affine one in each chart.** Let every form that vanishes at
`x` vanish at `y`, and let `y b ≠ 0`. Then the ratios `x i / x b` specialize to the ratios
`y i / y b`. -/
theorem _root_.SpecializesOver.div_of_forall_isHomogeneous {x : ι → K} {y : ι → L}
    (relations : ∀ (a : MvPolynomial ι R) e, a.IsHomogeneous e → aeval x a = 0 → aeval y a = 0)
    (hy : y b ≠ 0) : SpecializesOver R (x · / x b) (y · / y b) := by
  intro p hp
  have hx : x b ≠ 0 := by simpa [hy] using relations (X b) 1 (isHomogeneous_X R b)
  have zero : aeval y (homogenize b id p.totalDegree p) = 0 :=
    relations _ _ (isHomogeneous_homogenize ..)
      (by simp [aeval_homogenize_of_ne_zero le_rfl hx, hp])
  simpa [aeval_homogenize_of_ne_zero le_rfl hy, hy] using zero

end Value

/-! ### Dehomogenization -/

/-- Dehomogenization: the algebra homomorphism that sets the variable `none` to `1`. -/
noncomputable def dehomogenize : MvPolynomial (Option τ) R →ₐ[R] MvPolynomial τ R :=
  aeval fun o => o.elim 1 X

/-- At a point with `x none = 1`, the value of `H` is the value of its dehomogenization at the other
coordinates. -/
theorem aeval_dehomogenize [Algebra R A] {x : Option τ → A} (one : x none = 1)
    (H : MvPolynomial (Option τ) R) : aeval (x ∘ some) (dehomogenize H) = aeval x H := by
  rw [dehomogenize, comp_aeval_apply]
  congr 2 with (_ | i) <;> simp [one]

variable {H : MvPolynomial (Option τ) R} {d : ℕ}

/-- For a form `H` of degree `d` and `y none ≠ 0`, the dehomogenization of `H` has the value
`H(y) / y none ^ d` at the ratios `y (some i) / y none`. -/
theorem IsHomogeneous.aeval_div_dehomogenize {L : Type*} [Field L] [Algebra R L]
    (hH : H.IsHomogeneous d) {y : Option τ → L} (hy : y none ≠ 0) :
    MvPolynomial.aeval (fun i => y (some i) / y none) (dehomogenize H) =
      MvPolynomial.aeval y H / y none ^ d :=
  (aeval_dehomogenize (x := fun o => y o / y none) (div_self hy) H).trans (hH.aeval_div y _)

theorem dehomogenize_monomial (ν : Option τ →₀ ℕ) (r : R) :
    dehomogenize (monomial ν r) = monomial ν.some r := by
  rw [dehomogenize, aeval_monomial,
    Finsupp.prod_option_index _ _ (fun _ ↦ pow_zero _) fun _ ↦ pow_add _]
  simp [monomial_eq]

theorem map_dehomogenize (φ : R →+* A) (H : MvPolynomial (Option τ) R) :
    map φ (dehomogenize H) = dehomogenize (map φ H) := by
  induction H using induction_on' <;> simp [*, dehomogenize_monomial]

/-- A polynomial of total degree at most `d` is the dehomogenization of a form of degree `d`. -/
theorem exists_dehomogenize_eq {p : MvPolynomial τ R} (hp : p.totalDegree ≤ d) :
    ∃ H : MvPolynomial (Option τ) R, H.IsHomogeneous d ∧ dehomogenize H = p := by
  refine ⟨homogenize none some d p, isHomogeneous_homogenize .., ?_⟩
  rw [dehomogenize, aeval_homogenize hp (x := X)] <;> simp

theorem IsHomogeneous.totalDegree_dehomogenize_le (hH : H.IsHomogeneous d) :
    (dehomogenize H).totalDegree ≤ d := by
  have linear : ∀ o : Option τ, (o.elim 1 X : MvPolynomial τ R).totalDegree ≤ 1 :=
    Option.forall.2 ⟨by simp, fun j ↦ (isHomogeneous_X R j).totalDegree_le⟩
  grw [dehomogenize, totalDegree_aeval_le_mul linear, hH.totalDegree_le, mul_one]

/-- Dehomogenization maps the forms of degree `d` onto the polynomials of total degree at most
`d`. -/
theorem map_dehomogenize_homogeneousSubmodule (d : ℕ) :
    (homogeneousSubmodule (Option τ) R d).map dehomogenize.toLinearMap =
      restrictTotalDegree τ R d := by
  ext p
  rw [mem_restrictTotalDegree]
  exact ⟨fun ⟨_, form, eq⟩ ↦ eq ▸ form.totalDegree_dehomogenize_le, exists_dehomogenize_eq⟩

/-- In a monomial of degree `d`, the exponent of the variable `none` is `d` minus the sum of the
other exponents. -/
theorem _root_.Finsupp.optionElim_sub_degree_some {a : Option τ →₀ ℕ} (ha : a.weight 1 = d) :
    a.some.optionElim (d - a.some.degree) = a := by
  have degree_eq : a none + a.some.degree = d := by
    rw [← ha, Finsupp.weight_apply, Finsupp.sum_option_index _ _ (by simp) (by simp)]
    simp [Finsupp.degree_apply, Finsupp.sum]
  rw [← degree_eq, Nat.add_sub_cancel, a.optionElim_some]

/-- For a form `H` of degree `d`, the coefficient of `X ^ μ` in the dehomogenization is the
coefficient of `T ^ (d - deg μ) * X ^ μ` in `H`, where `T` is the variable `none`. -/
theorem IsHomogeneous.coeff_dehomogenize (hH : H.IsHomogeneous d) (μ : τ →₀ ℕ) :
    (dehomogenize H).coeff μ = H.coeff (μ.optionElim (d - μ.degree)) := by
  classical
  induction hH using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add P Q _ _ hP hQ => simp [hP, hQ]
  | monomial a r weight_eq =>
    have same : a.some = μ ↔ a = μ.optionElim (d - μ.degree) :=
      ⟨fun eq ↦ by rw [← eq, Finsupp.optionElim_sub_degree_some weight_eq], fun eq ↦ by simp [eq]⟩
    simp only [dehomogenize_monomial, coeff_monomial, same]

/-- A form is zero if and only if its dehomogenization is. -/
theorem IsHomogeneous.dehomogenize_eq_zero_iff (hH : H.IsHomogeneous d) :
    dehomogenize H = 0 ↔ H = 0 := by
  refine ⟨fun zero ↦ by_contra fun ne ↦ ?_, fun zero ↦ by rw [zero, map_zero]⟩
  -- A nonzero coefficient of `H` is a coefficient of its dehomogenization.
  obtain ⟨a, ha⟩ := exists_coeff_ne_zero ne
  rw [← Finsupp.optionElim_sub_degree_some (hH ha), ← hH.coeff_dehomogenize] at ha
  simp [zero] at ha

/-- Let `y none ≠ 0`. The ratios `y (some i) / y none` are algebraically independent if and only if
no nonzero form vanishes at `y`. -/
theorem algebraicIndependent_div_iff {L : Type*} [Field L] [Algebra R L] {y : Option τ → L}
    (hy : y none ≠ 0) : AlgebraicIndependent R (fun i ↦ y (some i) / y none) ↔
      ∀ ⦃H : MvPolynomial (Option τ) R⦄ ⦃d⦄, H.IsHomogeneous d → aeval y H = 0 → H = 0 := by
  -- Relations between the ratios are the dehomogenizations of the forms that vanish at `y`.
  rw [algebraicIndependent_iff]
  constructor
  · intro free H d form root
    exact form.dehomogenize_eq_zero_iff.1 (free _ (by simp [form.aeval_div_dehomogenize hy, root]))
  · intro free p root
    obtain ⟨H, form, rfl⟩ := exists_dehomogenize_eq (p := p) le_rfl
    rw [free form (by simpa [form.aeval_div_dehomogenize hy, hy] using root), map_zero]

end MvPolynomial
