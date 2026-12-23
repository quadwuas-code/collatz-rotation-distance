import Lib.Polynomial.Homogeneous.Basic
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Restriction of a polynomial to a line in a general direction

This file provides the linear change of variables in Noether normalisation. Let `P` be a polynomial
of total degree `d` over a commutative ring `R`; its top form is its homogeneous component of degree
`d`. The restriction of `P` to the line through `y` with direction `v` is the polynomial
`onLine y v P = P(y + T v)` in one variable `T`.

Its coefficient of `T ^ d` is the value of the top form at `v` (`coeff_onLine_totalDegree`). For
`P ≠ 0` over an infinite domain, it is nonzero at some direction outside a given coordinate
hyperplane (`exists_apply_ne_zero_and_eval_ne_zero`). If the value of the top form at a direction
`v` is a unit, the restriction is monic up to a unit, so the coordinates of a zero `x` of `P` are
integral over any algebra that contains the coordinates of a point `x - t v` of the line through `x`
(`isIntegral_of_sub_smul_mem`). The file is used in `Lib.Elimination.Variety.Noether` and
`Lib.Curve.PlaneModel.Bezoutian`, among others.
-/

open Set

namespace MvPolynomial

variable {R K A ι : Type*} [CommRing R] [Field K] [CommRing A] [Algebra R A] [Algebra K A]

/-! ### Degrees -/

/-- Over a domain, a multiple of `G` of degree at most `j + deg G` is `G` times a polynomial of
degree at most `j`. -/
theorem exists_totalDegree_le_and_eq_mul_of_dvd [IsDomain R] {G H : MvPolynomial ι R} {j : ℕ}
    (dvd : G ∣ H) (degree_le : H.totalDegree ≤ j + G.totalDegree) :
    ∃ Q : MvPolynomial ι R, Q.totalDegree ≤ j ∧ H = G * Q := by
  obtain rfl | ne := eq_or_ne H 0
  · exact ⟨0, by simp⟩
  obtain ⟨Q, rfl⟩ := dvd
  rw [totalDegree_mul_of_isDomain (left_ne_zero_of_mul ne) (right_ne_zero_of_mul ne)] at degree_le
  exact ⟨Q, by omega, rfl⟩

/-- The top form of a nonzero polynomial is not zero. -/
theorem homogeneousComponent_totalDegree_ne_zero {P : MvPolynomial ι R} (hP : P ≠ 0) :
    homogeneousComponent P.totalDegree P ≠ 0 := by
  obtain ⟨m, hm, top⟩ : ∃ m ∈ P.support, P.totalDegree = m.degree :=
    Finset.exists_mem_eq_sup _ (support_nonempty.mpr hP) _
  exact ne_zero_iff.mpr ⟨m, by simpa [coeff_homogeneousComponent, top] using hm⟩

omit [Algebra R A] in
theorem map_homogeneousComponent (φ : R →+* A) (d : ℕ) (P : MvPolynomial ι R) :
    (homogeneousComponent d P).map φ = homogeneousComponent d (P.map φ) := by
  simp [MvPolynomial.ext_iff, coeff_map, coeff_homogeneousComponent, apply_ite φ]

/-! ### Restriction to a line -/

/-- The restriction of polynomials to the line through `y` with direction `v`: `onLine y v P` is the
polynomial `P(y + T v)` in one variable `T`. -/
noncomputable def onLine (y : ι → A) (v : ι → R) : MvPolynomial ι R →ₐ[R] Polynomial A :=
  aeval fun i ↦ .C (y i) + v i • .X

@[simp]
theorem onLine_X (y : ι → A) (v : ι → R) (i : ι) :
    onLine y v (X i) = .C (y i) + v i • .X :=
  aeval_X _ _

theorem eval_onLine (y v : ι → R) (P : MvPolynomial ι R) (t : R) :
    (onLine y v P).eval t = eval (y + t • v) P := by
  rw [onLine, ← Polynomial.coe_aeval_eq_eval, comp_aeval_apply]
  simp [Pi.add_def, mul_comm t]

/-- The constant term of `P(y + T v)` is `P(y)`. -/
theorem coeff_zero_onLine (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff 0 = aeval y P := by
  induction P using induction_on <;> simp [*]

theorem natDegree_onLine_le (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).natDegree ≤ P.totalDegree := by
  -- Map the coefficients of `P` to `A`, then substitute polynomials of degree at most one.
  have linear (i) : (.C (y i) + v i • .X : Polynomial A).natDegree ≤ 1 := by compute_degree
  rw [onLine, ← aeval_map_algebraMap A, ← mul_one P.totalDegree]
  exact aeval_natDegree_le _ (totalDegree_map_le _ P) _ linear

/-- For a form `H` of degree `d`, the coefficient of `T ^ d` in `H(y + T v)` is `H(v)`. -/
theorem IsHomogeneous.coeff_onLine (y : ι → A) (v : ι → R) {H : MvPolynomial ι R} {d : ℕ}
    (hH : H.IsHomogeneous d) : (onLine y v H).coeff d = algebraMap R A (MvPolynomial.eval v H) := by
  -- `H` is a linear combination of products of `d` variables, each of degree ≤ 1 on the line.
  rw [← mem_homogeneousSubmodule, ← homogeneousSubmodule_one_pow,
    homogeneousSubmodule_one_eq_span_X, Submodule.span_pow] at hH
  induction hH using Submodule.span_induction with
  | mem H product =>
    obtain ⟨f, isVariable, rfl⟩ := mem_pow_iff_prod.1 product
    choose i hi using isVariable
    simpa [← hi, Algebra.algebraMap_eq_smul_one] using Polynomial.coeff_prod_of_natDegree_le .univ
      (fun k ↦ .C (y (i k)) + v (i k) • .X) 1 fun k _ ↦ by compute_degree
  | _ => simp [*, Algebra.smul_def]

/-- For `P` of total degree `d`, the coefficient of `T ^ d` in `P(y + T v)` is the value at `v` of
the top form of `P`. -/
theorem coeff_onLine_totalDegree (y : ι → A) (v : ι → R) (P : MvPolynomial ι R) :
    (onLine y v P).coeff P.totalDegree =
      algebraMap R A (eval v (homogeneousComponent P.totalDegree P)) := by
  -- The components of lower degree do not contribute.
  nth_rw 1 [← P.sum_homogeneousComponent]
  rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_range_succ,
    (homogeneousComponent_isHomogeneous _ P).coeff_onLine, add_eq_right]
  refine Finset.sum_eq_zero fun d hd ↦ Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  grw [natDegree_onLine_le, (homogeneousComponent_isHomogeneous d P).totalDegree_le]
  exact Finset.mem_range.1 hd

/-! ### General directions -/

/-- If a nonzero polynomial over a domain vanishes at all points with coordinates in a set `T`, then
the number of elements of `T` is at most its total degree. -/
theorem encard_le_totalDegree_of_eval_eq_zero [IsDomain R] [Finite ι] {P : MvPolynomial ι R}
    (hP : P ≠ 0) {T : Set R} (vanish : ∀ x : ι → R, (∀ i, x i ∈ T) → eval x P = 0) :
    T.encard ≤ P.totalDegree := by
  -- It suffices to bound the finite subsets `S` of `T`.
  rw [← toENat_cardinalMk, Cardinal.toENat_le_natCast,
    Cardinal.mk_le_iff_forall_finset_subset_card_le]
  intro S subset
  -- Otherwise `P` vanishes on a grid whose side `S` exceeds its degree in each variable.
  by_contra! large
  have degree_lt (i) : P.degreeOf i < S.card := (degreeOf_le_totalDegree P i).trans_lt large
  exact hP (eq_zero_of_eval_zero_at_prod_finset P (fun _ ↦ S) degree_lt fun x mem ↦
    vanish x (subset <| mem ·))

/-- **General directions.** A nonzero polynomial over an infinite domain is nonzero at some point
whose `i`-th coordinate is nonzero. -/
theorem exists_apply_ne_zero_and_eval_ne_zero [IsDomain R] [Infinite R] {H : MvPolynomial ι R}
    (ne : H ≠ 0) (i : ι) : ∃ v : ι → R, v i ≠ 0 ∧ eval v H ≠ 0 := by
  -- The polynomial `Xᵢ H` is nonzero, so it does not vanish everywhere.
  simpa [not_or] using mt MvPolynomial.funext (mul_ne_zero (X_ne_zero i) ne)

/-- The step of Noether normalisation that removes a coordinate. Let the value at `v` of the top
form of `P` be a unit. Then every coordinate of a zero `x` of `P` is integral over any subalgebra
that contains the sheared coordinates `x i - v i • t`. In use `t` is the coordinate to be
removed, divided by its entry of `v`. -/
theorem isIntegral_of_sub_smul_mem {P : MvPolynomial ι R} {v : ι → R}
    (unit : IsUnit (eval v (homogeneousComponent P.totalDegree P))) {x : ι → A} {t : A}
    (root : aeval x P = 0) {B : Subalgebra R A} (sheared : ∀ i, x i - v i • t ∈ B) (j : ι) :
    IsIntegral B (x j) := by
  -- With `y = x - t v`, the polynomial `P(y + T v)` is monic up to a scalar and vanishes at `t`.
  let y (i : ι) : B := ⟨_, sheared i⟩
  have value : Polynomial.aeval t (onLine y v P) = 0 := by
    refine (comp_aeval_apply _ ((Polynomial.aeval (R := B) t).restrictScalars R) P).trans ?_
    simpa [y, AlgHom.map_smul_of_tower] using root
  obtain ⟨u, inverse⟩ := unit.exists_left_inv
  have monic : (u • onLine y v P).Monic := Polynomial.monic_of_natDegree_le_of_coeff_eq_one _
    (by grw [Polynomial.natDegree_smul_le, natDegree_onLine_le])
    (by simp [coeff_onLine_totalDegree, Algebra.smul_def, ← map_mul, inverse])
  have integral : IsIntegral B t :=
    ⟨_, monic, by simp [← Polynomial.aeval_def, AlgHom.map_smul_of_tower, value]⟩
  simpa [y] using (isIntegral_algebraMap (x := y j) (A := A)).add (integral.smul (v j))

/-- Over a field `K`, a homogeneous equation that fails at the point `(1, 0)` is monic in the first
variable, up to a scalar. So at each solution the first coordinate is integral over the others. -/
theorem IsHomogeneous.isIntegral_of_eval_ne_zero {P : MvPolynomial (Option ι) K} {d}
    (hP : P.IsHomogeneous d) (ne : eval (·.elim 1 0) P ≠ 0) {x : Option ι → A}
    (root : P.aeval x = 0) {B : Subalgebra K A} (mem : ∀ i, x (some i) ∈ B) :
    IsIntegral B (x none) := by
  have top : IsUnit (eval (·.elim 1 0) (homogeneousComponent P.totalDegree P)) := by
    rwa [hP.totalDegree (ne_zero_of_map ne), homogeneousComponent_eq_self hP, isUnit_iff_ne_zero]
  exact isIntegral_of_sub_smul_mem (t := x none) top root (by simpa [Option.forall]) none

end MvPolynomial
