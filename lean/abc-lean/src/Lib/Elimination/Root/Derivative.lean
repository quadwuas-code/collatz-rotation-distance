import Lib.Derivation.Taylor
import Lib.Elimination.Root.Basic
import Lib.NumberField.Place.Average
import Lib.Polynomial.Divisibility.Relations

/-!
# Derivatives of algebraic elements of bounded size

This file bounds the effect of a derivation `D` of a commutative ring on polynomial expressions and
on algebraic elements. An element or polynomial has *size* `g` over a set `S` of *constants*
(`smallPolyValues g S`) if it arises, by substituting constants, from an integer polynomial of
degree at most `g` and `ℓ¹`-norm at most `2 ^ g`. A *root of size* `g` (`smallPolyRoots g S`) is a
root of a nonzero one-variable polynomial of that size. *Small* means of size `σ s`, for an
increasing sequence of bounds `σ` (`GrowthScale`); each result raises `s` by an absolute constant.

If `D` maps `S` to elements of bounded size over `S`, then by Leibniz's rule sizes grow linearly
with the order of differentiation, up to a logarithmic factor
(`iterate_derivation_mem_smallPolyValues`). In a domain of characteristic zero a small root is a
simple root of a small polynomial (`exists_isRoot_derivative_ne_zero`). Implicit differentiation
then shows that in a field of characteristic zero, if `D` maps `S` to small elements over `S`,
it maps a small root over `S` to another such root (`derivation_mem_smallPolyRoots`). These results
are used, for instance, for local uniformisation in `Lib.Resolution.Small`.
-/

open MvPolynomial Set

namespace Size

variable {k R κ : Type*} [CommRing k] [CommRing R] [Algebra k R] {σ : GrowthScale} {s g : ℕ}
  {S : Set R} {a : R}

/-! ### Leibniz's rule -/

/-- If `D` maps `S` to elements of size `E` over `S`, the `j`-th derivative of an element of size
`g` over `S` has size `g + j * (E + l)`, where `2 ^ l` bounds its degree `g + j * E`. -/
theorem iterate_derivation_mem_smallPolyValues {D : Derivation k R R} {E j l : ℕ}
    (hD : MapsTo D S (smallPolyValues E S)) (ha : a ∈ smallPolyValues g S)
    (degree_le : g + j * E ≤ 2 ^ l) : D^[j] a ∈ smallPolyValues (g + j * (E + l)) S := by
  -- Each derivative multiplies the number of monomials by `2 ^ E` and by the degree.
  suffices IsSignedMonomialSum S (2 ^ (g + j * (E + l))) (g + j * E) (D^[j] a) from
    this.mono le_rfl (by lia)
  induction j with
  | zero => simpa using! ha
  | succ j ih =>
    replace degree_le : g + j * E ≤ 2 ^ l := by lia
    rw [Function.iterate_succ_apply']
    refine ((ih degree_le).derivation D .rfl hD).mono ?_ (by lia)
    grw [degree_le]
    exact le_of_eq (by ring)

/-! ### Derivatives of a small polynomial in one variable -/

/-- The iterated derivatives of a polynomial of size `g` over `S` have size `g * (g + 1)` over
`S`. -/
theorem iterate_derivative_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallUnivariatePolys g S) (l : ℕ) :
    Polynomial.derivative^[l] P ∈ smallUnivariatePolys (g * (g + 1)) S := by
  -- The derivative maps `X` and the constants to `1` and `0`, and those of order above `g` vanish.
  have generators : MapsTo Polynomial.derivative' (insert .X (Polynomial.C '' S))
      (smallUnivariatePolys 0 S) := by
    simp [MapsTo, one_mem_smallPolyValues, zero_mem_smallPolyValues]
  obtain le | lt := le_or_gt l g
  · exact smallPolyValues_mono (by nlinarith) subset_rfl
      (iterate_derivation_mem_smallPolyValues generators hP g.lt_two_pow_self.le)
  · rw [P.iterate_derivative_eq_zero ((natDegree_le_of_mem_smallPolyValues hP).trans_lt lt)]
    exact zero_mem_smallPolyValues

/-- The iterated derivatives of a polynomial of size `σ s` over `S` have size `σ (s + 2)`. -/
theorem iterate_derivative_mem_smallPolyValues_add_two {P : Polynomial R}
    (hP : P ∈ smallUnivariatePolys (σ s) S) (l : ℕ) :
    Polynomial.derivative^[l] P ∈ smallUnivariatePolys (σ (s + 2)) S :=
  smallPolyValues_mono (σ.mul_le (σ.mono s.le_succ) (σ.add_le le_rfl (σ.one_le s))) subset_rfl
    (iterate_derivative_mem_smallPolyValues hP l)

/-! ### Simple roots -/

variable [IsDomain R] [CharZero R]

/-- In a domain of characteristic zero a root of size `σ s` over `S` is a simple root of a
polynomial of size `σ (s + 2)` over `S`, namely of a derivative of its equation. -/
theorem exists_isRoot_derivative_ne_zero (ha : a ∈ smallPolyRoots (σ s) S) :
    ∃ P ∈ smallUnivariatePolys (σ (s + 2)) S, P.IsRoot a ∧ ¬ P.derivative.IsRoot a := by
  obtain ⟨P, hP, ne, root⟩ := ha
  obtain ⟨_, ⟨m, rfl⟩, simple⟩ := P.exists_aeval_derivative_ne_zero (x := a) ne root
  exact ⟨_, iterate_derivative_mem_smallPolyValues_add_two hP m, simple⟩

/-- In a domain of characteristic zero, let the first entry `x none` of a point `x` be a root of
size `σ s` over the union of `S` and the set of the other entries. Then some polynomial of size
`σ (s + 2)` over `S` vanishes at `x` while its derivative in the first variable does not. Over a
field this says that its hypersurface is étale at `x` over the space of the other coordinates. -/
theorem exists_eval_pderiv_ne_zero {x : Option κ → R}
    (hx : x none ∈ smallPolyRoots (σ s) (S ∪ range (x ∘ some))) :
    ∃ P ∈ smallPolysOver (σ (s + 2)) S (Option κ), eval x P = 0 ∧ eval x (pderiv none P) ≠ 0 := by
  -- An equation with this simple root arises from a polynomial `P` by evaluating all variables but
  -- the first at the other entries `y`.
  set y := x ∘ some
  obtain ⟨_, small, root, simple⟩ := exists_isRoot_derivative_ne_zero hx
  let φ := (Polynomial.mapRingHom (eval y)).comp (optionEquivLeft R κ).toRingEquiv.toRingHom
  have image : insert .X (Polynomial.C '' (S ∪ range y)) = φ '' (C '' S ∪ range X) := by
    simp [φ, image_union, image_image, ← range_comp', Option.range_eq, image_insert_eq]
  rw [smallUnivariatePolys, image, ← image_smallPolyValues] at small
  obtain ⟨P, hP, rfl⟩ := small
  have value (Q) : eval x Q = (φ Q).eval (x none) := by
    simpa only [y, Option.elim_none_some] using! aeval_optionElim Q (x none) y
  exact ⟨P, hP, (value P).trans root,
    by simpa [value, φ, optionEquivLeft_pderiv_none] using simple⟩

/-! ### Derivatives of a small root -/

variable {K : Type*} [Field K] [CharZero K] [Algebra k K] {S : Set K} {a : K}

/-- **Implicit differentiation.** In a field of characteristic zero let `a` be a root of a nonzero
polynomial of size `σ s` over `S`, and let `D` map `S` to elements of size `σ s` over `S`. Then
`D a` is a quotient of two elements of size `σ (s + 4)` over `a` and `S`. -/
theorem derivation_mem_smallFractions (D : Derivation k K K) (ha : a ∈ smallPolyRoots (σ s) S)
    (hD : MapsTo D S (smallPolyValues (σ s) S)) :
    D a ∈ smallFractions (σ (s + 4)) (insert a S) := by
  -- Let `a` be a simple root of `P = ∑ cᵢ Xⁱ`, and let `δ P = ∑ D cᵢ Xⁱ`. By the chain rule
  -- `P'(a) * D a = -(δ P)(a)`.
  obtain ⟨P, hP, root, simple⟩ := exists_isRoot_derivative_ne_zero ha
  let : Differential K := ⟨D.restrictScalars ℤ⟩
  let δ := Differential.mapCoeffs (A := K)
  have chain : P.derivative.eval a * D a = -(δ P).eval a := by
    simpa [root.eq_zero, eq_neg_iff_add_eq_zero, add_comm]
      using! (Differential.deriv_aeval_eq a P).symm
  -- Both `P'` and `δ P` are small polynomials over `S`. Evaluate them at `a`.
  have denominator : P.derivative ∈ smallUnivariatePolys (σ (s + 4)) S :=
    iterate_derivative_mem_smallPolyValues_add_two hP 1
  have size : σ (s + 2) + σ s + σ (s + 2) ≤ σ (s + 4) := by
    linarith [σ.three_mul_le (s + 2), σ.mono (le_self_add : s ≤ s + 2)]
  have numerator : δ P ∈ smallUnivariatePolys (σ (s + 4)) S := by
    refine smallPolyValues_mono size .rfl (derivation_mem_smallPolyValues_add δ hP .rfl ?_)
    rintro _ (rfl | ⟨c, hc, rfl⟩)
    · simpa [δ] using zero_mem_smallPolyValues
    · rw [Differential.mapCoeffs_C]
      exact polynomial_C_mem_smallPolyValues (hD hc)
  rw [smallFractions, ← image_eval_smallUnivariatePolys]
  exact ⟨_, ⟨_, neg_mem_smallPolyValues numerator, rfl⟩, _, ⟨_, denominator, rfl⟩, Ne.isUnit simple,
    by simpa using chain⟩

/-- In a field of characteristic zero let `D` map `S` to elements of size `σ s` over `S`. The
derivative `D a` of a root `a` of size `σ s` over `S` is a root of size `σ (s + 15)` over `S`. -/
theorem derivation_mem_smallPolyRoots (D : Derivation k K K) (ha : a ∈ smallPolyRoots (σ s) S)
    (hD : MapsTo D S (smallPolyValues (σ s) S)) : D a ∈ smallPolyRoots (σ (s + 15)) S :=
  have root : D a ∈ smallPolyRoots (σ (s + 5)) (insert a S) :=
    mem_smallPolyRoots_of_mem_smallFractions (derivation_mem_smallFractions D ha hD)
  mem_smallPolyRoots_insert_trans root (mem_smallPolyRoots_of_le ha le_self_add)

end Size
