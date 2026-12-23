import Lib.Polynomial.ProjectiveLine.JetMatrix

/-!
# Substitution in families of polynomials

This file lets `2 × 2` matrices over a commutative ring `R` act on many polynomials at once. Read
the coordinates `σ` of a vector as the coefficients of polynomials of degree at most `r`, that is,
of binary forms `F` of degree `r` (`PolynomialCoords`). A matrix `γ` acts by `F ↦ F ∘ γ`;
the transposed matrices of these substitutions form a representation (`formAction`). The frame at
`s ∈ R ∪ {∞}` gives the Taylor coefficients at `s`, or the coefficients in reverse order if `s = ∞`
(`chart`, and `jet` in the standard coordinates). At finite points these automorphisms are
triangular (`le_of_chart_ne_zero`). The file is used in `New.ModP`, `New.Lift`, `New.WittVanishing`
and `New.Zeta`.
-/

open Function ParabolicBundle Matrix
open scoped Kronecker

noncomputable section

variable {σ R R' : Type} [CommRing R] [CommRing R'] {β : Type} {r : ℕ}

namespace ModP.SpectralMeasure

variable (σ) in
/-- A bijection of the coordinates `σ` with pairs `(b, l)`, `l ≤ r`. It reads a vector indexed by
`σ` as the coefficients of a tuple of polynomials of degree at most `r`, so that Taylor expansion
acts on such vectors. Two examples are `stdPolynomialCoords` and `linearPolynomialCoords`. -/
structure PolynomialCoords where
  /-- The index type of the polynomials. -/
  β : Type
  /-- The bound for their degrees. -/
  r : ℕ
  /-- The coordinate of the coefficient of `X ^ l` in the polynomial `b`. -/
  coord : β × Fin (r + 1) ≃ σ

namespace PolynomialCoords

variable (P : PolynomialCoords σ) (x : σ) (s : R) (v : σ → R)

/-- The values of `a` at the coefficients of `X ^ l` and `X ^ (l + 1)` in one polynomial are related
by `rel`, for all polynomials `b` and all `l < r` (as in `List.IsChain`). For `rel = (· ≤ ·)` this
says that `a` rises with the order. -/
def IsChain {α : Type*} (rel : α → α → Prop) (a : σ → α) : Prop :=
  ∀ i : P.β × Fin P.r, rel (a (P.coord (i.1, i.2.castSucc))) (a (P.coord (i.1, i.2.succ)))

/-- The exponent `l` of the monomial `X ^ l` whose coefficient is the coordinate `x`. -/
def order : ℕ := (P.coord.symm x).2

/-- The permutation `(b, l) ↦ (b, r - l)` of the coordinates, which corresponds to
`f(X) ↦ X ^ r f(1 / X)`. -/
def rev : Equiv.Perm σ := P.coord.permCongr (.prodCongr (.refl _) Fin.revPerm)

@[simp] theorem order_coord (y) : P.order (P.coord y) = y.2 := by simp [order]

@[simp] theorem rev_coord (y) : P.rev (P.coord y) = P.coord (y.1, y.2.rev) := by
  simp [rev, Prod.map]

@[simp] theorem rev_rev : P.rev (P.rev x) = x := by simp [rev, Prod.map]

/-! ### The representation of `2 × 2` matrices -/

variable [Fintype σ]

instance : Fintype P.β := .ofInjective (P.coord <| .mk · 0) fun _ _ => by simp

section Representation

variable [DecidableEq σ]

open Classical in
/-- The matrix by which `γ` moves the monomials of degree `r` in two variables, once for each
polynomial. Read the polynomials as binary forms `F` of degree `r`, and their coefficients as a row
vector `v`. Then `v ᵥ* P.formAction γ` is the vector of coefficients of the forms `F ∘ γ`. -/
def formAction : Matrix (Fin 2) (Fin 2) R →* Matrix σ σ R where
  toFun γ := reindex P.coord P.coord (1 ⊗ₖ (substMatrix γ (P.r + 1))ᵀ)
  map_one' := by simp [substMatrix_one]
  map_mul' γ δ := by simp [← mul_kronecker_mul, ← transpose_mul, substMatrix_mul_substMatrix]

variable (γ : Matrix (Fin 2) (Fin 2) R)

open Classical in
theorem formAction_coord (y y') : P.formAction γ (P.coord y) (P.coord y') =
    if y'.1 = y.1 then substMatrix γ _ y'.2 y.2 else 0 := by
  simp [formAction, Matrix.one_apply, eq_comm]

theorem formAction_map (f : R →+* R') : (P.formAction γ).map f = P.formAction (γ.map f) := by
  simp [formAction, ← Matrix.ext_iff, Matrix.one_apply, ← substMatrix_map, apply_ite f]

/-- The substitution of `(a X, d Y)` multiplies the coefficient of `X ^ l` by
`a ^ l * d ^ (r - l)`. -/
theorem formAction_diagonal (a d : R) :
    P.formAction !![a, 0; 0, d] = diagonal fun x => a ^ P.order x * d ^ P.order (P.rev x) := by
  simp [formAction, substMatrix_diagonal, ← diagonal_one, diagonal_kronecker_diagonal, order, rev,
    comp_def]

end Representation

/-! ### Charts -/

open Classical in
/-- The change of coordinates to the point `s`: the linear automorphism `c_s` that takes the
coefficients of each polynomial `f(X)` to those of `f(X + s)`, the Taylor coefficients at `s`. For
`s = ∞` it reverses their order. -/
@[irreducible] def chart (s : OnePoint R) : (σ → R) ≃ₗ[R] σ → R :=
  let u := Units.map P.formAction (frame s)
  toLinearEquivRight'OfInv u.inv_val u.val_inv

/-- The chart at `s` is the substitution of the frame at `s`. -/
theorem chart_apply [DecidableEq σ] (s : OnePoint R) :
    P.chart s v = v ᵥ* P.formAction (frame s).1 := by
  unfold chart
  rfl

theorem chart_coord (s : OnePoint R) (b l) :
    P.chart s v (P.coord (b, l)) = ∑ m, jetMatrix s _ l m * v (P.coord (b, m)) := by
  classical simp [chart_apply, vecMul, dotProduct, ← P.coord.sum_comp, Fintype.sum_prod_type,
    formAction_coord, jetMatrix, mul_comm]

/-- Taylor's formula in coordinates. -/
theorem chart_coe_coord (b l) : P.chart (.some s) v (P.coord (b, l)) =
    ∑ m : Fin (P.r + 1), (m : ℕ).choose l * s ^ (m - l : ℕ) * v (P.coord (b, m)) := by
  simp [chart_coord, jetMatrix_coe_apply, mul_comm (s ^ _)]

/-- Taylor expansion commutes with ring homomorphisms. -/
theorem map_chart (f : R →+* R') (s : OnePoint R) :
    f ∘ P.chart s v = P.chart (s.map f) (f ∘ v) := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, ← jetMatrix_map]

/-- The expansion at `0` is the identity. -/
theorem chart_zero : P.chart (.some 0) v = v := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_zero, Matrix.one_apply]

/-- The expansion at `∞` reverses the coefficients. -/
@[simp] theorem chart_infty : P.chart .infty v = v ∘ P.rev := by
  simp [funext_iff, P.coord.surjective.forall, chart_coord, jetMatrix_infty_apply]

open Classical in
/-- Let `a` increase from each coefficient of a polynomial to the next, and let `s` be finite. The
Taylor coefficient `x` at `s` involves only coordinates `y` with `a x ≤ a y`, namely coefficients
of the same polynomial of no lower order. -/
theorem le_of_chart_ne_zero {α : Type*} [Preorder α] {a : σ → α} (le : P.IsChain (· ≤ ·) a) :
    ∀ x y, (P.chart (.some s)).toMatrix' x y ≠ 0 → a x ≤ a y := by
  refine P.coord.surjective.forall₂.2 fun (b, l) (b', m) ne => ?_
  obtain ⟨rfl, entry⟩ : b = b' ∧ jetMatrix (.some s) _ l m ≠ 0 := by
    simpa [chart_apply, formAction_coord] using! ne
  have higher : l ≤ m := le_of_not_gt fun lower =>
    entry (by simp [jetMatrix_coe_apply, Nat.choose_eq_zero_of_lt lower])
  have monotone : Monotone fun m => a (P.coord (b, m)) :=
    Fin.monotone_iff_le_succ.2 fun m => le (b, m)
  exact monotone higher

end PolynomialCoords

/-! ### Two examples of polynomial coordinates -/

variable (β r) in
/-- Coordinates indexed by `β × {0, …, r}`: the pair `(b, l)` is the coefficient of `X ^ l` in the
polynomial `b`. -/
abbrev stdPolynomialCoords : PolynomialCoords (β × Fin (r + 1)) := ⟨β, r, .refl _⟩

/-- The automorphism that takes the coefficients of polynomials of degree at most `r`, indexed by
`β`, to their jets at `s`: the Taylor coefficients, or the coefficients in reverse order at `∞`. -/
abbrev _root_.ParabolicBundle.jet [Fintype β] (s : OnePoint R) :=
  (stdPolynomialCoords β r).chart s

open Polynomial in
/-- At a finite point the jets of polynomials of degree at most `r` are their Taylor
coefficients. -/
theorem _root_.ParabolicBundle.jet_coeff [Fintype β] (s : R) {f : β → R[X]}
    (degree : ∀ b, (f b).degree < (r + 1 : ℕ)) (b) (l : Fin (r + 1)) :
    jet (.some s) (fun k => (f k.1).coeff k.2) (b, l) = (taylor s (f b)).coeff l := by
  rw [taylor_coeff, hasseDeriv_apply, ← sum_fin _ (by simp) (degree b)]
  simpa [eval_finsetSum, mul_right_comm] using! (stdPolynomialCoords β r).chart_coe_coord s _ b l

variable (β) in
/-- The coordinates `β ⊕ β` as polynomials of degree at most one: constant terms on the left, slopes
on the right. -/
def linearPolynomialCoords : PolynomialCoords (β ⊕ β) :=
  ⟨β, 1, (Equiv.prodComm ..).trans ((finTwoEquiv.prodCongr (.refl β)).trans (.boolProdEquivSum β))⟩

@[simp] theorem linearPolynomialCoords_order (x) :
    (linearPolynomialCoords β).order x = x.elim (fun _ => 0) fun _ => 1 := by
  cases x <;> rfl

@[simp] theorem linearPolynomialCoords_rev (x) : (linearPolynomialCoords β).rev x = x.swap := by
  cases x <;> rfl

/-- For linear polynomials a chain is a relation between each constant term and its slope. -/
theorem PolynomialCoords.IsChain.linear {α : Type*} {rel : α → α → Prop} {a : β ⊕ β → α}
    (h : ∀ b, rel (a (.inl b)) (a (.inr b))) : (linearPolynomialCoords β).IsChain rel a :=
  fun (b, ⟨0, _⟩) => h b

/-- For linear polynomials the expansion at `s` is the shear `(u, v) ↦ (u + s v, v)`. -/
@[simp] theorem linearPolynomialCoords_chart_some [Fintype β] (s : R) (v : β ⊕ β → R) :
    (linearPolynomialCoords β).chart (.some s) v =
      Sum.elim (v ∘ .inl + s • v ∘ .inr) (v ∘ .inr) := by
  let P := linearPolynomialCoords β
  ext (b | b)
  · simpa using! (P.chart_coe_coord s v b 0).trans (Fin.sum_univ_two _)
  · simpa [P, linearPolynomialCoords] using! (P.chart_coe_coord s v b 1).trans (Fin.sum_univ_two _)

end ModP.SpectralMeasure
