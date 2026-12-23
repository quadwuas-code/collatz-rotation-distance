import Lib.CommAlg.WeightedNorm
import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.NumberField.Approximation.Strong
import Lib.NumberField.House.Bounds

/-!
# Short polynomials in algebraic integers

This file sets up the polynomials, with a degree and a norm, by which algebraic integers are written
as values of polynomials over `ℤ`. Let `F` be a number field of degree `d`. Take one variable `T x`
for each `x ∈ 𝓞 F`, and let `g` be the tautological point `T x = x`. The house of a number is the
largest absolute value of its conjugates. The house norm of a polynomial is the sum over its terms
of the house of the coefficient times `∏ house x ^ e`. A polynomial in a finite set `S` of
variables is short of level `k` if its degree is at most `k` and its norm at most `Y ^ k`; levels
add in products, so that one integer tracks both bounds. The main result is a form of Siegel's
lemma, which is known: if `Y` is large against the degree and discriminant of `F`, any `2 d` short
polynomials over `ℤ` have a nontrivial small integer combination that vanishes at `g`
(`IntegerVarPolynomial.exists_value_sum_zsmul_eq_zero`). The folder rests on this file.

## Glossary

* `value`, `conjValue σ τ`: the value at `g`; the value at `σ g` of the conjugate by `τ`.
* `BoundsDegreeDiscr`: `Y` is large against `F`.
* `IsShort`: short of level `k`, as above.
* `vanishingIdealAt ^ n`: the polynomials that vanish to order `n` at `g`.
* `SeparatesConjugates E` (in the file `Separation`): all conjugates of `E` other than `E` itself
  vanish at `g`.
-/

open NumberField Module Finset MvPolynomial Pointwise

noncomputable section

namespace WittVanishing

/-- For `2 ≤ Y`, two powers of `Y` add up to at most every higher power. -/
theorem pow_add_pow_le_pow {Y : ℝ} (hY : 2 ≤ Y) {j k l : ℕ} (lt : max j k < l) :
    Y ^ j + Y ^ k ≤ Y ^ l :=
  have one_le : 1 ≤ Y := by linarith
  calc _ ≤ Y ^ max j k + Y ^ max j k := by gcongr <;> simp
    _ ≤ Y ^ (max j k + 1) := by grw [← mul_two, pow_succ, hY]
    _ ≤ _ := pow_le_pow_right₀ one_le lt

variable {F : Type} [Field F] [NumberField F]

variable (F) in
/-- `X` bounds the degree `d` and the discriminant `D` of `F`: it is at least `exp L`, where
`L = 8 (1 + log d) + log |D| / d` is `logDegreeRootDiscr F`; every point of `F ⊗ ℝ` is within
`exp L` of an integer of `F`. Such an `X` bounds `d` and the constants in the theorems of Minkowski
and Siegel over `F`, so that all losses become powers of `X`. -/
structure BoundsDegreeDiscr (X : ℝ) : Prop where
  /-- `X` is at least `exp L`. -/
  field_le : Real.exp (logDegreeRootDiscr F) ≤ X

namespace BoundsDegreeDiscr

variable {X : ℝ} (h : BoundsDegreeDiscr F X)
include h

theorem mono {Y : ℝ} (le : X ≤ Y) : BoundsDegreeDiscr F Y := ⟨h.field_le.trans le⟩

theorem hundred_mul_le : 100 * finrank ℚ F ≤ X := (hundred_mul_finrank_le_exp F).trans h.field_le

theorem hundred_le : 100 ≤ X := by
  grw [← h.hundred_mul_le, ← Nat.one_le_cast.2 finrank_pos, mul_one]

theorem two_le : 2 ≤ X := by linarith [h.hundred_le]

theorem one_le : 1 ≤ X := by linarith [h.hundred_le]

theorem two_mul_finrank_le : 2 * finrank ℚ F ≤ X := by linarith [h.hundred_mul_le, h.one_le]

theorem finrank_le : finrank ℚ F ≤ X := by linarith [h.two_mul_finrank_le, h.one_le]

theorem add_one_le_pow (j : ℕ) : j + 1 ≤ X ^ j := by
  grw [← h.two_le]
  exact_mod_cast j.lt_two_pow_self

end BoundsDegreeDiscr

variable (F) in
/-- Polynomials over `F` with one variable `T x` for each algebraic integer `x` of `F`. They are
evaluated at the tautological point `T x = x`, so that a point with integral coordinates is given by
a choice of variables. -/
abbrev IntegerVarPolynomial : Type := MvPolynomial (𝓞 F) F

/-- The integers of `F` act on a polynomial by multiplying its coefficients. -/
instance : Algebra (𝓞 F) (IntegerVarPolynomial F) := AddMonoidAlgebra.algebra

namespace IntegerVarPolynomial

variable {A : Type} [CommRing A] [Algebra A F] {S S' : Finset (𝓞 F)} {Y Y' : ℝ} {j k k' : ℕ}
  {P Q : IntegerVarPolynomial F} {m : 𝓞 F →₀ ℕ} {x : 𝓞 F}

section

omit [NumberField F]

section

variable {B : Type} [CommRing B] [Algebra (𝓞 F) B]

/-- Evaluation at the tautological point `g`: substitute for each variable `T x` the integer `x`
that names it. The coefficients lie in an `𝓞 F`-algebra `B`, in use `F` or `𝓞 F`. -/
def value : MvPolynomial (𝓞 F) B →ₐ[B] B := aeval (algebraMap (𝓞 F) B)

@[simp] theorem value_X (x : 𝓞 F) : value (X x : MvPolynomial (𝓞 F) B) = algebraMap _ B x :=
  aeval_X ..

@[simp] theorem value_C (z : B) : value (C z : MvPolynomial (𝓞 F) B) = z := aeval_C ..

/-- The ideal of the polynomials that vanish at `g`. Membership in its `n`-th power means vanishing
to order `n`. -/
abbrev vanishingIdealAt : Ideal (MvPolynomial (𝓞 F) B) := RingHom.ker value

end

/-- Apply the embedding `τ` to the coefficients and evaluate at the point `σ g`, that is, at
`T x = σ x`. For `σ ≠ τ` this describes the values at `g` of the other conjugates of a
polynomial. -/
def conjValue (σ τ : F →+* ℂ) : IntegerVarPolynomial F →+* ℂ := eval₂Hom τ fun x => σ x

/-- With one embedding for the coefficients and the point, one gets the image of the value. -/
theorem conjValue_self (σ : F →+* ℂ) (P : IntegerVarPolynomial F) : conjValue σ σ P = σ (value P) :=
  (eval₂_comp σ _ P).symm

/-- An integer acts as multiplication by the constant polynomial. -/
theorem smul_def (x : 𝓞 F) (P : IntegerVarPolynomial F) :
    x • P = C (x : F) * P := Algebra.smul_def x P

/-! ### The degree -/

open Classical in
/-- The exponents of the monomials of total degree at most `k` in the variables `T x`, `x ∈ S`: the
sums of `k` vectors, each zero or a unit vector. -/
def exponents (S : Finset (𝓞 F)) (k : ℕ) : Finset (𝓞 F →₀ ℕ) :=
  k • insert 0 (S.image (Finsupp.single · 1))

/-- Induction over the monomials in `S` with a bound for the degree: start from `1`, and at each
step raise the bound, with or without multiplying by a variable of `S`. -/
@[elab_as_elim]
theorem exponents_induction {p : ℕ → (𝓞 F →₀ ℕ) → Prop} (hm : m ∈ exponents S k) (one : p 0 0)
    (succ : ∀ k m, p k m → p (k + 1) m)
    (mul_X : ∀ k, ∀ m ∈ exponents S k, ∀ x ∈ S, p k m → p (k + 1) (m + .single x 1)) : p k m := by
  classical
  induction k generalizing m with
  | zero => rwa [Finset.mem_zero.1 hm]
  | succ k ih =>
    obtain ⟨m, lower, e, he, rfl⟩ := Finset.mem_add.1 hm
    obtain rfl | ⟨x, hx, rfl⟩ : e = 0 ∨ ∃ x ∈ S, .single x 1 = e := by simpa using he
    · simpa using succ k m (ih lower)
    · exact mul_X k m lower x hx (ih lower)

variable (A) in
/-- The polynomials with coefficients from `A` (in use `ℤ`, `ℚ`, `𝓞 F` or `F`), of total degree at
most `k`, in the variables of `S`. -/
def ofDegreeLE (S : Finset (𝓞 F)) (k : ℕ) : Submodule A (IntegerVarPolynomial F) :=
  .span A ((monomial · 1) '' exponents S k)

theorem monomial_mem_ofDegreeLE (hm : m ∈ exponents S k) : monomial m 1 ∈ ofDegreeLE A S k :=
  Submodule.subset_span ⟨m, hm, rfl⟩

/-- A polynomial lies in `ofDegreeLE A S k` if and only if its monomials have degree at most `k` in
`S` and its coefficients come from `A`. -/
theorem mem_ofDegreeLE : P ∈ ofDegreeLE A S k ↔
    P.support ⊆ exponents S k ∧ ∀ m, ∃ z : A, algebraMap A F z = P.coeff m := by
  refine ⟨fun hP => ?_, fun ⟨subset, coeff_mem⟩ => ?_⟩
  · -- Each condition defines a submodule that contains the spanning monomials.
    have support : P ∈ restrictSupport F (exponents S k) := by
      rw [restrictSupport_eq_span]
      exact Submodule.span_subset_span A F _ hP
    have coeffs : ofDegreeLE A S k ≤ coeffsIn _ 1 := Submodule.span_le.2 <|
      Set.image_subset_iff.2 fun _ _ => monomial_mem_coeffsIn.2 (Submodule.one_le.1 le_rfl)
    exact ⟨support, fun m => Submodule.mem_one.1 (coeffs hP m)⟩
  · choose z hz using coeff_mem
    rw [P.as_sum]
    refine sum_mem fun m hm => ?_
    rw [← hz, Algebra.algebraMap_eq_smul_one, ← smul_monomial]
    exact Submodule.smul_mem _ (z m) (monomial_mem_ofDegreeLE (subset hm))

theorem ofDegreeLE_mono (hP : P ∈ ofDegreeLE A S k) (hk : k ≤ k' := by omega)
    (hS : S ⊆ S' := by rfl) : P ∈ ofDegreeLE A S' k' := by
  classical
  exact Submodule.span_mono (Set.image_mono <|
    coe_subset.2 (nsmul_subset_nsmul (by gcongr) (mem_insert_self 0 _) hk)) hP

/-- A polynomial over `A` is one over any ring `B` between `A` and `F`. -/
theorem mem_ofDegreeLE_of_tower (B : Type) [CommRing B] [Algebra A B] [Algebra B F]
    [IsScalarTower A B F] (hP : P ∈ ofDegreeLE A S k) : P ∈ ofDegreeLE B S k :=
  Submodule.span_subset_span A B _ hP

/-- Degrees add under multiplication, and each monomial of degree at most `j + k` is a product. -/
theorem ofDegreeLE_add : ofDegreeLE A S (j + k) = ofDegreeLE A S j * ofDegreeLE A S k := by
  classical
  simp only [ofDegreeLE, Submodule.span_mul_span, exponents, add_nsmul, Finset.coe_add]
  exact congrArg _ (Set.image_image2_distrib (by simp))

instance : SetLike.GradedMonoid (ofDegreeLE A S) where
  one_mem := monomial_mem_ofDegreeLE Finset.zero_mem_zero
  mul_mem _ _ _ _ hP hQ := ofDegreeLE_add.ge (Submodule.mul_mem_mul hP hQ)

/-- A constant from `A` has every degree bound. -/
theorem C_mem_ofDegreeLE (z : A) : C (algebraMap A F z) ∈ ofDegreeLE A S k :=
  ofDegreeLE_mono (SetLike.algebraMap_mem_graded _ z)

theorem X_mem_ofDegreeLE (hx : x ∈ S) : X x ∈ ofDegreeLE A S 1 := by
  classical
  exact monomial_mem_ofDegreeLE (by simpa [exponents] using ⟨x, hx, rfl⟩)

/-- Let `N k` be increasing submodules of an algebra, with `1 ∈ N 0` and `N j * N k ⊆ N (j + k)`. An
algebra map that takes the variables of `S` into `N 1` takes the polynomials of degree at most `k`
into `N k`. -/
theorem map_mem_of_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra A B]
    (φ : IntegerVarPolynomial F →ₐ[A] B) {N : ℕ → Submodule A B} [SetLike.GradedMonoid N]
    (mono : Monotone N) (hφ : ∀ x ∈ S, φ (X x) ∈ N 1) (hP : P ∈ ofDegreeLE A S k) : φ P ∈ N k := by
  -- By linearity take a monomial.
  suffices ∀ m ∈ exponents S k, φ (monomial m 1) ∈ N k from
    (φ.toLinearMap.map_span_le _ _).2 (Set.forall_mem_image.2 this) (Submodule.mem_map_of_mem hP)
  refine fun m hm => exponents_induction hm ?one (fun k m => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using SetLike.one_mem_graded N
  case succ => apply mono k.le_succ
  case mul_X => simpa [monomial_add_single] using SetLike.mul_mem_graded ih (hφ x hx)

/-- A subalgebra of `F` over `A` that contains the members of `S` contains the values of the
polynomials over `A` in `S`. -/
theorem value_mem (hP : P ∈ ofDegreeLE A S k) {R : Subalgebra A F} (hS : ∀ x ∈ S, ↑x ∈ R) :
    value P ∈ R :=
  have : SetLike.GradedMonoid fun _ : ℕ => R.toSubmodule :=
    { one_mem := R.one_mem, mul_mem _ _ _ _ := R.mul_mem }
  map_mem_of_mem_ofDegreeLE (value.restrictScalars A) (N := fun _ => R.toSubmodule) monotone_const
    (by simpa) hP

/-- The value of a polynomial with integral coefficients is an integer of `F`. -/
theorem exists_coe_eq_value [Algebra A (𝓞 F)] [IsScalarTower A (𝓞 F) F]
    (hP : P ∈ ofDegreeLE A S k) : ∃ x : 𝓞 F, x = value P :=
  value_mem hP (R := (IsScalarTower.toAlgHom A (𝓞 F) F).range) (by simp)

end

instance : Module.Finite ℚ (ofDegreeLE ℚ S k) := .span_of_finite _ (Set.toFinite _)

/-- The polynomials over `ℚ` of degree at most `k` in `S` have dimension at most `(#S + 1) ^ k`. -/
theorem finrank_ofDegreeLE_le : finrank ℚ (ofDegreeLE ℚ S k) ≤ (#S + 1) ^ k := by
  classical
  grw [ofDegreeLE, ← coe_image, ← Set.finrank, finrank_span_finset_le_card, card_image_le,
    exponents, card_nsmul_le, card_insert_le, card_image_le]

/-! ### The norm -/

/-- The house norm of a polynomial whose variables are named by algebraic integers `x`: the sum over
its terms `c T ^ m` of `house c * ∏ house x ^ m x`. It bounds the values when each variable is
replaced by a conjugate of its name (`norm_conjValue_le`). It is the majorant at the radii
`house x`, since the house is the norm that `F` inherits from its canonical embedding. -/
def houseNorm : RingSeminorm (IntegerVarPolynomial F) :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant F fun x : 𝓞 F ↦ ‖(x : F)‖₊

theorem houseNorm_apply (P : IntegerVarPolynomial F) :
    houseNorm P = ∑ m ∈ P.support, house (P.coeff m) * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_apply ..

theorem houseNorm_monomial (m : 𝓞 F →₀ ℕ) (z : F) :
    houseNorm (monomial m z) = house z * m.prod fun x (e : ℕ) ↦ house (x : F) ^ e :=
  let _ := SeminormedCommRing.induced F _ (canonicalEmbedding F)
  majorant_monomial ..

theorem houseNorm_C (z : F) : houseNorm (C z) = house z := by
  simpa using houseNorm_monomial 0 z

/-- A scalar multiplies the house norm by at most its house. -/
theorem houseNorm_smul_le (z : A) (P : IntegerVarPolynomial F) :
    houseNorm (z • P) ≤ house (algebraMap A F z) * houseNorm P := by
  grw [Algebra.smul_def, map_mul_le_mul, MvPolynomial.algebraMap_apply, houseNorm_C]

/-- For all embeddings `σ` and `τ`, the house norm of `P` bounds the value of the conjugate of `P`
by `τ` at the point `T x = σ x`. -/
theorem norm_conjValue_le (σ τ : F →+* ℂ) (P : IntegerVarPolynomial F) :
    ‖conjValue σ τ P‖ ≤ houseNorm P := by
  rw [conjValue, coe_eval₂Hom, eval₂_eq, houseNorm_apply]
  refine norm_sum_le_of_le _ fun m _ => norm_mul_le_of_le (norm_embedding_le_house ..) ?_
  simp only [norm_prod, norm_pow, Finsupp.prod]
  gcongr
  exact norm_embedding_le_house ..

/-! ### Short polynomials -/

variable (A) in
/-- `P` is short of level `k`: it has coefficients from `A`, variables in `S`, degree at most `k`
and house norm at most `Y ^ k`. Levels add in products. For example, if `1 ≤ Y`, a variable `T x`
with `x ∈ S` of house at most `Y` has level one. -/
structure IsShort (S : Finset (𝓞 F)) (Y : ℝ) (k : ℕ) (P : IntegerVarPolynomial F) : Prop where
  /-- `P` is a polynomial over `A` in `S` of degree at most `k`. -/
  mem : P ∈ ofDegreeLE A S k
  /-- The house norm of `P` is at most `Y ^ k`. -/
  norm_le : houseNorm P ≤ Y ^ k

/-- A constant from `A` of house at most `Y ^ k` is short of level `k`. -/
theorem isShort_C {z : A} (hz : house (algebraMap A F z) ≤ Y ^ k) :
    IsShort A S Y k (C (algebraMap A F z)) :=
  ⟨C_mem_ofDegreeLE z, (houseNorm_C _).trans_le hz⟩

theorem isShort_one : IsShort A S Y 0 1 := by
  simpa using isShort_C (F := F) (z := (1 : A)) (k := 0) (by simp [house])

/-- A variable `T x` with `x ∈ S` of house at most `Y` is short of level one. -/
theorem isShort_X (hx : x ∈ S) (house_le : house (x : F) ≤ Y) : IsShort A S Y 1 (X x) :=
  ⟨X_mem_ofDegreeLE hx, by simpa [X, houseNorm_monomial, house] using house_le⟩

namespace IsShort

/-- For `1 ≤ Y`, shortness persists when the level, the set of variables or `Y` grows. -/
theorem mono (h : IsShort A S Y k P) (hY : 1 ≤ Y) (hk : k ≤ k' := by omega) (hS : S ⊆ S' := by rfl)
    (le : Y ≤ Y' := by rfl) : IsShort A S' Y' k' P :=
  ⟨ofDegreeLE_mono h.mem hk hS, by grw [h.norm_le, pow_le_pow_right₀ hY hk, le]⟩

theorem pow_nonneg (h : IsShort A S Y k P) : 0 ≤ Y ^ k := (apply_nonneg ..).trans h.norm_le

/-- Levels add in products. -/
theorem mul (h : IsShort A S Y k P) (h' : IsShort A S Y k' Q) : IsShort A S Y (k + k') (P * Q) :=
  have := h.pow_nonneg
  ⟨SetLike.mul_mem_graded h.mem h'.mem, by grw [map_mul_le_mul, h.norm_le, h'.norm_le, pow_add]⟩

/-- A scalar of house at most `Y ^ j` raises the level by `j`. -/
theorem smul (h : IsShort A S Y k P) {z : A} (hz : house (algebraMap A F z) ≤ Y ^ j) :
    IsShort A S Y (j + k) (z • P) := by
  simpa [Algebra.smul_def] using (isShort_C hz).mul h

/-- For `1 ≤ Y`, a sum of at most `Y ^ j` polynomials of level `k` has level `j + k`. -/
theorem sum {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F} (hY : 1 ≤ Y)
    (card_le : #I ≤ Y ^ j)
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) : IsShort A S Y (j + k) (∑ i ∈ I, p i) where
  mem := ofDegreeLE_mono (sum_mem fun i hi => (h i hi).mem)
  norm_le := by
    grw [map_sum_le_sum, sum_le_card_nsmul _ _ _ fun i hi => (h i hi).norm_le, nsmul_eq_mul,
      card_le, pow_add]

/-- For `2 ≤ Y`, a difference of two short polynomials has every level above both of theirs. -/
theorem sub (hY : 2 ≤ Y) (h : IsShort A S Y j P) (h' : IsShort A S Y k Q)
    (lt : max j k < k' := by omega) : IsShort A S Y k' (P - Q) :=
  ⟨sub_mem (ofDegreeLE_mono h.mem) (ofDegreeLE_mono h'.mem),
    by grw [map_sub_le_add, h.norm_le, h'.norm_le, pow_add_pow_le_pow hY lt]⟩

/-- A product of `#I` polynomials of level `k` has level `#I * k`. -/
theorem prod {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F}
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) :
    IsShort A S Y (#I * k) (∏ i ∈ I, p i) := by
  induction I using Finset.cons_induction with
  | empty => simpa using isShort_one
  | cons i I hi ih =>
    rw [forall_mem_cons] at h
    simpa [add_mul, add_comm] using h.1.mul (ih h.2)

theorem pow (h : IsShort A S Y k P) (j : ℕ) : IsShort A S Y (j * k) (P ^ j) := by
  simpa using prod (I := range j) fun _ _ => h

/-- The value at `g` of a polynomial of level `k` has house at most `Y ^ k`. -/
theorem house_value_le (h : IsShort A S Y k P) : house (value P) ≤ Y ^ k :=
  house_le_iff_forall_embedding.2 fun σ => by grw [← conjValue_self, norm_conjValue_le, h.norm_le]

end IsShort

/-- Let `1 ≤ Y`. If polynomials of level `j` are substituted for the variables of `S`, a monomial in
`S` of degree at most `k` becomes a polynomial of level `k j`. -/
theorem isShort_map_monomial (hY : 1 ≤ Y) {φ : IntegerVarPolynomial F →ₐ[F] IntegerVarPolynomial F}
    (hφ : ∀ x ∈ S, IsShort A S Y j (φ (X x))) (hm : m ∈ exponents S k) :
    IsShort A S Y (k * j) (φ (monomial m 1)) := by
  refine exponents_induction hm ?one (fun k m ih => ?succ) fun k m _ x hx ih => ?mul_X
  case one => simpa using isShort_one
  case succ => exact ih.mono hY (by grind)
  case mul_X => simpa [monomial_add_single, add_one_mul] using ih.mul (hφ x hx)

/-- If `Y ≥ 1` bounds the houses of `S`, a monomial of degree at most `k` in `S` is short of level
`k`. -/
theorem isShort_monomial (hY : 1 ≤ Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y) (hm : m ∈ exponents S k) :
    IsShort A S Y k (monomial m 1) := by
  simpa using isShort_map_monomial hY (φ := .id F _) (fun x hx => isShort_X hx (hS x hx)) hm

/-- If `Y` bounds the degree `d` and the discriminant of `F`, a combination of `2 d` polynomials of
level `k` with integer coefficients of absolute value at most `Y ^ j` has level `1 + (j + k)`. -/
theorem isShort_sum_zsmul (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F}
    (hp : ∀ i, IsShort A S Y k (p i)) {c : _ → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ Y ^ j) :
    IsShort A S Y (1 + (j + k)) (∑ i, c i • p i) :=
  .sum h.one_le (by simpa using h.two_mul_finrank_le) fun i _ =>
    Int.cast_smul_eq_zsmul A (c i) (p i) ▸ (hp i).smul (by simpa using hc i)

/-- **Siegel's lemma for short polynomials.** Let `Y` bound the degree `d` and the discriminant of
`F`. Take `2 d` polynomials over `ℤ` of degree at most `k` and house norm at most `Y ^ k`. They have
a combination that vanishes when each variable `T x` is replaced by the integer `x` that names it,
with integer coefficients not all zero and of absolute value at most `Y ^ (k + 3)`. -/
theorem exists_value_sum_zsmul_eq_zero (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F} (hp : ∀ i, IsShort ℤ S Y k (p i)) :
    ∃ c : _ → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ Y ^ (k + 3)) ∧ value (∑ i, c i • p i) = 0 := by
  -- A number is zero if its traces against a small basis `b` are. These are `d` linear equations
  -- over `ℤ` in `2 d` unknowns, with a matrix `A` of small entries.
  obtain ⟨b, hb⟩ := exists_basis_house_le F
  choose a ha using fun i => exists_coe_eq_value (hp i).mem
  let A (j i) := Algebra.trace ℤ (𝓞 F) (a i * ⟨b j, (hb j).1⟩)
  have cast_A (j i) : A j i = Algebra.trace ℚ F (value (p i) * b j) :=
    ha i ▸ Algebra.coe_trace_int _
  have one_le := h.one_le
  have A_le (j i) : |(A j i : ℝ)| ≤ Y ^ (k + 2) := by
    have nonneg := house_nonneg (b j)
    grw [← Rat.cast_intCast, cast_A, abs_trace_le_finrank_mul_house, house_mul_le,
      (hp i).house_value_le, (hb j).2, h.field_le, h.finrank_le, ← pow_succ, ← pow_succ']
  have := Fin.pos_iff_nonempty.1 (mul_pos two_pos (finrank_pos (R := ℚ) (M := F)))
  obtain ⟨c, ne, zero, c_le⟩ := Int.exists_dotProduct_eq_zero_norm_le (by simp) (one_le_pow₀ one_le)
    fun j => (pi_norm_le_iff_of_nonempty (A j)).2 (A_le j)
  refine ⟨c, ne, fun i => (norm_le_pi_norm c i).trans ?_, b.traceDual.ext_elem fun j => ?_⟩
  · grw [c_le, pow_succ' Y (k + 2), ← h.two_mul_finrank_le]
    simp
  · simpa [dotProduct, cast_A, mul_comm, -zsmul_eq_mul, zsmul_eq_mul (_ : ℚ)] using
      congr(($(zero j) : ℚ))

end IntegerVarPolynomial

end WittVanishing
