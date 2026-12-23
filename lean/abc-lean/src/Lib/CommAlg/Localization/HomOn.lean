import Mathlib

/-!
# Functions that are homomorphisms on a subring

This file gives the rules for computing with a partially defined homomorphism, such as the value of
a rational function at a point or the residue at a valuation. Such a map is a homomorphism only on
the subring `A` of the functions that are regular there. We regard it as a function `z : K → F` on
the whole ring, with arbitrary values outside `A`, and state the property as `IsRingHomOn z A`, or
as `IsAlgHomOn R z A` if `A` contains the scalars `R` and `z` is compatible with them.

On elements of `A` such a function commutes with sums, products, determinants and polynomials
(`IsRingHomOn.map_det`, `IsAlgHomOn.map_aeval`), and for fields with the inverses of units of `A`.
The rules follow from those for the restriction `A →+* F` (`IsRingHomOn.toRingHom`). They are used
for places of curves (`Lib.Curve.Place`), values of rational functions on schemes
(`Lib.Scheme.FunctionValue`) and values of meromorphic functions. The file opens with the case
without poles, evaluation on an algebra of functions (`Subalgebra.eval`).
-/

/-- Evaluation at the point `x`, as a homomorphism on an algebra `S` of functions. -/
def Subalgebra.eval {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R (X → A)} (x : X) : S →ₐ[R] A :=
  (Pi.evalAlgHom R _ x).comp S.val

@[simp] theorem Subalgebra.eval_apply {R X A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {S : Subalgebra R (X → A)} (x : X) (f : S) : S.eval x f = f.1 x := rfl

variable {R K F S ι : Type*} [CommRing R] [SetLike S K]

/-- The function `z`, defined on all of `K`, restricts to a ring homomorphism on the subring `A`;
its values outside `A` are arbitrary. The model is evaluation of rational functions at a point, with
`A` the local ring of the point. -/
structure IsRingHomOn [CommRing K] [CommRing F] (z : K → F) (A : S) : Prop where
  map_one : z 1 = 1
  /-- The function is additive on `A`. -/
  map_add {f g : K} : f ∈ A → g ∈ A → z (f + g) = z f + z g
  /-- The function is multiplicative on `A`. -/
  map_mul {f g : K} : f ∈ A → g ∈ A → z (f * g) = z f * z g

variable (R) in
/-- The subring `A` of the `R`-algebra `K` contains the scalars, and the function `z` on `K`
restricts to a homomorphism of `R`-algebras on `A`. -/
structure IsAlgHomOn [CommRing K] [CommRing F] [Algebra R K] [Algebra R F] (z : K → F) (A : S) :
    Prop extends IsRingHomOn z A where
  /-- The scalars lie in `A`. -/
  algebraMap_mem (c : R) : algebraMap R K c ∈ A
  /-- Each scalar is its own value. -/
  map_algebraMap (c : R) : z (algebraMap R K c) = algebraMap R F c

/-! ### Ring homomorphisms -/

namespace IsRingHomOn

section Ring

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f g : K}

/-- A function that agrees on `A` with a ring homomorphism is a homomorphism on `A`. -/
theorem of_ringHom (ψ : A →+* F) (eq : ∀ a : A, z a = ψ a) : IsRingHomOn z A where
  map_one := (eq 1).trans ψ.map_one
  map_add {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_add, ← eq, AddMemClass.coe_add]
  map_mul {f g} hf hg := by rw [eq ⟨f, hf⟩, eq ⟨g, hg⟩, ← ψ.map_mul, ← eq, MulMemClass.coe_mul]

variable (h : IsRingHomOn z A)

/-- The restriction of `z` to the subring `A`, as a ring homomorphism. -/
def toRingHom : A →+* F :=
  RingHom.mk' ⟨⟨fun f ↦ z f, h.map_one⟩, fun f g ↦ h.map_mul f.2 g.2⟩ fun f g ↦ h.map_add f.2 g.2

@[simp] theorem toRingHom_apply (f : A) : h.toRingHom f = z f := rfl

include h

theorem map_zero : z 0 = 0 :=
  h.toRingHom.map_zero

theorem map_neg (hf : f ∈ A) : z (-f) = -z f :=
  h.toRingHom.map_neg ⟨f, hf⟩

theorem map_sub (hf : f ∈ A) (hg : g ∈ A) : z (f - g) = z f - z g :=
  h.toRingHom.map_sub ⟨f, hf⟩ ⟨g, hg⟩

theorem map_pow (hf : f ∈ A) (n : ℕ) : z (f ^ n) = z f ^ n :=
  h.toRingHom.map_pow ⟨f, hf⟩ n

theorem map_sum {I : Finset ι} {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, u i) = ∑ i ∈ I, z (u i) := by
  rw [← I.sum_coe_sort, ← I.sum_coe_sort]
  simpa only [toRingHom_apply, AddSubmonoidClass.coe_finsetSum] using
    _root_.map_sum h.toRingHom (fun i : I ↦ ⟨u i, hu i i.2⟩) Finset.univ

/-- The function `z` commutes with sums of products of elements of `A`. -/
theorem map_sum_mul [Fintype ι] {u v : ι → K} (hu : ∀ i, u i ∈ A) (hv : ∀ i, v i ∈ A) :
    z (∑ i, u i * v i) = ∑ i, z (u i) * z (v i) := by
  simp only [h.map_sum fun i _ ↦ mul_mem (hu i) (hv i), h.map_mul (hu _) (hv _)]

/-- The function `z` commutes with the determinant of a matrix with entries in `A`. -/
theorem map_det [Fintype ι] [DecidableEq ι] {M : Matrix ι ι K} (hM : ∀ i j, M i j ∈ A) :
    z M.det = (M.map z).det := by
  let N : Matrix ι ι A := .of fun i j ↦ ⟨M i j, hM i j⟩
  calc z M.det = z (N.det : A) := congrArg z ((SubringClass.subtype A).map_det N).symm
    _ = (M.map z).det := h.toRingHom.map_det N

end Ring

section Field

variable [Field K] [Field F] {z : K → F} {A : S} {f g : K} (h : IsRingHomOn z A)
include h

theorem map_mul_map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f * z f⁻¹ = 1 := by
  rw [← h.map_mul hf inv, mul_inv_cancel₀ ne, h.map_one]

/-- A unit of `A` has a nonzero value. -/
theorem map_ne_zero (hf : f ∈ A) (inv : f⁻¹ ∈ A) (ne : f ≠ 0) : z f ≠ 0 :=
  left_ne_zero_of_mul_eq_one (h.map_mul_map_inv hf inv ne)

variable [SubringClass S K]

theorem map_inv (hf : f ∈ A) (inv : f⁻¹ ∈ A) : z f⁻¹ = (z f)⁻¹ := by
  obtain rfl | ne := eq_or_ne f 0
  · rw [inv_zero, h.map_zero, inv_zero]
  · exact eq_inv_of_mul_eq_one_right (h.map_mul_map_inv hf inv ne)

theorem map_div (hf : f ∈ A) (hg : g ∈ A) (inv : g⁻¹ ∈ A) : z (f / g) = z f / z g := by
  rw [div_eq_mul_inv, h.map_mul hf inv, h.map_inv hg inv, div_eq_mul_inv]

theorem map_zpow (hf : f ∈ A) (inv : f⁻¹ ∈ A) (n : ℤ) : z (f ^ n) = z f ^ n := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using h.map_pow hf n
  · simpa [h.map_inv hf inv] using h.map_pow inv n

end Field

end IsRingHomOn

/-! ### Algebra homomorphisms -/

namespace IsAlgHomOn

variable [CommRing K] [CommRing F] [SubringClass S K] {z : K → F} {A : S} {f : K}
  [Algebra R K] [Algebra R F] (h : IsAlgHomOn R z A)

/-- The subring `A`, which contains the scalars, as an `R`-subalgebra of `K`. -/
def subalgebra : Subalgebra R K := { Subring.ofClass A with algebraMap_mem' := h.algebraMap_mem }

/-- Let the function `z` be an algebra homomorphism on the subring `A`. This is its restriction to a
subalgebra `B ⊆ A`, as a homomorphism of `R`-algebras. -/
def toAlgHom {B : Subalgebra R K} (le : (B : Set K) ⊆ A) : B →ₐ[R] F where
  __ := h.toRingHom.comp (B.val.toRingHom.codRestrict A fun f ↦ le f.2)
  commutes' := h.map_algebraMap

@[simp] theorem toAlgHom_apply {B : Subalgebra R K} (le : (B : Set K) ⊆ A) (f : B) :
    h.toAlgHom le f = z f := rfl

include h

omit [SubringClass S K] in
theorem restrictScalars (R₀ : Type*) [CommRing R₀] [Algebra R₀ R] [Algebra R₀ K] [Algebra R₀ F]
    [IsScalarTower R₀ R K] [IsScalarTower R₀ R F] : IsAlgHomOn R₀ z A where
  __ := h.toIsRingHomOn
  algebraMap_mem c := IsScalarTower.algebraMap_apply R₀ R K c ▸ h.algebraMap_mem _
  map_algebraMap c := by
    rw [IsScalarTower.algebraMap_apply R₀ R K, h.map_algebraMap, ← IsScalarTower.algebraMap_apply]

theorem map_smul (c : R) (hf : f ∈ A) : z (c • f) = c • z f :=
  _root_.map_smul (h.toAlgHom (B := h.subalgebra) subset_rfl) c ⟨f, hf⟩

theorem map_sum_smul {I : Finset ι} (c : ι → R) {u : ι → K} (hu : ∀ i ∈ I, u i ∈ A) :
    z (∑ i ∈ I, c i • u i) = ∑ i ∈ I, c i • z (u i) := by
  rw [h.map_sum fun i hi ↦ h.subalgebra.smul_mem (hu i hi) (c i)]
  exact Finset.sum_congr rfl fun i hi ↦ h.map_smul (c i) (hu i hi)

open MvPolynomial

theorem aeval_mem {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) : aeval u P ∈ A :=
  eval₂_mem (fun _ _ ↦ h.algebraMap_mem _) hu

/-- For elements `u i` of `A` and a polynomial `P` over `R`, the value of `P(u)` is `P(z ∘ u)`. -/
theorem map_aeval {u : ι → K} (hu : ∀ i, u i ∈ A) (P : MvPolynomial ι R) :
    z (aeval u P) = aeval (fun i ↦ z (u i)) P := by
  -- Evaluate `P` in the subalgebra `A`, on which `z` is an algebra homomorphism.
  lift u to ι → h.subalgebra using hu
  rw [Subalgebra.mvPolynomial_aeval_coe]
  exact comp_aeval_apply u (h.toAlgHom subset_rfl) P

end IsAlgHomOn
