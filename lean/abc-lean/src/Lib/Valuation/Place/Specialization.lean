import Lib.CommAlg.Localization.HomOn
import Lib.CommAlg.Localization.Specialization
import Lib.Valuation.Polynomial.Basic

/-!
# Specializations and places

This file defines two ways of evaluating the elements of a field `K`, thought of as functions, at a
point. A *specialization* (`Specialization K F`) is a ring homomorphism from a subring of `K`, its
domain, to a field `F`. It is written as a function on all of `K`, whose values outside the domain
are ignored. A *place* over a ring `k` with values in a field `S` (`PlaceOver k K S`) is a valuation
ring of `K` that contains the image of `k`, with a `k`-homomorphism to `S` whose kernel is the
maximal ideal. The place is *finite* on its valuation ring, and the other elements have a *pole*
there. An example is the evaluation of rational functions of one variable at a point.

Specializations can be composed (`Specialization.comp`). A place is a specialization, with the value
zero at a pole (`PlaceOver.toSpecialization`). If a place is finite at every member of a family `x`,
then `x` *specializes* to the family of its values in Weil's sense: every polynomial over `k` that
vanishes at `x` vanishes at the values (`PlaceOver.specializesOver`). The converse, for an
algebraically closed field of values, is in `Lib.Valuation.Place.SpecializationExtension`.
-/

namespace IsAlgHomOn

variable {R K F S ι : Type*} [CommRing R] [CommRing K] [CommRing F] [Algebra R K] [Algebra R F]
  [SetLike S K] [SubringClass S K] {A : S} {z : K → F} (h : IsAlgHomOn R z A) {x : ι → K}
include h

/-- If `z` is a homomorphism of `R`-algebras on a subring that contains all `x i`, then `x`
specializes to `z ∘ x` over `R`: every polynomial relation of `x` holds for `z ∘ x`. -/
theorem specializesOver (hx : ∀ i, x i ∈ A) : SpecializesOver R x (z ∘ x) :=
  fun q zero ↦ by rw [Function.comp_def, ← h.map_aeval hx, zero, h.map_zero]

/-- If `z` is a homomorphism of `R`-algebras on a subring that contains all `x i`, with the values
`y i`, then `x` specializes to `y` over `R`. -/
theorem specializesOver_of_apply_eq {y : ι → F} (value : ∀ i, x i ∈ A ∧ z (x i) = y i) :
    SpecializesOver R x y := by
  obtain rfl : z ∘ x = y := funext fun i ↦ (value i).2
  exact h.specializesOver fun i ↦ (value i).1

end IsAlgHomOn

namespace FunctionField

/-! ### Specializations -/

/-- A partial map on a field `K`: a function to `F` together with a subring of `K`, its domain. The
values outside the domain are ignored, except by equality of partial maps. -/
structure PartialMap (K F : Type*) [Field K] where
  /-- The subring on which the map is defined. -/
  domain : Subring K
  /-- The value of an element of `K`; it is arbitrary outside the domain. -/
  toFun : K → F

/-- A specialization of `K` with values in `F`: a ring homomorphism from a subring of `K` to `F`,
written as a function on all of `K`. The model is the evaluation of the functions regular at a
point. -/
structure Specialization (K F : Type*) [Field K] [Field F] extends PartialMap K F,
    IsRingHomOn toFun domain

namespace Specialization

variable {K L F : Type*} [Field K] [Field L] [Field F] {z : Specialization K F}

instance : CoeFun (Specialization K F) fun _ ↦ K → F := ⟨fun z ↦ z.toFun⟩

@[simp] theorem toFun_one : z 1 = 1 :=
  z.map_one

@[simp] theorem map_zero : z 0 = 0 :=
  z.toIsRingHomOn.map_zero

/-- The preimage of a subring `A` of the field of values: the elements of the domain of `z` whose
value lies in `A`. -/
def comap (z : Specialization K F) (A : Subring F) : Subring K :=
  A.comap z.toRingHom |>.map z.domain.subtype |>.copy {a ∈ z.domain | z a ∈ A}
    (Set.ext (by simp [and_comm]))

@[simp] theorem mem_comap {A : Subring F} {a : K} : a ∈ z.comap A ↔ a ∈ z.domain ∧ z a ∈ A := .rfl

/-- The composite specialization `a ↦ π (z a)`. Its domain consists of the elements of the domain of
`z` whose value lies in the domain of `π`. -/
def comp (π : Specialization L F) (z : Specialization K L) : Specialization K F where
  domain := z.comap π.domain
  toFun := π ∘ z
  map_one := by simp
  map_add ha hb := by simp [z.map_add ha.1 hb.1, π.map_add ha.2 hb.2]
  map_mul ha hb := by simp [z.map_mul ha.1 hb.1, π.map_mul ha.2 hb.2]

end Specialization

/-! ### Places -/

/-- A place of `K` over `k` with values in `S`: a valuation ring of `K` that contains the image of
`k`, with a local `k`-homomorphism to `S`, which need not be onto. The trivial places
(`ring = ⊤`) are included. -/
structure PlaceOver (k K S : Type*) [CommRing k] [Field K] [Field S] [Algebra k K]
    [Algebra k S] where
  /-- The valuation ring: the elements at which the place is finite. -/
  ring : ValuationSubring K
  /-- The value of an element of the valuation ring. -/
  hom : ring →+* S
  /-- The homomorphism is local: its kernel is the maximal ideal. -/
  [isLocalHom : IsLocalHom hom]
  /-- The place is finite on the constants. -/
  algebraMap_mem : ∀ c : k, algebraMap k K c ∈ ring
  /-- The value of a constant is that constant. -/
  hom_algebraMap : ∀ c : k, hom ⟨algebraMap k K c, algebraMap_mem c⟩ = algebraMap k S c

namespace PlaceOver

attribute [instance] isLocalHom

open MvPolynomial

variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]
  (φ : PlaceOver k K S) {a : K}

open Classical in
/-- A place as a specialization: the domain is its valuation ring, and an element outside that ring
(a pole) is given the value `0`. -/
noncomputable def toSpecialization : Specialization K S where
  domain := φ.ring.toSubring
  toFun a := if ha : a ∈ φ.ring then φ.hom ⟨a, ha⟩ else 0
  toIsRingHomOn := .of_ringHom (A := φ.ring.toSubring) φ.hom fun a ↦ dite_eq_left a.2

@[simp] theorem mem_domain_toSpecialization : a ∈ φ.toSpecialization.domain ↔ a ∈ φ.ring := Iff.rfl

theorem toSpecialization_of_mem (ha : a ∈ φ.ring) :
    φ.toSpecialization a = φ.hom ⟨a, ha⟩ := dite_eq_left ha

theorem toSpecialization_coe (a : φ.ring) :
    φ.toSpecialization a = φ.hom a := φ.toSpecialization_of_mem a.2

@[simp] theorem toSpecialization_algebraMap (c : k) :
    φ.toSpecialization (algebraMap k K c) = algebraMap k S c := by
  rw [φ.toSpecialization_of_mem (φ.algebraMap_mem c), φ.hom_algebraMap]

/-- A place is a homomorphism of `k`-algebras on its domain, the valuation ring. -/
theorem isAlgHomOn : IsAlgHomOn k φ.toSpecialization φ.toSpecialization.domain :=
  ⟨φ.toSpecialization.toIsRingHomOn, φ.algebraMap_mem, φ.toSpecialization_algebraMap⟩

/-- An element of the valuation ring has the value zero at the place if and only if it lies in the
maximal ideal. -/
theorem toSpecialization_eq_zero_iff (ha : a ∈ φ.ring) :
    φ.toSpecialization a = 0 ↔ φ.ring.valuation a < 1 := by
  rw [φ.toSpecialization_of_mem ha, ← φ.ring.valuation_lt_one_iff ⟨a, ha⟩]
  simp [← isUnit_map_iff φ.hom]

variable {φ} in
/-- An element with a nonzero value at the place lies in its valuation ring, since poles are given
the value zero. -/
theorem mem_of_toSpecialization_ne_zero (ha : φ.toSpecialization a ≠ 0) : a ∈ φ.ring :=
  of_not_not fun pole ↦ ha (dite_eq_right pole)

/-- An element is a unit of the valuation ring if and only if its value at the place is not zero. -/
theorem valuation_eq_one_iff_toSpecialization_ne_zero :
    φ.ring.valuation a = 1 ↔ φ.toSpecialization a ≠ 0 := by
  by_cases ha : a ∈ φ.ring
  · rw [Ne, φ.toSpecialization_eq_zero_iff ha, not_lt]
    exact (φ.ring.valuation_le_one ⟨a, ha⟩).ge_iff_eq.symm
  · exact iff_of_false (ha <| φ.ring.mem_of_valuation_le_one a ·.le)
      (ha <| mem_of_toSpecialization_ne_zero ·)

variable {φ}

/-- The inverse of an element with a nonzero value at the place lies in its valuation ring. -/
theorem inv_mem (ha : φ.toSpecialization a ≠ 0) : a⁻¹ ∈ φ.ring := by
  simp [← φ.ring.valuation_le_one_iff, φ.valuation_eq_one_iff_toSpecialization_ne_zero.2 ha]

variable (φ a) in
/-- A place commutes with inversion: at a zero or a pole both sides are zero. -/
@[simp] theorem toSpecialization_inv : φ.toSpecialization a⁻¹ = (φ.toSpecialization a)⁻¹ := by
  by_cases unit : φ.toSpecialization a ≠ 0
  · exact φ.toSpecialization.map_inv (mem_of_toSpecialization_ne_zero unit) (inv_mem unit)
  · have inv_nonunit : ¬φ.toSpecialization a⁻¹ ≠ 0 := by
      simpa [← valuation_eq_one_iff_toSpecialization_ne_zero, -ne_eq] using unit
    simp_all

/-- The inverse of a pole lies in the valuation ring and has the value zero. -/
theorem inv_mem_and_eq_zero (pole : a ∉ φ.ring) : a⁻¹ ∈ φ.ring ∧ φ.toSpecialization a⁻¹ = 0 :=
  ⟨(φ.ring.mem_or_inv_mem a).resolve_left pole,
    of_not_not fun ne ↦ pole (by simpa using inv_mem ne)⟩

variable {R ι : Type*} [CommRing R] [Algebra R k] [Algebra R K] [IsScalarTower R k K] {x : ι → K}

/-- A place that is finite at all `x i` commutes with polynomials in them with constant
coefficients. -/
theorem toSpecialization_aeval [Algebra R S] [IsScalarTower R k S] (hx : ∀ i, x i ∈ φ.ring)
    (p : MvPolynomial ι R) : φ.toSpecialization (aeval x p) = aeval (φ.toSpecialization ∘ x) p :=
  (φ.isAlgHomOn.restrictScalars R).map_aeval hx p

/-- If a place is finite at all `x i`, every polynomial over `k` that vanishes at `x` vanishes at
the values of the `x i`. -/
theorem specializesOver (hx : ∀ i, x i ∈ φ.ring) : SpecializesOver k x (φ.toSpecialization ∘ x) :=
  φ.isAlgHomOn.specializesOver hx

end PlaceOver

end FunctionField
