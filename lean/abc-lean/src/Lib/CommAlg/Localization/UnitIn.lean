import Mathlib

/-!
# Units of a subring of a field

This file lets one say that an element of a field `F` is a unit of a subring `A` without passing to
the subtype `A`. This is convenient when the local rings of many points are subrings of one function
field. The predicate `IsUnitIn A x` says that `x ≠ 0` and that both `x` and `x⁻¹` lie in `A`.

For elements of `A` it agrees with Mathlib's `IsUnit` (`isUnitIn_iff_isUnit`). It is closed under
products, quotients and powers, and a unit has valuation one for every valuation ring that contains
`A` (`IsUnitIn.valuation_eq_one`). It is used for local rings in `Lib.Valuation.LocalAt` and
`Lib.Scheme.LocalRing`, and for the charts of models of curves in `Lib.StableReduction`. An abstract
ring is compared with its image in the field by `RingHom.equivOfRangeEq`.
-/

/-- An injective ring homomorphism is an isomorphism onto its image `A`. -/
noncomputable def RingHom.equivOfRangeEq {R K S : Type*} [Semiring R] [Semiring K] [SetLike S K]
    [SubsemiringClass S K] (f : R →+* K) (hf : Function.Injective f) {A : S}
    (range_eq : Set.range f = A) : R ≃+* A :=
  .ofBijective (f.codRestrict A fun a ↦ range_eq.le ⟨a, rfl⟩)
    ⟨fun _ _ eq ↦ hf congr($(eq).1), fun a ↦ (range_eq.ge a.2).imp fun _ ↦ Subtype.ext⟩

/-- The element `x` of a field is a unit of the subring `A`: it is nonzero, and it lies in `A`
together with its inverse. For the local ring of a point, `x` has neither a zero nor a pole
there. -/
def IsUnitIn {F S : Type*} [Field F] [SetLike S F] (A : S) (x : F) : Prop :=
  x ≠ 0 ∧ x ∈ A ∧ x⁻¹ ∈ A

namespace IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] {A : S} {x y : F}

theorem ne_zero (hx : IsUnitIn A x) : x ≠ 0 := hx.1

theorem mem (hx : IsUnitIn A x) : x ∈ A := hx.2.1

theorem inv_mem (hx : IsUnitIn A x) : x⁻¹ ∈ A := hx.2.2

/-- A unit of `A` is a unit of every larger subring. -/
theorem mono {S' : Type*} [SetLike S' F] {B : S'} (hx : IsUnitIn A x) (hAB : (A : Set F) ⊆ B) :
    IsUnitIn B x :=
  ⟨hx.ne_zero, hAB hx.mem, hAB hx.inv_mem⟩

theorem inv (hx : IsUnitIn A x) : IsUnitIn A x⁻¹ :=
  ⟨inv_ne_zero hx.ne_zero, hx.inv_mem, by simpa using hx.mem⟩

/-- Differing by a unit is symmetric. -/
theorem div_symm (hxy : IsUnitIn A (x / y)) : IsUnitIn A (y / x) := inv_div x y ▸ hxy.inv

variable [SubmonoidClass S F]

@[simp] theorem one : IsUnitIn A (1 : F) := ⟨one_ne_zero, one_mem A, by simp⟩

theorem mul (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x * y) :=
  ⟨mul_ne_zero hx.ne_zero hy.ne_zero, mul_mem hx.mem hy.mem,
    mul_inv x y ▸ mul_mem hx.inv_mem hy.inv_mem⟩

theorem div (hx : IsUnitIn A x) (hy : IsUnitIn A y) : IsUnitIn A (x / y) :=
  div_eq_mul_inv x y ▸ hx.mul hy.inv

/-- Differing by a unit is transitive. -/
theorem div_trans {z : F} (hxy : IsUnitIn A (x / y)) (hyz : IsUnitIn A (y / z)) :
    IsUnitIn A (x / z) :=
  div_mul_div_cancel₀ (div_ne_zero_iff.1 hxy.ne_zero).2 ▸ hxy.mul hyz

theorem pow (hx : IsUnitIn A x) (n : ℕ) : IsUnitIn A (x ^ n) :=
  ⟨pow_ne_zero n hx.ne_zero, pow_mem hx.mem n, inv_pow x n ▸ pow_mem hx.inv_mem n⟩

theorem zpow (hx : IsUnitIn A x) (n : ℤ) : IsUnitIn A (x ^ n) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using hx.pow n
  · simpa using (hx.pow n).inv

/-- A unit of `A` can be cancelled from a product that lies in `A`. -/
theorem mem_of_mul_mem (hx : IsUnitIn A x) (hxy : x * y ∈ A) : y ∈ A := by
  simpa [hx.ne_zero] using mul_mem hx.inv_mem hxy

end IsUnitIn

variable {F S : Type*} [Field F] [SetLike S F] [SubmonoidClass S F] {A : S} {a : A}

/-- For an element of `A`, being a unit of `A` as an element of the field is the same as being a
unit of the monoid `A`. -/
theorem isUnitIn_iff_isUnit : IsUnitIn A (a : F) ↔ IsUnit a := by
  simp [IsUnitIn, Submonoid.isUnit_iff_and]

theorem IsUnit.isUnitIn (ha : IsUnit a) : IsUnitIn A (a : F) := isUnitIn_iff_isUnit.2 ha

/-- A product of two elements of `A` is a unit if and only if both factors are. -/
theorem IsUnitIn.mul_iff {x y : F} (hx : x ∈ A) (hy : y ∈ A) :
    IsUnitIn A (x * y) ↔ IsUnitIn A x ∧ IsUnitIn A y := by
  simpa only [← isUnitIn_iff_isUnit] using! IsUnit.mul_iff (x := (⟨x, hx⟩ : A)) (y := ⟨y, hy⟩)

/-- The units of a valuation ring are its elements of valuation one. -/
theorem ValuationSubring.valuation_eq_one_iff_isUnitIn (U : ValuationSubring F) {x : F} :
    U.valuation x = 1 ↔ IsUnitIn U x :=
  ⟨fun one ↦ ((U.valuation_eq_one_iff ⟨x, U.mem_of_valuation_le_one x one.le⟩).2 one).isUnitIn,
    fun unit ↦ (U.valuation_eq_one_iff ⟨x, unit.mem⟩).1 (isUnitIn_iff_isUnit.1 unit)⟩

omit [SubmonoidClass S F] in
/-- A unit of `A` has valuation one for every valuation ring that contains `A`. -/
theorem IsUnitIn.valuation_eq_one {x : F} (hx : IsUnitIn A x) {U : ValuationSubring F}
    (hU : (A : Set F) ⊆ U) : U.valuation x = 1 :=
  U.valuation_eq_one_iff_isUnitIn.2 (hx.mono hU)
