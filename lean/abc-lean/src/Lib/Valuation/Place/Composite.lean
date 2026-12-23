import Lib.Valuation.Extension.Basic
import Lib.Valuation.Place.Specialization

/-!
# Composites of places

This file composes a place of a field `K` with a valuation of its field of values. A *place* `φ`
with values in a field `S` (`PlaceOver k K S`) is a valuation ring `φ.ring` of `K` with a
homomorphism to `S` whose kernel is the maximal ideal. Write `φ a` for the image of `a`, in Lean
`φ.toSpecialization a`.

For a valuation ring `w` of `S`, the elements `a ∈ φ.ring` with `φ a ∈ w` form a valuation ring of
`K`, the *composite* (`FunctionField.PlaceOver.composite`). Its maximal ideal consists of the
elements of `φ.ring` whose images lie in the maximal ideal of `w`
(`FunctionField.PlaceOver.valuation_composite_lt_one_iff`). The residue map of a valuation ring `V`
is a place (`ValuationSubring.place`), so `V` can be composed with a valuation ring of its residue
field (`V.place.composite`). If `V` contains a local ring, some such composite dominates it
(`ValuationSubring.exists_composite_valuation_lt_one`). Composites are used for Chevalley's
extension theorem and to lift valuations along a homomorphism (`Lib.Valuation.Place.Chevalley`).

Reference: Zariski, Samuel, *Commutative Algebra II*, 1960, ch. VI; Bourbaki, *Commutative Algebra*,
1972.
-/

open IsLocalRing

noncomputable section

/-! ### The composite of a place with a valuation ring -/

namespace FunctionField.PlaceOver

variable {k K S : Type*} [CommRing k] [Field K] [Field S] [Algebra k K] [Algebra k S]

/-- The composite of a place `φ` with a valuation ring `w` of its field of values: the valuation
ring of the elements of `φ.ring` whose image under `φ` lies in `w`. -/
def composite (φ : PlaceOver k K S) (w : ValuationSubring S) : ValuationSubring K where
  toSubring := φ.toSpecialization.comap w.toSubring
  mem_or_inv_mem' a := by
    obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
    · simpa [zero] using φ.ring.mem_or_inv_mem a
    · -- Here `a` is a unit, and the value or its inverse lies in `w`.
      simpa [mem_of_toSpecialization_ne_zero ne, φ.inv_mem ne] using w.mem_or_inv_mem _

variable {φ : PlaceOver k K S} {w : ValuationSubring S} {a : K}

theorem mem_composite : a ∈ φ.composite w ↔ a ∈ φ.ring ∧ φ.toSpecialization a ∈ w := Iff.rfl

variable (φ w) in
theorem composite_le : φ.composite w ≤ φ.ring := fun _ ↦ And.left

variable (φ w) in
theorem coe_mem_composite (a : φ.ring) : ↑a ∈ φ.composite w ↔ φ.hom a ∈ w := by
  simp [mem_composite, toSpecialization_coe]

/-- The maximal ideal of the composite is the preimage of the maximal ideal of `w`. -/
theorem valuation_composite_lt_one_iff :
    (φ.composite w).valuation a < 1 ↔ a ∈ φ.ring ∧ w.valuation (φ.toSpecialization a) < 1 := by
  -- An element lies in the maximal ideal if and only if it is zero or its inverse is not in the
  -- ring.
  simp only [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or,
    mem_composite, toSpecialization_inv]
  obtain zero | ne := eq_or_ne (φ.toSpecialization a) 0
  · -- If `φ a = 0`, then `a` is no unit of `φ.ring`. It lies in the ring or is a pole.
    have nonunit : a ∈ φ.ring.nonunits ↔ a ∈ φ.ring :=
      ⟨(φ.ring.nonunits_subset ·), fun ha ↦ (φ.toSpecialization_eq_zero_iff ha).1 zero⟩
    simpa [zero, φ.ring.mem_nonunits_iff_or] using nonunit
  · -- Otherwise `a` is a unit of `φ.ring`.
    have a_ne : a ≠ 0 := fun zero ↦ by simp [zero] at ne
    simp [a_ne, ne, mem_of_toSpecialization_ne_zero ne, φ.inv_mem ne]

end FunctionField.PlaceOver

/-! ### The place of a valuation ring -/

namespace ValuationSubring

open FunctionField

variable {K : Type*} [Field K] (V : ValuationSubring K)

/-- The residue map of a valuation ring, as a place over `ℤ` with values in its residue field. -/
def place : PlaceOver ℤ K (ResidueField V) where
  ring := V
  hom := residue V
  algebraMap_mem := by simp
  hom_algebraMap n := (map_intCast (residue V) n).trans (eq_intCast _ n).symm

/-- Let the valuation ring `U` contain the image of a local ring `R`. Then there is a valuation ring
`A` of the residue field of `U` such that the composite of `U` with `A` contains the image of `R`,
and its maximal ideal contains the image of the maximal ideal of `R`. -/
theorem exists_composite_valuation_lt_one {R : Type*} [CommRing R] [IsLocalRing R]
    {U : ValuationSubring K} (ι : R →+* K) (hU : ∀ a, ι a ∈ U) :
    ∃ A : ValuationSubring (ResidueField U), (∀ a, ι a ∈ U.place.composite A) ∧
      ∀ a ∈ maximalIdeal R, (U.place.composite A).valuation (ι a) < 1 := by
  -- Compose `U` with a valuation ring `A` of its residue field that dominates the image of `R`.
  obtain ⟨A, centre⟩ := (maximalIdeal R).exists_valuationSubring_lt_one_iff
    ((residue U).comp (ι.codRestrict U hU)) (le_maximalIdeal (RingHom.ker_ne_top _))
  refine ⟨A, fun a ↦ (U.place.coe_mem_composite A ⟨ι a, hU a⟩).2 (centre a).1, fun a ha ↦ ?_⟩
  rw [U.place.valuation_composite_lt_one_iff, U.place.toSpecialization_of_mem (hU a)]
  exact ⟨hU a, (centre a).2.mpr ha⟩

end ValuationSubring

/-- Every valuation ring of `K` that contains `k` is the ring of a place over `k`. The residue map
is such a place. -/
theorem FunctionField.exists_placeOver_ring_eq.{u} {k : Type*} {K : Type u} [Field k] [Field K]
    [Algebra k K] {O : ValuationSubring K} (hk : O.IsOver k) :
    ∃ (S : Type u) (_ : Field S) (_ : Algebra k S) (φ : PlaceOver k K S), φ.ring = O := by
  let algebra : Algebra k (ResidueField O) :=
    ((residue O).comp ((algebraMap k K).codRestrict O hk)).toAlgebra
  exact ⟨_, _, algebra, { O.place with algebraMap_mem := hk, hom_algebraMap _ := rfl }, rfl⟩
