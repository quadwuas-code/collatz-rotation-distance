import New.Lift.DigitPoint.Basic

/-!
# Digit points of ring elements along several ring maps

This file, in step 6 (Lift) of the overview, extends digit points from random vectors of integers to
random elements of a ring. So one statement covers a vector of rational integers and an algebraic
integer with its conjugates, each of which gets its own weights in step 7. Let `L` be a number field
and `X` the filtration cone over `L`. The digit point (`FiltrationCone.digitPoint`) of a random
vector of integers of `L` weighs the digits of each coordinate, read modulo powers of a large prime
of degree one, by a profile in the spectral parameter `μ > 0`. Example: for a fixed prime `p`,
`t > 0` and `V` uniform on `[0, p)`, the weight one on the digit `0` for `μ ∈ (t, p t]` gives the
information point `𝓘(V)`.

Let `R` be a commutative ring and `κ` an index set. Its elements are called *sheets*, as the
profiles live on the half lines `{k} × (0, ∞)`. `SplittingHoms L R κ` is a family of distinct ring
maps `R → 𝓞 L` indexed by `κ`, with a basis of `R` indexed likewise. The vector of the images of
`x ∈ R` is a nonsingular matrix times the vector of its coordinates (`det_ne_zero`). The examples
are the coordinates of an integer vector (`intCoordinates`) and the conjugates of the entries of a
vector over `𝓞 L`, for `L` Galois over `ℚ` (`conjugates`); pairs inherit the structure (`prod`). A
random element of `R` has the digit point of its vector of images, `X.digitPoint a (C ∘ V)`.
-/

open Function NumberField

noncomputable section

namespace FiltrationCone

variable {κ : Type} (L : Type) [Field L] [NumberField L]

/-- A family of distinct ring maps `R → 𝓞 L`, indexed by a set `κ` of *sheets*, as many as the rank
of `R`. Example: the maps
`x ↦ x` and `x ↦ x̄` on `ℤ[i]`, which split `ℤ[i] ⊗ ℚ(i)` into two copies of `ℚ(i)`. -/
structure SplittingHoms (R κ : Type) [CommRing R] where
  /-- The ring maps, as one map to vectors. -/
  hom : R →+* κ → 𝓞 L
  /-- Different sheets give different maps. -/
  distinct : Injective fun k x => hom x k
  /-- A `ℤ`-basis of `R`, with one member for each sheet. -/
  basis : Module.Basis κ ℤ R

variable {L}

namespace SplittingHoms

/-- A family of ring maps acts as its map to vectors: `C x k` is the image of `x` on the sheet `k`,
and `C ∘ V` is the random vector of the images of `V`. -/
instance {R : Type} [CommRing R] : CoeFun (SplittingHoms L R κ) fun _ => R → κ → 𝓞 L :=
  ⟨fun C => C.hom⟩

variable (L) in
/-- The projections `ℤ ^ ι → ℤ` followed by the inclusion in `𝓞 L`. -/
def intCoordinates (ι : Type) [Finite ι] : SplittingHoms L (ι → ℤ) ι where
  hom := (Int.castRingHom _).compLeft ι
  distinct i j eq := by
    classical
    simpa [Pi.single_apply, eq_comm] using congrFun eq (Pi.single i 1)
  basis := Pi.basisFun ℤ ι

variable (L) in
/-- There is an integer `u` of `L` that singles out any pair `k₀ = (i, σ)` of a coordinate and an
automorphism: for the vector `r` with `u` at `i` and zero elsewhere, `τ (r j) = σ (r i)` holds only
for `(j, τ) = (i, σ)`. -/
theorem exists_forall_smul_single_eq :
    ∃ u : 𝓞 L, ∀ {ι : Type} [DecidableEq ι] (k₀ k : ι × Gal(L/ℚ)),
      letI r : ι → 𝓞 L := Pi.single k₀.1 u
      k.2 • r k.1 = k₀.2 • r k₀.1 → k = k₀ := by
  -- Take `u ≠ 0` with distinct conjugates. Off `i` the entry is zero, and `σ u ≠ 0`.
  obtain ⟨u, free, ne⟩ := exists_injective_smul (Set.finite_singleton (0 : L))
  refine ⟨u, fun (i, σ) (j, τ) same => ?_⟩
  obtain rfl : j = i := by_contra fun other =>
    ne (by simpa [other, smul_eq_zero_iff_eq] using same.symm)
  rw [free (by simpa using same : τ • u = σ • u)]

/-- The conjugates of the entries of a vector of integers of `L`: the map with index `(i, τ)` sends
`x` to `τ (x i)`, where `τ` is an automorphism of `L`. The basis has a copy of the integral basis
`ω` for each entry; as `ω` is indexed by the automorphisms, `L` is Galois over `ℚ`. -/
def conjugates (ω : Module.Basis Gal(L/ℚ) ℤ (𝓞 L)) (ι : Type) [Fintype ι] :
    SplittingHoms L (ι → 𝓞 L) (ι × Gal(L/ℚ)) where
  hom := .pi fun k => (MulSemiringAction.toRingHom _ _ k.2).comp (Pi.evalRingHom _ k.1)
  distinct k k₀ eq := by
    -- Test on a vector with one nonzero entry `u`.
    classical
    obtain ⟨u, alone⟩ := exists_forall_smul_single_eq L
    exact alone k₀ k (congrFun eq (Pi.single k₀.1 u))
  basis := (Pi.basis fun _ => ω).reindex (.sigmaEquivProd ..)

/-- Splitting homomorphisms of `R × R`, indexed by two copies of `κ`: apply the maps to the first or
to the second member. They serve pairs of random variables. -/
def prod {R : Type} [CommRing R] (S : SplittingHoms L R κ) : SplittingHoms L (R × R) (κ ⊕ κ) where
  hom := (RingEquiv.sumArrowEquivProdArrow ..).symm.toRingHom.comp (S.hom.prodMap S.hom)
  distinct := by
    rintro (k | k) (k' | k') eq
    · exact congrArg _ (S.distinct (funext fun x => congrFun eq (x, 0)))
    · simpa using congrFun eq (1, 0)
    · simpa using congrFun eq (1, 0)
    · exact congrArg _ (S.distinct (funext fun x => congrFun eq (0, x)))
  basis := S.basis.prod S.basis

/-! From here on the ring is called `Λ` and its family of ring maps `C`. -/

variable {Λ : Type} [CommRing Λ] (C : SplittingHoms L Λ κ)

/-- The images of a pair under `C.prod` are those of the first member, followed by those of the
second. -/
@[simp] theorem prod_apply (x : Λ × Λ) : C.prod x = Sum.elim (C x.1) (C x.2) := rfl

omit [NumberField L] in
/-- The matrix of the images of the basis is nonsingular, by the independence of characters. -/
theorem det_ne_zero [Fintype κ] [DecidableEq κ] :
    (Matrix.of fun k j => C (C.basis j) k).det ≠ 0 := by
  -- A relation between the rows holds on the basis, so between the maps on all of `Λ`.
  rw [Ne, ← Matrix.exists_vecMul_eq_zero_iff]
  rintro ⟨c, ne, rows⟩
  let χ (k) : Λ →+* 𝓞 L := (Pi.evalRingHom _ k).comp C.hom
  have relation : ∑ k, c k • (χ k).toIntAlgHom.toLinearMap = 0 :=
    C.basis.ext fun j => by simpa using! congrFun rows j
  have free : LinearIndependent (𝓞 L) fun k => (χ k).toIntAlgHom.toLinearMap :=
    (linearIndependent_algHom_toLinearMap ℤ Λ (𝓞 L)).comp _ fun _ _ eq => C.distinct congr(⇑$eq)
  exact ne (funext (Fintype.linearIndependent_iff.1 free c relation))

end SplittingHoms

end FiltrationCone
