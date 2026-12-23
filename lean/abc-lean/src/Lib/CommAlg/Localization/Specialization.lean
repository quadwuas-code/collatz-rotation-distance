import Lib.Polynomial.Multivariate.Descent

/-!
# Specialization of tuples

This file sets up specialization in the sense of Weil, a way to say in coordinates that one point
lies in the Zariski closure of another. Let `x` and `y` be tuples with the same index set in two
`R`-algebras `K` and `L`. Then `x` *specializes* to `y` over `R` if every polynomial over `R` that
vanishes at `x` vanishes at `y` (`SpecializesOver R x y`).

In that case `x ↦ y` extends to a homomorphism `R[x] → L` (`SpecializesOver.exists_algHom`), because
evaluation at `y` vanishes on the kernel of evaluation at `x`. Specialization is transitive, and is
preserved by polynomial maps and by the passage from `ℤ` to `ℚ`. It is used for points of varieties
(`Lib.Field.PointSpecialization`) and for the extension of specializations to places
(`Lib.Valuation.Place.SpecializationExtension`).
-/

open MvPolynomial

/-- The tuple `x` specializes to `y` over `R`, in the sense of Weil: every polynomial over `R` that
vanishes at `x` vanishes at `y`. For example, a generic point of a variety specializes to each of
its points. -/
def SpecializesOver (R : Type*) {K L σ : Type*} [CommRing R] [CommRing K] [CommRing L]
    [Algebra R K] [Algebra R L] (x : σ → K) (y : σ → L) : Prop :=
  ∀ q : MvPolynomial σ R, aeval x q = 0 → aeval y q = 0

namespace SpecializesOver

variable {R K L M σ τ : Type*} [CommRing R] [CommRing K] [CommRing L] [CommRing M]
  [Algebra R K] [Algebra R L] [Algebra R M] {x : σ → K} {y : σ → L} {z : σ → M}

theorem refl (x : σ → K) : SpecializesOver R x x := fun _ hq => hq

theorem trans (hxy : SpecializesOver R x y) (hyz : SpecializesOver R y z) :
    SpecializesOver R x z := fun q hq => hyz q (hxy q hq)

/-- Specialization is preserved when coordinates are selected, repeated or reordered. -/
theorem comp (hxy : SpecializesOver R x y) (e : τ → σ) : SpecializesOver R (x ∘ e) (y ∘ e) := by
  intro q
  simpa only [aeval_rename] using hxy (rename e q)

/-- If `x` specializes to `y`, then `p(x)` specializes to `p(y)` for every tuple `p` of polynomials
over `R`. -/
theorem aeval (hxy : SpecializesOver R x y) (p : τ → MvPolynomial σ R) :
    SpecializesOver R (fun t => aeval x (p t)) fun t => aeval y (p t) := by
  intro q
  simpa only [aeval_bind₁] using hxy (bind₁ p q)

/-- A coordinate that is a constant keeps its value under specialization. -/
theorem apply_eq_algebraMap (hxy : SpecializesOver R x y) {i : σ} {c : R}
    (hx : x i = algebraMap R K c) : y i = algebraMap R L c := by
  have root : MvPolynomial.aeval y (X i - C c) = 0 := hxy _ (by simp [hx])
  simpa [sub_eq_zero] using root

/-- A tuple specializes to its image under a homomorphism of `R`-algebras. -/
theorem algHom_comp (x : σ → K) (f : K →ₐ[R] L) : SpecializesOver R x (f ∘ x) := by
  intro q hq
  rw [Function.comp_def, ← comp_aeval_apply, hq, map_zero]

/-- The image of a tuple under an injective homomorphism of `R`-algebras specializes to the
tuple. -/
theorem of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    SpecializesOver R (f ∘ x) x := by
  intro q hq
  rwa [Function.comp_def, ← comp_aeval_apply, map_eq_zero_iff f hf] at hq

/-- A tuple and its image under an injective homomorphism have the same ideal of relations. -/
theorem _root_.MvPolynomial.ker_aeval_comp (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) :
    RingHom.ker (MvPolynomial.aeval (R := R) (f ∘ x)) = RingHom.ker (MvPolynomial.aeval x) :=
  le_antisymm (of_injective x f hf) (algHom_comp x f)

/-- A generic point specializes to every point: the image of a tuple under an injective
homomorphism of `R`-algebras specializes to its image under any homomorphism. -/
theorem comp_of_injective (x : σ → K) (f : K →ₐ[R] L) (hf : Function.Injective f) (g : K →ₐ[R] M) :
    SpecializesOver R (f ∘ x) (g ∘ x) :=
  (of_injective x f hf).trans (algHom_comp x g)

/-- A specialization over `R` is a specialization over any ring `S` that maps to `R`. -/
theorem restrictScalars (S : Type*) [CommRing S] [Algebra S R] [Algebra S K] [Algebra S L]
    [IsScalarTower S R K] [IsScalarTower S R L] (hxy : SpecializesOver R x y) :
    SpecializesOver S x y := by
  intro q
  simpa only [aeval_map_algebraMap] using hxy (map (algebraMap S R) q)

/-- If `x` specializes to `y`, there is a homomorphism of `R`-algebras `R[x] → L` that maps each
`x i` to `y i`. -/
theorem exists_algHom (hxy : SpecializesOver R x y) :
    ∃ φ : Algebra.adjoin R (Set.range x) →ₐ[R] L,
      ∀ i, φ ⟨x i, Algebra.subset_adjoin (Set.mem_range_self i)⟩ = y i := by
  -- Evaluation at `y` factors through the surjection `π : R[X] → R[x]`.
  let π := (MvPolynomial.aeval (R := R) x).rangeRestrict
  have hπ : Function.Surjective π := AlgHom.rangeRestrict_surjective _
  let φ := π.liftOfSurjective hπ (MvPolynomial.aeval y) fun q hq ↦ hxy q (congrArg Subtype.val hq)
  refine ⟨φ.comp (Subalgebra.inclusion (Algebra.adjoin_range_eq_range_aeval R x).le), fun i ↦ ?_⟩
  calc φ _ = φ (π (X i)) := congrArg φ (Subtype.ext (aeval_X x i).symm)
    _ = y i := (AlgHom.liftOfSurjective_apply ..).trans (aeval_X y i)

/-- A tuple that specializes to an algebraically independent one is algebraically independent. -/
theorem algebraicIndependent (hxy : SpecializesOver R x y) (hy : AlgebraicIndependent R y) :
    AlgebraicIndependent R x :=
  algebraicIndependent_iff.2 fun q hq => hy.eq_zero_of_aeval_eq_zero q (hxy q hq)

/-! ### Integer and rational polynomials -/

/-- A specialization over `ℤ` is a specialization over `ℚ`, by clearing denominators. -/
theorem of_int [Algebra ℚ K] [Algebra ℚ L] (hxy : SpecializesOver ℤ x y) :
    SpecializesOver ℚ x y := by
  intro q hq
  obtain ⟨n, hn, p, clear⟩ := q.exists_map_eq_smul (nonZeroDivisors ℤ)
  have at_y : MvPolynomial.aeval y p = 0 :=
    hxy p (by rw [← aeval_map_algebraMap ℚ, clear, map_zsmul, hq, smul_zero])
  rw [← aeval_map_algebraMap ℚ, clear, map_zsmul, ← algebraMap_smul ℚ] at at_y
  exact (IsLocalization.map_units ℚ ⟨n, hn⟩).smul_eq_zero.1 at_y

/-- Let `R` have at most one homomorphism to `B`, as `ℤ` and `ℚ` do. Then polynomials over `R`
commute with all ring homomorphisms to `B`. -/
theorem _root_.RingHom.map_aeval {A B : Type*} [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Subsingleton (R →+* B)] (φ : A →+* B) (x : τ → A) (P : MvPolynomial τ R) :
    φ (MvPolynomial.aeval x P) = MvPolynomial.aeval (φ ∘ x) P :=
  have commutes : φ.comp (algebraMap R A) = algebraMap R B := Subsingleton.elim ..
  P.comp_aeval_apply x ⟨φ, fun r ↦ congr($commutes r)⟩

end SpecializesOver
