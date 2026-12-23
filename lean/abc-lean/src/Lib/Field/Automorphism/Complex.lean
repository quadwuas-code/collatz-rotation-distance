import Definitions.NumberField.CMNumbers
import Lib.Field.Embedding

/-!
# Automorphisms of the complex numbers

This file sets up Galois theory with the group of all field automorphisms of `ℂ`, continuous or not.
Here `k` is a subfield of `ℂ`, `Gal(ℂ/k)` is the group of automorphisms that fix `k` pointwise, and
the conjugates of a number over `k` are its images under this group.

The field `ℂ` has infinite transcendence degree over each countable subfield, and the algebraic
closure and the finitely generated extensions of such a subfield are countable again. So `ℂ` serves
as a universal domain in Weil's sense. Two embeddings of a countable ring in `ℂ` differ by an
automorphism of `ℂ` (`Complex.exists_ringEquiv_apply_eq_of_injective`), by Steinitz's theorem.
A number with countably many conjugates over `k` is algebraic over `k`
(`Complex.isAlgebraic_of_countable_conjugates`), and the fixed field of `Gal(ℂ/k)` is `k`
(`Complex.mem_range_of_forall_ringEquiv_eq`). The results are used to find generic points and fields
of definition.

Reference: Steinitz, *Algebraische Theorie der Körper*, 1910.
-/

open Cardinal IntermediateField Set

/-! ### Countable fields in `ℂ` -/

/-- A countable set generates a countable subfield. -/
theorem Subfield.countable_closure {L : Type*} [Field L] {s : Set L} (hs : s.Countable) :
    Countable (closure s) :=
  mk_le_aleph0_iff.1 ((cardinalMk_closure_le_max s).trans (max_le hs.le_aleph0 le_rfl))

/-- A finitely generated extension of a countable field is countable. -/
theorem Algebra.EssFiniteType.countable (k L : Type*) [Field k] [Field L] [Algebra k L]
    [Countable k] [EssFiniteType k L] : Countable L := by
  obtain ⟨s, top⟩ := IntermediateField.fg_top k L
  have countable : Countable (IntermediateField.adjoin k (s : Set L)) :=
    Subfield.countable_closure ((countable_range _).union s.countable_toSet)
  rwa [top, topEquiv.countable_iff] at countable

/-- An algebraic extension of `ℚ` is countable. -/
instance Algebra.IsAlgebraic.countable_of_rat (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Countable K :=
  Algebra.IsAlgebraic.countable ℚ K

namespace AlgebraicNumbers

/-- An embedding of the algebraic numbers in `ℂ`, fixed once and for all. It makes every subfield of
`ℚ̄` a subfield of `ℂ`, in the files that open `AlgebraicNumbers`. -/
noncomputable scoped instance : Algebra (AlgebraicClosure ℚ) ℂ :=
  (IsAlgClosed.lift (R := ℚ)).toAlgebra

end AlgebraicNumbers

namespace Complex

instance uncountable : Uncountable ℂ := ofReal_injective.uncountable

variable {k : Type*} [Field k] [Algebra k ℂ] {z : ℂ}

/-- A field that embeds in `ℂ` has characteristic zero. -/
instance (priority := low) : CharZero k := (algebraMap k ℂ).charZero

instance [Countable k] : Fact (ℵ₀ ≤ Algebra.trdeg k ℂ) :=
  ⟨Algebra.aleph0_le_trdeg_of_uncountable k ℂ⟩

instance : IsAlgClosed (algebraicClosure k ℂ).toSubfield :=
  IsAlgClosure.isAlgClosed k (K := algebraicClosure k ℂ)

instance [Countable k] : Countable (algebraicClosure k ℂ).toSubfield :=
  Algebra.IsAlgebraic.countable k (algebraicClosure k ℂ)

instance {κ : Type} [Fintype κ] [Countable k] (t : κ → ℂ) :
    Countable (adjoin k (range t)).toSubfield :=
  Algebra.EssFiniteType.countable k (adjoin k (range t))

/-- A domain of characteristic zero with at most continuum many elements embeds in `ℂ`. -/
theorem exists_ringHom_injective_of_mk_le_continuum {A : Type} [CommRing A] [IsDomain A]
    [CharZero A] (card_le : #A ≤ 𝔠) : ∃ j : A →+* ℂ, Function.Injective j := by
  -- Independent sets of fractions have at most `𝔠` members, the transcendence degree of `ℂ`.
  obtain ⟨j⟩ : Nonempty (FractionRing A →ₐ[ℚ] ℂ) := nonempty_algHom_of_trdeg_le <| by
    rw [Algebra.trdeg_eq_cardinalMk_of_uncountable ℚ ℂ]
    exact ciSup_le' fun s ↦ (mk_set_le s.1).trans (by simpa [mk_complex])
  exact ⟨j.toRingHom.comp (algebraMap _ _), j.injective.comp (IsFractionRing.injective A _)⟩

/-- A countable field of characteristic zero embeds in `ℂ`. -/
theorem nonempty_ringHom_of_countable (K : Type) [Field K] [Countable K] [CharZero K] :
    Nonempty (K →+* ℂ) :=
  (exists_ringHom_injective_of_mk_le_continuum (mk_le_aleph0.trans aleph0_le_continuum)).nonempty

/-- Two embeddings of a countable ring into `ℂ` differ by an automorphism of `ℂ`. -/
theorem exists_ringEquiv_apply_eq_of_injective {A : Type*} [CommRing A] [Countable A]
    {ι ι' : A →+* ℂ} (hι : Function.Injective ι) (hι' : Function.Injective ι') :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x := by
  -- Both kernels vanish. The images are countable, so `ℂ` has transcendence degree `𝔠` over both.
  have ker_eq : RingHom.ker ι = RingHom.ker ι' := by simp_all [RingHom.injective_iff_ker_eq_bot]
  have (f : A →ₐ[ℤ] ℂ) : Countable f.range := (countable_range f).to_subtype
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_of_trdeg_eq
    (ι := ι.toIntAlgHom) (ι' := ι'.toIntAlgHom) ker_eq
    (by simp only [Algebra.trdeg_eq_cardinalMk_of_uncountable])
  exact ⟨σ, hσ⟩

/-- Two embeddings of a countable field into `ℂ` differ by an automorphism of `ℂ`. -/
theorem exists_ringEquiv_apply_eq {K : Type*} [Field K] [Countable K] (ι ι' : K →+* ℂ) :
    ∃ σ : ℂ ≃+* ℂ, ∀ x, σ (ι x) = ι' x :=
  exists_ringEquiv_apply_eq_of_injective ι.injective ι'.injective

/-- Every embedding of a countable field into `ℂ` is a given one followed by an automorphism. -/
theorem surjective_comp {K : Type*} [Field K] [Countable K] (ι : K →+* ℂ) :
    Function.Surjective fun σ : ℂ ≃+* ℂ ↦ σ.toRingHom.comp ι :=
  fun ι' ↦ (exists_ringEquiv_apply_eq ι ι').imp fun _ eq ↦ RingHom.ext eq

/-! ### Conjugates of a complex number -/

/-- A complex number whose conjugates over a subfield `k` all lie in a countable set is algebraic
over `k`. -/
theorem isAlgebraic_of_countable_conjugates {C : Set ℂ} (countable : C.Countable)
    (conjugates : ∀ σ : Gal(ℂ/k), σ z ∈ C) : IsAlgebraic k z := by
  -- Otherwise, for each `w`, one of `w` and `z + w` is a conjugate of `z`. So `ℂ` is countable.
  by_contra hz
  have translate : ((z + ·) ⁻¹' C).Countable := countable.preimage (add_right_injective z)
  refine not_countable_complex ((countable.union translate).mono fun w _ ↦ ?_)
  by_cases hw : IsAlgebraic k w
  · obtain ⟨σ, moves : σ z = z + w⟩ := Transcendental.exists_algEquiv_apply_eq_add hz hw
    simp [← moves, conjugates]
  · obtain ⟨σ, rfl : σ z = w⟩ := Transcendental.exists_algEquiv_apply_eq hz hw
    simp [conjugates]

/-! ### Subfields of `ℂ` are fixed fields -/

/-- Let `ι` embed a field in `ℂ`. A complex number lies in the image of `ι` if it is fixed by every
automorphism of `ℂ` that fixes this image pointwise. -/
theorem mem_range_of_forall_ringEquiv_eq {K : Type*} [Field K] (ι : K →+* ℂ)
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) → σ z = z) : z ∈ ι.range :=
  let := ι.toAlgebra
  IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv (F := K) fun σ ↦ hz σ σ.commutes

/-- A subfield of `ℂ` holds each number that the automorphisms of `ℂ` over it fix. -/
theorem _root_.IntermediateField.mem_of_forall_ringEquiv_eq {K : IntermediateField k ℂ}
    (hz : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ z = z) : z ∈ K := by
  simpa using mem_range_of_forall_ringEquiv_eq (algebraMap K ℂ) fun σ fixes ↦
    hz σ (Subtype.forall.1 fixes)

instance : Algebra.IsInvariant ℚ ℂ (ℂ ≃+* ℂ) :=
  ⟨fun _ fixed ↦ mem_range_of_forall_ringEquiv_eq (algebraMap ℚ ℂ) fun σ _ ↦ fixed σ⟩

variable (k) in
/-- The index of `Gal(ℂ/k)` in the group of all automorphisms of `ℂ` is the degree `[k : ℚ]`. Both
sides are `0` when they are infinite. -/
theorem index_range_toRingAut :
    (MulSemiringAction.toRingAut Gal(ℂ/k) ℂ).range.index = Module.finrank ℚ k := by
  let e := (algebraMap k ℂ).toRatAlgHom
  rw [e.equivFieldRange.toLinearEquiv.finrank_eq,
    e.fieldRange.finrank_eq_index_fixingSubgroup (ℂ ≃+* ℂ)]
  refine congrArg _ (le_antisymm ?_ fun σ fixes ↦ ⟨.ofRingEquiv fun a ↦ fixes ⟨_, a, rfl⟩, rfl⟩)
  rintro _ ⟨g, rfl⟩ ⟨_, a, rfl⟩
  exact g.commutes a

end Complex
