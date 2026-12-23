import Lib.Field.Adjoin
import Lib.Field.LinearDisjointness.RegularExtension

/-!
# Transcendence bases

This file gives criteria for a family to be a transcendence basis of a field extension `L / k`, and
the basic facts on finitely generated extensions.

Such an extension is finite over the field of a transcendence basis. Its subextensions satisfy the
ascending chain condition, since the ring `L ⊗[k] L` is noetherian, so they are finitely generated
(`Algebra.EssFiniteType.of_algHom`). A homomorphism from a domain is injective if the image of a
transcendence basis is algebraically independent
(`IsTranscendenceBasis.injective_of_algebraicIndependent_comp`), since every nonzero ideal contains
a nonzero polynomial in the basis. This is used for composita, embeddings and dimensions of points.

Reference: Lang, Algebra, 3rd ed., ch. VIII.
-/

open IntermediateField MvPolynomial Set

/-! ### Independent families and bases -/

variable {k L σ τ ι : Type*} [Field k] [Field L] [Algebra k L]

/-- A family in `L` that is algebraically independent over a domain `R` is algebraically independent
over every subfield `E` of `L` whose elements are algebraic over `R`. -/
theorem AlgebraicIndependent.of_forall_isAlgebraic {R E : Type*} [CommRing R] [IsDomain R]
    [Algebra R L] [Field E] [Algebra E L] {x : ι → L} (hx : AlgebraicIndependent R x)
    (algebraic : ∀ a, IsAlgebraic R (algebraMap E L a)) : AlgebraicIndependent E x :=
  let φ : E →+* Subalgebra.algebraicClosure R L := (algebraMap E L).codRestrict _ algebraic
  .of_ringHom_of_comp_eq φ (RingHom.id L) hx.subalgebraAlgebraicClosure φ.injective rfl

/-- An algebraically independent family `x` in an intermediate field `E` is a transcendence basis of
`E` if every element of `E` is algebraic over `k(x)`. -/
theorem IntermediateField.isTranscendenceBasis_of_isAlgebraic {E : IntermediateField k L}
    {x : σ → E} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ E, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x := by
  refine (AlgebraicIndependent.of_comp E.val independent).isTranscendenceBasis_iff_isAlgebraic.2
    ⟨fun a ↦ isAlgebraic_adjoin_iff.1 ?_⟩
  have in_L : IsAlgebraic ((adjoin k (range x)).map E.val) (a : L) := by
    rw [adjoin_map, ← range_comp]
    exact algebraic a a.2
  exact (isAlgebraic_ringHom_iff_of_comp_eq (equivMap _ E.val) E.val E.val.injective rfl).1 in_L

/-- An algebraically independent family `x` in `k(s)` is a transcendence basis of `k(s)` if every
element of `s` is algebraic over `k(x)`. -/
theorem IntermediateField.isTranscendenceBasis_of_forall_isAlgebraic {s : Set L}
    {x : σ → adjoin k s} (independent : AlgebraicIndependent k fun i ↦ (x i : L))
    (algebraic : ∀ a ∈ s, IsAlgebraic (adjoin k (range fun i ↦ (x i : L))) a) :
    IsTranscendenceBasis k x :=
  isTranscendenceBasis_of_isAlgebraic independent fun _ ha ↦
    (IsAlgebraic.of_mem ha).of_intermediateField_adjoin algebraic

/-- The variables are algebraically independent in the algebraic closure of the field of rational
functions. -/
theorem MvPolynomial.algebraicIndependent_X_algebraicClosure (σ K : Type*) [Field K] :
    AlgebraicIndependent K
      (algebraMap (MvPolynomial σ K) (AlgebraicClosure (FractionRing (MvPolynomial σ K))) ∘ X) :=
  let F := FractionRing (MvPolynomial σ K)
  (algebraicIndependent_X σ K).map' (f := IsScalarTower.toAlgHom _ _ (AlgebraicClosure F))
    ((algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective _ F))

/-- Some algebraically closed extension of `K` holds indeterminates indexed by `σ`. -/
theorem exists_isAlgClosed_algebraicIndependent.{u, v} (σ : Type u) (K : Type v) [Field K] :
    ∃ (Ω : Type (max u v)) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (t : σ → Ω),
      AlgebraicIndependent K t :=
  ⟨_, _, _, inferInstance, _, MvPolynomial.algebraicIndependent_X_algebraicClosure σ K⟩

/-! ### Monomials -/

/-- A family is algebraically independent if and only if its monomials are linearly independent. -/
theorem algebraicIndependent_iff_linearIndependent_monomials {R A ι : Type*} [CommRing R]
    [CommRing A] [Algebra R A] {x : ι → A} :
    AlgebraicIndependent R x ↔
      LinearIndependent R fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n := by
  have monomials : (fun m : ι →₀ ℕ => m.prod fun i n => x i ^ n) =
      (aeval x).toLinearMap ∘ basisMonomials ι R := by
    ext m
    simp [aeval_monomial]
  rw [monomials]
  exact ⟨fun hx => (basisMonomials ι R).linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr hx),
    LinearMap.injective_of_linearIndependent (basisMonomials ι R).span_eq⟩

/-- **The tower law for independent families.** Let the family `a` be linearly independent over `k`
and lie in a subalgebra `S` over which `b` is linearly independent. Then the products `a i * b j`
are linearly independent over `k`. -/
theorem LinearIndependent.mul_of_forall_mem {A : Type*} [CommRing A] [Algebra k A] {a : σ → A}
    (ha : LinearIndependent k a) {S : Subalgebra k A} {b : ι → A} (hb : LinearIndependent S b)
    (mem : ∀ i, a i ∈ S) : LinearIndependent k fun p : σ × ι ↦ a p.1 * b p.2 := by
  lift a to σ → S using mem
  exact (linearIndependent_smul (.of_comp S.val.toLinearMap ha) hb :)

/-! ### Finitely generated extensions -/

section Tower

variable {W : Type*} [Field W] [Algebra k W] [Algebra W L] [IsScalarTower k W L]

/-- Finite generation of field extensions is transitive. -/
theorem Algebra.EssFiniteType.trans (base : EssFiniteType k W) (fibre : EssFiniteType W L) :
    EssFiniteType k L :=
  .comp k W L

/-- A finitely generated extension is finitely generated over each intermediate field. -/
theorem Algebra.EssFiniteType.tower_top (fg : EssFiniteType k L) : EssFiniteType W L :=
  .of_comp k W L

end Tower

/-- A finitely generated field is finite over the field generated by a transcendence basis. -/
theorem IsTranscendenceBasis.finiteDimensional_adjoin [Algebra.EssFiniteType k L] {z : σ → L}
    (hz : IsTranscendenceBasis k z) : FiniteDimensional (adjoin k (range z)) L :=
  have := hz.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp k (adjoin k (range z)) L
  Algebra.finite_of_essFiniteType_of_isAlgebraic

open Algebra.TensorProduct in
open scoped TensorProduct in
/-- The intermediate fields of a finitely generated field extension satisfy the ascending chain
condition. -/
instance [Algebra.EssFiniteType k L] : WellFoundedGT (IntermediateField k L) := by
  -- The ring `L ⊗ L` is noetherian. Attach to `E` the ideal of the `d a = a ⊗ 1 - 1 ⊗ a` with
  -- `a ∈ E`. It suffices to show that `E ≤ F` if this holds for their ideals.
  let d := includeLeftSubRight k L
  have := Algebra.EssFiniteType.isNoetherianRing L (L ⊗[k] L)
  refine StrictMono.wellFoundedGT (f := fun E ↦ Ideal.span (d '' E))
    (strictMono_of_le_iff_le fun E F ↦ ⟨fun le ↦ Ideal.span_mono (image_mono le), fun le ↦ ?_⟩)
  -- The field `F` consists of the `a` for which `d a` vanishes in `L ⊗[F] L`, as `L` is free over
  -- it.
  let π := mapOfCompatibleSMul F k k L L
  have : Module.Free F L := .of_divisionRing F L
  have zero_iff (a) : d a ∈ RingHom.ker π ↔ a ∈ F :=
    (Algebra.IsEffective.of_faithfullyFlat F L a).trans (by simp)
  have le_iff (S) : Ideal.span (d '' S) ≤ RingHom.ker π ↔ S ⊆ F := by
    simp only [Ideal.span_le, subset_def, forall_mem_image, SetLike.mem_coe, zero_iff]
  exact (le_iff E).1 (le.trans ((le_iff F).2 subset_rfl))

/-- A field that embeds in a finitely generated extension of `k` is finitely generated. -/
theorem Algebra.EssFiniteType.of_algHom {W : Type*} [Field W] [Algebra k W]
    (fg : EssFiniteType k L) (j : W →ₐ[k] L) : EssFiniteType k W := by
  -- By the chain condition finitely many of the fields `k(j a)`, `a ∈ T`, generate all of them. So
  -- `k(T)` and `W` have the same image.
  obtain ⟨T, eq⟩ := Finset.exists_sup_eq_iSup fun a : W ↦ k⟮j a⟯
  have same : IntermediateField.adjoin k (j '' T) = .adjoin k (j '' univ) := by
    simpa only [← biSup_adjoin_simple (j '' _), iSup_image, iSup_univ, T.sup_eq_iSup] using! eq
  refine .of_adjoin_eq_top T.finite_toSet (map_injective j ?_)
  rwa [← IntermediateField.adjoin_univ, adjoin_map, adjoin_map]

/-- The lower step `W / k` of a finitely generated tower `L / W / k` is finitely generated. -/
theorem Algebra.EssFiniteType.tower_bot (fg : EssFiniteType k L) (W : Type*) [Field W] [Algebra k W]
    [Algebra W L] [IsScalarTower k W L] : EssFiniteType k W :=
  fg.of_algHom (IsScalarTower.toAlgHom k W L)

/-! ### Injectivity and base change -/

/-- A homomorphism of `K`-algebras from a domain is injective if it takes a transcendence basis to
an algebraically independent family. -/
theorem IsTranscendenceBasis.injective_of_algebraicIndependent_comp {K A B ι : Type*} [Field K]
    [CommRing A] [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] {t : ι → A}
    (ht : IsTranscendenceBasis K t) {φ : A →ₐ[K] B} (hφ : AlgebraicIndependent K (φ ∘ t)) :
    Function.Injective φ := by
  -- It is injective on `K[t]`, over which `A` is algebraic.
  let P := Algebra.adjoin K (range t)
  algebraize [φ.toRingHom, (φ.comp P.val).toRingHom]
  have := ht.isAlgebraic
  have comp_eq : algebraMap P B ∘ ht.1.aevalEquiv = aeval (φ ∘ t) :=
    _root_.funext fun c ↦ comp_aeval_apply t φ c
  exact Algebra.IsAlgebraic.injective_tower_top A
    (.of_comp_right (comp_eq ▸ hφ) ht.1.aevalEquiv.surjective)

/-- A homomorphism of `K`-algebras from a domain of transcendence degree at most `n` is injective if
its image contains `n` algebraically independent elements. -/
theorem AlgHom.injective_of_algebraicIndependent {K A B ι : Type*} [Field K] [CommRing A]
    [IsDomain A] [CommRing B] [Algebra K A] [Algebra K B] [Fintype ι] (φ : A →ₐ[K] B) {y : ι → B}
    (hy : AlgebraicIndependent K y) (mem : ∀ i, y i ∈ Set.range φ)
    (le : Algebra.trdeg K A ≤ Fintype.card ι) : Function.Injective φ := by
  obtain ⟨t, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 mem)
  have basis : IsTranscendenceBasis K t :=
    (hy.of_comp φ).isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simpa using le)
  exact basis.injective_of_algebraicIndependent_comp hy

/-- Let `x` be a transcendence basis of `F / L` and `χ : F → B` a homomorphism over `L`. Every value
of `χ` is algebraic over each subalgebra `S` of `B` that contains the `χ (x i)`. -/
theorem IsTranscendenceBasis.isAlgebraic_apply {L F ι : Type*} [Field L] [Field F] [Algebra L F]
    {x : ι → F} {K B : Type*} [CommRing K] [CommRing B] [IsDomain B]
    [Algebra L K] [Algebra L B] [Algebra K B] [IsScalarTower L K B]
    (hx : IsTranscendenceBasis L x) (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ i, χ (x i) ∈ S)
    (f : F) : IsAlgebraic S (χ f) :=
  (hx.isAlgebraic.isAlgebraic f).algHom_of_forall_mem χ S (forall_mem_range.2 mem)

/-- Let `t` generate a field `E` between `k` and `L`, and let `t` and `y` together be a
transcendence basis of `L / k`. Then `t` is one of `E / k`, and `y` is one of `L / E`. -/
theorem IsTranscendenceBasis.of_sumElim {E : Type*} [Field E] [Algebra k E] [Algebra E L]
    [IsScalarTower k E L] {t : σ → E} {y : τ → L} (top : adjoin k (range t) = ⊤)
    (basis : IsTranscendenceBasis k (Sum.elim (algebraMap E L ∘ t) y)) :
    IsTranscendenceBasis k t ∧ IsTranscendenceBasis E y := by
  -- The `t` are independent, and the `y` are independent over `k[t]`, over which `E` is algebraic.
  let ι := IsScalarTower.toAlgHom k E L
  have swapped : AlgebraicIndependent k (Sum.elim y (ι ∘ t)) := by
    simpa [ι] using basis.1.comp _ (Equiv.sumComm τ σ).injective
  obtain ⟨base, fibre⟩ := AlgebraicIndependent.sumElim_iff.1 swapped
  have ht : IsTranscendenceBasis k t := (base.of_comp ι).isTranscendenceBasis_iff_isAlgebraic.2
    (Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top)
  have free : AlgebraicIndependent E y := fibre.of_forall_isAlgebraic
    (ht.isAlgebraic_apply ι _ fun l ↦ Algebra.subset_adjoin ⟨l, rfl⟩)
  -- The field `L` is algebraic over `E[y]`, which contains `t` and `y`.
  have mem : ∀ l, Sum.elim (ι ∘ t) y l ∈ Algebra.adjoin E (range y) :=
    Sum.rec (fun l ↦ algebraMap_mem _ (t l)) fun i ↦ Algebra.subset_adjoin ⟨i, rfl⟩
  exact ⟨ht, free.isTranscendenceBasis_iff_isAlgebraic.2 ⟨basis.isAlgebraic_apply (.id k L) _ mem⟩⟩

/-- Let `t` and `y` together be a transcendence basis of `L / k`. Then `t` is one of `k(t) / k`, and
`y` is one of `L / k(t)`. -/
theorem IsTranscendenceBasis.adjoin_of_sumElim {t : σ → L} {y : τ → L}
    (basis : IsTranscendenceBasis k (Sum.elim t y)) :
    IsTranscendenceBasis k (fun l ↦ (⟨t l, subset_adjoin k _ ⟨l, rfl⟩⟩ : adjoin k (range t))) ∧
      IsTranscendenceBasis (adjoin k (range t)) y :=
  basis.of_sumElim (adjoin_range_coord_eq_top k t)
