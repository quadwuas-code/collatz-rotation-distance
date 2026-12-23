import Lib.Field.Automorphism.Galois
import Lib.LinearAlgebra.Subspace.Avoidance

/-!
# Generators of a field extension

This file draws the consequences of knowing a set of generators of a field extension. Throughout,
`K / k` is a field extension and `S` a subset of `K`; that `K = k(S)` is written `adjoin k S = ⊤`.

If `K = k(S)`, then `K` is the field of fractions of every subalgebra that contains `S`
(`Subalgebra.isFractionRing_of_adjoin_eq_top`), and `K` is algebraic over a subalgebra as soon as
the elements of `S` are (`Subalgebra.isAlgebraic_of_adjoin_eq_top`). If `k[S]` is integrally
closed, it contains the elements of `k(S)` that are integral over it
(`IsIntegrallyClosed.mem_adjoin_of_isIntegral`). For an embedding `j` of `K`
in a field that contains `F`, the compositum `F(j K)` is generated over `F` by `j S`
(`IntermediateField.adjoin_range_comp_of_adjoin_eq_top`). A compositum of `m` fields of degree at
most `n` has degree at most `n ^ m` (`IntermediateField.finrank_iSup_le_pow`), and in characteristic
zero a finite extension has a primitive element that is a linear form in given generators
(`IntermediateField.exists_primitive_element_coeff_le_finrank`). These lemmas are used for
transcendence bases (`Lib.Field.Transcendence.Basis`), function fields (`Lib.Curve.FunctionField`)
and the degrees of splitting fields.
-/

open IntermediateField Set

/-! ### Generators and towers -/

/-- In a tower of fields `L / E / k`, an intermediate field `C` of `L / E` gives a tower
`L / C / k`: the map `k → L` is the composite of `k → C` and the inclusion of `C`. -/
instance IntermediateField.isScalarTower_of_isScalarTower {k E L : Type*} [Field k] [Field E]
    [Field L] [Algebra k E] [Algebra k L] [Algebra E L] [IsScalarTower k E L]
    (C : IntermediateField E L) : IsScalarTower k C L :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- A homomorphism of algebras with values in the image of an injective one factors through it. -/
theorem AlgHom.exists_comp_eq_of_forall_mem_range {R A B C : Type*} [CommRing R] [Ring A] [Ring B]
    [Ring C] [Algebra R A] [Algebra R B] [Algebra R C] {j : B →ₐ[R] C}
    (injective : Function.Injective j) (f : A →ₐ[R] C) (mem : ∀ a, f a ∈ j.range) :
    ∃ g : A →ₐ[R] B, ∀ a, j (g a) = f a :=
  let e := AlgEquiv.ofInjective j injective
  ⟨e.symm.toAlgHom.comp (f.codRestrict j.range mem),
    fun _ ↦ congrArg Subtype.val (e.apply_symm_apply _)⟩

/-- A homomorphism with values in the image of an injective homomorphism factors through it. -/
theorem RingHom.exists_comp_eq_of_forall_mem_range {A B C : Type*} [Ring A] [Ring B] [Ring C]
    {j : B →+* C} (injective : Function.Injective j) (f : A →+* C) (mem : ∀ a, ∃ b, j b = f a) :
    ∃ g : A →+* B, ∀ a, j (g a) = f a :=
  have ⟨g, hg⟩ := j.toIntAlgHom.exists_comp_eq_of_forall_mem_range injective f.toIntAlgHom mem
  ⟨g, hg⟩

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A subset generates an intermediate field `E`, regarded as a field in its own right, if and only
if it generates `E` inside `K`. -/
theorem IntermediateField.adjoin_eq_top_iff_image_val {E : IntermediateField k K} {S : Set E} :
    adjoin k S = ⊤ ↔ adjoin k (Subtype.val '' S) = E := by
  rw [← lift_inj, lift_adjoin, lift_top]

variable (k) in
/-- The field `k(S)`, regarded as a field in its own right, is generated over `k` by the elements of
`S`. -/
theorem IntermediateField.adjoin_preimage_val_eq_top (S : Set K) :
    adjoin k (Subtype.val ⁻¹' S : Set (adjoin k S)) = ⊤ := by
  rw [adjoin_eq_top_iff_image_val, image_preimage_eq_of_subset (by simp)]

/-- A field with finitely many generators is a finitely generated extension. -/
theorem Algebra.EssFiniteType.of_adjoin_eq_top {S : Set K} (finite : S.Finite)
    (top : IntermediateField.adjoin k S = ⊤) : EssFiniteType k K :=
  fg_top_iff.1 (top ▸ fg_adjoin_of_finite finite)

variable (k) in
/-- The coordinates of `x`, as elements of `k(x)`, generate it. -/
theorem IntermediateField.adjoin_range_coord_eq_top {τ : Type*} (x : τ → K) :
    adjoin k (range fun i ↦
      (⟨x i, subset_adjoin k _ (mem_range_self i)⟩ : adjoin k (range x))) = ⊤ := by
  rw [adjoin_eq_top_iff_image_val, ← range_comp]
  rfl

variable (k) in
/-- The field `k(s)` is generated over `k` by `s`, regarded as an element of `k(s)`. -/
theorem IntermediateField.adjoin_gen_eq_top (s : K) : k⟮AdjoinSimple.gen k s⟯ = ⊤ := by
  simp [adjoin_eq_top_iff_image_val]

/-- A basis of a field extension generates it. -/
theorem Module.Basis.adjoin_range_eq_top {ι : Type*} (b : Basis ι k K) : adjoin k (range b) = ⊤ :=
  top_unique fun a _ ↦ algebra_adjoin_le_adjoin k _ (Algebra.span_le_adjoin k _ (b.mem_span a))

/-- Let `K = k(s)`. A ring homomorphism on `K` that maps `k` and `s` into a subfield maps all of `K`
into that subfield. -/
theorem IntermediateField.map_mem_of_adjoin_eq_top {L : Type*} [Field L] {s : Set K}
    (top : adjoin k s = ⊤) (f : K →+* L) {S : Subfield L}
    (constants : ∀ c, f (algebraMap k K c) ∈ S) (generators : ∀ a ∈ s, f a ∈ S) (a : K) : f a ∈ S :=
  adjoin_le_subfield k s (K := S.comap f) (range_subset_iff.mpr constants) generators
    (top.ge mem_top)

/-- Two homomorphisms of fields over `k` that agree on generators of `K = k(s)` are equal. -/
theorem IntermediateField.algHom_ext_of_adjoin_eq_top {L : Type*} [Field L] [Algebra k L]
    {s : Set K} (top : adjoin k s = ⊤) {f g : K →ₐ[k] L} (agree : ∀ a ∈ s, f a = g a) : f = g :=
  AlgHom.ext <| map_mem_of_adjoin_eq_top top (.id K) (S := f.toRingHom.eqLocusField g) (by simp)
    agree

/-- An element and its inverse generate the same field. -/
theorem IntermediateField.adjoin_simple_inv (f : K) : k⟮f⁻¹⟯ = k⟮f⟯ :=
  eq_of_forall_ge_iff fun F ↦ by simp only [adjoin_simple_le_iff, inv_mem_iff]

/-- Subtracting a constant does not change the field that an element generates. -/
theorem IntermediateField.adjoin_simple_sub_algebraMap (f : K) (a : k) :
    k⟮f - algebraMap k K a⟯ = k⟮f⟯ := by
  rw [sub_eq_add_neg, ← map_neg, adjoin_simple_add_algebraMap]

/-- If `K` is algebraic over an intermediate field `E`, it is algebraic over every intermediate
field that contains `E`. -/
theorem IntermediateField.isAlgebraic_of_le {E F : IntermediateField k K} (le : E ≤ F)
    [Algebra.IsAlgebraic E K] : Algebra.IsAlgebraic F K :=
  ⟨fun a ↦ IsAlgebraic.tower_top_of_subalgebra_le (A := E.toSubalgebra) (B := F.toSubalgebra) le
    (Algebra.IsAlgebraic.isAlgebraic (R := E) a)⟩

/-! ### Degrees -/

section Degree

open Module

/-- The degree over `k` of an element of a finite subextension `E` is at most `[E : k]`. -/
theorem IntermediateField.natDegree_minpoly_le_finrank {E : IntermediateField k K}
    [FiniteDimensional k E] {a : K} (ha : a ∈ E) : (minpoly k a).natDegree ≤ finrank k E := by
  simpa only [minpoly_eq] using minpoly.natDegree_le (A := k) (⟨a, ha⟩ : E)

variable (k) in
/-- Finitely many algebraic numbers lie in a number field that contains a given one. -/
theorem NumberField.exists_intermediateField_subset [NumberField k] [Algebra.IsAlgebraic k K]
    {B : Set K} (finite : B.Finite) : ∃ E : IntermediateField k K, NumberField E ∧ B ⊆ E := by
  have := finite.to_subtype
  exact ⟨adjoin k B, .of_module_finite k _, subset_adjoin k B⟩

/-- The elements of an intermediate field of finite degree over `k` are algebraic over `k`. -/
theorem IntermediateField.isAlgebraic_of_finiteDimensional (E : IntermediateField k K)
    [FiniteDimensional k E] {a : K} (ha : a ∈ E) : IsAlgebraic k a :=
  (isAlgebraic_iff (x := ⟨a, ha⟩)).1 (.of_finite ..)

/-- A compositum of `m` fields of degree at most `n` has degree at most `n ^ m`. An infinite degree
counts as `0`, and then the bound is empty. -/
theorem IntermediateField.finrank_iSup_le_pow {ι : Type*} [Fintype ι]
    {F : ι → IntermediateField k K} {n : ℕ} (degree : ∀ i, finrank k (F i) ≤ n) :
    finrank k ↥(⨆ i, F i) ≤ n ^ Fintype.card ι := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.card_univ]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact IntermediateField.finrank_bot.le
  | cons i s hi ih => grw [Finset.sup_cons, Finset.card_cons, pow_succ', finrank_sup_le, ih, degree]

/-- The normal closure of an extension of degree `d` has degree at most `d ^ d`. -/
theorem IntermediateField.finrank_normalClosure_le (L : Type*) [Field L] [Algebra k L]
    [FiniteDimensional k K] : finrank k (normalClosure k K L) ≤ finrank k K ^ finrank k K := by
  -- It is the compositum of at most `d` conjugate fields.
  have conjugate (f : K →ₐ[k] L) : finrank k f.fieldRange ≤ finrank k K :=
    f.toLinearMap.finrank_range_le
  grw [normalClosure_def, finrank_iSup_le_pow conjugate, Fintype.card_eq_nat_card,
    card_algHom_le_finrank]
  exact finrank_pos

variable (k) in
/-- Let `K / F` be Galois and `F / k` finite. A family of `n` elements whose range is stable under
`Gal(K/F)` generates over `k` an extension of degree at most `[F : k] n ^ n`. -/
theorem IntermediateField.finrank_adjoin_range_le_mul_pow_self {F ι : Type*} [Field F] [Algebra F K]
    [IsGalois F K] [Algebra k F] [IsScalarTower k F K] [FiniteDimensional k F] [Fintype ι]
    {b : ι → K} (stable : ∀ (γ : Gal(K/F)) i, γ (b i) ∈ range b) :
    finrank k (adjoin k (range b)) ≤ finrank k F * Fintype.card ι ^ Fintype.card ι := by
  -- The family has at most `n ^ n` conjugates over `F`, and `k(b)` lies in `E = F(b)`.
  classical
  have mem (γ : Gal(K/F)) : γ • b ∈ Fintype.piFinset fun _ ↦ Finset.univ.image b := by
    simpa using stable γ
  obtain ⟨finite, relative_le⟩ := finrank_adjoin_le_card_of_forall_smul_mem F mem
  set E := adjoin F (range b)
  have : FiniteDimensional k (E.restrictScalars k) := .trans k F E
  calc finrank k (adjoin k (range b)) ≤ finrank k (E.restrictScalars k) :=
        finrank_le_of_le_right (adjoin_le_iff.2 (subset_adjoin F _))
    _ = finrank k F * finrank F E := (finrank_mul_finrank k F E).symm
    _ ≤ _ := by
        grw [relative_le, Fintype.card_piFinset, Finset.prod_const, Finset.card_image_le,
          Finset.card_univ]

/-- **Primitive element theorem**, with a bound. If the `x i` generate a finite extension `L / k` in
characteristic zero, then so does some `∑ c i * x i` with natural numbers `c i ≤ [L : k]`. -/
theorem IntermediateField.exists_primitive_element_coeff_le_finrank {ι : Type*} [CharZero k]
    [Fintype ι] {x : ι → K} {L : IntermediateField k K} [FiniteDimensional k L]
    (generates : adjoin k (range x) = L) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ finrank k L) ∧ k⟮∑ i, c i * x i⟯ = L := by
  -- Fix an embedding `φ` of `L`. For each other embedding `ψ`, the form
  -- `c ↦ (φ - ψ) (∑ c i * x i)` is nonzero. Avoid the zeros of these forms.
  classical
  subst generates
  set L := adjoin k (range x)
  let y (i) : L := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  let Ω := AlgebraicClosure k
  let φ : L →ₐ[k] Ω := IsAlgClosed.lift
  have few : (Finset.univ.erase φ).card ≤ finrank k L := by
    grw [Finset.card_erase_le, Finset.card_univ, AlgHom.card]
  have differ (ψ) (hψ : ψ ∈ Finset.univ.erase φ) : ∃ i, φ (y i) - ψ (y i) ≠ 0 := by
    by_contra! agree
    exact Finset.ne_of_mem_erase hψ <| adjoin_algHom_ext k fun _ ⟨i, eq⟩ ↦
      eq ▸ (sub_eq_zero.1 (agree i)).symm
  obtain ⟨c, le, avoids⟩ := Finset.exists_nat_sum_mul_ne_zero _ _ differ
  have separates (ψ : L →ₐ[k] Ω) (agree : φ (∑ i, c i * y i) = ψ (∑ i, c i * y i)) : φ = ψ := by
    by_contra ne
    exact avoids ψ (by simpa using Ne.symm ne) (by simpa [mul_sub, sub_eq_zero] using agree)
  have primitive : k⟮∑ i, c i * y i⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval k Ω
    (fun _ ↦ IsAlgClosed.splits _) _ φ).2 separates
  exact ⟨c, fun i ↦ (le i).trans few,
    by simpa [y] using adjoin_eq_top_iff_image_val.1 primitive⟩

end Degree

/-! ### Fields of fractions -/

section FractionRing

variable {O : Type*} [CommRing O] [Algebra O k] [IsFractionRing O k] [Algebra O K]
  [IsScalarTower O k K] {S : Set K}

variable (O) in
/-- Let `K = k(S)`, and let `O` be a ring with field of fractions `k` (for instance `k` itself).
Then `K` is the field of fractions of every `O`-algebra `A` embedded in `K` whose image contains
`S`. -/
theorem IsFractionRing.of_adjoin_eq_top {A : Type*} [CommRing A] [Algebra O A] [Algebra A K]
    [IsScalarTower O A K] [FaithfulSMul A K] (top : adjoin k S = ⊤)
    (subset : S ⊆ range (algebraMap A K)) : IsFractionRing A K := by
  -- The subfield `E` generated by `A` contains `O`, hence `k`, hence all of `K`.
  let E := Subfield.closure ((algebraMap A K).range : Set K)
  have base (a : O) : algebraMap O K a ∈ E :=
    Subfield.subset_closure ⟨_, (IsScalarTower.algebraMap_apply ..).symm⟩
  have constants (c : k) : algebraMap k K c ∈ E := by
    obtain ⟨a, b, -, rfl⟩ := div_surjective (A := O) c
    simpa [← IsScalarTower.algebraMap_apply] using div_mem (base a) (base b)
  have mem (z) : z ∈ E :=
    map_mem_of_adjoin_eq_top top (.id K) constants (subset.trans Subfield.subset_closure) z
  -- The elements of `E` are the quotients of elements of `A`.
  exact .of_field A K
    (by simpa [E, Subfield.mem_closure_iff, -RingHom.coe_range, eq_comm] using mem)

/-- Let `O` be a ring with field of fractions `k` (for instance `k` itself). The field `K = k(S)` is
the field of fractions of every `O`-subalgebra that contains `S`. -/
theorem Subalgebra.isFractionRing_of_adjoin_eq_top {R : Subalgebra O K} (top : adjoin k S = ⊤)
    (subset : S ⊆ R) : IsFractionRing R K :=
  .of_adjoin_eq_top O top fun a ha ↦ ⟨⟨a, subset ha⟩, rfl⟩

/-- The inclusion of `O[S]` in `k(S)`. -/
local instance : Algebra (Algebra.adjoin O S) (adjoin k S) :=
  (Subalgebra.inclusion (T := (adjoin k S).toSubalgebra.restrictScalars O)
    (Algebra.adjoin_le (subset_adjoin k S))).toAlgebra

local instance : IsScalarTower (Algebra.adjoin O S) (adjoin k S) K := .of_algebraMap_eq' rfl

/-- The field `k(S)` is a field of fractions of `O[S]`. -/
local instance : IsFractionRing (Algebra.adjoin O S) (adjoin k S) :=
  have : IsScalarTower O (Algebra.adjoin O S) (adjoin k S) := .of_algebraMap_eq' rfl
  have := FaithfulSMul.tower_bot (Algebra.adjoin O S) (adjoin k S) K
  .of_adjoin_eq_top O (adjoin_preimage_val_eq_top k S)
    fun a ha ↦ ⟨⟨a, Algebra.subset_adjoin ha⟩, rfl⟩

/-- Let `O` be a ring with field of fractions `k` (for instance `k` itself). If `O[S]` is integrally
closed, it contains the elements of `k(S)` that are integral over it. -/
theorem IsIntegrallyClosed.mem_adjoin_of_isIntegral
    (normal : IsIntegrallyClosed (Algebra.adjoin O S)) {y : K} (mem : y ∈ adjoin k S)
    (integral : IsIntegral (Algebra.adjoin O S) y) : y ∈ Algebra.adjoin O S := by
  lift y to adjoin k S using mem
  obtain ⟨a, rfl⟩ := algebraMap_eq_of_integral ((isIntegral_algebraMap_iff (x := y)).1 integral)
  exact a.2

/-- Let `O` be a ring with field of fractions `k`, and let `x` be algebraically independent over
`k`. If the polynomial ring over `O` is integrally closed, then an element of `k(x)` that is
integral over `O[x]` is a polynomial in `x` over `O`. -/
theorem AlgebraicIndependent.exists_aeval_eq_of_isIntegral {ι : Type*} {x : ι → K} {a : K}
    [IsIntegrallyClosed (MvPolynomial ι O)] (independent : AlgebraicIndependent k x)
    (integral : IsIntegral (Algebra.adjoin O (range x)) a) (mem : a ∈ adjoin k (range x)) :
    ∃ P : MvPolynomial ι O, MvPolynomial.aeval x P = a := by
  -- The ring `O[x]` is a polynomial ring, so integrally closed.
  have normal : IsIntegrallyClosed (Algebra.adjoin O (range x)) := .of_equiv
    (independent.restrictScalars (IsFractionRing.injective O k)).aevalEquiv.toRingEquiv
  exact (Algebra.adjoin_range_eq_range_aeval O x).le (normal.mem_adjoin_of_isIntegral mem integral)

variable (k) in
/-- **Finiteness of the normalisation.** Let `O` be a noetherian ring with field of fractions `k`,
and let `S` be finite. If `O[S]` is integrally closed, then its integral closure in a finite
separable extension `K` of `k(S)` is of finite type over `O`. -/
theorem Algebra.finiteType_integralClosure_adjoin [IsNoetherianRing O] [Finite S]
    [IsIntegrallyClosed (adjoin O S)] [FiniteDimensional (IntermediateField.adjoin k S) K]
    [Algebra.IsSeparable (IntermediateField.adjoin k S) K] :
    FiniteType O (integralClosure (adjoin O S) K) := by
  -- The noetherian ring `A = O[S]` has the field of fractions `k(S)`, so the closure is finite over
  -- `A`.
  let A := adjoin O S
  have := FiniteType.isNoetherianRing O A
  have := IsScalarTower.subalgebra' A K K (integralClosure A K)
  have finite : Module.Finite A (integralClosure A K) :=
    IsIntegralClosure.finite A (IntermediateField.adjoin k S) K _
  exact .trans (S := A) inferInstance finite.finiteType

open MvPolynomial in
/-- An element of `k(x)` is a quotient of polynomials in `x`, with a nonzero denominator. -/
theorem IntermediateField.exists_aeval_ne_zero_eq_div {ι : Type*} {x : ι → K} {a : K}
    (ha : a ∈ adjoin k (range x)) :
    ∃ p q : MvPolynomial ι k, aeval x q ≠ 0 ∧ a = aeval x p / aeval x q := by
  obtain ⟨p, q, eq⟩ := (mem_adjoin_range_iff k x a).1 ha
  by_cases zero : aeval x q = 0
  · exact ⟨0, 1, by simp, by simp [eq, zero]⟩
  · exact ⟨p, q, zero, eq⟩

open scoped algebraAdjoinAdjoin in
/-- Finitely many members of `k(S)` have a common denominator in `k[S]`. -/
theorem IntermediateField.exists_mul_mem_algebraAdjoin {T : Set (adjoin k S)} (finite : T.Finite) :
    ∃ θ ∈ Algebra.adjoin k S, θ ≠ 0 ∧ ∀ s ∈ T, θ * s ∈ Algebra.adjoin k S := by
  obtain ⟨⟨θ, ne⟩, cleared⟩ := IsLocalization.exist_integer_multiples_of_finset
    (nonZeroDivisors (Algebra.adjoin k S)) finite.toFinset
  refine ⟨θ, θ.2, by simpa using ne, fun s hs ↦ ?_⟩
  obtain ⟨b, eq⟩ := cleared s (finite.mem_toFinset.2 hs)
  exact mem_of_eq_of_mem congr(($eq.symm : K)) b.2

end FractionRing

/-! ### The compositum with a copy of a field -/

section Compositum

variable {F L : Type*} [Field F] [Field L] [Algebra k F] [Algebra k L] [Algebra F L]
  [IsScalarTower k F L] {j : K →ₐ[k] L}

/-- The compositum of `F` and the image of `k(S)` is generated over `F` by `j S`. -/
theorem IntermediateField.adjoin_image_adjoin (j : K →ₐ[k] L) (S : Set K) :
    adjoin F (j '' adjoin k S) = adjoin F (j '' S) := by
  rw [← coe_map, adjoin_map, adjoin_adjoin_right]

/-- The images of `S` and of its span over `k` have the same span over `F`. -/
theorem Submodule.span_image_span (j : K →ₐ[k] L) (S : Set K) :
    span F (j '' span k S) = span F (j '' S) := by
  rw [← j.coe_toLinearMap, ← map_coe, map_span, span_span_of_tower]

/-- If `S` generates `K` over `k`, then `j S` generates the compositum `F(j K)` over `F`. -/
theorem IntermediateField.adjoin_image_of_adjoin_eq_top (j : K →ₐ[k] L) {S : Set K}
    (top : adjoin k S = ⊤) : adjoin F (j '' S) = adjoin F (range j) := by
  rw [← adjoin_image_adjoin, top, coe_top, image_univ]

/-- If a family `x` generates `K` over `k`, then `j ∘ x` generates the compositum `F(j K)` over
`F`. -/
theorem IntermediateField.adjoin_range_comp_of_adjoin_eq_top {ι : Type*} (j : K →ₐ[k] L) {x : ι → K}
    (hx : adjoin k (range x) = ⊤) : adjoin F (range (j ∘ x)) = adjoin F (range j) := by
  rw [range_comp, adjoin_image_of_adjoin_eq_top j hx]

/-- The compositum of `F` and a finitely generated field is finitely generated over `F`. -/
theorem Algebra.EssFiniteType.of_adjoin_range_eq_top (fg : EssFiniteType k K)
    (top : IntermediateField.adjoin F (range j) = ⊤) : EssFiniteType F L :=
  have ⟨T, hT⟩ := fg_top k K
  .of_adjoin_eq_top (T.finite_toSet.image j) ((adjoin_image_of_adjoin_eq_top j hT).trans top)

/-- An embedding `j` of `K` restricts to an embedding `j'` into the compositum `E = F(j K)`, and the
image of `j'` generates `E` over `F`. -/
theorem IntermediateField.exists_algHom_of_adjoin_range_eq {E : IntermediateField F L}
    (hE : adjoin F (range j) = E) :
    ∃ j' : K →ₐ[k] E, adjoin F (range j') = ⊤ ∧ ∀ a, (j' a : L) = j a := by
  refine ⟨j.codRestrict (E.toSubalgebra.restrictScalars k) fun a ↦
    hE.le (subset_adjoin F _ ⟨a, rfl⟩), ?_, fun _ ↦ rfl⟩
  rw [adjoin_eq_top_iff_image_val, ← range_comp]
  exact hE

end Compositum

/-- If `K = k(S)` and `L = K(T)`, then `L = k(S ∪ T)`. -/
theorem IntermediateField.adjoin_image_union_eq_top {L : Type*} [Field L] [Algebra K L]
    [Algebra k L] [IsScalarTower k K L] {S : Set K} {T : Set L} (hS : adjoin k S = ⊤)
    (hT : adjoin K T = ⊤) : adjoin k (algebraMap K L '' S ∪ T) = ⊤ := by
  -- We have `k(S ∪ T) = k(K ∪ T)`, and already `K ∪ T` generates the field `L`.
  have base : adjoin k (algebraMap K L '' S) = adjoin k (range (algebraMap K L)) :=
    adjoin_image_of_adjoin_eq_top (IsScalarTower.toAlgHom k K L) hS
  rw [adjoin_union, base, ← adjoin_union]
  exact top_unique fun _ _ ↦ Subfield.closure_mono subset_union_right (hT.ge mem_top)

/-- If `K` generates `L` over `F`, then `F` generates `L` over `K`. -/
theorem IntermediateField.adjoin_range_algebraMap_comm {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Algebra K L] (gen : adjoin F (range (algebraMap K L)) = ⊤) :
    adjoin K (range (algebraMap F L)) = ⊤ :=
  toSubfield_injective <| by simpa [adjoin_toSubfield, union_comm] using congr($(gen).toSubfield)

/-! ### Algebraic elements -/

/-- The elements of a subring, subalgebra or subfield are algebraic over it. -/
theorem IsAlgebraic.of_mem {A σ : Type*} [CommRing A] [Nontrivial A] [SetLike σ A]
    [SubringClass σ A] {S : σ} {a : A} (ha : a ∈ S) : IsAlgebraic S a :=
  isAlgebraic_algebraMap (⟨a, ha⟩ : S)

/-- Transitivity of algebraicity: an element of a domain that is algebraic over `R[Y]` is algebraic
over a domain `F` if all elements of `R` and of `Y` are. -/
theorem IsAlgebraic.of_isAlgebraic_adjoin {R F A : Type*} [CommRing R] [CommRing F] [IsDomain F]
    [CommRing A] [IsDomain A] [Algebra R A] [Algebra F A] {a : A} {Y : Set A}
    (ha : IsAlgebraic (Algebra.adjoin R Y) a) (hR : ∀ r : R, IsAlgebraic F (algebraMap R A r))
    (hY : ∀ y ∈ Y, IsAlgebraic F y) : IsAlgebraic F a := by
  -- The elements that are algebraic over `F` form a ring `E`, which contains `R[Y]`.
  let E := Subalgebra.algebraicClosure F A
  let E' : Subalgebra R A := { E with algebraMap_mem' := hR }
  have over_E : IsAlgebraic E a := ha.tower_top_of_subalgebra_le (B := E') (Algebra.adjoin_le hY)
  exact over_E.restrictScalars F

section Field

variable {s : Set K} {a : K}

variable (k) in
/-- The generators of a field are algebraic over it. -/
theorem IntermediateField.isAlgebraic_adjoin_of_mem (ha : a ∈ s) : IsAlgebraic (adjoin k s) a :=
  .of_mem (subset_adjoin k s ha)

/-- An element that is algebraic over `k(s)` is algebraic over a domain `E` between `k` and `K` if
all elements of `s` are. -/
theorem IsAlgebraic.of_intermediateField_adjoin {E : Type*} [CommRing E] [IsDomain E] [Algebra k E]
    [Algebra E K] [IsScalarTower k E K] (ha : IsAlgebraic (adjoin k s) a)
    (hs : ∀ b ∈ s, IsAlgebraic E b) : IsAlgebraic E a :=
  (isAlgebraic_adjoin_iff.1 ha).of_isAlgebraic_adjoin
    (fun c ↦ (isAlgebraic_algebraMap c).extendScalars (algebraMap k E).injective) hs

/-- The field `K = k(s)` is algebraic over the ring `k[s]`. -/
theorem Algebra.isAlgebraic_adjoin_of_adjoin_eq_top (top : IntermediateField.adjoin k s = ⊤) :
    Algebra.IsAlgebraic (adjoin k s) K :=
  isAlgebraic_adjoin_iff_top.1 ⟨fun _ ↦ .of_mem (top.ge mem_top)⟩

/-- The field `K = k(s)` is algebraic over a subalgebra `B` if all elements of `s` are. -/
theorem Subalgebra.isAlgebraic_of_adjoin_eq_top (B : Subalgebra k K)
    (gen : IntermediateField.adjoin k s = ⊤) (alg : ∀ a ∈ s, _root_.IsAlgebraic B a) :
    Algebra.IsAlgebraic B K :=
  ⟨fun _ ↦ (IsAlgebraic.of_mem (gen.ge mem_top)).of_intermediateField_adjoin alg⟩

end Field

/-- Let `a` in a field `F` be algebraic over `L[s]`, let `B` be a nonzero algebra over an
`L`-algebra `K`, and let `χ : F → B` be a homomorphism over `L`. Then `χ a` is algebraic over every
`K`-subalgebra of `B` that contains the image of `s`. -/
theorem IsAlgebraic.algHom_of_forall_mem {L F K B : Type*} [Field L] [Field F] [Algebra L F]
    [CommRing K] [CommRing B] [Nontrivial B] [Algebra L K] [Algebra L B] [Algebra K B]
    [IsScalarTower L K B] {s : Set F} {a : F} (ha : IsAlgebraic (Algebra.adjoin L s) a)
    (χ : F →ₐ[L] B) (S : Subalgebra K B) (mem : ∀ b ∈ s, χ b ∈ S) : IsAlgebraic S (χ a) :=
  -- The map `χ` embeds `L[s]` in `S`.
  have le : Algebra.adjoin L s ≤ (S.restrictScalars L).comap χ := Algebra.adjoin_le mem
  ha.ringHom_of_comp_eq (χ.toRingHom.restrict _ S le) χ.toRingHom
    (fun _ _ eq ↦ Subtype.ext (χ.injective congr($eq))) rfl

/-- Let `S` be a domain over `K` in which `R` embeds. If `K` is algebraic over `R`, an element of
`S` that is algebraic over `K[s]` is algebraic over `R[s]`. -/
theorem IsAlgebraic.adjoin_restrictScalars (R : Type*) {K S : Type*} [CommRing R] [CommRing K]
    [CommRing S] [IsDomain S] [Algebra R K] [Algebra K S] [Algebra R S] [IsScalarTower R K S]
    [FaithfulSMul R S] [Algebra.IsAlgebraic R K] {s : Set S} {x : S}
    (hx : IsAlgebraic (Algebra.adjoin K s) x) : IsAlgebraic (Algebra.adjoin R s) x := by
  -- By transitivity it is enough that the members of `s` and of `K` are algebraic over `R[s]`.
  refine hx.of_isAlgebraic_adjoin (fun a ↦ ?_) fun _ hy ↦ .of_mem (Algebra.subset_adjoin hy)
  have over_R : IsAlgebraic R (algebraMap K S a) := (Algebra.IsAlgebraic.isAlgebraic a).algebraMap
  have := FaithfulSMul.tower_bot R (Algebra.adjoin R s) S
  exact over_R.extendScalars (FaithfulSMul.algebraMap_injective R _)
