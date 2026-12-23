import Lib.Field.Adjoin

/-!
# The exchange law for algebraically independent families

This file states the exchange law, in the form that compares sizes, and the choice of transcendence
bases for indexed families in a domain `A` over a ring `R`, where Mathlib's matroid of algebraic
independence speaks of subsets.

If `R → A` is injective, every family is algebraic over an algebraically independent subfamily
(`exists_algebraicIndependent_restrict`). If an independent family is algebraic over `R[w]`, then
`w` has an independent subfamily with the same index set (Steinitz exchange,
`AlgebraicIndependent.exists_comp_of_isAlgebraic`). Both follow from the properties of bases in that
matroid. So a generic point of affine space, scaled by an indeterminate, is generic in the cone
(`AlgebraicIndependent.X_mul_C`). Further, the transcendence degree of an uncountable algebraically
closed field over a countable subring is its cardinality, and generators of a domain over a subring
contain a transcendence basis. These facts are used for the dimension of a point, for generic points
and for automorphisms of `ℂ`.

Reference: Steinitz, Algebraische Theorie der Körper, 1910.
-/

open Cardinal Set

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- An extension of fields is injective. The general search for this instance is slow on subfields
and on residue fields. -/
instance {k l : Type*} [Field k] [Field l] [Algebra k l] : FaithfulSMul k l := inferInstance

/-! ### Bases of a family and the exchange law -/

variable (R) in
/-- Every family in a domain that contains `R` has an algebraically independent subfamily over which
it is algebraic. -/
theorem exists_algebraicIndependent_restrict [IsDomain A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      ∀ i, IsAlgebraic (Algebra.adjoin R (range fun i : T ↦ x i)) (x i) := by
  obtain ⟨t, basis⟩ := (AlgebraicIndependent.matroid R A).exists_isBasis (range x) (subset_univ _)
  obtain ⟨independent, subset, algebraic⟩ := AlgebraicIndependent.matroid_isBasis_iff.1 basis
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  rw [forall_mem_range, image_eq_range] at algebraic
  exact ⟨T, (algebraicIndependent_image injOn).2 independent, algebraic⟩

namespace AlgebraicIndependent

variable [IsDomain A] {x : ι → A}

/-- **Steinitz exchange**, in the form that compares sizes. If every member of an algebraically
independent family `x` is algebraic over `R[w]`, then `w` has an algebraically independent subfamily
with the same index set as `x`. -/
theorem exists_comp_of_isAlgebraic (hx : AlgebraicIndependent R x) {w : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range w)) (x i)) :
    ∃ f : ι → κ, AlgebraicIndependent R (w ∘ f) := by
  -- A maximal independent subset `t` of `w` is a basis of the algebraic closure of `R[w]`.
  have := (faithfulSMul_iff_algebraMap_injective R A).2 hx.algebraMap_injective
  have := (algebraMap R A).domain_nontrivial
  let M := matroid R A
  obtain ⟨t, ht⟩ := M.exists_isBasis (range w) (subset_univ _)
  have indep : M.Indep (range x) := hx.to_subtype_range
  have spanned : range x ⊆ M.closure (range w) :=
    (range_subset_iff.2 alg).trans matroid_closure_eq.ge
  obtain ⟨e⟩ : Nonempty (range x ↪ t) :=
    indep.cardinalMk_le_isBasis ht.isBasis_closure_right spanned
  let g : ι ↪ t := (Equiv.ofInjective x hx.injective).toEmbedding.trans e
  choose f hf using fun i ↦ ht.subset (g i).2
  exact ⟨f, by simpa [Function.comp_def, hf] using AlgebraicIndependent.comp ht.indep g g.injective⟩

/-- If `n` algebraically independent elements are algebraic over `R[y]` for a family `y` of at most
`n` elements, then `y` is algebraically independent. -/
theorem of_isAlgebraic_of_card_le [Finite κ] (hx : AlgebraicIndependent R x) {y : κ → A}
    (alg : ∀ i, IsAlgebraic (Algebra.adjoin R (range y)) (x i)) (card : Nat.card κ ≤ Nat.card ι) :
    AlgebraicIndependent R y := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨f, hf⟩ := hx.exists_comp_of_isAlgebraic alg
  have bijective : f.Bijective := hf.injective.of_comp.bijective_of_nat_card_le card
  exact (algebraicIndependent_equiv (.ofBijective f bijective)).1 hf

open Polynomial in
/-- If `x₁, …, xₙ` are algebraically independent, so are `X, X x₁, …, X xₙ` for an indeterminate
`X`: a generic point of affine space, scaled by `X`, is generic in the cone over that space. -/
theorem X_mul_C {n : ℕ} {x : Fin (n + 1) → A} (independent : AlgebraicIndependent R (Fin.tail x))
    (one : x 0 = 1) : AlgebraicIndependent R fun i ↦ X * C (x i) := by
  -- The indeterminate and the `x i` are independent, and they are fractions of the `X * x i`.
  let B := Algebra.adjoin R (range fun i ↦ X * C (x i))
  have mem (i) : IsAlgebraic B (X * C (x i)) := .of_mem (Algebra.subset_adjoin ⟨i, rfl⟩)
  have first : IsAlgebraic B (X : A[X]) := by simpa [one] using mem 0
  have indeterminate : AlgebraicIndependent A fun _ : Unit ↦ (X : A[X]) := by
    simpa using transcendental_X A
  exact (independent.sumElim_comp indeterminate).of_isAlgebraic_of_card_le
    (Sum.rec (fun _ ↦ first) fun i ↦ .of_mul (by simp) first (mem i.succ)) (by simp [add_comm])

end AlgebraicIndependent

/-! ### Independent families of a given length -/

/-- For every natural number `n` that is at most the transcendence degree, there are `n`
algebraically independent elements. -/
theorem Algebra.exists_algebraicIndependent_of_le_trdeg [IsDomain A] [FaithfulSMul R A] {n : ℕ}
    (le : n ≤ Algebra.trdeg R A) : ∃ x : Fin n → A, AlgebraicIndependent R x := by
  have := (algebraMap R A).domain_nontrivial
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis R A
  obtain ⟨f⟩ : Nonempty (Fin n ↪ s) := by
    simpa [← Cardinal.lift_mk_le', hs.cardinalMk_eq_trdeg] using le
  exact ⟨_, hs.1.comp f f.injective⟩

/-- If any `n + 1` elements of a field `k` are algebraically dependent, then `k` has a transcendence
degree at most `n`. -/
theorem IntermediateField.trdeg_le_of_forall_not_algebraicIndependent {F K : Type*} [Field F]
    [Field K] [Algebra F K] {k : IntermediateField F K} {n : ℕ}
    (dependent : ∀ f : Fin (n + 1) → K, (∀ i, f i ∈ k) → ¬AlgebraicIndependent F f) :
    Algebra.trdeg F k ≤ n := by
  by_contra! lt
  obtain ⟨f, free⟩ := Algebra.exists_algebraicIndependent_of_le_trdeg (n := n + 1)
    (by simpa using Cardinal.add_one_le_of_lt lt)
  exact dependent _ (fun i ↦ (f i).2) (free.map' (f := k.val) Subtype.val_injective)

/-! ### Extensions of countable rings -/

variable (R A) in
/-- A domain that is algebraic over a countable one is countable. -/
theorem Algebra.IsAlgebraic.countable [IsDomain R] [IsDomain A] [Module.IsTorsionFree R A]
    [Countable R] [Algebra.IsAlgebraic R A] : Countable A :=
  countable_univ_iff.1 <| (Algebraic.countable R A).mono fun a _ ↦ Algebra.IsAlgebraic.isAlgebraic a

section AlgebraicClosure

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

instance [Countable F] : Countable (algebraicClosure F E) := Algebra.IsAlgebraic.countable F _

instance [IsAlgClosed E] : IsAlgClosed (algebraicClosure F E) := IsAlgClosure.isAlgClosed F

end AlgebraicClosure

/-- Over a countable subring, the transcendence degree of an uncountable algebraically closed field
is its cardinality. -/
theorem Algebra.trdeg_eq_cardinalMk_of_uncountable (R L : Type*) [CommRing R] [Countable R]
    [Field L] [IsAlgClosed L] [Uncountable L] [Algebra R L] [FaithfulSMul R L] :
    trdeg R L = #L := by
  have := (algebraMap R L).domain_nontrivial
  obtain ⟨s, basis⟩ := exists_isTranscendenceBasis R L
  simpa [basis.cardinalMk_eq_trdeg, eq_comm] using
    IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt _ basis mk_le_aleph0
      aleph0_lt_mk

/-- An uncountable algebraically closed field has infinite transcendence degree over a countable
subfield. -/
theorem Algebra.aleph0_le_trdeg_of_uncountable (k L : Type*) [Field k] [Countable k] [Field L]
    [IsAlgClosed L] [Algebra k L] [Uncountable L] : ℵ₀ ≤ trdeg k L :=
  aleph0_lt_mk.le.trans_eq (trdeg_eq_cardinalMk_of_uncountable k L).symm

/-! ### Transcendence bases within a family -/

section Selection

variable {k : Type*} [Field k] [IsDomain A] [Algebra k A] {x : ι → A}

variable (R x) in
/-- If a domain that contains `R` is algebraic over `R[x]`, then a subfamily of `x` is a
transcendence basis. -/
theorem exists_isTranscendenceBasis_restrict [FaithfulSMul R A]
    [Algebra.IsAlgebraic (Algebra.adjoin R (range x)) A] :
    ∃ T : Set ι, IsTranscendenceBasis R fun i : T ↦ x i := by
  obtain ⟨t, subset, basis⟩ := exists_isTranscendenceBasis_subset (R := R) (range x)
  obtain ⟨T, rfl, injOn⟩ := exists_image_eq_injOn_of_subset_range subset
  exact ⟨T, (isTranscendenceBasis_image injOn).2 basis⟩

/-- If a domain is algebraic over `k[x]`, then a subfamily of `x` with the same index set as a given
transcendence basis `z` is a transcendence basis. -/
theorem IsTranscendenceBasis.exists_comp_of_isAlgebraic {z : κ → A} (hz : IsTranscendenceBasis k z)
    (algebraic : Algebra.IsAlgebraic (Algebra.adjoin k (range x)) A) :
    ∃ T : κ → ι, IsTranscendenceBasis k (x ∘ T) := by
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k x
  obtain ⟨e⟩ : Nonempty (κ ≃ T) := lift_mk_eq'.1 (hz.lift_cardinalMk_eq basis)
  exact ⟨fun i ↦ e i, basis.comp_equiv e⟩

/-- The transcendence degree of the ring generated by a family `x` in a domain that contains `R` is
the size of an algebraically independent subfamily. -/
theorem exists_algebraicIndependent_mk_eq_trdeg (R) {A ι : Type} [CommRing R] [CommRing A]
    [IsDomain A] [Algebra R A] [FaithfulSMul R A] (x : ι → A) :
    ∃ T : Set ι, AlgebraicIndependent R (fun i : T ↦ x i) ∧
      #T = Algebra.trdeg R (Algebra.adjoin R (range x)) := by
  -- The family `r` of the `x i` in the ring `S` generates it, so it contains a transcendence basis.
  let S := Algebra.adjoin R (range x)
  let r (i) : S := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have generate : ⊤ ≤ Algebra.adjoin R (range r) := Algebra.adjoin_adjoin_coe_preimage.ge.trans
    (Algebra.adjoin_mono fun _ ⟨a, eq⟩ ↦ ⟨a, Subtype.ext eq⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin R (range r)) S := ⟨fun _ ↦ .of_mem (generate trivial)⟩
  have := (algebraMap R A).domain_nontrivial
  have : FaithfulSMul R S := .tower_bot R S A
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict R r
  exact ⟨T, basis.1.map' (f := S.val) Subtype.val_injective, basis.cardinalMk_eq_trdeg⟩

end Selection

/-! ### Change of the field of constants -/

/-- The tower law for a ring `A` over `k` that embeds by `f` in `L`, where `k ⊆ W ⊆ L` are fields:
the transcendence degree of `A` is at most that of its image over `W` plus that of `W`. -/
theorem AlgHom.trdeg_le_trdeg_adjoin_add {k A L : Type} (W : Type) [Field k] [Field W] [Field L]
    [CommRing A] [Algebra k A] [Algebra k W] [Algebra W L] [Algebra k L] [IsScalarTower k W L]
    {f : A →ₐ[k] L} (injective : Function.Injective f) :
    Algebra.trdeg k A ≤ Algebra.trdeg W (Algebra.adjoin W (range f)) + Algebra.trdeg k W := by
  let T := (Algebra.adjoin W (range f)).restrictScalars k
  rw [add_comm, trdeg_add_eq]
  exact trdeg_le_of_injective (f.codRestrict T fun a ↦ Algebra.subset_adjoin ⟨a, rfl⟩)
    (.of_comp (f := Subtype.val) injective)

variable {k W L : Type*} [Field k] [Field W] [Field L] [Algebra k W] [Algebra k L] [Algebra W L]
  [IsScalarTower k W L]

/-- Let `k ⊆ W ⊆ L` be fields and `z` a pair of elements of `L`. Suppose that a polynomial over `k`
takes at `z` a value in `W` that is transcendental over `k`, and that one coordinate of `z` is
transcendental over `W`. Then the two coordinates are algebraically independent over `k`. -/
theorem Transcendental.algebraicIndependent_of_aeval_eq {r : W} (hr : Transcendental k r)
    {f : MvPolynomial (Fin 2) k} {z : Fin 2 → L} (eq : f.aeval z = algebraMap W L r) {l : Fin 2}
    (hz : Transcendental W (z l)) : AlgebraicIndependent k z := by
  -- The coordinate and the value are independent, and both lie in `k[z]`.
  have independent : AlgebraicIndependent k (Sum.elim ![z l] (algebraMap W L ∘ ![r])) :=
    .sumElim_comp (by simpa) (by simpa)
  have mem : ∀ i, Sum.elim ![z l] (algebraMap W L ∘ ![r]) i ∈ Algebra.adjoin k (range z) := by
    simpa [← eq, Algebra.adjoin_range_eq_range_aeval] using ⟨.X l, by simp⟩
  exact independent.of_isAlgebraic_of_card_le (fun i ↦ .of_mem (mem i)) (by simp)

/-- Let `k ⊆ W ⊆ L` be fields and `u` a family in `L` that is algebraically independent over `W`. An
element of `W` that is algebraic over `k[u]` is algebraic over `k`. -/
theorem AlgebraicIndependent.isAlgebraic_of_isAlgebraic_adjoin_range {u : ι → L}
    (hu : AlgebraicIndependent W u) {a : W}
    (algebraic : IsAlgebraic (Algebra.adjoin k (range u)) (algebraMap W L a)) :
    IsAlgebraic k a := by
  -- Otherwise `u` and `a` together are algebraically independent over `k`.
  by_contra transcendental
  have larger : AlgebraicIndependent k (Sum.elim u fun _ : Unit ↦ algebraMap W L a) :=
    .sumElim_comp (algebraicIndependent_unique_type_iff.2 transcendental) hu
  refine larger.transcendental_adjoin (s := range .inl) (i := .inr ()) (by simp) ?_
  rwa [← range_comp]

open MvPolynomial in
/-- Let `k ⊆ W ⊆ L` be fields and `u` a family in `L` that is algebraically independent over `W`.
Then `W ∩ k(u) = k`. -/
theorem AlgebraicIndependent.mem_range_of_mem_adjoin_range {u : ι → L}
    (hu : AlgebraicIndependent W u) {a : W}
    (mem : algebraMap W L a ∈ IntermediateField.adjoin k (range u)) :
    a ∈ range (algebraMap k W) := by
  -- If `a = P(u) / Q(u)`, then `P = a Q` over `W`, so `a` is a quotient of two coefficients.
  obtain ⟨P, Q, ne, eq⟩ := IntermediateField.exists_aeval_ne_zero_eq_div mem
  have same : P.map (algebraMap k W) = C a * Q.map (algebraMap k W) :=
    hu (by simp [aeval_map_algebraMap, eq, ne])
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero (ne_zero_of_map ne)
  use P.coeff d / Q.coeff d
  simpa [coeff_map, div_eq_iff, hd] using congr(($same).coeff d)
