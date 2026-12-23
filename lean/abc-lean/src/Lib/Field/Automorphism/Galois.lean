import Lib.CommAlg.IntegralExtension.Conjugate
import Lib.LinearAlgebra.BaseChange.Basic

/-!
# Galois theory of a group of automorphisms

This file extends the basic theorems of Galois theory to extensions that need not be algebraic. A
group `G`, finite or infinite, acts on a field `F` with fixed field `k`.

The degree over `k` of an intermediate field is the index of the subgroup that fixes it pointwise
(Artin's theorem, `IntermediateField.finrank_eq_index_fixingSubgroup`): the index counts the
embeddings of the field that come from `G`, and Artin's lemma on linear independence bounds the
degree by their number. The lemma is a case of descent for linear independence
(`LinearIndependent.of_forall_relation_stable`). In characteristic zero an open subgroup of
`Gal(F/k)` in the Krull topology consists of all automorphisms that fix its fixed field
(`IntermediateField.fixingSubgroup_fixedField_of_isOpen`). This is used for the automorphisms of `ℂ`
(`Lib.Field.Automorphism.Complex`) and for Galois groups of number fields.

Reference: Artin, *Galois Theory*, 1942, Theorems 14 and 16 (for finite groups); Lang, *Algebra*,
3rd ed., ch. VI.
-/

open IntermediateField Module MulAction Polynomial

/-! ### Normal extensions -/

/-- Two embeddings of a normal extension `E / k` in a field that agree on `k` differ by an
automorphism of `E` over `k`. -/
theorem Normal.exists_algEquiv_comp_eq (k : Type*) {E L : Type*} [Field k] [Field E] [Field L]
    [Algebra k E] [Normal k E] (ι ι' : E →+* L)
    (agree : ι'.comp (algebraMap k E) = ι.comp (algebraMap k E)) :
    ∃ τ : E ≃ₐ[k] E, ∀ x, ι (τ x) = ι' x := by
  algebraize [ι, ι.comp (algebraMap k E)]
  let φ : E →ₐ[k] L := ⟨ι', RingHom.congr_fun agree⟩
  exact ⟨φ.restrictNormal' E, φ.restrictNormal_commutes E⟩

/-! ### Descent of linear independence -/

/-- Let `D a` be additive operators on `L` such that only elements `c` of `K` satisfy
`D a c = D a 1 * c` for all `a`, for instance automorphisms with fixed field `K` or derivations with
field of constants `K`. If the `D a` take linear relations over `L` among the vectors `u i` to
relations, and `u` is linearly independent over `K`, then it is linearly independent over `L`. -/
theorem LinearIndependent.of_forall_relation_stable {K L M α ι : Type*} [Field K] [Field L]
    [Algebra K L] [AddCommGroup M] [Module K M] [Module L M] [IsScalarTower K L M] (D : α → L →+ L)
    (constants : ∀ c, (∀ a, D a c = D a 1 * c) → c ∈ Set.range (algebraMap K L)) {u : ι → M}
    (stable : ∀ a (s : Finset ι) (v : s → L), ∑ i, v i • u i = 0 → ∑ i, D a (v i) • u i = 0)
    (hu : LinearIndependent K u) : LinearIndependent L u := by
  -- The space of relations among the `u i`, `i ∈ s`, is spanned by relations over `K`, which are
  -- zero.
  refine linearIndependent_iff_finset_linearIndependent.2 fun s ↦ ?_
  have le_bot : (Fintype.linearCombination L fun i : s ↦ u i).ker ≤ ⊥ :=
    Submodule.le_of_stable_of_forall_algebraMap_comp_mem D constants (stable · s) fun v hv ↦ by
      have relation : ∑ i, v i • u i = 0 := by simpa [Fintype.linearCombination_apply] using hv
      simp [funext_iff, Fintype.linearIndependent_iff.1
        (hu.comp _ Subtype.val_injective) v relation]
  exact Fintype.linearIndependent_iff.2 fun v hv ↦ congrFun (le_bot hv)

/-! ### Artin's theorem -/

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

section Artin

variable {G ι : Type*} [Group G] [MulSemiringAction G F]

instance : Algebra.IsInvariant (FixedPoints.subfield G F) F G :=
  ⟨fun x fixed ↦ ⟨⟨x, fixed⟩, rfl⟩⟩

variable [Algebra.IsInvariant k F G]

/-- **Artin's lemma** for vectors: if a family `a` of vectors over `F` is linearly independent over
the fixed field `k`, then the functions `g ↦ g • a i` on `G` are linearly independent over `F`. -/
theorem FixedPoints.linearIndependent_smul_pi {μ : Type*} {a : ι → μ → F}
    (independent : LinearIndependent k a) :
    LinearIndependent F fun i (p : G × μ) ↦ p.1 • a i p.2 := by
  -- They are independent over `k`, by their values at `1`.
  have over_k : LinearIndependent k fun i (p : G × μ) ↦ p.1 • a i p.2 :=
    .of_comp (LinearMap.funLeft k F (Prod.mk 1)) (by simpa [Function.comp_def, LinearMap.funLeft])
  refine over_k.of_forall_relation_stable (DistribSMul.toAddMonoidHom F : G → F →+ F)
    (fun c fixed ↦ Algebra.IsInvariant.isInvariant c (by simpa using fixed))
    fun h s v relation ↦ funext fun p ↦ ?_
  -- Apply `h` to the value of a relation at `h⁻¹ g`.
  simpa [Finset.smul_sum, smul_smul] using congr(h • $relation (h⁻¹ * p.1, p.2))

/-- **Artin's lemma**: if a family `a` in `F` is linearly independent over the fixed field `k`, then
the functions `g ↦ g • a i` on `G` are linearly independent over `F`. -/
theorem FixedPoints.linearIndependent_smul {a : ι → F} (independent : LinearIndependent k a) :
    LinearIndependent F fun i (g : G) ↦ g • a i :=
  .of_comp (.funLeft F F Prod.fst)
    (linearIndependent_smul_pi (a := fun i (_ : Unit) ↦ a i) (.of_comp (.proj ()) independent))

namespace IntermediateField

variable [SMulCommClass G k F]

variable (G) in
/-- **Artin's theorem**: the degree of an intermediate field over the fixed field `k` of `G` is the
index of the subgroup of `G` that fixes it pointwise. If one is infinite, so is the other, and both
sides are then `0`. -/
theorem finrank_eq_index_fixingSubgroup (E : IntermediateField k F) :
    finrank k E = (_root_.fixingSubgroup G (E : Set F)).index := by
  -- The index is the size of the orbit `O` of the inclusion, which consists of embeddings of `E`.
  -- There are at most `[E : k]` of them, and by Artin's lemma there are at least as many.
  let O := orbit G ((↑) : E → F)
  have stabilizer_eq : _root_.fixingSubgroup G (E : Set F) = stabilizer G ((↑) : E → F) :=
    Subgroup.ext fun _ ↦ funext_iff.symm
  have embeddings : O ⊆ Set.range ((↑) : (E →ₐ[k] F) → _) :=
    Set.range_subset_iff.2 fun g ↦ ⟨(MulSemiringAction.toAlgHom k F g).comp E.val, rfl⟩
  rw [stabilizer_eq, index_stabilizer]
  obtain finite | infinite := O.finite_or_infinite
  · have := finite.fintype
    -- Independent elements of `E` give independent functions on `O`.
    have artin : Module.rank k E ≤ O.ncard := rank_le fun s independent ↦ by
      have functions : LinearIndependent F fun (a : s) (φ : O) ↦ φ.1 a :=
        .of_comp (LinearMap.funLeft F F (Set.rangeFactorization _))
          (FixedPoints.linearIndependent_smul (LinearIndependent.algebraMap_comp_iff.2 independent))
      simpa using functions.fintype_card_le_finrank
    have : Module.Finite k E := rank_lt_aleph0_iff.1 (artin.trans_lt Cardinal.natCast_lt_aleph0)
    refine (finrank_le_of_rank_le artin).antisymm ?_
    grw [Set.ncard_le_ncard embeddings, Set.ncard_range_of_injective DFunLike.coe_injective,
      card_algHom_le_finrank]
  · rw [infinite.ncard]
    exact finrank_of_not_finite fun _ ↦ infinite ((Set.finite_range _).subset embeddings)

/-- The degree over the fixed field `k` of `G` of the fixed field of a subgroup divides its
index. -/
theorem finrank_fixedPoints_dvd_index (H : Subgroup G) :
    finrank k (FixedPoints.intermediateField H : IntermediateField k F) ∣ H.index := by
  rw [finrank_eq_index_fixingSubgroup G]
  exact Subgroup.index_dvd_of_le fun h mem x ↦ x.2 ⟨h, mem⟩

/-- The degree over the fixed field `k` of `G` of the fixed field of a subgroup of finite index is
at most the index. -/
theorem finrank_fixedPoints_le_index (H : Subgroup G) [H.FiniteIndex] :
    finrank k (FixedPoints.intermediateField H : IntermediateField k F) ≤ H.index :=
  Nat.le_of_dvd H.index_ne_zero_of_finite.bot_lt (finrank_fixedPoints_dvd_index H)

/-- The fixed field of a subgroup of finite index in `G` is a finite extension of `k`, the fixed
field of `G`. -/
instance finiteDimensional_fixedPoints (H : Subgroup G) [H.FiniteIndex] :
    FiniteDimensional k (FixedPoints.intermediateField H : IntermediateField k F) :=
  .of_finrank_pos <|
    Nat.pos_of_dvd_of_pos (finrank_fixedPoints_dvd_index H) H.index_ne_zero_of_finite.bot_lt

variable (k G) in
/-- The degree over the fixed field `k` of `G` of the field generated by a family `x` is the size of
the `G`-orbit of `x`. Both sides are `0` when they are infinite. -/
theorem finrank_adjoin_eq_ncard_orbit (x : ι → F) :
    finrank k (adjoin k (Set.range x)) = (orbit G x).ncard := by
  rw [finrank_eq_index_fixingSubgroup G, ← index_stabilizer]
  congr 1
  ext g
  simp [_root_.mem_fixingSubgroup_iff, forall_mem_adjoin_smul_eq_self_iff, funext_iff]

variable (k) in
/-- Let `k` be the fixed field of `G`. If all `G`-conjugates of a family `x` lie in a finite set
`S`, then `k(x)` is a finite extension of `k` of degree at most `#S`. -/
theorem finrank_adjoin_le_card_of_forall_smul_mem {x : ι → F} {S : Finset (ι → F)}
    (mem : ∀ g : G, g • x ∈ S) :
    FiniteDimensional k (adjoin k (Set.range x)) ∧ finrank k (adjoin k (Set.range x)) ≤ S.card := by
  have subset : orbit G x ⊆ S := Set.range_subset_iff.2 mem
  refine ⟨.of_finrank_pos ?_, ?_⟩ <;> rw [finrank_adjoin_eq_ncard_orbit k G]
  · exact (Set.ncard_pos (S.finite_toSet.subset subset)).2 (nonempty_orbit x)
  · simpa using Set.ncard_le_ncard subset

end IntermediateField

end Artin

/-! ### The Galois correspondence -/

/-- If `k` is the fixed field of `Gal(F/k)`, open subgroups have finite index, as they contain the
group that fixes some finite extension. -/
theorem AlgEquiv.finiteIndex_of_isOpen [Algebra.IsInvariant k F Gal(F/k)] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : H.FiniteIndex := by
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  have : E.fixingSubgroup.FiniteIndex :=
    ⟨(finrank_pos.trans_eq (E.finrank_eq_index_fixingSubgroup Gal(F/k))).ne'⟩
  exact Subgroup.finiteIndex_of_le le

/-- **Galois correspondence**, the half for open subgroups: in any field extension `F / k` of
characteristic zero, a subgroup `H` of `Gal(F/k)` that is open in the Krull topology is the group
of all automorphisms that fix the fixed field of `H` pointwise. -/
theorem IntermediateField.fixingSubgroup_fixedField_of_isOpen [CharZero k] {H : Subgroup Gal(F/k)}
    (isOpen : IsOpen (H : Set Gal(F/k))) : (fixedField H).fixingSubgroup = H := by
  -- `H` contains the group that fixes a finite extension `k(a)`.
  obtain ⟨E, _, le⟩ := (krullTopology_mem_nhds_one_iff k F _).1 (isOpen.mem_nhds H.one_mem)
  obtain ⟨a, generates : k⟮a⟯ = ⊤⟩ := Field.exists_primitive_element k E
  have integral : IsIntegral k a.1 := isIntegral_iff.1 (.of_finite k a)
  rw [← lift_top k E, ← generates, lift_adjoin_simple] at le
  -- If `σ` fixes the invariants of `H`, it agrees at `a` with some `h ∈ H`. So `h⁻¹ σ ∈ H`.
  refine ((le_fixedField_iff_le_fixingSubgroup _ _).1 le_rfl).antisymm' fun σ hσ ↦ ?_
  obtain ⟨h, eq : σ a = h.1 a⟩ := RingHom.exists_apply_eq_apply_smul (f := .id F) (f' := σ)
    (fun c fixed ↦ hσ ⟨c, fixed⟩) (integral.isAlgebraic.finite_orbit H)
  have fixes : ∀ x ∈ k⟮a.1⟯, (h.1⁻¹ * σ) • x = x :=
    (forall_mem_adjoin_smul_eq_self_iff k _).2 (by simpa using h.1.symm_apply_eq.2 eq)
  have quotient_mem : h.1⁻¹ * σ ∈ H := le fun x ↦ fixes x x.2
  simpa using H.mul_mem h.2 quotient_mem
