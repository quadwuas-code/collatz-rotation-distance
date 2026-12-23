import Lib.Group.IndexBound

/-!
# Indices of subgroups of abelian groups

This file computes and bounds indices of subgroups of abelian groups. We write `[V : P]` for
`P.relIndex V`, the index of `P ∩ V` in `V`; it is `0` if the index is infinite.

Let `n ≠ 0`. A finitely generated group of rank `r` has `n ^ r` times as many classes modulo `n` as
points killed by `n` (`AddSubgroup.index_range_nsmul_eq_mul`; for a quotient `A / H` see
`AddSubgroup.index_sup_range_nsmul_eq_mul`). A torsion-free group of rank at most `r`, finitely
generated or not, has at most `n ^ r` classes modulo `n` (`AddSubgroup.index_range_nsmul_mem_Icc`),
because finitely many classes always come from a free subgroup.
A subgroup that contains `x` whenever it contains `n x` has the same number of points killed by `n`
as the whole group, and its classes modulo `n` may be taken in either group. The results are used in
class field theory and to count points of small height (`Lib.Height.Regulator`).
-/

namespace AddSubgroup

/-! ### Classes modulo `n` -/

/-- In a torsion-free abelian group of rank at most `r`, finitely generated or not, the multiples of
`n ≠ 0` have finite index, at most `n ^ r`. -/
theorem index_range_nsmul_mem_Icc {M : Type*} [AddCommGroup M] [Module.IsTorsionFree ℤ M] {r n : ℕ}
    (rank_le : Module.rank ℤ M ≤ r) (hn : n ≠ 0) :
    (nsmulAddMonoidHom (α := M) n).range.index ∈ Set.Icc 1 (n ^ r) := by
  -- Finitely many classes come from a free subgroup `L`.
  set nM := (nsmulAddMonoidHom (α := M) n).range
  have card_le (s : Finset (M ⧸ nM)) : s.card ≤ n ^ r := by
    let L := Submodule.span ℤ (Quotient.out '' (s : Set (M ⧸ nM)))
    have : Module.Finite ℤ L := .span_of_finite ℤ (s.finite_toSet.image _)
    let nL := (nsmulAddMonoidHom (α := L) n).range
    have index_eq : nL.index = n ^ Module.finrank ℤ L := AddSubgroup.index_range_nsmul L n
    have : nL.FiniteIndex := ⟨index_eq ▸ pow_ne_zero _ hn⟩
    let φ := QuotientAddGroup.map nL nM L.subtype.toAddMonoidHom fun _ ⟨z, eq⟩ ↦ ⟨z, congr($eq.1)⟩
    have subset : ↑s ⊆ Set.range φ := fun x hx ↦
      ⟨(⟨x.out, Submodule.subset_span ⟨x, hx, rfl⟩⟩ : L), x.out_eq'⟩
    calc s.card ≤ (Set.range φ).ncard := by simpa using Set.ncard_le_ncard subset
      _ ≤ nL.index := Finite.card_range_le φ
      _ ≤ n ^ r := index_eq.trans_le <| Nat.pow_le_pow_right hn.bot_lt
        (Module.finrank_le_of_rank_le (L.rank_le.trans rank_le))
  have := fintypeOfFinsetCardLe (n ^ r) card_le
  exact ⟨Nat.card_pos, Nat.card_eq_fintype_card.trans_le (card_le .univ)⟩

/-- The classes of `A / H` modulo `n` are the classes of `A` modulo `H` and `n`. -/
theorem index_range_nsmul_quotient {A : Type*} [AddCommGroup A] (H : AddSubgroup A) (n : ℕ) :
    (nsmulAddMonoidHom (α := A ⧸ H) n).range.index = (H ⊔ (nsmulAddMonoidHom n).range).index := by
  have image : (nsmulAddMonoidHom (α := A ⧸ H) n).range =
      (nsmulAddMonoidHom n).range.map (QuotientAddGroup.mk' H) :=
    AddSubgroup.ext (by simp [QuotientAddGroup.mk_surjective.exists])
  rw [← index_comap_of_surjective _ (QuotientAddGroup.mk'_surjective H), image,
    QuotientAddGroup.comap_map_mk']

section Saturated

variable {A : Type*} [AddCommGroup A] {T : AddSubgroup A} {n : ℕ}
  (saturated : T.comap (nsmulAddMonoidHom n) = T)
include saturated

/-- If `n x ∈ T` implies `x ∈ T`, then the classes of `T` modulo `n A` are those modulo `n T`. -/
theorem relIndex_range_nsmul_of_comap_eq :
    (nsmulAddMonoidHom n).range.relIndex T = (nsmulAddMonoidHom (α := T) n).range.index := by
  rw [← inf_relIndex_right, ← map_comap_eq, saturated, relIndex,
    addSubgroupOf_map_nsmulAddMonoidHom_eq_range]

/-- If `n x ∈ T` implies `x ∈ T`, then `T` and `A` have the same number of points killed by `n`
(counted by `Nat.card`, so `0` if there are infinitely many). -/
theorem card_ker_nsmul_of_comap_eq :
    Nat.card (nsmulAddMonoidHom (α := T) n).ker = Nat.card (nsmulAddMonoidHom (α := A) n).ker :=
  Nat.card_congr <| (Equiv.subtypeEquivRight fun _ => Subtype.ext_iff).trans
    (addSubgroupOfEquivOfLe ((T.ker_le_comap _).trans saturated.le)).toEquiv

end Saturated

/-- On a finitely generated abelian group of rank `r` the cokernel of the multiplication by `n ≠ 0`
is `n ^ r` times as large as its kernel. -/
theorem index_range_nsmul_eq_mul (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] {n : ℕ}
    (hn : n ≠ 0) : (nsmulAddMonoidHom (α := A) n).range.index =
      n ^ Module.finrank ℤ A * Nat.card (nsmulAddMonoidHom (α := A) n).ker := by
  -- Count in the free group `A / T`, and in the finite torsion group `T`.
  set ν := nsmulAddMonoidHom (α := A) n
  let T := (Submodule.torsion ℤ A).toAddSubgroup
  have : Finite T :=
    Module.finite_of_fg_torsion (Submodule.torsion ℤ A) Submodule.torsion_isTorsion
  have free : (T ⊔ ν.range).index = n ^ Module.finrank ℤ A := by
    rw [← index_range_nsmul_quotient, ← finrank_quotient_eq_of_le_torsion le_rfl]
    exact index_range_nsmul (A ⧸ Submodule.torsion ℤ A) n
  have saturated : T.comap ν = T := AddSubgroup.ext fun x => by
    simp [T, ν, Submodule.torsion_int, AddCommGroup.mem_torsion, hn]
  have finite : ν.range.relIndex T = Nat.card ν.ker := by
    rw [relIndex_range_nsmul_of_comap_eq saturated, index_range,
      card_ker_nsmul_of_comap_eq saturated]
  rw [← relIndex_mul_index (le_sup_right (a := T)), relIndex_sup_right, finite, free, mul_comm]

/-- Let `A / H` be finitely generated of rank `r`, and `n ≠ 0`. Then `A` has `n ^ r` times as many
classes modulo `H` and `n` as there are classes modulo `H` of solutions of `n x ∈ H`. -/
theorem index_sup_range_nsmul_eq_mul {A : Type*} [AddCommGroup A] (H : AddSubgroup A)
    [Module.Finite ℤ (A ⧸ H)] {n : ℕ} (hn : n ≠ 0) : (H ⊔ (nsmulAddMonoidHom n).range).index =
      n ^ Module.finrank ℤ (A ⧸ H) * H.relIndex (H.comap (nsmulAddMonoidHom n)) := by
  have roots : (nsmulAddMonoidHom n).ker.comap (QuotientAddGroup.mk' H) =
      H.comap (nsmulAddMonoidHom n) := AddSubgroup.ext fun x => QuotientAddGroup.eq_zero_iff (n • x)
  rw [← index_range_nsmul_quotient, index_range_nsmul_eq_mul _ hn,
    ← map_comap_eq_self_of_surjective (QuotientAddGroup.mk'_surjective H) (AddMonoidHom.ker _),
    roots, ← relIndex_ker, QuotientAddGroup.ker_mk']

end AddSubgroup

/-! ### Maps with a finite kernel -/

/-- An abelian group that maps with a finite kernel to a finitely generated group is finitely
generated, of at most the same rank. -/
theorem LinearMap.finite_and_finrank_le_of_finite_ker {A D : Type*} [AddCommGroup A]
    [AddCommGroup D] [Module.Finite ℤ D] (f : A →ₗ[ℤ] D) [Finite f.ker] :
    Module.Finite ℤ A ∧ Module.finrank ℤ A ≤ Module.finrank ℤ D := by
  have : Module.Finite ℤ A := .of_exact (f := f.ker.subtype)
    (by rw [exact_iff, ker_rangeRestrict, Submodule.range_subtype]) f.surjective_rangeRestrict
  have zero : Module.finrank ℤ f.ker = 0 := Module.finrank_eq_zero_iff_isTorsion.2
    (isAddTorsion_iff_isTorsion_int.1 isAddTorsion_of_finite)
  refine ⟨this, ?_⟩
  rw [← f.finrank_range_add_finrank_ker, zero]
  exact f.range.finrank_le
