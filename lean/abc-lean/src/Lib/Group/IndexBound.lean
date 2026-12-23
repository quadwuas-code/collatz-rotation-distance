import Mathlib

/-!
# Upper bounds for the index of a subgroup

This file gives elementary ways to show that a subgroup has finite index and to bound the index
explicitly. For subgroups `H`, `K` of a group `G`, the number `H.relIndex K` is the index of `H ∩ K`
in `K`, and is `0` if that is infinite. So `H.relIndex K ∈ Set.Icc 1 a` says that the index is
finite and at most `a`.

If each fibre of a map from `G` to a finite set `X` lies in one coset of `H`, then the index is at
most `|X|` (`index_mem_Icc_of_fibers`); for a relative index apply this to `H.subgroupOf K`.
Such bounds multiply along a chain of subgroups (`relIndex_mem_Icc_trans`), and pass to overgroups,
preimages and intersections. The results are used mainly for arithmetic groups and Galois groups.
-/

namespace Subgroup

variable {G X : Type*} [Group G] {H K : Subgroup G}

/-- If each fibre of a map from `G` to a finite set `X` lies in one left coset of `H`, then the
index of `H` is finite and at most `|X|`. -/
@[to_additive /-- A map to a finite set whose fibres lie in cosets bounds the index. -/]
theorem index_mem_Icc_of_fibers [Finite X] (f : G → X)
    (mem : ∀ a b, f a = f b → b⁻¹ * a ∈ H) : H.index ∈ Set.Icc 1 (Nat.card X) := by
  have injective : Function.Injective fun q : G ⧸ H ↦ f q.out := fun p q eq ↦ by
    rw [← p.out_eq', ← q.out_eq']
    exact QuotientGroup.eq.2 (mem _ _ eq.symm)
  have := Finite.of_injective _ injective
  exact ⟨Nat.card_pos, Nat.card_le_card_of_injective _ injective⟩

/-- If a map on `G` has its values in a set of at most `c` elements and each fibre lies in one left
coset of `H`, then the index of `H` is finite and at most `c`. -/
theorem index_mem_Icc_of_mem_finset {Y : Type*} {T : Finset Y} {c : ℕ} (card_le : T.card ≤ c)
    {f : G → Y} (values : ∀ a, f a ∈ T) (mem : ∀ a b, f a = f b → b⁻¹ * a ∈ H) :
    H.index ∈ Set.Icc 1 c :=
  Set.Icc_subset_Icc_right ((Nat.card_eq_finsetCard T).trans_le card_le) <|
    index_mem_Icc_of_fibers (fun a ↦ ⟨f a, values a⟩) fun a b same ↦ mem a b congr($same.1)

/-- If `H` has finite index at most `a` in `K`, and `K` has finite index at most `b` in `L`, then
`H` has finite index at most `a b` in `L`. No inclusions between the subgroups are needed. -/
@[to_additive]
theorem relIndex_mem_Icc_trans {L : Subgroup G} {a b : ℕ}
    (inner : H.relIndex K ∈ Set.Icc 1 a) (outer : K.relIndex L ∈ Set.Icc 1 b) :
    H.relIndex L ∈ Set.Icc 1 (a * b) := by
  have ne : H.relIndex K ≠ 0 := Nat.one_le_iff_ne_zero.1 inner.1
  have ne' : K.relIndex L ≠ 0 := Nat.one_le_iff_ne_zero.1 outer.1
  have finite := relIndex_ne_zero_trans ne ne'
  refine ⟨Nat.pos_of_ne_zero finite, ?_⟩
  grw [relIndex_le_of_le_left (inf_le_left (b := K)) (relIndex_inf_ne_zero finite ne'),
    ← relIndex_inf_mul_relIndex, relIndex_le_of_le_right inf_le_left ne, inner.2, outer.2]

/-- A subgroup that contains one of finite index at most `a` has finite index at most `a`. -/
theorem index_mem_Icc_of_le {a : ℕ} (le : H ≤ K) (hH : H.index ∈ Set.Icc 1 a) :
    K.index ∈ Set.Icc 1 a :=
  ⟨Nat.pos_of_dvd_of_pos (index_dvd_of_le le) hH.1,
    (Nat.le_of_dvd hH.1 (index_dvd_of_le le)).trans hH.2⟩

/-- If `H` and the range of `f` have finite indices at most `a` and `b`, then `f H` has finite index
at most `a b`. -/
theorem index_map_mem_Icc {G' : Type*} [Group G'] {f : G →* G'} {a b : ℕ}
    (hH : H.index ∈ Set.Icc 1 a)
    (hf : f.range.index ∈ Set.Icc 1 b) : (H.map f).index ∈ Set.Icc 1 (a * b) :=
  have ⟨pos, le⟩ := index_mem_Icc_of_le (le_sup_left (b := f.ker)) hH
  H.index_map f ▸ ⟨Nat.mul_pos pos hf.1, Nat.mul_le_mul le hf.2⟩

/-- The preimage of a subgroup of finite index at most `a` has finite index at most `a`. -/
theorem index_comap_mem_Icc {G' : Type*} [Group G'] (f : G' →* G) {a : ℕ}
    (hH : H.index ∈ Set.Icc 1 a) :
    (H.comap f).index ∈ Set.Icc 1 a := by
  simpa [index_comap] using relIndex_mem_Icc_trans (K := ⊤) (L := f.range) (b := 1)
    (by simpa) (by simp)

/-- The intersection of subgroups of finite indices at most `a` and `b` has finite index at most
`a b`. -/
theorem index_inf_mem_Icc {a b : ℕ} (hH : H.index ∈ Set.Icc 1 a) (hK : K.index ∈ Set.Icc 1 b) :
    (H ⊓ K).index ∈ Set.Icc 1 (a * b) :=
  ⟨Nat.pos_of_ne_zero (index_inf_ne_zero (Nat.ne_zero_of_lt hH.1) (Nat.ne_zero_of_lt hK.1)),
    index_inf_le.trans (Nat.mul_le_mul hH.2 hK.2)⟩

end Subgroup
