import Dyadic
import Mathlib.Data.Nat.Dist

/-!
A common finite ascending-chain argument produces both an empty interval of
pair distances and a stable pair of spans of exact integral relations. The
last lemma lifts an evaluated relation on retained axes by zero extension.
-/

namespace End92

open DyadicAudit Module Submodule Finset

/-- There are N+1 transitions but at most N strict increases. -/
private theorem plateau92 {N : ℕ} {f : ℕ → ℕ}
    (hm : Monotone f) (hb : ∀ i, f i ≤ N) :
    ∃ i ≤ N, f i = f (i+1) := by
  by_contra! h
  have inc : ∀ i ≤ N+1, i ≤ f i := by
    intro i
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro hi
      have hi' : i ≤ N := Nat.le_of_succ_le_succ hi
      have hl : f i < f (i+1) := lt_of_le_of_ne (hm (Nat.le_succ i)) (h i hi')
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) hl)
  exact Nat.not_succ_le_self N ((inc (N+1) le_rfl).trans (hb (N+1)))

/-- Filtering ordered pairs suffices without counting distinct positive
distances. Equality across two levels excludes the entire half-open gap. -/
theorem choose_gap92 {S : Finset ℕ} {W : ℕ} {c : ℕ → ℕ}
    (hs : S.card ≤ W) (hc : Monotone c) :
    ∃ i ≤ W^2, ∀ x ∈ S, ∀ y ∈ S, Nat.dist x y ≤ c i ∨ c (i+1) < Nat.dist x y := by
  let F (i : ℕ) := (S ×ˢ S).filter (fun pair => Nat.dist pair.1 pair.2 ≤ c i)
  have hm : Monotone F := by
    intro i j hij pair hpair
    obtain ⟨hp, hdist⟩ := mem_filter.mp hpair
    exact mem_filter.mpr ⟨hp, hdist.trans (hc hij)⟩
  have hb : ∀ i, (F i).card ≤ W^2 := by
    intro i
    calc
      _ ≤ (S ×ˢ S).card := card_le_card (filter_subset _ _)
      _ = S.card * S.card := card_product _ _
      _ ≤ W^2 := by rw [pow_two]; exact Nat.mul_le_mul hs hs
  obtain ⟨i, hi, hcard⟩ := plateau92 (f := fun i => (F i).card)
    (fun _ _ hij => card_le_card (hm hij)) hb
  have heq : F i = F (i+1) :=
    eq_of_subset_of_card_le (hm (Nat.le_succ i)) hcard.ge
  refine ⟨i, hi, ?_⟩
  intro x hx y hy
  refine or_iff_not_imp_right.mpr ?_
  intro h
  have hmem : (x,y) ∈ F (i+1) :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, le_of_not_gt h⟩
  rw [← heq] at hmem
  exact (mem_filter.mp hmem).2

/-- Increasing the coefficient ceiling can only add true relations. -/
theorem relation_span_mono92 {ι : Type} (ev : (ι → ℚ) →ₗ[ℚ] ℚ) :
    Monotone (fun k => span ℚ (relations k ev)) := by
  intro k l hkl
  apply span_mono
  rintro x ⟨hx, hzero⟩
  refine ⟨?_, hzero⟩
  intro i
  obtain ⟨z, he, hz⟩ := hx i
  exact ⟨z, he, hz.trans (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hkl)⟩

/-- Some consecutive stages generate the same rational subspace, including
when the free dimension is strictly smaller than its supplied ceiling. -/
theorem exists_stable92 {ι : Type} [Fintype ι] {D : ℕ} {h : ℕ → ℕ}
    (hd : Fintype.card ι ≤ D) (ev : (ι → ℚ) →ₗ[ℚ] ℚ) (hh : Monotone h) :
    ∃ j ≤ D, span ℚ (relations (h j) ev) = span ℚ (relations (h (j+1)) ev) := by
  let N (j : ℕ) := span ℚ (relations (h j) ev)
  have hm : Monotone N := (relation_span_mono92 ev).comp hh
  have hb : ∀ j, finrank ℚ (N j) ≤ D := by
    intro j
    exact (N j).finrank_le.trans ((finrank_pi ℚ).le.trans hd)
  obtain ⟨j, hj, heq⟩ := plateau92 (f := fun j => finrank ℚ (N j))
    (fun _ _ hij => Submodule.finrank_mono (hm hij)) hb
  exact ⟨j, hj, Submodule.eq_of_le_of_finrank_eq (hm (Nat.le_succ j)) heq⟩

/-- A bounded integer combination of distinct axes is bounded entrywise by
the original coefficient ceiling, with no dimension factor. -/
private theorem small_lift92 {ι β : Type} [Fintype β] [DecidableEq ι]
    {h : ℕ} (axis : β → ι) (hinj : Function.Injective axis)
    (z : β → ℤ) (hz : ∀ i, |z i| ≤ 2^h) :
    Small h (∑ i, (z i : ℚ) • (Pi.single (axis i) 1 : ι → ℚ)) := by
  intro j
  rw [Finset.sum_apply]
  by_cases hj : ∃ i, axis i = j
  · obtain ⟨i, rfl⟩ := hj
    refine ⟨z i, ?_, hz i⟩
    rw [Fintype.sum_eq_single i]
    · simp
    · intro k hki
      have hne : axis i ≠ axis k := fun he => hki (hinj he.symm)
      simp [hne]
  · refine ⟨0, ?_, by simp⟩
    rw [Int.cast_zero]
    apply Finset.sum_eq_zero
    intro i _
    have hne : j ≠ axis i := fun he => hj ⟨i, he.symm⟩
    simp [hne]

/-- Under stability, no nonzero small integral relation survives on the
evaluation vector of independent retained axes. Spanning is unnecessary. -/
theorem retained_axes_rigid92 {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι]
    {h h' : ℕ} {ev : (ι → ℚ) →ₗ[ℚ] ℚ}
    (hs : span ℚ (relations h ev) = span ℚ (relations h' ev))
    (axis : β → ι)
    (hi : LinearIndependent ℚ (fun i => (span ℚ (relations h ev)).mkQ
      (Pi.single (axis i) 1)))
    (z : β → ℤ) (hz : ∀ i, |z i| ≤ 2^h')
    (hzero : ∑ i, (z i : ℚ) * ev (Pi.single (axis i) 1) = 0) :
    ∀ i, z i = 0 := by
  have hinj : Function.Injective axis := by
    intro i j he
    apply hi.injective
    dsimp only
    rw [he]
  let x : ι → ℚ := ∑ i, (z i : ℚ) • (Pi.single (axis i) 1 : ι → ℚ)
  have hx : x ∈ span ℚ (relations h ev) := by
    rw [hs]
    apply subset_span
    refine ⟨small_lift92 axis hinj z hz, ?_⟩
    simpa only [x, map_sum, map_smul, smul_eq_mul] using hzero
  have hq : (span ℚ (relations h ev)).mkQ x = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr hx
  simp only [x, map_sum, map_smul] at hq
  intro i
  exact Int.cast_eq_zero.mp ((Fintype.linearIndependent_iff.mp hi) (fun j => (z j : ℚ)) hq i)

end End92
