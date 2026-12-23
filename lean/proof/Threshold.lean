import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A fresh formalization of the threshold calculation in DYADIC §3.

At one threshold in block i, V is the already-formed rational vector space.
U contains the later blocks and endpoints. Axis is the list for block i.
The two W families have a common block-i term and potentially different tails
in U. Each W is also a difference between two vectors of High.
Independence of the differences is a hypothesis from §5, and the chosen
translated axis index f must be injective. No independence of Axis is assumed.
-/

open Module Submodule

namespace V11

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
variable {S I : Type*} [Fintype S] [Fintype I]

/-- Rank-nullity on P for the quotient map by U, with both kernels viewed in V. -/
theorem project_rank (P U : Submodule ℚ V) :
    finrank ℚ (P.map U.mkQ) + finrank ℚ (P ⊓ U : Submodule ℚ V) = finrank ℚ P := by
  have h := (U.mkQ.domRestrict P).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ker_mkQ,
    ← P.finrank_map_subtype_eq (U.comap P.subtype), map_comap_subtype] at h
  exact h

/-- Every unrepresented index can cost at most one dimension. The vectors
themselves can have repetitions or be zero. -/
theorem omitted_axes (Y : Submodule ℚ V) (axis : S → V) (f : I → S)
    (hf : Function.Injective f) (used : ∀ i, axis (f i) ∈ Y) :
    finrank ℚ (span ℚ (Set.range axis)) ≤
      finrank ℚ Y + (Fintype.card S - Fintype.card I) := by
  classical
  let missing : {s : S // s ∉ Set.range f} → V := fun s => axis s.val
  let Z := span ℚ (Set.range missing)
  have count : Fintype.card {s : S // s ∉ Set.range f} =
      Fintype.card S - Fintype.card I := by
    rw [Fintype.card_subtype_compl (fun s => s ∈ Set.range f)]
    change Fintype.card S - Fintype.card (Set.range f) = _
    rw [Set.card_range_of_injective hf]
  have loss : finrank ℚ Z ≤ Fintype.card S - Fintype.card I :=
    (finrank_range_le_card (R := ℚ) missing).trans count.le
  have incl : span ℚ (Set.range axis) ≤ Y ⊔ Z := by
    apply span_le.mpr
    rintro _ ⟨s, rfl⟩
    by_cases hs : s ∈ Set.range f
    · obtain ⟨i, rfl⟩ := hs
      exact (show Y ≤ Y ⊔ Z from le_sup_left) (used i)
    · have hx : axis s ∈ Z := subset_span ⟨⟨s, hs⟩, rfl⟩
      exact (show Z ≤ Y ⊔ Z from le_sup_right) hx
  exact (finrank_mono incl).trans <|
    (finrank_add_le_finrank_add_finrank Y Z).trans (Nat.add_le_add_left loss _)

omit [FiniteDimensional ℚ V] [Fintype S] in
/-- The image of Low equals the span of all projected block-i axes. -/
theorem project_low (Low U : Submodule ℚ V) (axis : S → V)
    (hLow : Low = U ⊔ span ℚ (Set.range axis)) :
    Low.map U.mkQ = span ℚ (Set.range fun s => U.mkQ (axis s)) := by
  have zero : U.map U.mkQ = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    have h : U.mkQ x = 0 := (Submodule.Quotient.mk_eq_zero U).mpr hx
    rw [h]
    exact zero_mem _
  rw [hLow, Submodule.map_sup, zero, bot_sup_eq, Submodule.map_span]
  congr 1
  ext y
  constructor
  · rintro ⟨_, ⟨s, rfl⟩, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨axis s, ⟨s, rfl⟩, rfl⟩

/-- The unrounded statement, with the loss term on the right to avoid
natural-number subtraction of a potentially larger loss from a small rank. -/
theorem threshold_rank
    (Low High U : Submodule ℚ V) (axis : S → V)
    (hLow : Low = U ⊔ span ℚ (Set.range axis))
    (f : I → S) (hf : Function.Injective f)
    (c : I → ℚ) (hc : ∀ i, c i ≠ 0) (W T : Bool → I → V)
    (tail : ∀ r i, W r i - c i • axis (f i) ∈ U)
    (frame : ∀ r i, T r i ∈ High)
    (earlier : ∀ r i, T r i - W r i ∈ High)
    (indep : LinearIndependent ℚ (fun i => W false i - W true i)) :
    Fintype.card I + finrank ℚ (Low.map U.mkQ) ≤
      finrank ℚ (Low ⊓ High : Submodule ℚ V) + (Fintype.card S - Fintype.card I) := by
  let P := Low ⊓ High
  have leU : U ≤ Low := hLow.symm ▸ le_sup_left
  have leA : span ℚ (Set.range axis) ≤ Low := hLow.symm ▸ le_sup_right
  have rows : ∀ r i, W r i ∈ P := by
    intro r i
    constructor
    · have mem : axis (f i) ∈ Low := leA (subset_span (Set.mem_range_self _))
      have h := Low.add_mem (leU (tail r i)) (Low.smul_mem (c i) mem)
      rwa [sub_add_cancel] at h
    · have h := High.sub_mem (frame r i) (earlier r i)
      rwa [sub_sub_cancel] at h
  have common : ∀ r i, U.mkQ (W r i) = c i • U.mkQ (axis (f i)) := by
    intro r i
    have h : U.mkQ (W r i - c i • axis (f i)) = 0 :=
      (Submodule.Quotient.mk_eq_zero U).mpr (tail r i)
    rwa [map_sub, map_smul, sub_eq_zero] at h
  have kernel_gain : Fintype.card I ≤ finrank ℚ (P ⊓ U : Submodule ℚ V) := by
    rw [← finrank_span_eq_card indep]
    apply finrank_mono
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨P.sub_mem (rows false i) (rows true i), ?_⟩
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (W false i - W true i) = 0
    rw [map_sub, common false, common true, sub_self]
  have used : ∀ i, U.mkQ (axis (f i)) ∈ P.map U.mkQ := by
    intro i
    apply ((P.map U.mkQ).smul_mem_iff (hc i)).mp
    rw [← common false i]
    exact mem_map_of_mem (rows false i)
  have image_gain := omitted_axes (P.map U.mkQ) (fun s => U.mkQ (axis s)) f hf used
  rw [← project_low Low U axis hLow] at image_gain
  have rank := project_rank P U
  change _ ≤ finrank ℚ P + _
  omega

/-- The .98 coefficient in (6), clearing denominators exactly. d counts
the increase in the low span after adding the current block. -/
theorem threshold_98
    (Low High U : Submodule ℚ V) (axis : S → V)
    (hLow : Low = U ⊔ span ℚ (Set.range axis))
    (f : I → S) (hf : Function.Injective f)
    (c : I → ℚ) (hc : ∀ i, c i ≠ 0) (W T : Bool → I → V)
    (tail : ∀ r i, W r i - c i • axis (f i) ∈ U)
    (frame : ∀ r i, T r i ∈ High)
    (earlier : ∀ r i, T r i - W r i ∈ High)
    (indep : LinearIndependent ℚ (fun i => W false i - W true i))
    (density : 99 * Fintype.card S ≤ 100 * Fintype.card I)
    (d : ℕ) (hd : finrank ℚ U + d = finrank ℚ Low) :
    98 * Fintype.card S + 100 * d ≤ 100 * finrank ℚ (Low ⊓ High : Submodule ℚ V) := by
  have h := threshold_rank Low High U axis hLow f hf c hc W T tail frame earlier indep
  have hU : U ≤ Low := hLow.symm ▸ le_sup_left
  have identity := project_rank Low U
  rw [inf_eq_right.mpr hU] at identity
  have size := Fintype.card_le_of_injective f hf
  omega

#print axioms project_rank
#print axioms omitted_axes
#print axioms project_low
#print axioms threshold_rank
#print axioms threshold_98

end V11
