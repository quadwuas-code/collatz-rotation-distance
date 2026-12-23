import V11High
import Evaluate92
import Rows92
import V05Geo

/-! Actual weighted flag inequality at an arbitrary threshold in block i.
The free bounded rows and their nonvanishing translated evaluations supply
the independence argument. The low count uses the labels of the selected
basis, while all tail weights are the unadjusted ones. -/
noncomputable section
open Module Submodule Finset RotationLead RotationV13

namespace End92

variable {a s n c R : ℕ} (P : Paths a s n) (F : Shifts a s c R (generators P))
variable {κ : Type} [Fintype κ]

theorem flag_gain92 (h : ℕ) (hwid : 3*(c+1) ≤ h) (hg : heightBudget (D s) h ≤ R)
    (b₀ b₁ : Basis κ ℚ (Space h (ev92 P F.S)))
    (idx : κ → Axis n F.S) (idx' : κ → HighIdx n F.S F.I)
    (hb₀ : ∀ j, b₀ j = (rel h (ev92 P F.S)).mkQ (ax92 F.S (idx j)))
    (hflag₀ : ∀ k, flagLow P (fun z => (rel h (ev92 P F.S)).mkQ (ax92 F.S z)) k =
      selectedSpan b₀ (univ.filter fun j => keyLabel P (idx j).1 ≤ k))
    (hflag₁ : ∀ k, flagHigh P F (rel h (ev92 P F.S)).mkQ k =
      selectedSpan b₁ (univ.filter fun j => k < highWeight P F (idx' j)))
    (i : Fin n) (k : ℕ) (lower : P.v i ≤ k) (upper : k < P.v i + P.L i) :
    98 * F.S.card + 100 * (univ.filter fun j => tagLabel (idx j).1 = some i).card +
      100 * countAbove (fun j => wtLabel P (idx j).1) k ≤
      100 * countAbove (fun j => highWeight P F (idx' j)) k := by
  let q := (rel h (ev92 P F.S)).mkQ
  let A : Axis n F.S → Space h (ev92 P F.S) := fun z => q (ax92 F.S z)
  let order := (univ : Finset ↥F.S).toList
  have cover : ∀ m, m ∈ order := by intro m; simp [order]
  have density : 99 * Fintype.card ↥F.S ≤ 100 * Fintype.card ↥F.I := by
    simpa only [Fintype.card_coe] using F.density
  obtain ⟨u, hu, eval⟩ := eval_rowDiff P F i
  rw [← flag_count P A b₀ idx hflag₀ i order cover, ← Fintype.card_coe]
  refine spaced_to_tail (axis_card92 P F) hwid (ev92 P F.S)
    (fun m => rowW P F i false m - rowW P F i true m) (rowDiff_bound P F i)
    Subtype.val (inner_gap92 F hg) u hu eval
    (flagAxis A) (flagEndpoints A) (flagT P F q) (flag_axes_span A b₀ idx hb₀)
    P.v i (P.L i) k (flags_v_strict P).antitone (P.vgap i)
    (Nat.lt_succ_of_le lower) upper
    (flagLow P A (k+1)) (flagHigh P F q k) (flagLow P A (P.v i))
    (flagLow_eq P A (k+1)) (flagHigh_eq P F q k (upper.trans_le (P.vtop i)))
    (flag_before P A i) (F.translate (32*P.b)) (rowShift_injective P F)
    (fun m => -(dyCoeff F (32*P.b) m)) (fun m => neg_ne_zero.mpr (dyCoeff_ne F _ m))
    (fun r m j => q (rowTerm P F i r m j)) ?_ ?_
    (fun r m => q (rowZ P F i r m)) (fun r m => q (rowW P F i r m))
    (fun r m => q (rowT P F i r m)) ?_ ?_ ?_ ?_ ?_
    density order cover b₀ b₁ (fun j => wtLabel P (idx j).1)
    (fun j => highWeight P F (idx' j)) (flag_selected_low P A b₀ idx hflag₀ k) (hflag₁ k)
  · intro r m j
    rw [rowTerm, map_smul]
    apply Submodule.smul_mem
    exact subset_span ⟨F.translate (32*P.b - P.u i r + P.u j r) m, rfl⟩
  · intro r m
    rw [rowTerm_shared, map_smul]
    rfl
  · intro r m
    rw [rowZ, map_smul]
    apply Submodule.smul_mem
    exact subset_span ⟨(r, F.translate (2*(32*P.b) - P.u i r) m), rfl⟩
  · intro r m
    rw [rowW_split, map_add, map_add, map_sum]
  · intro r m
    rw [rowT_split, map_add, map_sum]
  · intro r m
    exact subset_span ⟨(i,r,m), rfl⟩
  · intro m
    exact (map_sub q _ _).symm

#print axioms flag_gain92
end End92
