import High92

/-! Ordered cuts and coefficient bounds for the free rows. -/
noncomputable section
open Finset

namespace End92
variable {a s n c R : ℕ} (P : Paths a s n) (F : Shifts a s c R (generators P))
variable (i : Fin n) (r : Bool) (m : F.I)

theorem rowW_split : rowW P F i r m =
    rowZ P F i r m + (∑ j ∈ univ.filter (i < ·), rowTerm P F i r m j) +
      rowTerm P F i r m i := by
  have hin : i ∈ univ.filter (i ≤ ·) := by simp
  have herase : (univ.filter (i ≤ ·)).erase i = univ.filter (i < ·) := by
    ext j
    simp [lt_iff_le_and_ne, and_comm, ne_comm]
  rw [rowW, ← sum_erase_add _ _ hin, herase, add_assoc]

theorem rowT_split : rowT P F i r m =
    rowW P F i r m + ∑ j ∈ univ.filter (· < i), rowTerm P F i r m j := by
  rw [rowT, rowW, add_assoc, ← sum_filter_add_sum_filter_not univ (i ≤ ·)]
  simp only [not_le]

/-- Compute a free endpoint coordinate for an arbitrary subcollection of blocks. -/
theorem row_support_Z (J : Finset (Fin n)) (r' : Bool) (y : F.S) :
    (rowZ P F i r m + ∑ j ∈ J, rowTerm P F i r m j) (.inl r', y) =
      rowZ P F i r m (.inl r', y) := by
  rw [Pi.add_apply, Finset.sum_apply]
  simp [rowTerm, ax92]

/-- A block coordinate cannot collect contributions from other block labels. -/
theorem row_support_D (J : Finset (Fin n)) (j : Fin n) (y : F.S) :
    (rowZ P F i r m + ∑ k ∈ J, rowTerm P F i r m k) (.inr j, y) =
      if j ∈ J then rowTerm P F i r m j (.inr j, y) else 0 := by
  rw [Pi.add_apply, Finset.sum_apply]
  have hz : rowZ P F i r m (.inr j, y) = 0 := by
    simp [rowZ, ax92]
  rw [hz, zero_add]
  have off : ∀ k, k ≠ j → rowTerm P F i r m k (.inr j, y) = 0 := by
    intro k hk
    simp [rowTerm, ax92, hk.symm]
  by_cases hj : j ∈ J
  · rw [ite_eq_left hj]
    exact sum_eq_single_of_mem j hj (fun k _ hk => off k hk)
  · rw [ite_eq_right hj]
    exact sum_eq_zero (fun k hk => off k (fun he => hj (he ▸ hk)))

theorem row_subset_bound (J : Finset (Fin n)) (x : Axis n F.S) :
    ∃ z : ℤ, (2 : ℚ)^c * (rowZ P F i r m + ∑ j ∈ J, rowTerm P F i r m j) x =
      (z : ℚ) ∧ |z| ≤ 2^(2*c) := by
  rcases x with ⟨r' | j, y⟩
  · rw [row_support_Z, rowZ, Pi.smul_apply, ax92, Pi.single_apply, smul_eq_mul]
    split
    · rw [mul_one]
      exact dyCoeff_bound F (gen_endpoint P i r) m
    · exact ⟨0, by simp, by simp⟩
  · rw [row_support_D]
    split
    · rw [rowTerm, Pi.smul_apply, ax92, Pi.single_apply, smul_eq_mul]
      split
      · obtain ⟨z, he, hb⟩ := dyCoeff_bound F (gen_block P i j r) m
        exact ⟨-z, by rw [mul_one, mul_neg, he, Int.cast_neg], by rwa [abs_neg]⟩
      · exact ⟨0, by simp, by simp⟩
    · exact ⟨0, by simp, by simp⟩

theorem rowT_bound (x : Axis n F.S) :
    ∃ z : ℤ, (2 : ℚ)^c * rowT P F i r m x = (z : ℚ) ∧ |z| ≤ 2^(2*c+1) := by
  obtain ⟨z, he, hb⟩ := row_subset_bound P F i r m univ x
  exact ⟨z, he, hb.trans (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2)
    (Nat.le_succ _))⟩

theorem rowW_bound (x : Axis n F.S) :
    ∃ z : ℤ, (2 : ℚ)^c * rowW P F i r m x = (z : ℚ) ∧ |z| ≤ 2^(2*c) :=
  row_subset_bound P F i r m (univ.filter (i ≤ ·)) x

theorem rowDiff_bound (x : Axis n F.S) :
    ∃ z : ℤ, (2 : ℚ)^c * (rowW P F i false m - rowW P F i true m) x =
       (z : ℚ) ∧ |z| ≤ 2^(2*c+1) := by
  obtain ⟨u, hu, hbu⟩ := rowW_bound P F i false m x
  obtain ⟨v, hv, hbv⟩ := rowW_bound P F i true m x
  refine ⟨u-v, ?_, ?_⟩
  · rw [Pi.sub_apply, mul_sub, hu, hv, Int.cast_sub]
  · rw [pow_succ, mul_two]
    exact (abs_sub u v).trans (add_le_add hbu hbv)

theorem highRow_bound (z : HighIdx n F.S F.I) (x : Axis n F.S) :
    ∃ w : ℤ, (2 : ℚ)^c * highRow P F z x = (w : ℚ) ∧ |w| ≤ 2^(2*c+1) := by
  rcases z with z | ⟨j, b, y⟩
  · rw [highRow, ax92, Pi.single_apply]
    split
    · refine ⟨2^c, by simp, ?_⟩
      rw [abs_of_pos (by positivity : (0 : ℤ) < 2^c)]
      exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
    · exact ⟨0, by simp, by simp⟩
  · exact rowT_bound P F j b y x

end End92
