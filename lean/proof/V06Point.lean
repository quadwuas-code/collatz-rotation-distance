import Mathlib.NumberTheory.Height.NumberField

/-! Projective multiplicative height of a positive integral point over ℚ. -/
open Height Finset
namespace End92

private theorem natGcdCast92 {d : ℕ} (S : Finset (Fin d)) (Y : Fin d → ℕ) :
    S.gcd (fun i => (Y i : ℤ)) = (↑(S.gcd Y) : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.gcd_insert, Finset.gcd_insert, ih]
    rfl

theorem pointGcdPos92 {d : ℕ} [NeZero d] (X : Fin d → ℕ) (hx : ∀ i, 0 < X i) :
    0 < univ.gcd X := by
  exact Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨0, mem_univ _, (hx 0).ne'⟩)

/-- A primitive representative can be used to compute the projective height. -/
theorem pointPrimitive92 {d : ℕ} [NeZero d] (X : Fin d → ℕ) (hx : ∀ i, 0 < X i)
    (Y : Fin d → ℕ) (hY : ∀ i, X i = univ.gcd X * Y i) (h1 : univ.gcd Y = 1) :
    mulHeight (fun i => (X i : ℚ)) = (↑(univ.sup Y) : ℝ) := by
  have hg : (↑(univ.gcd X) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pointGcdPos92 X hx).ne'
  have hcast : univ.gcd (fun i => (Y i : ℤ)) = 1 := by
    rw [natGcdCast92, h1, Nat.cast_one]
  have hvec : (fun i => (X i : ℚ)) =
      (↑(univ.gcd X) : ℚ) • (Int.cast ∘ (fun i => (Y i : ℤ)) : Fin d → ℚ) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Int.cast_natCast, hY i,
      Nat.cast_mul]
  have hsup : (⨆ i, |(Y i : ℤ)|) = (↑(univ.sup Y) : ℤ) := by
    apply le_antisymm
    · apply ciSup_le
      intro i
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast (Finset.le_sup (f := Y) (mem_univ i))
    · obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup univ_nonempty Y
      rw [hi]
      exact (le_abs_self _).trans (Finite.le_ciSup (fun j => |(Y j : ℤ)|) i)
  rw [hvec, mulHeight_smul_eq_mulHeight _ hg, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hcast,
    hsup, Int.cast_natCast]

/-- Each point height is the archimedean maximum divided by the full gcd. -/
theorem pointHeight92 {d : ℕ} [NeZero d] (X : Fin d → ℕ) (hx : ∀ i, 0 < X i) :
    mulHeight (fun i => (X i : ℚ)) = (↑(univ.sup X) : ℝ) / (↑(univ.gcd X) : ℝ) := by
  obtain ⟨Y, hY, h1⟩ := univ.extract_gcd X univ_nonempty
  have hy : ∀ i, X i = univ.gcd X * Y i := fun i => hY i (mem_univ i)
  have hs : univ.sup X = univ.gcd X * univ.sup Y := by
    apply le_antisymm
    · apply Finset.sup_le
      intro i _
      rw [hy i]
      exact Nat.mul_le_mul_left _ (Finset.le_sup (mem_univ i))
    · obtain ⟨i, _, hi⟩ := univ.exists_mem_eq_sup univ_nonempty Y
      rw [hi, ← hy i]
      exact Finset.le_sup (mem_univ i)
  rw [pointPrimitive92 X hx Y hy h1, hs, Nat.cast_mul]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (pointGcdPos92 X hx).ne')).mpr
  exact mul_comm _ _

theorem pointHeightUpper92 {d a t : ℕ} [NeZero d] (X : Fin d → ℕ) (hx : ∀ i, 0 < X i)
    (hmax : ∀ i, X i ≤ 2^(t*a)) :
    mulHeight (fun i => (X i : ℚ)) ≤ (2:ℝ)^(t*a) := by
  have hg : (1 : ℝ) ≤ (↑(univ.gcd X) : ℝ) := by exact_mod_cast pointGcdPos92 X hx
  have hs : univ.sup X ≤ 2^(t*a) := Finset.sup_le fun i _ => hmax i
  rw [pointHeight92 X hx]
  exact (div_le_self (Nat.cast_nonneg _) hg).trans (by exact_mod_cast hs)

end End92
