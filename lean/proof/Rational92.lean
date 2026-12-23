import V09Heights

/-!
Specialize the exact effective subspace theorem to the three rational places
used for the rotation bound. The last module supplies the archived proof of
the quantified input. The dimension is arbitrary and the third frame may
be any independent rational frame with bounded cleared entries.
-/
open NumberField Height Module

namespace End92

private def coords92 (d : ℕ) (i : Fin d) : Fin d → ℚ := Pi.single i 1

private def forms92 {d : ℕ} (rows : Fin d → Fin d → ℚ) : Finset (Fin d → ℚ) :=
  Finset.univ.image (coords92 d) ∪ Finset.univ.image rows

private theorem formsCard92 {d : ℕ} (rows : Fin d → Fin d → ℚ) :
    (forms92 rows).card ≤ d + d := by
  refine (Finset.card_union_le _ _).trans ?_
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Nat.add_le_add (Finset.card_image_le (s := Finset.univ) (f := coords92 d))
      (Finset.card_image_le (s := Finset.univ) (f := rows))

private theorem formsHeight92 {d J : ℕ} (rows : Fin d → Fin d → ℚ)
    (hrows : ∀ i, ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^J ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^J) ∧ ∀ j, (q : ℚ) * rows i j = (z j : ℚ)) :
    ∀ l ∈ forms92 rows, logHeight (Fin.cons 1 l : Fin (d+1) → ℚ) / (↑(1 : ℕ) : ℝ) ≤ J := by
  intro l hl
  rw [Nat.cast_one, div_one]
  apply rationalRowHeight92
  rcases Finset.mem_union.mp hl with h | h
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    have hpow : 1 ≤ (2 : ℕ)^J := Nat.one_le_pow J 2 (by decide)
    refine ⟨1, one_ne_zero, by simpa using hpow, Pi.single i 1, fun j => ?_, fun j => ?_⟩
    · by_cases he : j = i
      · simpa [he] using hpow
      · simp [he]
    · by_cases he : j = i <;> simp [coords92, he]
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
    exact hrows i

private theorem thresholdMono92 {d D R t : ℕ} (hd : d ≤ D) (hr : R ≤ d+d) :
    (2 : ℝ) ^ ((16 * (d + R + 1)) ^ (3*d+37) * t^4 * (Nat.log 2 (2*t)+1)^3) ≤
    (2 : ℝ) ^ ((16 * (3*D + 1)) ^ (3*D+37) * t^4 * (Nat.log 2 (2*t)+1)^3) := by
  apply pow_le_pow_right₀ (by norm_num)
  refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
  have hbase : 16 * (d + R + 1) ≤ 16 * (3*D + 1) := by omega
  exact (Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by omega) (by omega))

open Classical in
private theorem large92 {d D R t J : ℕ} (hd : d ≤ D) (hr : R ≤ d+d) (ht : 0 < t)
    (v₂ v₃ : FinitePlace ℚ)
    (h₂ : Ideal.absNorm v₂.maximalIdeal.asIdeal = 2)
    (h₃ : Ideal.absNorm v₃.maximalIdeal.asIdeal = 3)
    (ne : v₂ ≠ v₃) {H : ℝ}
    (large : (2 : ℝ) ^ ((16 * (3*D + 1)) ^ (3*D + 37) * t^4 * (Nat.log 2 (2*t) + 1)^3) *
      (1 + (J : ℝ) + Real.log 6) ≤ Real.log H) :
    (2 : ℝ) ^ ((16 * (d + R + 1)) ^ (3*d+37) * (t-1+1)^4 *
      (Nat.log 2 ((1+1) * (t-1+1))+1)^3) *
      (1 + (J : ℝ) + Real.log |(discr ℚ : ℝ)| +
          (∑ v ∈ ({v₂,v₃} : Finset (FinitePlace ℚ)),
            Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / (↑(1 : ℕ) : ℝ)) ≤
        Real.log H / (↑(1 : ℕ) : ℝ) := by
  rw [Nat.sub_add_cancel ht, Rat.numberField_discr, Int.cast_one, abs_one, Real.log_one, add_zero,
    Finset.sum_pair ne, h₂, h₃, Nat.cast_one, div_one, div_one]
  simp only [Nat.cast_ofNat]
  rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
    show (2:ℝ) * 3 = 6 by norm_num]
  have h6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  exact (mul_le_mul_of_nonneg_right (thresholdMono92 hd hr) (by positivity)).trans large

open Classical in
private theorem small92 {d t : ℕ} (ht : 0 < t) (v₂ v₃ : FinitePlace ℚ) (ne : v₂ ≠ v₃)
    (x : Fin d → ℚ) (rows : Fin d → Fin d → ℚ)
    (small : (∏ i, Rat.infinitePlace (x i) / ⨆ j, Rat.infinitePlace (x j)) *
      ((∏ i, v₂ (x i) / ⨆ j, v₂ (x j)) * (∏ i, v₃ (rows i ⬝ᵥ x) / ⨆ j, v₃ (x j))) ≤
        mulHeight x ^ (-(d + 1 / (t:ℝ)) : ℝ)) :
    (∏ w : InfinitePlace ℚ, ∏ i, (w (coords92 d i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ ({v₂,v₃} : Finset (FinitePlace ℚ)), ∏ i,
        v ((if v = v₃ then rows else coords92 d) i ⬝ᵥ x) / ⨆ j, v (x j) ≤
        mulHeight x ^ (-(d + 1 / ((↑(t-1 : ℕ) : ℝ) + 1)) : ℝ) := by
  rw [Fintype.prod_unique, show (default : InfinitePlace ℚ) = Rat.infinitePlace from rfl,
    Rat.isReal_infinitePlace.mult_eq_one, Finset.prod_pair ne, ← Nat.cast_succ,
    show (t-1).succ = t by omega]
  simpa only [ne, ↓reduceIte, coords92, single_dotProduct, one_mul, pow_one] using small

/-- Apply the effective theorem to the coordinate frame at infinity and 2
and the given frame at 3. Only the third frame needs a nontrivial height bound. -/
theorem rationalST_of_effective (effective : EffectiveST)
    {d D t J K : ℕ} (ht : 0 < t) (hd : d ≤ D) (x : Fin d → ℚ) (hx : x ≠ 0)
    (rows : Fin d → Fin d → ℚ) (hli : LinearIndependent ℚ rows)
    (hrows : ∀ i, ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^J ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^J) ∧ ∀ j, (q : ℚ) * rows i j = (z j : ℚ))
    (small : ∀ v₂ v₃ : FinitePlace ℚ, v₂ (2 : ℚ) * 2 = 1 → v₃ (3 : ℚ) * 3 = 1 →
      (∏ i, Rat.infinitePlace (x i) / ⨆ j, Rat.infinitePlace (x j)) *
      ((∏ i, v₂ (x i) / ⨆ j, v₂ (x j)) * (∏ i, v₃ (rows i ⬝ᵥ x) / ⨆ j, v₃ (x j))) ≤
        mulHeight x ^ (-(d + 1 / (t:ℝ)) : ℝ))
    (large : (2 : ℝ) ^ ((16 * (3*D + 1)) ^ (3*D + 37) * t^4 * (Nat.log 2 (2*t) + 1)^3) *
      (1 + (J : ℝ) + Real.log 6) ≤ Real.log (mulHeight x))
    (land : Real.exp (4 ^ d * ((d : ℝ) + 1)^2 * (1 + (J : ℝ))) ≤ (2 : ℝ)^K) :
    ∃ z : Fin d → ℤ, z ≠ 0 ∧ (∀ j, (z j).natAbs ≤ 2^K) ∧ (fun i => (z i:ℚ)) ⬝ᵥ x = 0 := by
  classical
  obtain ⟨v₂, h₂, h₂', _⟩ := primePlace92 Nat.prime_two
  obtain ⟨v₃, h₃, h₃', _⟩ := primePlace92 Nat.prime_three
  have ne : v₂ ≠ v₃ := fun h => by rw [h, h₃] at h₂; contradiction
  have hci : LinearIndependent ℚ (coords92 d) := Pi.linearIndependent_single_one (Fin d) ℚ
  have hcm (i : Fin d) : coords92 d i ∈ forms92 rows :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hrm (i : Fin d) : rows i ∈ forms92 rows :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hs := small92 ht v₂ v₃ ne x rows (small v₂ v₃ (by simpa using h₂') (by simpa using h₃'))
  have hl := large92 hd (formsCard92 rows) ht v₂ v₃ h₂ h₃ ne large
  obtain ⟨y, hy, hdot, hb⟩ := effective (K := ℚ) (d := 1) (η := J)
    (Module.finrank_self ℚ) (forms92 rows) rfl (formsHeight92 rows hrows) {v₂, v₃}
    (fun _ => coords92 d) (fun v => if v = v₃ then rows else coords92 d)
    (fun _ => hcm) (fun v _ => by split <;> assumption)
    (fun _ => hci) (fun v _ => by split <;> assumption)
    (t-1) hx (H := mulHeight x) le_rfl hs hl
  rw [Nat.cast_one, div_one] at hb
  obtain ⟨z, hz, _, hd0, hb'⟩ := primitiveNormal92 hy hdot hb
  refine ⟨z, hz, fun i => ?_, hd0⟩
  have lim := (hb' i).trans land
  exact_mod_cast (show ((z i).natAbs : ℝ) ≤ (2:ℝ)^K by simpa using lim)

end End92
