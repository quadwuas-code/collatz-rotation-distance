import Spec92

/-!
Rational height lemmas for the two-frame application.

The quantified proposition is the signature of Theorems.schmidt_subspace_effective.
The final specialization instantiates this argument with the upstream proof.
The place construction, denominator lemma and primitive normal are adapted from
Seat5Places, Lib/LinearAlgebra/Denominator/Basic and Seat5Limited in archive v1.0.
-/
open NumberField Height Module

namespace End92

private theorem span_norm_nat (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 ℚ)}) = n := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank, Module.finrank_self, pow_one]

/-- For each rational prime, use its principal ideal in the ring of integers.
The multiplicity of this ideal in itself is one. On integers prime to it the
associated finite place has value one. -/
theorem primePlace92 {p : ℕ} (hp : p.Prime) :
    ∃ v : FinitePlace ℚ, Ideal.absNorm v.maximalIdeal.asIdeal = p ∧
      v (p : ℚ) * (p : ℝ) = 1 ∧
      ∀ n : ℕ, ¬ p ∣ n → v (n : ℚ) = 1 := by
  let I := Ideal.span {(p : 𝓞 ℚ)}
  have hnorm : Ideal.absNorm I = p := span_norm_nat p
  have hirr : Irreducible (Ideal.absNorm I) := by
    rw [hnorm, Nat.irreducible_iff_prime]
    exact Nat.prime_iff.mp hp
  let P : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    ⟨I, Ideal.isPrime_of_irreducible_absNorm hirr,
      fun h => hp.ne_zero (hnorm.symm.trans (Ideal.absNorm_eq_zero_iff.mpr h))⟩
  let v : FinitePlace ℚ := FinitePlace.mk P
  have hv : v.maximalIdeal.asIdeal = I := by
    rw [show v = FinitePlace.mk P from rfl, FinitePlace.maximalIdeal_mk]
  refine ⟨v, hv ▸ hnorm, ?_, ?_⟩
  · have hp' : (p : 𝓞 ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have h := v.apply_mul_absNorm_pow_eq_one hp'
    have hm : multiplicity I (Ideal.span {(p : 𝓞 ℚ)}) = 1 :=
      (Ideal.irreducible_of_irreducible_absNorm hirr).multiplicity_self
    rw [hv, hnorm, hm, pow_one, RingOfIntegers.coe_eq_algebraMap, map_natCast] at h
    exact h
  · intro n hn
    have notmem : (n : 𝓞 ℚ) ∉ v.maximalIdeal.asIdeal := by
      intro h
      have d := map_dvd Ideal.absNorm (Ideal.dvd_span_singleton.mpr h)
      rw [hv, hnorm, span_norm_nat] at d
      exact hn d
    have h := (FinitePlace.norm_eq_one_iff_notMem ℚ v.maximalIdeal (n : 𝓞 ℚ)).mpr notmem
    rw [map_natCast, FinitePlace.norm_embedding_eq] at h
    exact h

/-- Some positive integer multiple of a rational vector is an integer vector. -/
private theorem clearDenom92 {ι : Type*} [Finite ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : ι → ℤ, (↑) ∘ a = m • x := by
  obtain ⟨⟨d, hd⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) x
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hd)
  choose a ha using integral
  exact ⟨m, Int.natCast_pos.mp hd, a, funext fun i ↦ by simpa using ha i⟩

/-- Clearing denominators and removing the common factor preserves the projective
height. Hence the height bound controls every integer coefficient individually. -/
theorem primitiveNormal92 {n : ℕ} {x y : Fin n → ℚ} {B : ℝ}
    (hy : y ≠ 0) (orthogonal : y ⬝ᵥ x = 0) (bound : logHeight y ≤ B) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ Finset.univ.gcd z = 1 ∧
      ((↑) ∘ z : Fin n → ℚ) ⬝ᵥ x = 0 ∧ ∀ i, |(z i : ℝ)| ≤ Real.exp B := by
  have : Nonempty (Fin n) := (Function.ne_iff.mp hy).nonempty
  obtain ⟨m, hm, a, ha⟩ := clearDenom92 y
  have ma : ((↑) ∘ a : Fin n → ℚ) = (m : ℚ) • y := by
    rw [ha, Nat.cast_smul_eq_nsmul]
  have mq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha0 : ((↑) ∘ a : Fin n → ℚ) ≠ 0 := ma ▸ smul_ne_zero mq hy
  obtain ⟨z, hz, hg⟩ := Finset.univ.extract_gcd a Finset.univ_nonempty
  let g : ℚ := (Finset.univ.gcd a : ℤ)
  have gz : ((↑) ∘ a : Fin n → ℚ) = g • ((↑) ∘ z : Fin n → ℚ) := by
    ext i
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, g, hz i (Finset.mem_univ _),
      Int.cast_mul]
  have g0 : g ≠ 0 := fun h => ha0 (by rw [gz, h, zero_smul])
  have z0 : z ≠ 0 := fun h => ha0 (by
    rw [gz, h]
    have zero : ((↑) ∘ (0 : Fin n → ℤ) : Fin n → ℚ) = 0 := by ext; simp
    rw [zero, smul_zero])
  refine ⟨z, z0, hg, ?_, fun i ↦ ?_⟩
  · apply (smul_eq_zero_iff_right g0).mp
    rw [← smul_dotProduct, ← gz, ma, smul_dotProduct, orthogonal, smul_zero]
  · have h : logHeight ((↑) ∘ z : Fin n → ℚ) ≤ B := by
      rw [← logHeight_smul_eq_logHeight _ g0, ← gz, ma, logHeight_smul_eq_logHeight _ mq]
      exact bound
    rw [Rat.logHeight_eq_max_abs_of_gcd_eq_one hg] at h
    refine le_trans ?_ ((Real.le_exp_log _).trans (Real.exp_le_exp.mpr h))
    exact_mod_cast Finite.le_ciSup (fun j => |z j|) i


/-- An integral representative bounds the projective height, even without
coprime entries. The finite factor estimate follows Theorems.Bridge.Subspace. -/
theorem intHeightLe92 {n : ℕ} (x : Fin n → ℤ) (hz : x ≠ 0)
    {M : ℕ} (bound : ∀ i, (x i).natAbs ≤ M) :
    mulHeight (fun i => (x i : ℚ)) ≤ (M : ℝ) := by
  have : Nonempty (Fin n) := (Function.ne_iff.mp hz).nonempty
  have h0 : (fun i => (x i : ℚ)) ≠ 0 := by simpa [funext_iff] using hz
  have finite_part : ∏ᶠ v : FinitePlace ℚ, ⨆ j, v (x j) ∈ Set.Icc (0 : ℝ) 1 := by
    refine finprod_induction (· ∈ Set.Icc (0 : ℝ) 1) (by simp)
      (fun a b ha hb ↦
        ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩) fun v ↦ ?_
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    exact ⟨Real.iSup_nonneg fun _ ↦ apply_nonneg v _, Real.iSup_le
      (fun j ↦ hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v))
      zero_le_one⟩
  rw [NumberField.mulHeight_eq h0, Fintype.prod_unique,
    show (default : InfinitePlace ℚ) = Rat.infinitePlace from rfl,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  refine (mul_le_of_le_one_right (Real.iSup_nonneg fun _ ↦ apply_nonneg _ _) finite_part.2).trans ?_
  refine ciSup_le fun i ↦ ?_
  rw [Rat.infinitePlace_apply, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast, Rat.cast_natCast]
  exact_mod_cast bound i

/-- An integral common denominator and cleared numerators bounded by 2^J
give a natural log height bound J on the affine row. -/
theorem rationalRowHeight92 {d J : ℕ} (row : Fin d → ℚ)
    (h : ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^J ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^J) ∧ ∀ j, (q : ℚ) * row j = (z j : ℚ)) :
    logHeight (Fin.cons 1 row : Fin (d+1) → ℚ) ≤ (J : ℝ) := by
  obtain ⟨q, hq, hq', z, hz, hrow⟩ := h
  let w : Fin (d+1) → ℤ := Fin.cons q z
  have hw : w ≠ 0 := fun e => hq (by simpa [w] using congrFun e 0)
  have he : (q : ℚ) • (Fin.cons 1 row : Fin (d+1) → ℚ) = fun i => (w i : ℚ) := by
    ext i
    cases i using Fin.cases with
    | zero => simp [w]
    | succ j => simp [w, hrow]
  have hb : ∀ i, (w i).natAbs ≤ 2^J := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [w] using hq'
    | succ j => simpa [w] using hz j
  rw [← logHeight_smul_eq_logHeight _ (show (q : ℚ) ≠ 0 by exact_mod_cast hq),
    he, logHeight_eq_log_mulHeight]
  refine (Real.log_le_log (mulHeight_pos _) (intHeightLe92 w hw hb)).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have h2 : Real.log 2 ≤ 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num))
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) h2

end End92
