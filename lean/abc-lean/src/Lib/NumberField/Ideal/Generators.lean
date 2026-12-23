import Mathlib

/-!
# Generators of the ring of integers modulo an ideal

This file shows that a finite quotient of the ring of integers of a number field `F` of degree `d`
is generated as a ring by `O(log d)` elements. Precisely, if `d ≤ 2 ^ l` and `I ≠ 0`, then `𝓞 F / I`
has `l + 2` generators (`exists_generators_mod_ideal`). They are a common primitive root modulo the
primes dividing `I`, `l` integers whose residues `0` and `1` distinguish the primes above one
rational prime, and a generator of the radical of `I` modulo `I`.
`New.WittVanishing.CriticalValue.SmallMultiples` uses this to write each class modulo a principal
ideal as the value of a polynomial over `ℤ` of low degree in few small integers.

Reference: Pleasants, The number of generators of the integers of a number field, Mathematika 21,
1974; as quoted in H. Smith, arXiv 1909.07184, §1, and Kravchenko, Mazur, Petrenko, arXiv 1406.6465.
-/

open Module Finset IsDedekindDomain

namespace NumberField

variable {F : Type*} [Field F] [NumberField F] {l : ℕ}

/-- If `F` has degree at most `2 ^ l`, the primes above a prime `p` of `ℤ` can be labelled by
distinct subsets of `Fin l`. -/
theorem exists_label_injOn_primesOver (hl : finrank ℚ F ≤ 2 ^ l) (p : Ideal ℤ)
    (prime : p.IsPrime) :
    ∃ label : Ideal (𝓞 F) → Finset (Fin l), Set.InjOn label (p.primesOver (𝓞 F)) := by
  have := (Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) p).fintype
  have card_le := calc Fintype.card (p.primesOver (𝓞 F))
    _ ≤ ∑ q : p.primesOver (𝓞 F), q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ := by
        rw [Fintype.card_eq_sum_ones]
        exact sum_le_sum fun q _ => mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)
    _ ≤ 2 ^ l := by rwa [Ideal.sum_ramification_inertia_eq_finrank, RingOfIntegers.rank]
  obtain ⟨f⟩ : Nonempty (p.primesOver (𝓞 F) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_finset, Fintype.card_fin])
  exact Set.exists_injOn_iff_injective.2 ⟨f, f.injective⟩

variable (hl : finrank ℚ F ≤ 2 ^ l) {I : Ideal (𝓞 F)} (hI : I ≠ 0)
include hl hI

/-- If `F` has degree at most `2 ^ l` and `I ≠ 0`, the quotient of `𝓞 F` by the radical of `I`, a
finite product of residue fields, is generated as a ring by `l + 1` elements. -/
theorem exists_generators_mod_radical : ∃ g : Fin (l + 1) → 𝓞 F,
    ∀ x, ∃ r ∈ Algebra.adjoin ℤ (Set.range g), x - r ∈ I.radical := by
  -- Modulo each prime `v` of `I`, let `g 0` be a primitive root `θ v`, and let `g (j + 1)` be `0`
  -- or `1` according as `j` is in the label of `v` or not. Then apply the Chinese remainder theorem
  -- in the ring `R` that they generate.
  let S := I.minimalPrimes
  have : Finite S := I.finite_minimalPrimes_of_isNoetherianRing
  have (v : S) : v.1.IsMaximal := v.2.isPrime.isMaximal (ne_bot_of_le_ne_bot hI v.2.le)
  let _ (v : S) := Ideal.Quotient.field v.1
  choose θ primitive using fun v : S => IsCyclic.exists_monoid_generator (α := (𝓞 F ⧸ v.1)ˣ)
  choose! labels injective using exists_label_injOn_primesOver hl
  let label (v : S) := labels (v.1.under ℤ) v
  choose g hg using fun j : Fin (l + 1) => Ideal.pi_quotient_surjective
    (fun v w ne => Ideal.isCoprime_of_isMaximal (Subtype.coe_ne_coe.2 ne))
    fun v : S => j.cases (θ v) fun j => if j ∈ label v then 0 else 1
  have bit_iff (v : S) (j : Fin l) : j ∈ label v ↔ g j.succ ∈ v.1 := by
    simp [← Ideal.Quotient.eq_zero_iff_mem, hg]
  let R := Algebra.adjoin ℤ (Set.range g)
  have g_mem (j) : g j ∈ R := Algebra.subset_adjoin (by simp)
  have : Algebra.IsIntegral R (𝓞 F) := .tower_top ℤ
  have coprime (v w : S) (ne : v ≠ w) : IsCoprime (v.1.under R) (w.1.under R) := by
    -- The prime of `R` under `v` determines the characteristic and the label of `v`.
    refine Ideal.isCoprime_of_isMaximal fun eq => ne (Subtype.ext ?_)
    have under_eq : v.1.under ℤ = w.1.under ℤ := by
      simpa only [Ideal.under_under] using congr(Ideal.under ℤ $eq)
    have label_eq : label v = label w := Finset.ext fun j => by
      rw [bit_iff, bit_iff]
      exact SetLike.ext_iff.1 eq ⟨g j.succ, g_mem _⟩
    exact injective _ (w.2.isPrime.under ℤ _) ⟨v.2.isPrime, ⟨under_eq.symm⟩⟩ ⟨w.2.isPrime, ⟨rfl⟩⟩
      (by simpa only [label, under_eq] using label_eq)
  refine ⟨g, fun x => ?_⟩
  -- Thanks to the primitive root, `R` maps onto each residue field.
  have onto (v : S) : ∃ r : R, x - r ∈ v.1 := by
    by_cases hx : x ∈ v.1
    · exact ⟨0, by simpa⟩
    obtain ⟨n, hn⟩ := primitive v (.mk0 _ (mt Ideal.Quotient.eq_zero_iff_mem.1 hx))
    refine ⟨⟨g 0, g_mem 0⟩ ^ n, Ideal.Quotient.eq.1 ?_⟩
    simpa [hg] using congrArg Units.val hn.symm
  choose r hr using onto
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : R, ∀ v, r₀ - r v ∈ v.1.under R :=
    Ideal.exists_forall_sub_mem_ideal coprime r
  refine ⟨r₀, r₀.2, I.sInf_minimalPrimes.le (Ideal.mem_sInf.2 fun v hv => ?_)⟩
  simpa using sub_mem (hr ⟨v, hv⟩) (hr₀ ⟨v, hv⟩)

/-- If `F` has degree at most `2 ^ l` and `I ≠ 0`, then `𝓞 F / I` is generated as a ring by `l + 2`
elements. -/
theorem exists_generators_mod_ideal :
    ∃ g : Fin (l + 2) → 𝓞 F, ∀ x, ∃ r ∈ Algebra.adjoin ℤ (Set.range g), x - r ∈ I := by
  -- Take generators `g` modulo the radical, and a generator `ϖ` of the radical modulo `I`.
  obtain ⟨g, onto⟩ := exists_generators_mod_radical hl hI
  obtain ⟨ϖ, radical_eq⟩ : ∃ ϖ, I ⊔ Ideal.span {ϖ} = I.radical :=
    exists_sup_span_eq Ideal.le_radical hI
  refine ⟨Fin.cons ϖ g, fun x => ?_⟩
  set R := Algebra.adjoin ℤ (Set.range (Fin.cons ϖ g))
  have ϖ_mem : ϖ ∈ R := Algebra.subset_adjoin (by simp)
  -- Expand `x` modulo `I` in powers of `ϖ`, with digits `s` from the ring of `g`.
  have expand (k : ℕ) : ∃ r ∈ R, ∃ y, x - r - y * ϖ ^ k ∈ I := by
    induction k with
    | zero => exact ⟨0, zero_mem R, x, by simp⟩
    | succ k ih =>
      obtain ⟨r, hr, y, rest⟩ := ih
      obtain ⟨s, hs, near⟩ := onto y
      obtain ⟨y', z, hz, digit⟩ : ∃ y', ∃ z ∈ I, y' * ϖ + z = y - s := by
        rwa [← Ideal.mem_span_singleton_sup, sup_comm, radical_eq]
      have s_mem : s ∈ R := Algebra.adjoin_mono (by simp) hs
      refine ⟨r + s * ϖ ^ k, add_mem hr (mul_mem s_mem (pow_mem ϖ_mem k)), y', ?_⟩
      convert add_mem rest (I.mul_mem_left (ϖ ^ k) hz) using 1
      linear_combination -ϖ ^ k * digit
  -- The expansion ends, because some power of `ϖ` lies in `I`.
  obtain ⟨k, nilpotent⟩ : ϖ ∈ I.radical :=
    radical_eq.le (Ideal.mem_sup_right (Ideal.mem_span_singleton_self ϖ))
  obtain ⟨r, hr, y, rest⟩ := expand k
  exact ⟨r, hr, by simpa using add_mem rest (I.mul_mem_left y nilpotent)⟩

end NumberField
