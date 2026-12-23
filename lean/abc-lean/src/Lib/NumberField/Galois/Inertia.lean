import Lib.NumberField.Discriminant.Different
import Lib.Valuation.Inertia.Field

/-!
# Inertia groups and criteria for unramified primes

This file gives criteria for a prime `w` of a number field `L` to be unramified over a subfield `K`.
The inertia group of `w` consists of the automorphisms that act as `x ↦ x` modulo `w`; `ActsAsPow`
says more generally that one acts as `x ↦ x ^ n`, which also covers Frobenius elements.
Let `O` be a valuation ring above `w` in a Galois extension of `K`, finite or not. Each member of
the inertia field of `O` has the value of a number in `K`. So if this field contains `L`, the
ramification index divides the order of a uniformiser and is one
(`ramificationIdx_eq_one_of_inertia_fixes`). A special case is that of `n`-th roots of numbers whose
orders are multiples of `n`, at a prime not dividing `n` (`ramificationIdx_eq_one_of_dvd_ord`). The
file is used in discriminant bounds, class field theory and integral models of curves.

Reference: Neukirch, Algebraic Number Theory, 1999, ch. I §9, ch. II §9; Serre, Local Fields, 1979.
-/

open Module Function IsDedekindDomain NumberField

/-- If the number of terms is a unit of `O`, then so is a sum of conjugates of a unit under elements
of the inertia group. -/
theorem ValuationSubring.valuation_sum_inertia {Ω G ι : Type*} [Field Ω] [Group G]
    [MulSemiringAction G Ω] {O : ValuationSubring Ω} {s : Finset ι} {σ : ι → G}
    (mem : ∀ i ∈ s, σ i ∈ O.inertia G) (tame : O.valuation s.card = 1) {u : Ω}
    (unit : O.valuation u = 1) : O.valuation (∑ i ∈ s, σ i • u) = 1 := by
  -- All terms are congruent to `u`.
  have multiple : O.valuation (∑ _ ∈ s, u) = 1 := by simp [unit, tame]
  rw [← multiple]
  refine O.valuation.map_eq_of_sub_lt ?_
  rw [multiple, ← Finset.sum_sub_distrib]
  exact O.valuation.map_sum_lt one_ne_zero fun i hi ↦
    mem i hi u (O.mem_of_valuation_le_one u unit.le)

namespace NumberField

variable {L : Type*} [Field L] {G : Type*} [Group G] [MulSemiringAction G L] {σ : G} {n : ℕ}
  {Q : HeightOneSpectrum (𝓞 L)}

/-- `σ` acts as `x ↦ x ^ n` on the integers of `L` modulo the prime `Q`. For `n = 1` this defines
the inertia group of `Q`, and for `n` the norm of the prime below `Q` the Frobenius elements at
`Q`. -/
def ActsAsPow (σ : G) (n : ℕ) (Q : HeightOneSpectrum (𝓞 L)) : Prop :=
  ∀ x : 𝓞 L, σ • x - x ^ n ∈ Q.asIdeal

@[simp] theorem actsAsPow_one_iff : ActsAsPow σ 1 Q ↔ σ ∈ Q.asIdeal.inertia G := by
  simp [ActsAsPow]

/-- If `σ` acts as `x ↦ x ^ n` modulo `Q`, then `σ ^ j` acts as `x ↦ x ^ n ^ j`. -/
theorem ActsAsPow.pow (acts : ActsAsPow σ n Q) (j : ℕ) : ActsAsPow (σ ^ j) (n ^ j) Q := by
  intro x
  simp only [ActsAsPow, ← Ideal.Quotient.eq] at acts ⊢
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_smul, acts, map_pow, ih, ← map_pow, ← pow_mul, pow_succ]

end NumberField

namespace IsDedekindDomain.HeightOneSpectrum

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
  (w : HeightOneSpectrum (𝓞 L)) {G : Type*} [Group G] [MulSemiringAction G L]

/-! ### The inertia group and the inertia field -/

/-- If the congruence `σ a ≡ a ^ q` modulo `w` holds for all `a ∈ 𝓞 L`, it holds for all elements of
`L` that are integral at `w`. -/
theorem valuation_smul_sub_pow_lt_one {σ : G} {q : ℕ} (hσ : ActsAsPow σ q w) {x : L}
    (hx : w.valuation L x ≤ 1) : w.valuation L (σ • x - x ^ q) < 1 := by
  -- Write `x = a / b` with `b` a unit at `w`, and divide the congruence for `a` by that for `b`.
  have integral (a : 𝓞 L) : w.valuation L (σ • (a : L) - (a : L) ^ q) < 1 :=
    (w.valuation_lt_one_iff_mem (σ • a - a ^ q)).mpr (hσ a)
  obtain ⟨a, b, hab⟩ := w.exists_primeCompl_mul_eq_of_integer x hx
  have unit : w.valuation L (b.1 : L) = 1 := w.valuation_eq_one_iff_notMem.mpr b.2
  refine (w.valuation L).map_sub_lt_one_of_map_mul_sub_mul_lt_one
    (by simpa using pow_le_one' hx q) (by simp [unit])
    (integral b) ?_
  rw [← smul_mul', ← mul_pow, hab]
  exact integral a

variable [Algebra K L]

variable {w} in
/-- If `L / K` is Galois, each member of the inertia field at `w` has the absolute value of a
number in `K`. -/
theorem exists_abs_eq_of_mem_inertiaField [IsGalois K L] {x : L}
    (mem : x ∈ w.valuationRing.inertiaField K) :
    ∃ a : K, ((Place.finite w).under K).abs a = (Place.finite w).abs x := by
  obtain ⟨a, same⟩ := w.valuationRing.exists_valuation_eq_of_mem_inertiaField
    (AlgEquiv.isLocallyConstant_smul K) mem
  replace same : w.valuation L (algebraMap K L a) = w.valuation L x :=
    (w.valuation L).isEquiv_valuation_valuationSubring.eq_iff.2 same
  exact ⟨a, by simp only [← Place.abs_algebraMap, le_antisymm_iff, Place.abs_finite_le_iff, same.le,
    same.ge, and_self]⟩

/-! ### Unramified primes -/

section Above

variable {Ω : Type*} [Field Ω] [Algebra K Ω] [Algebra L Ω] [IsScalarTower K L Ω]
  {O : ValuationSubring Ω} (hO : O.LiesOver w.valuationRing)
include hO

/-- Let `O` be a valuation ring above `w`. If each number in `L` has the value of a number in `K`,
then `w` is unramified over `K`. -/
theorem ramificationIdx_eq_one_of_valuation_eq
    (same : ∀ x, ∃ a, O.valuation (algebraMap L Ω x) = O.valuation (algebraMap K Ω a)) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  -- The ramification index divides the order of a uniformiser `x`.
  obtain ⟨x, -, ord_x⟩ := w.exists_ord_eq L 1
  obtain ⟨a, eq⟩ := same x
  rw [IsScalarTower.algebraMap_apply K L] at eq
  have ord_a : w.asIdeal.ramificationIdx (𝓞 K) * (w.under (𝓞 K)).ord a = 1 := by
    rw [← ord_algebraMap, ← ord_x]
    exact Valuation.ord_congr _ (hO.comap_isEquiv.eq_iff.1 eq.symm)
  exact mod_cast Int.eq_one_of_mul_eq_one_right (by positivity) ord_a

/-- **Criterion for unramified primes.** Embed `L` in a Galois extension `Ω` of `K`, finite or
not, with a valuation ring `O` above `w`. If the inertia field of `O` contains generators of `L`,
then `w` is unramified over `K`. -/
theorem ramificationIdx_eq_one_of_inertia_fixes [IsGalois K Ω] {T : Set L}
    (hT : IntermediateField.adjoin K T = ⊤) (mem : ∀ t ∈ T, algebraMap L Ω t ∈ O.inertiaField K) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  -- The inertia field contains `L`, and its members have the values of numbers in `K`.
  have contains : ⊤ ≤ (O.inertiaField K).comap (IsScalarTower.toAlgHom K L Ω) :=
    hT ▸ IntermediateField.adjoin_le_iff.2 mem
  exact w.ramificationIdx_eq_one_of_valuation_eq hO fun x ↦
    (O.exists_valuation_eq_of_mem_inertiaField (AlgEquiv.isLocallyConstant_smul K)
      (contains trivial)).imp fun _ ↦ Eq.symm

end Above

/-- Let `L` be generated over `K` by `n`-th roots of elements whose orders at the prime below `w`
are multiples of `n`. If `w` does not divide `n`, then `w` is unramified over `K`. -/
theorem ramificationIdx_eq_one_of_dvd_ord {T : Set L}
    (hT : IntermediateField.adjoin K T = ⊤) {n : ℕ} (hn : ¬w.p ∣ n)
    (pow_eq : ∀ t ∈ T, ∃ a : K, (n : ℤ) ∣ (w.under (𝓞 K)).ord a ∧ t ^ n = algebraMap K L a) :
    w.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  let ι := IsScalarTower.toAlgHom K L (AlgebraicClosure L)
  obtain ⟨O, hO⟩ := w.valuationRing.exists_liesOver (L := AlgebraicClosure L)
  have tame : O.valuation (n : AlgebraicClosure L) = 1 := hO.valuation_natCast_eq_one_iff.2 hn
  refine w.ramificationIdx_eq_one_of_inertia_fixes hO hT fun t ht ⟨τ, hτ⟩ ↦ ?_
  obtain ⟨a, ⟨k, ord_a⟩, root⟩ := pow_eq t ht
  obtain rfl | ne := eq_or_ne t 0
  · simp
  -- If `a` has the order `n k` and `y ∈ K` the order `k`, then `u = t / y` is a root of a unit.
  obtain ⟨y, hy, ord_y⟩ := (w.under (𝓞 K)).exists_ord_eq K k
  let u := t / algebraMap K L y
  have a_ne : a ≠ 0 := by simpa [root] using pow_ne_zero n ne
  have power : ι u ^ n = ι (algebraMap K L (a / y ^ n)) := by simp [u, div_pow, ← map_pow, root]
  have unit : O.valuation (ι u ^ n) = 1 := by
    rw [power]
    refine hO.valuation_algebraMap_eq_one_iff.2 (w.valuation_algebraMap_eq_one_iff.2 ?_)
    simp [valuation_eq_exp_neg_ord, a_ne, hy, ord_a, ord_y]
  -- Inertia acts as `x ↦ x ^ 1` on residues and fixes `u ^ n`, so it fixes `u`.
  have fixed : τ (ι u) = ι u ^ 1 :=
    O.valuation.apply_eq_pow_of_pow (by simpa using! hτ) tame unit (by simp [power])
  simpa [u, hy] using! fixed

end IsDedekindDomain.HeightOneSpectrum
