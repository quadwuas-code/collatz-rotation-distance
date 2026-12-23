import Lib.NumberField.Place.AbsoluteValue
import Lib.Group.AbelianIndex
import Lib.NumberField.Order
import Lib.NumberField.Ideal.Count
import Lib.Valuation.Congruence

/-!
# Divisors, ray groups and norms

This file defines the ray groups of a number field `K`, for class field theory and for Hecke
L-functions. Fractional ideals are written additively, as divisors: finite integer combinations of
finite primes (`Divisor`); the ideal of `-a` is `Divisor.sections a`. For a set `S` of primes and a
natural number `c`, the ray group (`Divisor.ray`) consists of the divisors of the elements that are
units congruent to one modulo `c` at `S`; there is no condition at the real places. The ray class
group is the quotient of all divisors by the ray group and the divisors supported on `S`.

For `c ≠ 0` its exponent is at most `(c * |discr K|!) ^ [K : ℚ]`
(`Divisor.exists_nsmul_mem_sup_ray`): one counts the residues modulo `c`, and by Minkowski's bound
every ideal class holds an ideal that divides `|discr K|!`. The norm from a finite extension `L`
maps ray groups of `L` into ray groups of `K` (`Divisor.ray_le_comap_norm`). The last section
proves the `S`-unit theorem, on finite generation and rank (`finite_and_finrank_unit`).

Reference: Milne, Class Field Theory (notes v4.03, 2020), V Thm 1.7.
-/

open IsDedekindDomain Ideal Module
open scoped nonZeroDivisors

namespace NumberField

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-! ### Elements congruent to one -/

/-- The valuation of `m` is less than one at a prime that divides `m`. -/
theorem valuation_lt_one_of_mem_primesDividing {m : ℕ} {v} (hv : v ∈ primesDividing K m) :
    v.valuation K m < 1 :=
  (v.valuation_lt_one_iff_mem (K := K) m).2 (v.natCast_mem_iff.2 hv)

variable {K} in
/-- A prime of `K` does not divide `m` if and only if its norm is prime to `m`. -/
theorem notMem_primesDividing_iff {m : ℕ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∉ primesDividing K m ↔ (absNorm v.asIdeal).Coprime m := by
  rw [← pow_inertiaDeg v.p, Nat.coprime_pow_left_iff (v.asIdeal.inertiaDeg_pos ℤ)]
  exact v.prime_p.coprime_iff_not_dvd.symm

variable {K} in
/-- The primes of `L` that lie above a prime of `S`. -/
abbrev primesLyingOver (S : Set (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 L)) :=
  {w | w.under (𝓞 K) ∈ S}

section Congruent

variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))

/-- The subgroup of `Kˣ`, written additively, of the elements that are units at the primes of `S`
and congruent to one modulo `c` there. -/
def congruentOne (c : ℕ) : AddSubgroup (Additive Kˣ) where
  carrier := {x | ∀ v ∈ S, x.toMul ∈ (v.valuation K).higherUnits (v.valuation K c)}
  zero_mem' _ _ := one_mem _
  add_mem' hx hy v hv := mul_mem (hx v hv) (hy v hv)
  neg_mem' hx v hv := inv_mem (hx v hv)

variable {c r : ℕ}

/-- A congruence to one modulo `r` at `T` implies one modulo any divisor of `r` at any subset of
`T`. -/
theorem congruentOne_mono {S T : Set (HeightOneSpectrum (𝓞 K))} (subset : S ⊆ T) (dvd : c ∣ r) :
    congruentOne T r ≤ congruentOne S c := fun _ hx v hv =>
  ⟨(hx v (subset hv)).1, (hx v (subset hv)).2.trans (Valuation.map_natCast_le_of_dvd _ dvd)⟩

/-- If all primes of `S` divide `c`, membership in `congruentOne S c` is just the congruence `x ≡ 1`
modulo `c` at `S`: it forces `x` to be a unit there. -/
theorem mem_congruentOne {S} (subset : S ⊆ primesDividing K c) {x : Additive Kˣ} :
    x ∈ congruentOne S c ↔ ∀ v ∈ S, v.valuation K (x.toMul - 1) ≤ v.valuation K c :=
  forall₂_congr fun v hv =>
    (v.valuation K).mem_higherUnits (valuation_lt_one_of_mem_primesDividing K (subset hv))

/-- Let the elements of `A` be units at `S`, and let `f` map `A` to a finite set `X`, such that
elements with the same value are congruent modulo `c` at `S`. Then the elements congruent to one
modulo `c` have finite index in `A`, at most `|X|`. -/
theorem relIndex_congruentOne_mem_Icc_card {A : AddSubgroup (Additive Kˣ)} {X : Type*} [Finite X]
    (unit : ∀ (x : A) (v : S), v.1.valuation K x.1.toMul = 1) (f : A → X)
    (congruent : ∀ x y, f x = f y →
      ∀ v : S, v.1.valuation K (x.1.toMul - y.1.toMul) ≤ v.1.valuation K c) :
    (congruentOne S c).relIndex A ∈ Set.Icc 1 (Nat.card X) :=
  AddSubgroup.index_mem_Icc_of_fibers f fun x y same v hv => by
    simp [Valuation.higherUnits, unit _ ⟨v, hv⟩, inv_mul_eq_div, div_sub_one,
      congruent x y same ⟨v, hv⟩]

/-- For `r ≠ 0`, the elements congruent to one modulo `c r` at `S` have finite index, at most
`r ^ [K : ℚ]`, in those congruent to one modulo `c`. -/
theorem relIndex_congruentOne_mul_mem_Icc_pow_finrank (c : ℕ) (hr : r ≠ 0) :
    (congruentOne S (c * r)).relIndex (congruentOne S c) ∈ Set.Icc 1 (r ^ finrank ℚ K) := by
  -- The multiples of `c` at `S` form a group `𝔞` of rank at most `[K : ℚ]`. The class of `x` modulo
  -- `c r` is determined by that of `x - 1` in `𝔞 / r 𝔞`.
  let 𝔞 : AddSubgroup K := ⨅ v : S, (v.1.valuation K).leAddSubgroup (v.1.valuation K c)
  have rank_le : Module.rank ℤ 𝔞 ≤ finrank ℚ K := by
    rw [finrank_eq_rank, IsFractionRing.rank_right_eq ℤ ℚ K]
    exact 𝔞.toIntSubmodule.rank_le
  let multiples := (nsmulAddMonoidHom (α := 𝔞) r).range
  obtain ⟨pos, index_le⟩ : multiples.index ∈ Set.Icc 1 (r ^ finrank ℚ K) :=
    AddSubgroup.index_range_nsmul_mem_Icc rank_le hr
  have : multiples.FiniteIndex := ⟨Nat.one_le_iff_ne_zero.1 pos⟩
  let invariant (x : congruentOne S c) : 𝔞 ⧸ multiples :=
    (⟨x.1.toMul - 1, AddSubgroup.mem_iInf.2 fun v => (x.2 v v.2).2⟩ : 𝔞)
  refine Set.Icc_subset_Icc_right index_le <|
    relIndex_congruentOne_mem_Icc_card S (fun x v => (x.2 v v.2).1) invariant fun x y eq v => ?_
  -- If the classes agree, then `x - y = z r` with `z` in `𝔞`, a multiple of `c r` at `v`.
  obtain ⟨z, hz⟩ := QuotientAddGroup.eq_iff_sub_mem.1 eq
  have sub_eq : (x.1.toMul - y.1.toMul : K) = z * r := by
    simpa [mul_comm] using congr(($hz : K)).symm
  have z_le : v.1.valuation K z ≤ v.1.valuation K c := AddSubgroup.mem_iInf.1 z.2 v
  grw [sub_eq, Nat.cast_mul, map_mul, map_mul, z_le]

/-- If `x` is congruent to one modulo `c` above `S`, then its norm is so at `S`. -/
theorem norm_mem_congruentOne {x : Lˣ} (hx : .ofMul x ∈ congruentOne (primesLyingOver L S) c) :
    .ofMul (Units.map (Algebra.norm K) x) ∈ congruentOne S c := by
  -- The norm is the product of the conjugates, and these are near one at a prime `w` of the normal
  -- closure `N` above `v`.
  intro v hv
  let Ω := AlgebraicClosure L
  let N := IntermediateField.normalClosure K L Ω
  have : NumberField N := .of_module_finite K N
  obtain ⟨w, rfl⟩ := under_surjective N v
  let u := w.valuation N
  have conjugate (σ : L →ₐ[K] N) : x.map σ ∈ u.higherUnits (u c) := by
    let := σ.toAlgebra
    exact (Valuation.map_mem_higherUnits_iff w.valuation_algebraMap_le_iff).2
      (hx (w.under (𝓞 L)) (by simpa [w.under_under] using hv))
  have norm_eq : (x.map (Algebra.norm K)).map (algebraMap K N) =
      ∏ σ : L →ₐ[K] N, (x.map σ : Nˣ) := by
    ext
    simpa [← (normalClosure.algHomEquiv K L Ω).prod_comp]
      using! Algebra.norm_eq_prod_embeddings K Ω x.1
  refine (Valuation.map_mem_higherUnits_iff w.valuation_algebraMap_le_iff).1 ?_
  simpa [norm_eq] using prod_mem fun σ _ => conjugate σ

end Congruent

/-! ### The divisors of elements and of ideals -/

/-- The divisors of `K`: the free abelian group on its finite primes. This is the group of nonzero
fractional ideals, written additively; there is no archimedean part. -/
abbrev Divisor := HeightOneSpectrum (𝓞 K) →₀ ℤ

namespace Divisor

/-- The principal divisor of a nonzero element: the sum of the primes, each multiplied by the order
of the element there. -/
noncomputable def principal : Additive Kˣ →+ Divisor K where
  toFun x := .ofSupportFinite (fun v => v.ord (x.toMul : K))
    (HeightOneSpectrum.hasFiniteSupport_ord _)
  map_zero' := Finsupp.ext fun _ => Valuation.ord_one _
  map_add' x y := Finsupp.ext fun _ => Valuation.ord_mul _ x.toMul.ne_zero y.toMul.ne_zero

variable {K}

@[simp] theorem principal_apply (x : Kˣ) (v : HeightOneSpectrum (𝓞 K)) :
    principal K (.ofMul x) v = v.ord (x : K) := rfl

section OfIdeal

open FractionalIdeal

variable {𝔞 𝔟 : FractionalIdeal (𝓞 K)⁰ K} {a : Divisor K}

/-- The divisor of a nonzero fractional ideal, given by the exponents of its prime factorisation.
The zero ideal is sent to zero. -/
noncomputable def ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) : Divisor K :=
  .ofSupportFinite (𝔟.count K ·) 𝔟.finite_factors

theorem ofIdeal_apply (v : HeightOneSpectrum (𝓞 K)) : ofIdeal 𝔟 v = 𝔟.count K v := rfl

/-- The divisor of a product of nonzero ideals is the sum of their divisors. -/
theorem ofIdeal_mul (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal (𝔞 * 𝔟) = ofIdeal 𝔞 + ofIdeal 𝔟 :=
  Finsupp.ext fun v => count_mul K v h𝔞 h𝔟

theorem ofIdeal_pow (n : ℕ) : ofIdeal (𝔟 ^ n) = n • ofIdeal 𝔟 :=
  Finsupp.ext fun v => count_pow K v n 𝔟

theorem ofIdeal_inv : ofIdeal 𝔟⁻¹ = -ofIdeal 𝔟 := Finsupp.ext fun v => count_inv K v 𝔟

@[simp] theorem ofIdeal_one : ofIdeal (1 : FractionalIdeal (𝓞 K)⁰ K) = 0 :=
  Finsupp.ext (count_one K)

@[simp] theorem ofIdeal_asIdeal (v : HeightOneSpectrum (𝓞 K)) :
    ofIdeal (K := K) v.asIdeal = .single v 1 := by
  classical
  ext w
  rw [ofIdeal_apply, count_maximal, Finsupp.single_apply]

/-- The divisor of a nonzero element is that of the fractional ideal it generates. -/
theorem principal_eq_ofIdeal (x : Kˣ) :
    principal K (.ofMul x) = ofIdeal (spanSingleton _ (x : K)) :=
  Finsupp.ext fun v => v.ord_eq_count _

/-- To divide is to contain: on nonzero ideals the divisor reverses inclusion. -/
theorem ofIdeal_le_ofIdeal (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 ≤ ofIdeal 𝔟 ↔ 𝔟 ≤ 𝔞 :=
  (le_iff_forall_count_le h𝔟 h𝔞).symm

/-- A nonzero ideal is determined by its divisor. -/
theorem ofIdeal_inj (h𝔞 : 𝔞 ≠ 0) (h𝔟 : 𝔟 ≠ 0) : ofIdeal 𝔞 = ofIdeal 𝔟 ↔ 𝔞 = 𝔟 := by
  rw [le_antisymm_iff, ofIdeal_le_ofIdeal h𝔞 h𝔟, ofIdeal_le_ofIdeal h𝔟 h𝔞, ge_antisymm_iff]

/-- An element has trivial divisor if and only if it is a unit of the ring of integers. -/
theorem principal_eq_zero_iff {x : Kˣ} : principal K (.ofMul x) = 0 ↔
    ∃ u : (𝓞 K)ˣ, Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K) u = x := by
  -- Both sides say that `x` generates the same ideal as `1`.
  have same_ideal :
      principal K (.ofMul x) = 0 ↔ spanSingleton (𝓞 K)⁰ 1 = spanSingleton _ (x : K) := by
    rw [principal_eq_ofIdeal, map_one, ← ofIdeal_inj one_ne_zero (by simp), ofIdeal_one, eq_comm]
  rw [same_ideal, spanSingleton_eq_spanSingleton]
  simp [Units.ext_iff, Units.smul_def, Algebra.smul_def]

/-- The sections of the divisor `a`: the fractional ideal `∏ v ^ (-a v)`. It consists of the
elements of `K` whose pole at each finite prime `v` has order at most `a v` (`mem_sections`). -/
noncomputable def sections (a : Divisor K) : FractionalIdeal (𝓞 K)⁰ K := (-a).prod (·.asIdeal ^ ·)

@[simp] theorem sections_ne_zero : sections a ≠ 0 := by
  simp [sections, zpow_ne_zero, HeightOneSpectrum.ne_bot]

@[simp] theorem zero_mem_sections : 0 ∈ sections a := zero_mem _

@[simp] theorem ofIdeal_sections : ofIdeal (sections a) = -a :=
  Finsupp.ext fun v => count_finsuppProd K v _

theorem mem_sections {x : K} :
    x ∈ sections a ↔ ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K x ≤ .exp (a v) := by
  simp [mem_iff_forall_valuation_le, ← ofIdeal_apply]

/-- A nonzero element is a section of `a` if and only if its divisor plus `a` is effective. -/
theorem coe_mem_sections {x : Additive Kˣ} : ↑x.toMul ∈ sections a ↔ 0 ≤ principal K x + a :=
  mem_sections.trans <| forall_congr' fun v => by
    rw [v.valuation_eq_exp_neg_ord x.toMul.ne_zero, WithZero.exp_le_exp]
    exact neg_le_iff_add_nonneg'

/-- The nonzero ideals of the ring of integers correspond to the effective divisors. -/
theorem bijOn_ofIdeal : Set.BijOn (fun I : Ideal (𝓞 K) => ofIdeal (K := K) I) {⊥}ᶜ (.Ici 0) := by
  refine ⟨fun I _ v => count_coeIdeal_nonneg K v I, fun I hI J hJ eq => ?_, fun a effective => ?_⟩
  · exact coeIdeal_injective ((ofIdeal_inj (coeIdeal_ne_zero.2 hI) (coeIdeal_ne_zero.2 hJ)).1 eq)
  · -- The sections of `-a` are integers.
    have integral : sections (-a) ≤ 1 := by simpa [← ofIdeal_le_ofIdeal]
    obtain ⟨I, eq⟩ := le_one_iff_exists_coeIdeal.1 integral
    exact ⟨I, by simp [← coeIdeal_ne_zero (K := K), eq], by simp [eq]⟩

end OfIdeal

/-! ### The degree -/

/-- There are countably many primes, since finitely many ideals have a given norm. -/
instance : Countable (HeightOneSpectrum (𝓞 K)) :=
  have : Countable (Ideal (𝓞 K)) :=
    Set.Countable.of_preimage_singleton fun n =>
      (Ring.HasFiniteQuotients.finite_absNorm_eq n).countable
  HeightOneSpectrum.asIdeal_injective.countable

/-- The degree of a divisor `∑ a v • v` is `∑ a v * log N v`, the logarithm of the norm of its
fractional ideal. -/
noncomputable def degree : Divisor K →+ ℝ := Finsupp.weight fun v => v.logNorm

/-- The degree of the divisor of a fractional ideal is the logarithm of its norm. For the zero ideal
both sides are `0` by convention. -/
theorem degree_ofIdeal (𝔟 : FractionalIdeal (𝓞 K)⁰ K) :
    degree (ofIdeal 𝔟) = Real.log 𝔟.absNorm := by
  rw [← finsum_count_mul_logNorm, finsum_eq_sum_of_support_subset (s := (ofIdeal 𝔟).support)]
  · simp [degree, Finsupp.weight_apply, Finsupp.sum, ofIdeal_apply]
  · exact Function.support_subset_iff'.2 (by simp +contextual [ofIdeal_apply])

/-- The degree of a principal divisor is the logarithm of the absolute norm of the element. This is
the part of the product formula at the finite primes. -/
theorem degree_principal (x : Additive Kˣ) :
    degree (principal K x) = Real.log (|Algebra.norm ℚ (x.toMul : K)| : ℚ) := by
  simpa [degree_ofIdeal] using congr(degree $(principal_eq_ofIdeal x.toMul))

open Classical Finset Real in
/-- The number of divisors between `0` and `a` is at most the norm of `a`. -/
theorem card_Icc_le_exp_degree (a : Divisor K) : #(Icc 0 a) ≤ exp (degree a) := by
  -- A prime `v` with the coefficient `k ≥ 0` offers `k + 1 ≤ N v ^ k` choices.
  have choices (v : HeightOneSpectrum (𝓞 K)) : ∀ k : ℤ, #(Icc 0 k) ≤ exp (k * v.logNorm)
    | (k : ℕ) => by
      have one_lt := HeightOneSpectrum.one_lt_absNorm v
      simpa [HeightOneSpectrum.logNorm, exp_nat_mul, exp_log, one_lt.pos]
        using (Nat.cast_le (α := ℝ)).2 (Nat.lt_pow_self (n := k) one_lt)
    | .negSucc k => by simp [exp_nonneg]
  calc (#(Icc 0 a) : ℝ) = ∏ v ∈ a.support, (#(Icc 0 (a v)) : ℝ) := by simp [Finsupp.card_Icc]
    _ ≤ ∏ v ∈ a.support, exp (a v * v.logNorm) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun v _ => choices v (a v)
    _ = exp (degree a) := by simp [degree, Finsupp.weight_apply, Finsupp.sum, exp_sum]

/-! ### The support of a divisor -/

section Support

variable {T : Set (HeightOneSpectrum (𝓞 K))} {a : Divisor K} {v : HeightOneSpectrum (𝓞 K)}
omit [NumberField K]

/-- The subgroup of the divisors whose coefficients vanish outside the set of primes `T`. -/
noncomputable def supportedOn (T : Set (HeightOneSpectrum (𝓞 K))) : AddSubgroup (Divisor K) :=
  (Finsupp.supported ℤ ℤ T).toAddSubgroup

theorem mem_supportedOn : a ∈ supportedOn T ↔ ∀ v ∉ T, a v = 0 := Finsupp.mem_supported' ℤ a

theorem single_mem_supportedOn (hv : v ∈ T) (k : ℤ) : Finsupp.single v k ∈ supportedOn T :=
  Finsupp.single_mem_supported ℤ k hv

/-- A subgroup contains the divisors supported on `T` if and only if it contains each prime of
`T`. -/
theorem supportedOn_le_iff {H : AddSubgroup (Divisor K)} :
    supportedOn T ≤ H ↔ ∀ v ∈ T, Finsupp.single v 1 ∈ H := by
  simp [supportedOn, Finsupp.supported_eq_span_single, Submodule.span_int_eq_addSubgroupClosure,
    Set.subset_def]

/-- Every divisor is uniquely the sum of one supported on `T` and one supported outside `T`. -/
theorem isCompl_supportedOn : IsCompl (supportedOn T) (supportedOn Tᶜ) :=
  AddSubgroup.toIntSubmodule.symm.isCompl
    ⟨Finsupp.disjoint_supported_supported disjoint_compl_right,
      Finsupp.codisjoint_supported_supported isCompl_compl.codisjoint⟩

end Support

/-! ### The ray group -/

variable {S : Set (HeightOneSpectrum (𝓞 K))} {c m : ℕ}

/-- The `S`-units are the elements of `Kˣ` whose divisor is supported on `S`. -/
theorem comap_principal_supportedOn :
    (supportedOn S).comap (principal K) = (S.unit K).toAddSubgroup :=
  AddSubgroup.ext fun x => mem_supportedOn.trans
    (forall₂_congr fun v _ => v.ord_eq_zero_iff x.toMul.ne_zero)

/-- The elements congruent to one at `S` are units at `S`, that is, `Sᶜ`-units. -/
theorem congruentOne_le_unit : congruentOne S c ≤ (Sᶜ.unit K).toAddSubgroup :=
  fun _ hx v mem => (hx v (not_not.1 mem)).1

/-- Modulo `1` the congruence is empty, and what remains are the units at `S`. -/
theorem congruentOne_one : congruentOne S 1 = (Sᶜ.unit K).toAddSubgroup :=
  congruentOne_le_unit.antisymm fun x hx v hv => by
    simpa [Valuation.mem_higherUnits_one] using hx v (not_not.2 hv)

/-- For `c ≠ 0` the units at `S` form finitely many classes modulo `c`, at most `c ^ [K : ℚ]`. -/
theorem relIndex_congruentOne_unit_mem_Icc (hc : c ≠ 0) :
    (congruentOne S c).relIndex (Sᶜ.unit K).toAddSubgroup ∈ Set.Icc 1 (c ^ finrank ℚ K) := by
  simpa [congruentOne_one] using relIndex_congruentOne_mul_mem_Icc_pow_finrank S 1 hc

variable (S c) in
/-- The ray group: the divisors of the elements that are units congruent to one modulo `c` at the
primes of `S`. No signs are prescribed at the real places. -/
noncomputable def ray : AddSubgroup (Divisor K) := (congruentOne S c).map (principal K)

/-- The ray group shrinks when the modulus is replaced by a multiple. -/
theorem ray_mono (dvd : c ∣ m) : ray S m ≤ ray S c :=
  AddSubgroup.map_mono (congruentOne_mono subset_rfl dvd)

theorem ray_le_supportedOn : ray S c ≤ supportedOn Sᶜ :=
  AddSubgroup.map_le_iff_le_comap.2 (congruentOne_le_unit.trans comap_principal_supportedOn.ge)

/-- A divisor prime to `S` whose ray class is trivial lies in the ray group. -/
theorem mem_ray_of_mem_sup {a : Divisor K} (mem : a ∈ supportedOn S ⊔ ray S c)
    (prime_to : a ∈ supportedOn Sᶜ) : a ∈ ray S c := by
  have modular : (supportedOn S ⊔ ray S c) ⊓ supportedOn Sᶜ = ray S c := by
    rw [sup_comm, sup_inf_assoc_of_le _ ray_le_supportedOn, isCompl_supportedOn.inf_eq_bot,
      sup_bot_eq]
  exact modular.le ⟨mem, prime_to⟩

/-- By Minkowski's bound every divisor is equivalent to an effective one that is at most the divisor
of `|discr K|!`. -/
theorem exists_principal_add_nonneg (a : Divisor K) : ∃ x, 0 ≤ principal K x + a ∧
    ∀ v, (principal K x + a) v ≤ v.ord ((discr K).natAbs.factorial : K) := by
  -- This holds for some `0 < m ≤ |discr K|` in place of the factorial, and `m` divides the latter.
  obtain ⟨m, ⟨pos, le⟩, x, ne, order⟩ := exists_ord_sub_mem_Icc (-a).hasFiniteSupport
  refine ⟨.ofMul (.mk0 x ne), fun v => by simpa using (order v).1, fun v => ?_⟩
  grw [← v.ord_natCast_le_of_dvd (by positivity) (Nat.dvd_factorial pos le)]
  simpa using (order v).2

/-- If `|discr K|!` divides `m`, then the primes dividing `m` generate the class group. -/
theorem supportedOn_sup_range_principal (large : (discr K).natAbs.factorial ∣ m) :
    supportedOn (primesDividing K m) ⊔ (principal K).range = ⊤ := by
  -- A divisor `a` is equivalent to one that divides `|discr K|!`.
  refine top_unique fun a _ => ?_
  obtain ⟨x, effective, le⟩ := exists_principal_add_nonneg a
  have small : principal K x + a ∈ supportedOn (primesDividing K m) :=
    mem_supportedOn.2 fun v off =>
      ((le v).trans_eq (v.ord_natCast_of_not_dvd (mt (·.trans large) off))).antisymm (effective v)
  exact AddSubgroup.mem_sup.2 ⟨_, small, _, ⟨-x, rfl⟩, by simp⟩

/-- **A bound for the class number.** The principal divisors have finite index in all divisors, at
most the norm of `|discr K|!`. -/
theorem index_range_principal_mem_Icc :
    (principal K).range.index ∈ Set.Icc 1 ((discr K).natAbs.factorial ^ finrank ℚ K) := by
  -- Each class holds a divisor between `0` and the divisor `d` of `N = |discr K|!`.
  classical
  set N := (discr K).natAbs.factorial
  have pos : 0 < N := Nat.factorial_pos _
  let d := principal K (.ofMul (.mk0 N (mod_cast pos.ne')))
  have onto : Function.Surjective fun b : Finset.Icc 0 d => (b : Divisor K ⧸ (principal K).range) :=
    QuotientAddGroup.mk_surjective.forall.2 fun a =>
      have ⟨x, small⟩ := exists_principal_add_nonneg a
      ⟨⟨principal K x + a, Finset.mem_Icc.2 small⟩, by simp⟩
  have norm_eq : Real.exp (degree d) = N ^ finrank ℚ K := by
    simp [d, degree_principal, Algebra.norm_natCast, Real.exp_nat_mul, Real.exp_log, pos]
  have count : Nat.card (Finset.Icc 0 d) ≤ N ^ finrank ℚ K := by
    rw [Nat.card_eq_finsetCard]
    exact mod_cast (card_Icc_le_exp_degree d).trans_eq norm_eq
  have := Finite.of_surjective _ onto
  exact ⟨Nat.card_pos, (Nat.card_le_card_of_surjective _ onto).trans count⟩

/-- The class group is finite: the principal divisors have finite index in all divisors. -/
instance finiteIndex_range_principal : (principal K).range.FiniteIndex :=
  ⟨Nat.one_le_iff_ne_zero.1 index_range_principal_mem_Icc.1⟩

/-- **An exponent for the ray class group.** For `c ≠ 0`, the quotient of all divisors by the ray
group and the divisors supported on `S` is killed by a positive number at most
`(c * |discr K|!) ^ [K : ℚ]`. -/
theorem exists_nsmul_mem_sup_ray (hc : c ≠ 0) :
    ∃ e ∈ Set.Icc 1 ((c * (discr K).natAbs.factorial) ^ finrank ℚ K),
      ∀ a, e • a ∈ supportedOn S ⊔ ray S c := by
  -- Take the product of the number `r` of residues modulo `c` and the class number `h`.
  let r := (congruentOne S c).relIndex (Sᶜ.unit K).toAddSubgroup
  let h := (principal K).range.index
  obtain ⟨r_pos, r_le⟩ := relIndex_congruentOne_unit_mem_Icc (S := S) hc
  obtain ⟨h_pos, h_le⟩ := index_range_principal_mem_Icc (K := K)
  refine ⟨r * h, ⟨one_le_mul r_pos h_pos, by grw [mul_pow, ← r_le, ← h_le]⟩, fun a => ?_⟩
  -- If `b` is the part of `a` prime to `S`, then `h b` is the divisor of a unit `x` at `S`, and
  -- `x ^ r ≡ 1`.
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    AddSubgroup.mem_sup.1 ((isCompl_supportedOn (T := S)).sup_eq_top.ge (AddSubgroup.mem_top a))
  obtain ⟨x, eq⟩ : h • b ∈ (principal K).range := AddSubgroup.nsmul_index_mem _ b
  have unit : x ∈ (Sᶜ.unit K).toAddSubgroup :=
    comap_principal_supportedOn.le (by simpa [eq] using nsmul_mem hb h)
  have mem : (r * h) • b ∈ ray S c :=
    ⟨r • x, AddSubgroup.nsmul_relIndex_mem _ unit, by rw [map_nsmul, eq, mul_smul]⟩
  rw [smul_add]
  exact AddSubgroup.add_mem_sup (nsmul_mem ha _) mem

/-! ### Norms -/

variable (K) {L} in
/-- The norm of divisors from `L` to `K`: a prime `w` above `v` goes to `f v`, where `f` is the
residue degree of `w` over `v`. -/
noncomputable def norm : Divisor L →+ Divisor K :=
  Finsupp.weight fun w => .single (w.under (𝓞 K)) (w.asIdeal.inertiaDeg (𝓞 K))

omit [NumberField K] [NumberField L] in
@[simp] theorem norm_single (w : HeightOneSpectrum (𝓞 L)) (k : ℤ) :
    norm K (.single w k) = .single (w.under (𝓞 K)) (k * w.asIdeal.inertiaDeg (𝓞 K)) := by
  simp [norm, Finsupp.weight_single]

/-- The norm of the divisor of `I` is the divisor of the norm of `I`. -/
theorem norm_ofIdeal {I : Ideal (𝓞 L)} (hI : I ≠ ⊥) :
    norm K (ofIdeal (K := L) I) = ofIdeal (relNorm (𝓞 K) I) := by
  -- Both sides are additive in `I`, and the norm of a prime is the `f`-th power of the one below.
  refine Ideal.induction_on_heightOneSpectrum hI (by simp) fun w I ne ih => ?_
  rw [map_mul, relNorm_eq_pow_of_isMaximal w.asIdeal (w.under (𝓞 K)).asIdeal]
  -- Both sides are `f` times the prime below `w`, plus the divisor of the norm of `I`.
  simp [ofIdeal_mul, ofIdeal_pow, FractionalIdeal.coeIdeal_pow, HeightOneSpectrum.ne_bot, ne, ih,
    -HeightOneSpectrum.under_asIdeal]

/-- The norm of the divisor of `x` is the divisor of the norm of `x`. -/
theorem norm_principal (x : Lˣ) :
    norm K (principal L (.ofMul x)) = principal K (.ofMul (Units.map (Algebra.norm K) x)) := by
  have integral {a : 𝓞 L} (ha : (a : L) ≠ 0) : norm K (principal L (.ofMul (.mk0 _ ha))) =
      principal K (.ofMul (Units.map (Algebra.norm K) (.mk0 _ ha))) := by
    have ne_bot : span {a} ≠ ⊥ := by simpa using ha
    simpa [principal_eq_ofIdeal, relNorm_singleton, FractionalIdeal.coeIdeal_span_singleton,
      Algebra.algebraMap_intNorm (L := L)] using norm_ofIdeal (K := K) L ne_bot
  obtain ⟨a, b, -, eq⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (x : L)
  obtain ⟨ha, hb⟩ := div_ne_zero_iff.1 (eq.trans_ne x.ne_zero)
  obtain rfl : .mk0 _ ha / .mk0 _ hb = x := Units.ext (by simpa using eq)
  simp only [map_div, ofMul_div, map_sub, integral]

/-- The norm maps the ray group of `L` modulo `m` above `S` into that of `K` at `S`. -/
theorem ray_le_comap_norm : ray (primesLyingOver L S) m ≤ (ray S m).comap (norm K) :=
  AddSubgroup.map_le_iff_le_comap.2 fun x hx =>
    ⟨_, norm_mem_congruentOne L S hx, (norm_principal L x.toMul).symm⟩

omit [NumberField K] [NumberField L] in
/-- The norm of a divisor supported above `S` is supported on `S`. -/
theorem supportedOn_le_comap_norm :
    supportedOn (primesLyingOver L S) ≤ (supportedOn S).comap (norm K) :=
  supportedOn_le_iff.2 fun w mem => by simpa using single_mem_supportedOn (T := S) mem _

end Divisor

/-! ### `S`-units -/

open Divisor AddSubgroup

variable {K} (S : Set (HeightOneSpectrum (𝓞 K)))

/-- **The `S`-unit theorem.** For finite `S` the `S`-units are finitely generated, and their rank is
one less than the number of primes in `S` and infinite places. -/
theorem finite_and_finrank_unit [Fintype S] : Module.Finite ℤ (S.unit K).toAddSubgroup ∧
    finrank ℤ (S.unit K).toAddSubgroup + 1 = Fintype.card S + Fintype.card (InfinitePlace K) := by
  -- The divisors of the `S`-units have finite index in the divisors supported on `S`.
  rw [← comap_principal_supportedOn]
  let U := (supportedOn S).comap (principal K)
  let e := Finsupp.supportedEquivFinsupp (R := ℤ) (M := ℤ) S
  have : Module.Finite ℤ (supportedOn S) := .equiv e.symm
  let f := ((principal K).addSubgroupComap (supportedOn S)).toIntLinearMap
  have principal_le : (principal K).range.addSubgroupOf _ ≤ f.range.toAddSubgroup := by
    rintro ⟨_, mem⟩ ⟨x, rfl⟩
    exact ⟨⟨x, mem⟩, rfl⟩
  have := finiteIndex_of_le principal_le
  have divisors : finrank ℤ f.range = Fintype.card S :=
    (finrank_eq_of_finiteIndex f.range.toAddSubgroup).trans (e.finrank_eq.trans (by simp))
  -- The kernel is the group of units.
  let ι : Additive (𝓞 K)ˣ →ₗ[ℤ] U :=
    ((Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)).toAdditive.codRestrict _ fun x =>
      ker_le_comap _ _ (principal_eq_zero_iff.2 ⟨x, rfl⟩)).toIntLinearMap
  have injective : Function.Injective ι := fun _ _ eq =>
    Units.map_injective RingOfIntegers.coe_injective congr($eq.1)
  have units : f.ker = ι.range := Submodule.ext fun x => by
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    exact principal_eq_zero_iff
  have : Module.Finite ℤ U :=
    .of_exact (f := ι) (by simp [LinearMap.exact_iff, units]) f.surjective_rangeRestrict
  refine ⟨this, ?_⟩
  rw [← f.finrank_range_add_finrank_ker, divisors, units, ι.finrank_range_of_inj injective,
    Units.finrank_eq, add_assoc, Units.rank, Nat.sub_add_cancel Fintype.card_pos]

/-- For `n ≠ 0`, an `n`-th root of an `S`-unit is an `S`-unit. -/
theorem comap_nsmul_unit (n : ℕ) [NeZero n] :
    (S.unit K).toAddSubgroup.comap (nsmulAddMonoidHom n) = (S.unit K).toAddSubgroup :=
  AddSubgroup.ext fun _ => forall₂_congr fun _ _ => by simp [NeZero.ne n]

end NumberField
