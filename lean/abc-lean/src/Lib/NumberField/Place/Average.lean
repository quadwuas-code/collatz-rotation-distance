import Lib.NumberField.Place.Basic

/-!
# Averages over the places of a number field

This file defines the weighted sum over all places from which heights and global estimates are
built. A place `w` of a number field `K` is an infinite place or a prime, and its absolute value
`w.abs` extends the real or the `p`-adic one of `ℚ`. The *average* `placeAverage f` is the sum of
the `f w` with the weights `[K_w : ℚ_p] / [K : ℚ]`. It is a normalised sum, not a mean: the weights
add up to `1` above each place of `ℚ`, and `f` must have finite support. For example, the average of
`log⁺ |x|_w` is the absolute height of `x` (`Lib.Height.Absolute`).

The main results are the product formula, that the average of `log |x|_w` is zero
(`placeAverage_log_abs`), and the invariance of the average under a finite extension `L / K`
(`placeAverage_under`). Both come from splitting it into the mean over the complex embeddings and
`primeAverage b = (∑ b v · log N v) / [K : ℚ]`, the normalised degree of a divisor `∑ b v · v`
(`Lib.NumberField.Order`). With coefficients `1` on a set of primes this degree is the *truncated
count* of the set, as in abc and Vojta's inequality. The last section treats Mathlib's
normalisation.

Reference: Bombieri, Gubler, Heights in Diophantine Geometry, 2006, §1.4.
-/

open Module Function Real IsDedekindDomain
open scoped BigOperators

namespace NumberField

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-! ### Functions of finite support -/

namespace Place

/-- The sum of a finitely supported function over all places is the sum over the infinite places
plus the sum over the primes. -/
theorem finsum_eq {M : Type*} [AddCommMonoid M] {f : Place K → M} (hf : HasFiniteSupport f) :
    ∑ᶠ w, f w = ∑ v, f (infinite v) + ∑ᶠ v, f (finite v) := by
  have compl : (Set.range infinite)ᶜ = Set.range (finite (K := K)) := by ext (v | v) <;> simp
  rw [← finsum_mem_univ, ← Set.union_compl_self (Set.range infinite),
    finsum_mem_union' disjoint_compl_right (hf.inter_of_right _) (hf.inter_of_right _), compl,
    finsum_mem_range fun _ _ ↦ infinite.inj, finsum_mem_range fun _ _ ↦ finite.inj,
    finsum_eq_sum_of_fintype]

/-- A function on the places has finite support if and only if its restriction to the primes has. -/
theorem hasFiniteSupport_iff_comp_finite {M : Type*} [Zero M] {f : Place K → M} :
    HasFiniteSupport f ↔ HasFiniteSupport fun v ↦ f (finite v) := by
  refine ⟨fun hf ↦ Set.Finite.preimage (fun _ _ _ _ ↦ finite.inj) hf, fun hf ↦ ?_⟩
  -- There are only finitely many infinite places.
  refine ((Set.finite_range infinite).union (hf.image finite)).subset ?_
  rintro (v | v) <;> simp

/-- For each `x`, `log |x|_w` vanishes at all but finitely many places (with `log 0 = 0`). -/
@[fun_prop] theorem hasFiniteSupport_log_abs (x : K) :
    HasFiniteSupport fun w : Place K ↦ log (w.abs x) := by
  simp only [hasFiniteSupport_iff_comp_finite, log_abs_finite]
  fun_prop (disch := simp)

/-- If `log f` has finite support, then so has `log⁺ f`. -/
@[fun_prop] theorem _root_.Function.HasFiniteSupport.posLog {α : Type*} {f : α → ℝ}
    (hf : HasFiniteSupport fun w ↦ log (f w)) : HasFiniteSupport fun w ↦ log⁺ (f w) := by
  simp only [posLog_apply]
  fun_prop

/-- If at each place one of finitely many numbers is chosen, the logarithm of its absolute value
vanishes at all but finitely many places. -/
theorem _root_.NumberField.hasFiniteSupport_log_abs_apply {ι : Type*} [Finite ι] (x : ι → K)
    (c : Place K → ι) : HasFiniteSupport fun w : Place K ↦ log (w.abs (x (c w))) :=
  (Set.finite_iUnion fun i ↦ hasFiniteSupport_log_abs (x i)).subset fun w hw ↦
    Set.mem_iUnion.2 ⟨c w, hw⟩

/-- For a finite family `x`, `log (max |x i|_w)` vanishes at all but finitely many places. -/
@[fun_prop] theorem hasFiniteSupport_log_iSup_abs {ι : Type*} [Finite ι] (x : ι → K) :
    HasFiniteSupport fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  cases isEmpty_or_nonempty ι
  · simp [HasFiniteSupport]
  -- At each place the supremum is attained.
  choose c attained using fun w : Place K ↦ exists_eq_ciSup_of_finite (f := fun i ↦ w.abs (x i))
  simpa only [attained] using hasFiniteSupport_log_abs_apply x c

/-- The function `arch`, which is `1` at infinite places and `0` at primes, has finite support. -/
@[fun_prop] theorem hasFiniteSupport_arch : HasFiniteSupport fun w : Place K ↦ (w.arch : ℝ) :=
  hasFiniteSupport_iff_comp_finite.2 (by simp [HasFiniteSupport])

variable (L) in
/-- A finitely supported function on the places of `K` pulls back to one on the places of `L`. -/
theorem hasFiniteSupport_comp_under {M : Type*} [Zero M] {f : Place K → M}
    (hf : HasFiniteSupport f) :
    HasFiniteSupport fun w : Place L ↦ f (w.under K) :=
  hasFiniteSupport_iff_comp_finite.2
    (finite_preimage_under L (hasFiniteSupport_iff_comp_finite.1 hf))

end Place

/-! ### The average -/

/-- The average of `f` over the places of `K`: the sum of the `f w` with the weights
`[K_w : ℚ_p] / [K : ℚ]`, which add up to `1` above each place of `ℚ`. For `f w = log⁺ |x|_w` it is
the absolute logarithmic height of `x`. It has the junk value `0` unless `f` has finite support. -/
noncomputable def placeAverage (f : Place K → ℝ) : ℝ :=
  (∑ᶠ w, w.localDegree * f w) / finrank ℚ K

variable {f g : Place K → ℝ}

@[simp] theorem placeAverage_zero : placeAverage (fun _ : Place K ↦ 0) = 0 := by
  simp [placeAverage]

/-- The average over the places is additive on functions of finite support. -/
theorem placeAverage_add (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w + g w) = placeAverage f + placeAverage g := by
  simp only [placeAverage, mul_add]
  rw [finsum_add_distrib (by fun_prop) (by fun_prop), add_div]

@[simp] theorem placeAverage_neg : placeAverage (fun w ↦ -f w) = -placeAverage f := by
  simp only [placeAverage, mul_neg, finsum_neg_distrib, neg_div]

theorem placeAverage_sub (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) :
    placeAverage (fun w ↦ f w - g w) = placeAverage f - placeAverage g := by
  simpa [sub_eq_add_neg] using placeAverage_add hf hg.fun_neg

@[simp] theorem placeAverage_const_mul (c : ℝ) :
    placeAverage (fun w ↦ c * f w) = c * placeAverage f := by
  simp only [placeAverage, ← mul_div_assoc, mul_finsum, mul_left_comm]

/-- The average over the places commutes with finite sums of functions of finite support. -/
theorem placeAverage_sum {ι : Type*} {s : Finset ι} {f : ι → Place K → ℝ}
    (hf : ∀ i ∈ s, HasFiniteSupport (f i) := by fun_prop) :
    placeAverage (fun w ↦ ∑ i ∈ s, f i w) = ∑ i ∈ s, placeAverage (f i) := by
  simp only [placeAverage, Finset.mul_sum]
  rw [finsum_sum_comm s _ fun i hi ↦ (hf i hi).fun_mul_right _, Finset.sum_div]

/-- A mean of functions of finite support has finite support. -/
@[fun_prop] theorem _root_.Function.HasFiniteSupport.expect {ι α : Type*} {s : Finset ι}
    {f : ι → α → ℝ} (hf : ∀ i, HasFiniteSupport (f i)) :
    HasFiniteSupport fun w ↦ 𝔼 i ∈ s, f i w := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_mul_inv]
  fun_prop

/-- The average over the places commutes with means of functions of finite support. -/
theorem placeAverage_expect {ι : Type*} {s : Finset ι} {f : ι → Place K → ℝ}
    (hf : ∀ i, HasFiniteSupport (f i) := by fun_prop) :
    placeAverage (fun w ↦ 𝔼 i ∈ s, f i w) = 𝔼 i ∈ s, placeAverage (f i) := by
  simp only [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [placeAverage_const_mul, placeAverage_sum fun i _ ↦ hf i]

/-- The average over the places is monotone on functions of finite support. -/
theorem placeAverage_mono (hfg : ∀ w, f w ≤ g w) (hf : HasFiniteSupport f := by fun_prop)
    (hg : HasFiniteSupport g := by fun_prop) : placeAverage f ≤ placeAverage g := by
  unfold placeAverage
  gcongr
  exact finsum_le_finsum (by fun_prop) (by fun_prop) fun w ↦ by grw [hfg]

theorem placeAverage_nonneg (hf : ∀ w, 0 ≤ f w) : 0 ≤ placeAverage f :=
  div_nonneg (finsum_nonneg fun w ↦ by positivity [hf w]) (by positivity)

/-- Each value of a nonnegative function of finite support is at most `[K : ℚ]` times its average,
since every local degree is at least `1`. This is the source of Liouville's inequalities. -/
theorem le_finrank_mul_placeAverage (nonneg : ∀ w, 0 ≤ f w) (w : Place K)
    (hf : HasFiniteSupport f := by fun_prop) : f w ≤ finrank ℚ K * placeAverage f :=
  calc f w ≤ w.localDegree * f w := le_mul_of_one_le_left (nonneg w) (mod_cast w.localDegree_pos)
    _ ≤ ∑ᶠ v, v.localDegree * f v :=
        single_le_finsum w (by fun_prop) fun v ↦ mul_nonneg (Nat.cast_nonneg _) (nonneg v)
    _ = finrank ℚ K * placeAverage f := (mul_div_cancel₀ _ (mod_cast finrank_pos.ne')).symm

/-- The average of a function that vanishes outside a finite set `T` is a weighted sum over `T`. -/
theorem placeAverage_eq_sum {T : Finset (Place K)} (hT : ∀ w ∉ T, f w = 0) :
    placeAverage f = (∑ w ∈ T, w.localDegree * f w) / finrank ℚ K := by
  rw [placeAverage, finsum_eq_sum_of_support_subset]
  exact support_subset_iff'.mpr fun w hw ↦ by simp [hT w hw]

/-! ### Divisors -/

section Divisor

variable {b : HeightOneSpectrum (𝓞 K) → ℝ}

variable (b) in
/-- The local contribution of a place to the degree of the divisor `∑ b v · v`. At a prime `v` above
`p`, with ramification index `e`, it is `b v · (log p) / e`, and at infinity it is zero. For the
divisor of `x` it is `-log |x|_v` at the primes. -/
noncomputable def Place.divisorSize : Place K → ℝ
  | infinite _ => 0
  | finite v => b v * (finite v).valueGroupStep

@[simp] theorem Place.divisorSize_infinite (v) : divisorSize b (infinite v) = 0 := rfl

@[simp] theorem Place.divisorSize_finite (v) :
    divisorSize b (finite v) = b v * (finite v).valueGroupStep := rfl

theorem Place.divisorSize_nonneg (hb : ∀ v, 0 ≤ b v) : ∀ w, 0 ≤ divisorSize b w
  | infinite _ => le_rfl
  | finite v => mul_nonneg (hb v) (valueGroupStep_nonneg _)

@[simp] theorem Place.divisorSize_mem (n : HeightOneSpectrum (𝓞 K) → ℤ) :
    ∀ w, divisorSize (n ·) w ∈ w.valueGroup
  | infinite _ => trivial
  | finite _ => ⟨_, zsmul_eq_mul ..⟩

@[fun_prop] theorem Place.hasFiniteSupport_divisorSize (hb : HasFiniteSupport b) :
    HasFiniteSupport (divisorSize b) :=
  hasFiniteSupport_iff_comp_finite.2 (hb.mul_left _)

/-- The average of the local contributions of a divisor is its degree `∑ b v · log N v`, divided by
`[K : ℚ]`. -/
@[simp] theorem placeAverage_divisorSize : placeAverage (Place.divisorSize b) = primeAverage b := by
  refine congrArg (· / _) ?_
  calc _ = ∑ᶠ w ∈ Set.range Place.finite, w.localDegree * w.divisorSize b :=
        finsum_congr fun w ↦ by cases w <;> simp
    _ = ∑ᶠ v, b v * v.logNorm := by
        rw [finsum_mem_range fun _ _ ↦ Place.finite.inj]
        simp only [Place.divisorSize, mul_left_comm _ (b _), Place.localDegree_mul_valueGroupStep]

end Divisor

/-! ### Complex embeddings and primes; the product formula -/

/-- A sum over the complex embeddings counts each infinite place with its multiplicity. -/
theorem InfinitePlace.sum_comp_mk_eq_sum_mult_mul (g : InfinitePlace K → ℝ) :
    ∑ σ : K →+* ℂ, g (InfinitePlace.mk σ) = ∑ v : InfinitePlace K, v.mult * g v := by
  classical
  rw [← Finset.sum_fiberwise' Finset.univ InfinitePlace.mk]
  simp [InfinitePlace.card_filter_mk_eq]

/-- The average of a function `f` of finite support is its mean over the complex embeddings plus
`(∑ b v · log N v) / [K : ℚ]`. Here `b v` is the value of `f` at the prime `v` in units of
`valueGroupStep`, that is of `-log |π|` for a uniformiser `π`. -/
theorem placeAverage_eq_embeddings_add_primeAverage {b : HeightOneSpectrum (𝓞 K) → ℝ}
    (hb : ∀ v, f (.finite v) = b v * (Place.finite v).valueGroupStep)
    (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage f =
      (∑ σ : K →+* ℂ, f (.infinite (InfinitePlace.mk σ))) / finrank ℚ K + primeAverage b := by
  -- Split the sum into the infinite places, which the embeddings count, and the primes.
  have infinite : ∑ v, (Place.infinite v).localDegree * f (.infinite v) =
      ∑ σ : K →+* ℂ, f (.infinite (.mk σ)) :=
    (InfinitePlace.sum_comp_mk_eq_sum_mult_mul fun v ↦ f (.infinite v)).symm
  have finite (v) : (Place.finite v).localDegree * f (.finite v) = b v * v.logNorm := by
    rw [hb, mul_left_comm, Place.localDegree_mul_valueGroupStep]
  rw [placeAverage, Place.finsum_eq (by fun_prop), infinite, finsum_congr finite, add_div,
    primeAverage]

/-- The weights of the infinite places add up to `1`. -/
@[simp] theorem placeAverage_arch : placeAverage (fun w : Place K ↦ (w.arch : ℝ)) = 1 := by
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun _ ↦ 0) (by simp)]
  simp [Embeddings.card, finrank_pos.ne']

/-- The function that is `c` at the infinite places and `0` at the primes has average `c`. -/
@[simp] theorem placeAverage_arch_mul (c : ℝ) :
    placeAverage (fun w : Place K ↦ w.arch * c) = c := by
  simp [mul_comm _ c, placeAverage_const_mul]

/-- The **product formula**: the average of `log |x|_w` over the places is zero. This includes
`x = 0`, since `log 0 = 0`. -/
@[simp] theorem placeAverage_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ log (w.abs x)) = 0 := by
  -- The infinite places contribute `log |N x| / [K : ℚ]` and the finite places its negative.
  rw [placeAverage_eq_embeddings_add_primeAverage (b := fun v ↦ -v.ord x)
    fun v ↦ by rw [Place.log_abs_finite, neg_mul]]
  simp [sum_log_norm_embedding, primeAverage_ord, normalizedLogAbsNorm]

/-! ### Finite extensions -/

variable (L) in
/-- For an extension `L / K` of number fields, the mean of `F` over the complex embeddings of `K` is
the mean of its values at the restrictions of the complex embeddings of `L`. -/
theorem sum_embeddings_comp_div_finrank (F : (K →+* ℂ) → ℝ) :
    (∑ φ : L →+* ℂ, F (φ.comp (algebraMap K L))) / finrank ℚ L = (∑ ψ, F ψ) / finrank ℚ K := by
  -- Each embedding of `K` has `[L : K]` extensions to `L`.
  classical
  have card (ψ : K →+* ℂ) :
      Fintype.card {φ : L →+* ℂ // φ.comp (algebraMap K L) = ψ} = finrank K L := by
    let := ψ.toAlgebra
    rw [← AlgHom.card K L ℂ]
    exact Fintype.card_congr
      { toFun φ := ⟨φ.1, RingHom.congr_fun φ.2⟩
        invFun φ := ⟨φ, φ.comp_algebraMap⟩ }
  rw [← Fintype.sum_fiberwise' (RingHom.comp · (algebraMap K L)), ← finrank_mul_finrank ℚ K L]
  simp [card, ← Finset.mul_sum, mul_comm (finrank ℚ K : ℝ), mul_div_mul_left, finrank_pos.ne']

variable (L) in
/-- The average of a finitely supported function on the places of `K` is the average of its
pull-back to the places of a finite extension `L`. -/
theorem placeAverage_under (hf : HasFiniteSupport f := by fun_prop) :
    placeAverage (fun w : Place L ↦ f (w.under K)) = placeAverage f := by
  -- The averages over the complex embeddings and over the primes are each unchanged. If `f` is
  -- `b v` steps at the prime `v`, it is `e(w / v) b v` of the smaller steps at a prime `w` above.
  let b (v : HeightOneSpectrum (𝓞 K)) := f (.finite v) / (Place.finite v).valueGroupStep
  have hb (v) : f (.finite v) = b v * (Place.finite v).valueGroupStep :=
    (div_mul_cancel₀ _ (Place.valueGroupStep_finite_pos v).ne').symm
  have finite : HasFiniteSupport b := (Place.hasFiniteSupport_iff_comp_finite.1 hf).fun_mul_left _
  rw [placeAverage_eq_embeddings_add_primeAverage hb,
    ← sum_embeddings_comp_div_finrank L, ← primeAverage_under L finite]
  refine placeAverage_eq_embeddings_add_primeAverage (fun w ↦ ?_)
    (Place.hasFiniteSupport_comp_under L hf)
  rw [Place.under_finite, hb, ← Place.under_finite, Place.valueGroupStep_under]
  ring

/-! ### The truncated count -/

/-- The function that is `-log |π|`, for a uniformiser `π`, at the primes in `S` and `0` at all
other places has as its average the truncated count `(∑ log N v) / [K : ℚ]` of the primes `v` in
`S`. -/
theorem placeAverage_indicator_valueGroupStep (S : Set (Place K)) :
    placeAverage (S.indicator Place.valueGroupStep) = truncatedCount {v | .finite v ∈ S} := by
  rw [truncatedCount_eq_primeAverage, ← placeAverage_divisorSize]
  congr with (_ | _) <;> simp [Set.indicator]

/-! ### Mathlib's normalisation of the finite places -/

namespace FinitePlace

variable (v : FinitePlace K)

/-- The absolute value of a `FinitePlace`, which is `1 / N v` on a uniformiser, is `Place.abs` to
the power of the local degree. -/
theorem apply_eq_abs_pow (x : K) :
    v x = (Place.finite v.maximalIdeal).abs x ^ (Place.finite v.maximalIdeal).localDegree := by
  rw [Place.abs_finite_pow_localDegree, mk_maximalIdeal]

/-- Mathlib's absolute value of `x` at a prime is at most `1` if and only if `x` is integral
there. -/
theorem apply_le_one_iff_valuation_le_one {x : K} : v x ≤ 1 ↔ v.maximalIdeal.valuation K x ≤ 1 := by
  rw [apply_eq_abs_pow, pow_le_one_iff_of_nonneg (apply_nonneg _ x) (Place.localDegree_pos _).ne',
    Place.abs_finite_le_one_iff]

/-- Being an idele does not depend on the normalisation: for nonzero elements `μ w`, one for each
place, `log |μ w|_w` has finite support if and only if `v (μ v) = 1` for all but finitely many
`v : FinitePlace K`. Here `|p|_w = 1 / p` above `p`, whereas `v` takes the value `1 / N v` on a
uniformiser. -/
theorem hasFiniteSupport_log_abs_iff {μ : Place K → K} (ne : ∀ w, μ w ≠ 0) :
    HasFiniteSupport (fun w : Place K ↦ log (w.abs (μ w))) ↔
      {v : FinitePlace K | v (μ (.finite v.maximalIdeal)) ≠ 1}.Finite := by
  have ne_one_iff (v : FinitePlace K) (w) :
      v (μ w) ≠ 1 ↔ log ((Place.finite v.maximalIdeal).abs (μ w)) ≠ 0 := by
    -- A power of a positive number is `1`, or its logarithm is `0`, only if the number is `1`.
    simp [apply_eq_abs_pow, pow_eq_one_iff_of_nonneg, (Place.localDegree_pos _).ne',
      (neg_one_lt_zero.trans_le (apply_nonneg _ _)).ne', ne]
  simp only [Place.hasFiniteSupport_iff_comp_finite, ne_one_iff]
  exact ⟨fun h ↦ h.preimage maximalIdeal_injective.injOn,
    fun h ↦ Set.Finite.of_preimage h equivHeightOneSpectrum.surjective⟩

/-- The average of `f`, times `[K : ℚ]`, is the sum of its values over Mathlib's infinite and finite
places, each counted with its local degree. -/
theorem finrank_mul_placeAverage (hf : HasFiniteSupport f := by fun_prop) :
    finrank ℚ K * placeAverage f = ∑ v : InfinitePlace K, v.mult * f (.infinite v) +
      ∑ᶠ v : FinitePlace K,
        (Place.finite v.maximalIdeal).localDegree * f (.finite v.maximalIdeal) := by
  rw [placeAverage, mul_div_cancel₀ _ (mod_cast finrank_pos.ne'), Place.finsum_eq (by fun_prop),
    ← finsum_comp_equiv equivHeightOneSpectrum]
  rfl

/-- If `log |μ w|_w` has finite support, then `[K : ℚ]` times its average is the logarithm of the
idele norm of `μ`, written with Mathlib's infinite places, their multiplicities and Mathlib's finite
places. -/
theorem finrank_mul_placeAverage_log_abs {μ : Place K → K}
    (hμ : HasFiniteSupport fun w : Place K ↦ log (w.abs (μ w))) :
    finrank ℚ K * placeAverage (fun w ↦ log (w.abs (μ w))) =
      ∑ v : InfinitePlace K, v.mult * log (v (μ (.infinite v))) +
        ∑ᶠ v : FinitePlace K, log (v (μ (.finite v.maximalIdeal))) := by
  simp only [finrank_mul_placeAverage hμ, apply_eq_abs_pow, log_pow, Place.abs_infinite]

end FinitePlace

end NumberField
