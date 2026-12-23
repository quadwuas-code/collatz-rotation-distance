import Lib.NumberField.Adelic.Duality

/-!
# A weak Minkowski theorem and covering radii in a number field

This file finds elements of a number field `K` of degree `d` with prescribed bounds at all places.
An adelic interval is the set of numbers of absolute value at most `exp (r w)` at each place `w`.
Here `r` vanishes at almost all places, and at a prime `r w` is in the value group, that is, of the
form `log |x|`. Suppose that the average of `r` over the places (`placeAverage`) is at least
`logDegreeRootDiscr K = 8 (1 + log d) + log |D_K| / d`. Then the interval contains a basis of `K`
over `ℚ` (`exists_basis_abs_le_exp`, which allows an average lower by `log d`): by the product
formula no nonzero linear form on `K` is small on it, so the transference theorem applies. Hence it
contains a nonzero number (`exists_ne_zero_abs_le_exp`), and by rounding of coordinates each of its
translates at infinity meets `K` (`exists_abs_le_and_norm_sub_le`). Later files use the resulting
algebraic integers of small house (largest absolute value of a conjugate).

Reference: Couveignes, Enumerating number fields, 2019, Prop 1 (a similar bound); Vaaler, Widmer, A
note on generators of number fields, 2012, §2; for duality, Thiel, arXiv 1111.4097, Thm 1.1.
-/

open Module Function Real IsDedekindDomain Submodule Finset
open scoped ComplexConjugate

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {r : Place K → ℝ}

/-! ### Intervals -/

/-- **A large adelic interval contains a basis.** Let `r` take values in the value groups, with an
average of at least `logDegreeRootDiscr K - log [K : ℚ]`. Then some basis of `K` over `ℚ` has
members that are at most `exp (r w)` at each place `w`. The term `log [K : ℚ]` leaves room for sums
over the basis. -/
theorem exists_basis_abs_le_exp (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
    (volume : logDegreeRootDiscr K - log (finrank ℚ K) ≤ placeAverage r) :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i w, w.abs (b i) ≤ exp (r w) := by
  -- The interval is the unit ball of an adelic norm `N` on `K`.
  let N : AdelicNorm K K Unit :=
    { forms _ := .pi fun _ ↦ .id
      side w _ := r w
      injective _ _ _ eq := congrFun eq ()
      finite_range := Set.finite_range_const
      hasFiniteSupport_side := hr.subset fun w ↦ by simp [funext_iff]
      side_mem w _ := mem w }
  -- The number one has the mean logarithmic norm `-placeAverage r`. So by the product formula a
  -- nonzero form has height at least `placeAverage r`, more than the loss `C` in transference.
  let C := log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + 1)
  have C_lt : C < placeAverage r := by
    linarith [logDegreeRootDiscr.eq_def K, log_natCast_nonneg (finrank ℚ K)]
  have near (U) : N.MeanLogDistLE U (-placeAverage r) 1 := by
    simpa [N, AdelicNorm.apply_eq] using N.meanLogDistLE_log (x := 1)
  have long (φ) (short : N.IsFormOfHeightLE ⊤ C φ) : φ = 0 := LinearMap.ext_ring <|
    by_contra fun ne ↦ C_lt.not_ge (by simpa using short.add_nonneg (near _) mem_top ne)
  have spans (z) : z ∈ span ℚ {z | N.IsShort 0 z} :=
    N.mem_span_isShort_of_le ℚ (s := C) (fun φ short ↦ by simp [long φ short]) (by simp [C])
  obtain ⟨b, short⟩ := (finBasis ℚ K).exists_forall_mem_of_span_eq_top (eq_top_iff'.2 spans)
  exact ⟨b, fun i w ↦ by simpa using! N.isShort_iff.1 (short i) w ()⟩

section Interval

variable (hr : r.HasFiniteSupport) (mem : ∀ w, r w ∈ w.valueGroup)
  (volume : logDegreeRootDiscr K ≤ placeAverage r)
include hr mem volume

/-- **A weak form of Minkowski's theorem** in dimension one. Let `r` take values in the value
groups, with an average of at least `logDegreeRootDiscr K`. Then some nonzero number has absolute
value at most `exp (r w)` at each place `w`. Classically an average of `log |D_K| / (2 [K : ℚ])` is
enough; that is not proved here. -/
theorem exists_ne_zero_abs_le_exp : ∃ c : K, c ≠ 0 ∧ ∀ w, w.abs c ≤ exp (r w) :=
  have ⟨b, hb⟩ :=
    exists_basis_abs_le_exp hr mem ((sub_le_self _ (log_natCast_nonneg _)).trans volume)
  ⟨b ⟨0, finrank_pos⟩, b.ne_zero _, hb _⟩

/-- Let `r` take values in the value groups, with an average of at least `logDegreeRootDiscr K`, and
let `x` be a point of `K ⊗ ℝ`, given by its images under the complex embeddings. Some `z : K` is at
most `exp (r v)` at each prime `v`, and within `exp (r w)` of `x` at each infinite place `w`. This
bounds the covering radius of a fractional ideal. -/
theorem exists_abs_le_and_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ z : K, (∀ v, (Place.finite v).abs z ≤ exp (r (.finite v))) ∧
      ∀ σ : K →+* ℂ, ‖x σ - σ z‖ ≤ exp (r (.infinite (.mk σ))) := by
  -- Round the real coordinates `c` of `x` in a basis `e` that is smaller by the factor `d` at
  -- infinity.
  set d := finrank ℚ K
  have pos : (0 : ℝ) < d := mod_cast finrank_pos
  have large : logDegreeRootDiscr K - log d ≤ placeAverage fun w ↦ r w - w.arch * log d := by
    grw [placeAverage_sub, placeAverage_arch_mul, volume]
  obtain ⟨e, he⟩ := exists_basis_abs_le_exp (by fun_prop) (by simp [sub_mem, mem]) large
  let c (i) := (∑ τ, τ (e.traceDual i) * x τ).re
  have hc (σ) : x σ = ∑ i, c i * σ (e i) := by
    simp [c, sum_re_mul_embedding_eq, hx, -Complex.re_sum]
  refine ⟨∑ i, ⌊c i⌋ * e i, fun v ↦ ?_, fun σ ↦ ?_⟩
  · refine (Place.isNonarchimedean_abs_finite v).abs_sum_le_of_forall_le (exp_nonneg _) fun i _ ↦ ?_
    grw [map_mul, AbsoluteValue.intCast_le_pow_arch, he]
    simp
  have e_le (i) : ‖σ (e i)‖ ≤ exp (r (.infinite (.mk σ))) / d := by
    simpa [exp_sub, exp_log, pos] using he i (.infinite (.mk σ))
  calc _ = ‖∑ i, Int.fract (c i) • σ (e i)‖ := by
        simp [hc, Int.fract, sub_mul, -Int.self_sub_floor]
    _ ≤ ∑ _ : Fin d, 1 * (exp (r (.infinite (.mk σ))) / d) := by
        grw [norm_sum_le, norm_smul_le, e_le,
          (norm_of_nonneg (Int.fract_nonneg _)).le, Int.fract_lt_one]
    _ = _ := by simp [field]

end Interval

variable (K) in
/-- The integers of house at most `exp (logDegreeRootDiscr K)` contain a basis of the field. -/
theorem exists_basis_house_le : ∃ b : Basis (Fin (finrank ℚ K)) ℚ K,
    ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ exp (logDegreeRootDiscr K) := by
  obtain ⟨b, hb⟩ :=
    exists_basis_abs_le_exp (r := fun w : Place K ↦ w.arch * logDegreeRootDiscr K)
      (by fun_prop) (by simp) (by simp [log_natCast_nonneg])
  exact ⟨b, fun i ↦ isIntegral_and_house_le_iff.2 (hb i)⟩

/-- A combination of algebraic integers of house at most `H`, with natural coefficients at most `C`,
is an algebraic integer of house at most `C H` times the number of terms. -/
theorem isIntegral_and_house_sum_le {ι : Type*} [Fintype ι] {b : ι → K} {c : ι → ℕ} {C : ℕ} {H : ℝ}
    (hb : ∀ i, IsIntegral ℤ (b i) ∧ house (b i) ≤ H) (hc : ∀ i, c i ≤ C) :
    IsIntegral ℤ (∑ i, c i * b i) ∧ house (∑ i, c i * b i) ≤ Fintype.card ι * (C * H) := by
  refine ⟨.sum _ fun i _ ↦ (isIntegral_natCast _).mul (hb i).1, ?_⟩
  have term (i) : house (c i * b i) ≤ C * H := (house_nat_mul ..).trans_le <|
    mul_le_mul (mod_cast hc i) (hb i).2 (house_nonneg _) C.cast_nonneg
  grw [house_sum_le_sum_house, term]
  simp

variable (K) in
/-- The numbers of height at most `logDegreeRootDiscr K` contain a basis of the field. -/
theorem exists_basis_absLogHeight₁_le :
    ∃ b : Basis (Fin (finrank ℚ K)) ℚ K, ∀ i, absLogHeight₁ (b i) ≤ logDegreeRootDiscr K :=
  (exists_basis_house_le K).imp fun _ hb i ↦
    absLogHeight₁_le_of_house_le (hb i).1 (zero_le_one.trans (one_le_logDegreeRootDiscr K)) (hb i).2

/-- The covering radius of the ring of integers: every point of `K ⊗ ℝ` is within
`exp (logDegreeRootDiscr K)` of some algebraic integer of `K` under all complex embeddings. -/
theorem exists_integer_norm_sub_le {x : (K →+* ℂ) → ℂ}
    (hx : ∀ σ, x (ComplexEmbedding.conjugate σ) = conj (x σ)) :
    ∃ u : 𝓞 K, ∀ σ : K →+* ℂ, ‖x σ - σ u‖ ≤ exp (logDegreeRootDiscr K) := by
  obtain ⟨u, integral, near⟩ :=
    exists_abs_le_and_norm_sub_le (r := (·.arch * logDegreeRootDiscr K)) (by fun_prop) (by simp)
      (by simp) hx
  exact ⟨⟨u, Place.isIntegral_iff_abs_finite_le_one.2 (by simpa using integral)⟩,
    by simpa using! near⟩

end NumberField

