import Lib.LFunction.Hecke.ArakelovClassGroup
import Lib.LFunction.Hecke.Series

/-!
# Theta series on the Arakelov class group

This file proves the transformation law of the theta series of a number field `K`, and Hecke's
formula for the completed zeta function as an integral of it. An Arakelov divisor `(a, u)`
stands for the lattice of the sections of the divisor `a` (the `x` with `div x + a ≥ 0`), dilated by
`exp (-u w)` at each infinite place `w`. Its theta series `theta` is the sum of the Gaussian
`exp (-π |x|²)` over the nonzero points of the lattice.

Poisson summation compares a lattice with its dual (`poisson_summation_gaussian_coset_le`) and gives
the Riemann–Roch formula `theta_add_one`. For the Haar measure of the class group (`haar`), the
integral of `theta` times `covolume ^ s` unfolds to a Gamma factor times the zeta function
(`hecke_integral_formula`); with a weight `c` on divisors the unfolded integral gives its L-series
(`integral_effectivity_mul_exp`). The formulas of Riemann–Roch and Hecke together show that the
classes of degree zero have finite volume (`map_logCovolume_haar`).
`Lib.LFunction.Dedekind.Completed` and `Lib.LFunction.Hecke.Continuation` continue the L-functions
by these formulas.

Reference: van der Geer, Schoof, Effectivity of Arakelov divisors and the theta divisor of a number
field, 2000, §3 Prop. 1, §4; Tate, Fourier analysis in number fields and Hecke's zeta-functions,
thesis, 1950.
-/

open Complex Matrix MeasureTheory Module NumberField.Divisor Submodule
open scoped Classical

namespace NumberField.ArakelovClassGroup

variable {K : Type*} [Field K] [NumberField K] (E : ArakelovDivisor K)
  (D : ArakelovClassGroup K)

/-! ### Theta series -/

/-- The effectivity of an Arakelov divisor `(a, u)`, after van der Geer and Schoof. It is the term
of the point `1` in the theta series of the lattice of `(a, u)`: zero unless `a ≥ 0`, and then the
Gaussian `exp (-π ‖1‖²) = exp (-π ∑ [K_w : ℝ] exp (-2 u w))`. -/
noncomputable def effectivity : ℝ := if 0 ≤ E.1 then minkowskiGaussian E.2 1 else 0

@[fun_prop]
theorem measurable_effectivity : Measurable (effectivity (K := K)) := by
  refine measurable_from_prod_countable_right fun _ => ?_
  simp only [effectivity, minkowskiGaussian, norm_sq_minkowskiEmbedding]
  split_ifs <;> fun_prop

/-- The theta series of an Arakelov class, without its constant term: the sum over `x ∈ Kˣ` of the
effectivity of a representative plus the principal Arakelov divisor of `x`. It is the sum of
`exp (-π ‖x‖²)` over the nonzero points of the lattice. -/
noncomputable def theta : ArakelovClassGroup K → ℝ :=
  (ArakelovDivisor.principal K).periodize effectivity

theorem theta_nonneg : 0 ≤ theta D :=
  D.inductionOn fun _ => tsum_nonneg fun _ => ite_nonneg (Real.exp_nonneg _) le_rfl

/-- The theta series of the dual lattice, divided by the covolume of `D`: the right side of
Poisson's formula for `D` without its constant term, the inverse covolume. -/
noncomputable def dualTheta : ℝ := Real.exp (-D.logCovolume) * theta (canonical K - D)

theorem dualTheta_nonneg : 0 ≤ dualTheta D := mul_nonneg (Real.exp_nonneg _) (theta_nonneg _)

/-- The effectivity of `E = (a, u)` plus the principal divisor of `x` vanishes unless `x` is a
section of `a`, and then it is the Gaussian at `x` dilated by `exp (-u)`. -/
theorem effectivity_principal_add (x : Additive Kˣ) : effectivity (.principal K x + E) =
    if ↑x.toMul ∈ sections E.1 then minkowskiGaussian E.2 x.toMul else 0 := by
  -- The point `1` dilated by `|x|_w exp (-u w)` has the absolute values of `x` dilated by
  -- `exp (-u)`.
  refine if_congr coe_mem_sections.symm ?_ rfl
  simp [minkowskiGaussian, norm_sq_minkowskiEmbedding, ArakelovDivisor.principal, Real.exp_add,
    Real.exp_log (InfinitePlace.pos_iff.2 x.toMul.ne_zero), mul_comm]

omit [NumberField K] in
/-- A sum over the nonzero elements of a field is the sum over all elements less the term at `0`. -/
theorem _root_.HasSum.units {f : K → ℝ} {T : ℝ} (hf : HasSum f T) :
    HasSum (fun x : Additive Kˣ => f x.toMul) (T - f 0) :=
  unitsEquivNeZero.hasSum_iff.2 ((hasSum_singleton 0 f).hasSum_iff_compl.1 hf)

/-- Let `T` be the sum of the Gaussian over the sections of `a`, dilated by `exp (-u)`. Then the
theta series of `E = (a, u)` converges to `T` less the term `1` of the origin. -/
theorem hasSum_effectivity {T : ℝ}
    (lattice : HasSum (fun x => if x ∈ sections E.1 then minkowskiGaussian E.2 x else 0) T) :
    HasSum (fun x => effectivity (.principal K x + E)) (T - 1) := by
  simpa [effectivity_principal_add] using lattice.units

/-! ### Poisson summation -/

open FractionalIdeal nonZeroDivisors

/-- A nonzero fractional ideal has a `ℤ`-basis whose discriminant is the square of the norm of the
ideal times the discriminant of the field. -/
theorem exists_basis_discr_eq_absNorm_sq_mul_discr (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ b : Basis (K →+* ℂ) ℚ K,
      (I.val : Submodule (𝓞 K) K).restrictScalars ℤ = span ℤ (Set.range b) ∧
      Algebra.discr ℚ b = I.val.absNorm ^ 2 * discr K := by
  -- The determinant of a basis `b` with respect to an integral basis is the norm, up to sign.
  let e := (integralBasis K).indexEquiv (basisOfFractionalIdeal K I)
  let b := (basisOfFractionalIdeal K I).reindex e.symm
  refine ⟨b.reindex (equivReindex K).symm,
    Submodule.ext fun _ => by simpa [b] using (mem_span_basisOfFractionalIdeal K).symm, ?_⟩
  calc _ = (integralBasis K).det b ^ 2 * discr K := by
        rw [Basis.coe_reindex, Algebra.discr_reindex, coe_discr, Basis.det_apply,
          ← Algebra.discr_of_matrix_vecMul, Basis.toMatrix_map_vecMul]
    _ = _ := by rw [← sq_abs, det_basisOfFractionalIdeal_eq_absNorm]

/-- A basis that describes the lattice of the Arakelov divisor `E = (a, u)`, its dual and its
covolume, as Poisson summation needs them. Write `sections a` for the fractional ideal of the `x`
with `div x + a ≥ 0`. It has a `ℤ`-basis `b` with two further properties. The dual basis for the
trace form spans `sections (𝔡 - a)`, where `𝔡` is the different. The Gram determinant of `b` in
Minkowski space, dilated by `exp (-u w)` at each infinite place `w`, is the square of the covolume
of `E`. -/
theorem exists_basis : ∃ b : Basis (K →+* ℂ) ℚ K,
    (∀ x, x ∈ sections E.1 ↔ x ∈ span ℤ (Set.range b)) ∧
    (∀ x, x ∈ sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - E.1) ↔
      x ∈ span ℤ (Set.range b.traceDual)) ∧
    √(Matrix.gram ℝ (minkowskiEmbedding E.2 ∘ b)).det = Real.exp (logCovolume (K := K) E) := by
  -- Take a basis of the ideal `I` of the sections.
  set I := sections E.1
  have hI : I ≠ 0 := sections_ne_zero
  obtain ⟨b, span_eq, discr_eq⟩ := exists_basis_discr_eq_absNorm_sq_mul_discr (.mk0 I hI)
  have dual_eq : sections (ofIdeal (differentIdeal ℤ (𝓞 K)) - E.1) = I.dual ℤ ℚ := by
    simp [← ofIdeal_inj, dual_eq_mul_inv ℤ ℚ I, coeIdeal_differentIdeal ℤ ℚ K, ofIdeal_mul,
      ofIdeal_inv, I, add_comm]
  have norm_eq : I.absNorm = Real.exp (-E.1.degree) := by
    rw [← map_neg, ← ofIdeal_sections, degree_ofIdeal,
      Real.exp_log (mod_cast (absNorm_nonneg _).lt_of_ne' (by simp))]
  refine ⟨b, fun x => by rw [← span_eq]; rfl, fun x => ?_, ?_⟩
  · rw [dual_eq, ← traceDual_span_of_basis ℤ _ b span_eq, Units.val_mk0,
      ← coeToSubmodule_dual ℤ ℚ hI]
    rfl
  · -- Both sides are `exp (-∑ w, w.mult * u w) * I.absNorm * √|discr K|`.
    rw [sqrt_det_gram, discr_eq]
    simp [norm_eq, logCovolume, degree_mk, sub_eq_add_neg, Real.exp_add, Real.exp_log,
      discr_ne_zero, abs_mul, Real.sqrt_sq, Real.exp_nonneg]
    ring

/-- **Poisson summation** over a coset of the lattice of `E = (a, u)`, as an inequality. Let `T` be
the sum of the Gaussian `exp (-π |x|²)` over the coset of `z` modulo the fractional ideal
`sections a` of the `x` with `div x + a ≥ 0`, dilated by `exp (-u)`. Then `T` differs from the
inverse `1 / V` of the covolume by at most `1 / V` times the sum of the Gaussian over the nonzero
points of the dual lattice. -/
theorem poisson_summation_gaussian_coset_le (z : K) : ∃ T : ℝ,
    HasSum (fun x => if x - z ∈ sections E.1 then minkowskiGaussian E.2 x else 0) T ∧
    |T - Real.exp (-logCovolume (K := K) E)| ≤ dualTheta (K := K) E := by
  -- Theta inversion compares the sums `S` and `R` for the Gram matrix of a basis `b` and for its
  -- inverse. These are the sums over the coset and over the dual lattice.
  obtain ⟨b, mem_iff, mem_dual_iff, det_eq⟩ := exists_basis E
  obtain ⟨S, R, hS, hR, poisson⟩ := (posDef_gram E.2 b).exists_hasSum_gaussian (b.repr z ·)
  rw [inv_eq_right_inv (gram_mul_gram_traceDual E.2 b)] at hR
  have theta_eq : theta (K := K) (canonical K - E) = R - 1 :=
    HasSum.tsum_eq <| hasSum_effectivity (_ - E) <| by
      simpa [mem_dual_iff] using
        hasSum_minkowskiGaussian_coset (-E.2) b.traceDual 0 (by simpa using hR)
  simp only [mem_iff]
  exact ⟨S, hasSum_minkowskiGaussian_coset E.2 b z hS,
    by rwa [dualTheta, theta_eq, Real.exp_neg, ← det_eq]⟩

/-- **Riemann–Roch** for number fields. With the constant terms `1` added, the theta series of `D`
is that of the dual class `canonical K - D` divided by the covolume of `D`. -/
theorem theta_add_one : theta D + 1 = dualTheta D + Real.exp (-D.logCovolume) := by
  -- Poisson summation for the whole lattice gives one inequality, and for its dual the other.
  have le (D : ArakelovClassGroup K) : theta D + 1 ≤ dualTheta D + Real.exp (-D.logCovolume) := by
    obtain ⟨E, rfl⟩ := QuotientAddGroup.mk_surjective D
    obtain ⟨T, lattice, close⟩ := poisson_summation_gaussian_coset_le E 0
    have sum_eq : theta (K := K) E = T - 1 :=
      (hasSum_effectivity E (by simpa using lattice)).tsum_eq
    linarith [le_of_abs_le close]
  refine (le D).antisymm ?_
  simpa [dualTheta, Real.exp_neg, ← mul_add_one, inv_mul_le_iff₀, Real.exp_pos]
    using le (canonical K - D)

/-! ### The Haar measure and the integral formula -/

/-- Let `re s > 0`, and let the sum of `c a / N(a) ^ s` over the effective divisors `a` converge
absolutely to `L`. Then the product of the weight `c`, the effectivity and the `s`-th power of the
covolume is integrable over all Arakelov divisors, and its integral is
`dedekindGammaFactor K s * L`. -/
theorem integral_effectivity_mul_exp {c : Divisor K → ℂ} {s L : ℂ} (hs : 0 < s.re)
    (series : HasSum (fun a : Set.Ici (0 : Divisor K) => c a * exp (-(s * a.1.degree))) L) :
    let g (D : ArakelovDivisor K) := c D.1 * effectivity D * exp (s * logCovolume (K := K) D)
    Integrable g (ArakelovDivisor.haar K) ∧
      ∫ D, g D ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * L := by
  -- The integrand is a term `b` of the series, extended by zero to all divisors, times the
  -- integrand `W` of the Gamma factor.
  intro g
  let b := fun a => if 0 ≤ a then c a * exp (-(s * a.degree)) else 0
  replace series : HasSum b L := (hasSum_subtype_iff_indicator (s := Set.Ici 0)).1 series
  let W (u : InfinitePlace K → ℝ) :=
    minkowskiGaussian u 1 * exp (s * (Real.log √|(discr K : ℝ)| - (∑ w, w.mult * u w : ℝ)))
  have product : g = fun D => b D.1 * W D.2 := funext fun ⟨a, u⟩ => by
    simp [g, b, W, effectivity, logCovolume, degree_mk, apply_ite ofReal, sub_eq_add_neg, mul_add,
      exp_add]
    ring_nf
  have counting : Integrable b .count := integrable_count_iff.2 series.summable.norm
  have mellin : ∫ u, W u = _ := integral_minkowskiGaussian_mul_exp K hs
  have gamma : Integrable W :=
    .of_integral_ne_zero (by simp [mellin, dedekindGammaFactor_ne_zero_of_re_pos K hs])
  rw [product, integral_prod_mul b W, integral_countable counting, integral_smul_nnreal_measure,
    mellin]
  exact ⟨counting.mul_prod gamma.smul_measure_nnreal,
    by simp [series.tsum_eq, NNReal.smul_def, mul_comm L]⟩

variable (K)

/-- The Arakelov class group has a measure, invariant under translation and negation, for which
Weil's formula holds (`integral_periodize`). -/
theorem exists_haar : ∃ ν : Measure (ArakelovClassGroup K),
    ν.IsAddLeftInvariant ∧ ν.IsNegInvariant ∧
    ∀ g : ArakelovDivisor K → ℂ, Measurable g → Integrable g (ArakelovDivisor.haar K) →
      Integrable ((ArakelovDivisor.principal K).periodize g) ν ∧
        ∫ D, (ArakelovDivisor.principal K).periodize g D ∂ν = ∫ E, g E ∂ArakelovDivisor.haar K := by
  -- The theta series converges, and every class has an effective member.
  have : Countable (Additive Kˣ) := Units.val_injective.countable
  let p := ArakelovDivisor.principal K
  have summable (E) : Summable fun x => effectivity (p x + E) := by
    obtain ⟨_, lattice, -⟩ := poisson_summation_gaussian_coset_le E 0
    exact (hasSum_effectivity E (by simpa using lattice)).summable
  have positive (E) : ∃ x, effectivity (p x + E) ≠ 0 := by
    obtain ⟨x, effective : 0 ≤ (p x).1 + E.1, -⟩ := exists_principal_add_nonneg E.1
    exact ⟨x, by simp [effectivity, effective, minkowskiGaussian]⟩
  exact p.exists_invariant_measure_integral_periodize _ measurable_effectivity summable positive

/-- The Haar measure of the Arakelov class group: the quotient of that of the Arakelov divisors by
the counting measure on `Kˣ`. -/
noncomputable def haar : Measure (ArakelovClassGroup K) := (exists_haar K).choose

instance : (haar K).IsAddLeftInvariant := (exists_haar K).choose_spec.1

instance : (haar K).IsNegInvariant := (exists_haar K).choose_spec.2.1

variable {K} in
/-- **Weil's formula.** Sum a measurable integrable function of Arakelov divisors over the
translates of a divisor by the principal divisors of all `x ∈ Kˣ` (so each member of the class
counts once for each root of unity). This gives an integrable function of the class, with the same
integral. -/
theorem integral_periodize {g : ArakelovDivisor K → ℂ} (hg : Measurable g)
    (integrable : Integrable g (ArakelovDivisor.haar K)) :
    Integrable ((ArakelovDivisor.principal K).periodize g) (haar K) ∧
      ∫ D, (ArakelovDivisor.principal K).periodize g D ∂haar K = ∫ E, g E ∂ArakelovDivisor.haar K :=
  (exists_haar K).choose_spec.2.2 g hg integrable

/-- **Hecke's integral formula.** For `re s > 1` the product of `theta` and `covolume ^ s` is
integrable over the Arakelov class group, and its integral is the Gamma factor times `ζ_K(s)`. -/
theorem hecke_integral_formula {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => theta D * exp (s * D.logCovolume)) (haar K) ∧
      ∫ D, theta D * exp (s * D.logCovolume) ∂haar K =
        dedekindGammaFactor K s * dedekindZeta K s := by
  -- The integrand is the periodisation of `g`, as the covolume depends only on the class.
  let p := ArakelovDivisor.principal K
  let g (E : ArakelovDivisor K) := effectivity E * exp (s * logCovolume (K := K) E)
  have periodic : p.periodize g = fun D => theta D * exp (s * D.logCovolume) := by
    refine (p.periodize_mul (effectivity ·) (exp <| s * logCovolume ·)).trans ?_
    refine funext <| Quotient.ind fun E => ?_
    simpa using! (ofReal_tsum _).symm
  obtain ⟨integrable, eq⟩ : Integrable g (ArakelovDivisor.haar K) ∧
      ∫ E, g E ∂ArakelovDivisor.haar K = dedekindGammaFactor K s * dedekindZeta K s := by
    simpa using integral_effectivity_mul_exp (c := 1) (one_pos.trans hs)
      (by simpa using hasSum_exp_neg_mul_degree_dedekindZeta K hs)
  rw [← periodic, ← eq]
  exact integral_periodize (by fun_prop) integrable

variable {K} in
/-- Hecke's integral over the dual classes. For `re s > 1` the product of `dualTheta`, translated by
a class `N`, and `covolume ^ (1 - s)` is integrable. -/
theorem integrable_dualTheta_mul_exp (N : ArakelovClassGroup K) {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun D => dualTheta (N + D) * exp ((1 - s) * D.logCovolume)) (haar K) := by
  -- Up to a constant factor this is Hecke's integrand `G` at the class dual to `N + D`.
  let G (D : ArakelovClassGroup K) := theta D * exp (s * D.logCovolume)
  have reflect (D) : dualTheta (N + D) * exp ((1 - s) * D.logCovolume) =
      exp ((1 - s) * degree N) * G (canonical K - (N + D)) := by
    simp only [G, logCovolume_canonical_sub]
    simp [dualTheta, logCovolume, sub_mul, mul_sub, mul_add, exp_sub, exp_add, field]
  simp only [reflect, ← sub_sub]
  exact ((hecke_integral_formula K hs).1.comp_sub_left (canonical K - N)).const_mul _

/-- The volume of the group of the classes of degree zero: the Haar measure of the classes whose
`logCovolume` lies in an interval of length one. It is the residue at `s = 1` of the Gamma factor
times `ζ_K(s)`, that is, the value at `1` of the entire function `dedekindXi K`. -/
noncomputable def volumeDegreeZero : NNReal := ((haar K).map logCovolume (.Icc 0 1)).toNNReal

/-- **The classes of degree zero have finite volume**: the image of the Haar measure under
`logCovolume` is a finite multiple of Lebesgue measure. -/
theorem map_logCovolume_haar : (haar K).map logCovolume = volumeDegreeZero K • volume := by
  -- The image `μ` is translation-invariant, because the degree takes every real value.
  rw [volumeDegreeZero]
  set μ := (haar K).map logCovolume
  have : μ.IsAddLeftInvariant := ⟨fun t => by
    obtain ⟨E, -, eq⟩ := exists_degree_mk_eq (K := K) 0 (-t)
    have shift (D) : logCovolume (K := K) (E + D) = t + logCovolume D := by
      simp [logCovolume, eq]
      ring
    exact ((measurable_logCovolume.measurePreserving _).of_semiconj
      (measurePreserving_add_left (haar K) _) shift (by fun_prop)).map_eq⟩
  -- It is finite on an interval, where by Riemann–Roch the integrand of Hecke's formula at `s = 2`
  -- is bounded below.
  have finite : μ (.Ioo (-2) (-1)) < ⊤ := by
    rw [Measure.map_apply measurable_logCovolume measurableSet_Ioo]
    refine lt_of_le_of_lt (measure_mono ?_) <|
      (hecke_integral_formula K (s := 2) (by simp)).1.measure_norm_ge_lt_top (Real.exp_pos (2 * -2))
    rintro D ⟨lower, upper⟩
    have large : 1 ≤ theta D := by
      linarith [theta_add_one D, dualTheta_nonneg D, Real.add_one_le_exp (-D.logCovolume)]
    calc _ ≤ theta D * Real.exp (2 * D.logCovolume) := by grw [← large, ← lower, one_mul]
      _ = _ := by simp [norm_exp, abs_of_nonneg, theta_nonneg]
  have : IsFiniteMeasureOnCompacts μ :=
    ⟨fun _ => measure_lt_top_of_isCompact_of_isAddLeftInvariant _ isOpen_Ioo (by simp) finite.ne⟩
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  simp

end NumberField.ArakelovClassGroup

