import Lib.Analysis.Mellin.Basic
import Lib.Complex.Holomorphic.Osgood
import Lib.LinearAlgebra.Rank.Basic

/-!
# Fourier coefficients of periodic functions

This file restates the theory of Fourier series on the torus `ℝ^ι / ℤ^ι`, for a finite set `ι`, in
terms of periodic functions on `ℝ^ι` and integrals over the unit cube. Write `𝐞 t = exp (2 π i t)`.
An absolutely convergent series has its terms as coefficients (`TorusFourier.coeff_tsum`) and
satisfies Parseval's identity (`TorusFourier.integral_norm_tsum_sq`), and a continuous periodic
function with summable coefficients is the sum of its series
(`TorusFourier.IsPeriodic.hasSum_coeff`). All three follow by descent to the torus. Hence a bound
for the sum of a series bounds its terms (`TorusFourier.norm_le_of_hasSum`). The mean of the
periodisation of an integrable function on `ℝ^ι` is its integral
(`Real.integral_cube_tsum_translate`). The file is used for Cauchy's inequalities for polynomials
and Laurent series, for Poisson's formula (`Lib.Analysis.Fourier.Poisson`) and for theta functions
(`Lib.Theta.LineBundle.Space`).

Reference: Stein, Weiss, Introduction to Fourier Analysis on Euclidean Spaces, 1971, ch. VII.
-/

open Complex Matrix MeasureTheory
open scoped FourierTransform Real

noncomputable section

variable {ι : Type*} [Fintype ι]

/-! ### Periodic functions and their coefficients -/

namespace TorusFourier

open UnitAddTorus

variable {F : (ι → ℝ) → ℂ}

/-- The function `F` on `ℝ^ι` has the periods `ℤ^ι`: `F (t + n) = F t` for every integer vector
`n`. -/
def IsPeriodic {β : Type} (F : (ι → ℝ) → β) : Prop :=
  ∀ n : ι → ℤ, Function.Periodic F (Int.cast ∘ n)

/-- The Fourier coefficient of index `n ∈ ℤ^ι` of a function `F` on `ℝ^ι`: the integral of
`𝐞 (-n ⬝ t) F t` over the unit cube. It is meant for functions with the periods `ℤ^ι`. It is `0` if
`F` is not integrable on the cube. -/
def coeff (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : ℂ :=
  ∫ t in Set.Icc (0 : ι → ℝ) 1, 𝐞 (-∑ i, n i * t i) * F t

theorem coeff_add {G : (ι → ℝ) → ℂ} (hF : Continuous F) (hG : Continuous G) (n : ι → ℤ) :
    coeff (F + G) n = coeff F n + coeff G n := by
  simp only [coeff, Pi.add_apply, mul_add]
  apply integral_add <;> apply Continuous.integrableOn_Icc <;> fun_prop

theorem coeff_smul (a : ℂ) (F : (ι → ℝ) → ℂ) (n : ι → ℤ) : coeff (a • F) n = a * coeff F n := by
  simp only [coeff, Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul]

/-- The character of index `n` of the torus takes the value `𝐞 (n ⬝ t)` at the class of
`t ∈ ℝ^ι`. -/
theorem mFourier_coe (n : ι → ℤ) (t : ι → ℝ) :
    mFourier n (fun i ↦ t i) = 𝐞 (∑ i, n i * t i) := by
  simp [mFourier, Real.fourierChar_apply, mul_comm _ I, Finset.mul_sum, exp_sum, mul_assoc]

theorem isPeriodic_fourierChar (n : ι → ℤ) :
    IsPeriodic fun t : ι → ℝ ↦ (𝐞 (-∑ i, n i * t i) : ℂ) := fun m t ↦ by
  simp only [AddChar.map_neg_eq_inv, Circle.coe_inv, ← mFourier_coe]
  simp

omit [Fintype ι] in
/-- A function with the periods `ℤ^ι` factors through the torus `ℝ^ι / ℤ^ι`. -/
theorem IsPeriodic.exists_eq_comp {β : Type} {F : (ι → ℝ) → β} (periodic : IsPeriodic F) :
    ∃ G : UnitAddTorus ι → β, F = fun t ↦ G fun i ↦ t i := by
  have : Nonempty β := ⟨F 0⟩
  refine (Function.factorsThrough_iff (f := fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle)) F).1
    fun x y eq ↦ ?_
  have integral (i : ι) : ∃ n : ℤ, (n : ℝ) = -x i + y i := by
    simpa [AddSubgroup.mem_zmultiples_iff] using QuotientAddGroup.eq.1 (congrFun eq i)
  choose n hn using integral
  simpa [Pi.add_def, hn] using (periodic n x).symm

omit [Fintype ι] in
theorem isOpenQuotientMap_coe : IsOpenQuotientMap fun (t : ι → ℝ) i ↦ (t i : UnitAddCircle) :=
  .piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk

omit [Fintype ι] in
/-- A continuous function with the periods `ℤ^ι` has compact range, as the torus is compact. -/
theorem IsPeriodic.isCompact_range {β : Type} [TopologicalSpace β] {F : (ι → ℝ) → β}
    (periodic : IsPeriodic F) (hF : Continuous F) : IsCompact (Set.range F) := by
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  exact isOpenQuotientMap_coe.surjective.range_comp G ▸
    _root_.isCompact_range (isOpenQuotientMap_coe.continuous_comp_iff.1 hF)

section Integral

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The integral over the unit cube of a function lifted from the torus `ℝ^ι / ℤ^ι` is its integral
for the Haar probability measure of the torus. -/
theorem integral_cube_eq_integral_torus (G : UnitAddTorus ι → E) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, G (fun i ↦ t i) =
      ∫ x, G x ∂.pi fun _ ↦ AddCircle.haarAddCircle := by
  -- The half open cube, which differs from the cube by a null set, is a fundamental domain.
  refine (setIntegral_congr_set Measure.univ_pi_Ioc_ae_eq_Icc).symm.trans ?_
  simpa [Set.pi, volume_pi] using! (integral_preimage G 0).symm

open Matrix.Module in
/-- If `F` has the periods `ℤ^ι`, then `t ↦ F (A t + v)` and `F` have the same integral over the
unit cube, for every matrix `A` invertible over `ℤ` and every real vector `v`. -/
theorem IsPeriodic.integral_comp_mulVec_add [DecidableEq ι] {F : (ι → ℝ) → E}
    (periodic : IsPeriodic F) {A : Matrix ι ι ℤ} (hA : IsUnit A) (v : ι → ℝ) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, F (A.map (↑) *ᵥ t + v) = ∫ t in Set.Icc (0 : ι → ℝ) 1, F t := by
  -- On the torus the map is an automorphism `L` and the translation by `a`; both preserve the Haar
  -- measure.
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  let haar : Measure (UnitAddTorus ι) := .pi fun _ ↦ AddCircle.haarAddCircle
  let L : UnitAddTorus ι ≃+ UnitAddTorus ι := DistribMulAction.toAddEquiv _ hA.unit
  have L_apply (x : UnitAddTorus ι) : L x = fun i ↦ ∑ j, A i j • x j := rfl
  have continuous : Continuous L := by
    rw [funext L_apply]
    fun_prop
  let a : UnitAddTorus ι := fun i ↦ v i
  have preserving : MeasurePreserving L haar haar :=
    L.toAddMonoidHom.measurePreserving continuous L.surjective rfl
  calc _ = ∫ x, G (L x + a) ∂haar := by
        simp [haar, ← integral_cube_eq_integral_torus, a, L_apply, mulVec, dotProduct, Pi.add_def,
          ← zsmul_eq_mul]
    _ = ∫ x, G (x + a) ∂haar :=
        preserving.integral_comp (continuous.measurableEmbedding L.injective) fun x ↦ G (x + a)
    _ = _ := by rw [integral_add_right_eq_self, integral_cube_eq_integral_torus]

/-- The integral of an integrable function `f` on `ℝ^ι` equals the integral over the unit cube of
its periodisation `x ↦ ∑ f (x + n)`, the sum being over `n ∈ ℤ^ι`. -/
theorem _root_.Real.integral_cube_tsum_translate [CompleteSpace E] {f : (ι → ℝ) → E}
    (hf : Integrable f) :
    ∫ x in Set.Icc (0 : ι → ℝ) 1, ∑' n : ι → ℤ, f (fun i => x i + n i) = ∫ x, f x := by
  -- Each point lies in one integer translate of the half open cube.
  classical
  let cube : Set (ι → ℝ) := .pi .univ fun _ => .Ico 0 1
  have measurable : MeasurableSet cube := .univ_pi fun _ => measurableSet_Ico
  let T (n : ι → ℤ) := MeasurableEquiv.addRight fun i => (n i : ℝ)
  have mem_iff (x n) : (T n).symm x ∈ cube ↔ n = fun i => ⌊x i⌋ := by
    simp [T, cube, funext_iff, eq_comm (a := n _), Int.floor_eq_iff, add_comm (1 : ℝ)]
  -- So the translates of its indicator function add up to one, and one can unfold.
  have unfolding : ∫ x in cube, ∑' n, f (T n x) = ∫ x, f x := by
    simpa only [withDensity_indicator_one measurable] using
      (hf.tsum_comp_withDensity T (fun _ => measurePreserving_add_right _ _)
        (measurable_one.indicator measurable) (by simp [Set.indicator_apply, mem_iff])).2
  exact (setIntegral_congr_set Measure.univ_pi_Ico_ae_eq_Icc).symm.trans unfolding

end Integral

/-- A translation multiplies the Fourier coefficients of a periodic function by characters. -/
theorem IsPeriodic.coeff_comp_add (periodic : IsPeriodic F) (s : ι → ℝ) (n : ι → ℤ) :
    coeff (fun t ↦ F (t + s)) n = 𝐞 (∑ i, n i * s i) * coeff F n := by
  classical
  have twisted : IsPeriodic fun t ↦ 𝐞 (-∑ i, n i * t i) * F t :=
    fun m ↦ (isPeriodic_fourierChar n m).mul (periodic m)
  rw [coeff, coeff, ← twisted.integral_comp_mulVec_add isUnit_one s, ← integral_const_mul]
  simp [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, mul_add, Finset.sum_add_distrib]

/-! ### Fourier series -/

/-- The Fourier coefficients of a function lifted from the torus to `ℝ^ι` are its Fourier
coefficients on the torus. -/
theorem coeff_comp_coe (G : UnitAddTorus ι → ℂ) :
    coeff (fun t ↦ G fun i ↦ t i) = mFourierCoeff G := funext fun n ↦ by
  simpa [coeff, mFourier_coe] using! integral_cube_eq_integral_torus fun x ↦ mFourier (-n) x * G x

/-- A continuous function with the periods `ℤ^ι` and summable Fourier coefficients is the sum of its
Fourier series. -/
theorem IsPeriodic.hasSum_coeff (periodic : IsPeriodic F) (hF : Continuous F)
    (summable : Summable (coeff F)) (t : ι → ℝ) :
    HasSum (fun n ↦ coeff F n * 𝐞 (∑ i, n i * t i)) (F t) := by
  -- `F` descends to a continuous function `G` on the torus.
  obtain ⟨G, rfl⟩ := periodic.exists_eq_comp
  have continuous : Continuous G := isOpenQuotientMap_coe.continuous_comp_iff.1 hF
  rw [coeff_comp_coe] at summable ⊢
  simpa [mFourier_coe] using
    hasSum_mFourier_series_apply_of_summable (f := ⟨G, continuous⟩) summable fun i ↦ t i

section Series

variable {A : Type*} {e : A → ι → ℤ} (injective : e.Injective) {c : A → ℂ}
include injective

/-- Let `e a` be distinct integer vectors. For a summable family `c`, the series `∑ c a 𝐞 (e a ⬝ t)`
defines a continuous function on the torus, whose Fourier coefficient of index `e a` is `c a`. -/
theorem exists_mFourierCoeff_eq (hc : Summable c) :
    ∃ G : C(UnitAddTorus ι, ℂ), mFourierCoeff G ∘ e = c ∧
      ∀ t : ι → ℝ, ∑' a, c a * 𝐞 (∑ i, e a i * t i) = G fun i ↦ t i := by
  -- The series converges uniformly. So it converges in `L²`, where the characters are orthonormal.
  classical
  obtain ⟨G, series⟩ : Summable fun a ↦ c a • mFourier (e a) :=
    .of_norm (by simpa [norm_smul, mFourier_norm] using hc.norm)
  refine ⟨G, funext fun b ↦ ?_, fun t ↦ by
    simpa [← mFourier_coe] using (series.mapL (ContinuousMap.evalCLM ℂ _)).tsum_eq⟩
  let toL2 := ContinuousMap.toLp (E := ℂ) 2 (.pi fun _ : ι ↦ AddCircle.haarAddCircle (T := 1)) ℂ
  let φ := innerSL ℂ (mFourierLp 2 (e b)) ∘L toL2
  calc mFourierCoeff G (e b) = φ G := by
        simpa [HilbertBasis.repr_apply_apply, ← mFourierCoeff_toLp] using!
          (mFourierBasis_repr (toL2 G) _).symm
    _ = ∑' a, inner ℂ (mFourierLp 2 (e b)) (c a • mFourierLp 2 (e a)) :=
        (series.mapL φ).tsum_eq.symm
    _ = c b := by
        simp [inner_smul_right, orthonormal_iff_ite.1 orthonormal_mFourier, injective.eq_iff]

/-- Let `e a` be distinct integer vectors. For a summable family `c`, the Fourier coefficient of
index `e a` of `t ↦ ∑ c a 𝐞 (e a ⬝ t)` is `c a`. -/
theorem coeff_tsum (hc : Summable c) :
    coeff (fun t ↦ ∑' a, c a * 𝐞 (∑ i, e a i * t i)) ∘ e = c := by
  obtain ⟨G, rfl, value⟩ := exists_mFourierCoeff_eq injective hc
  rw [funext value, coeff_comp_coe]

/-- Let `e a` be distinct integer vectors. If the series `∑ c a 𝐞 (e a ⬝ t)` converges for every
`t`, with a sum of norm at most `B`, then each `c a` has norm at most `B`. -/
theorem norm_le_of_hasSum {B : ℝ}
    (series : ∀ t : ι → ℝ, ∃ b, HasSum (fun a ↦ c a * 𝐞 (∑ i, e a i * t i)) b ∧ ‖b‖ ≤ B) (a : A) :
    ‖c a‖ ≤ B := by
  -- The number `c a` is a Fourier coefficient of the sum `F`.
  choose F sum le using series
  obtain rfl : coeff F ∘ e = c := by
    simpa only [(sum _).tsum_eq] using
      coeff_tsum injective (c := c) (by simpa using (sum 0).summable)
  calc ‖coeff F (e a)‖ ≤ B * volume.real (Set.Icc (0 : ι → ℝ) 1) :=
        norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top (by simp [le])
    _ = B := by simp [Measure.real, Real.volume_Icc_pi]

end Series

/-- **Parseval's identity.** For a summable family `c`, the mean of `|∑ c n 𝐞 (n ⬝ t)|²` over the
unit cube is `∑ |c n|²`. -/
theorem integral_norm_tsum_sq {c : (ι → ℤ) → ℂ} (hc : Summable c) :
    ∫ t in Set.Icc (0 : ι → ℝ) 1, ‖∑' n, c n * 𝐞 (∑ i, n i * t i)‖ ^ 2 = ∑' n, ‖c n‖ ^ 2 := by
  -- The sum is a continuous function `G` on the torus. Its class in `L²` has the same coefficients
  -- and satisfies the identity, and it equals `G` almost everywhere.
  obtain ⟨G, rfl : mFourierCoeff G = c, value⟩ :=
    exists_mFourierCoeff_eq (e := (·)) (fun _ _ ↦ id) hc
  simp only [value]
  rw [integral_cube_eq_integral_torus (‖G ·‖ ^ 2), ← funext (mFourierCoeff_toLp G),
    (hasSum_sq_mFourierCoeff _).tsum_eq]
  exact integral_congr_ae <|
    (G.coeFn_toLp (𝕜 := ℂ) (p := 2) (.pi fun _ ↦ AddCircle.haarAddCircle)).symm.fun_comp (‖·‖ ^ 2)

/-- A continuous periodic function whose Fourier coefficients vanish for `n ≠ 0` is constant. -/
theorem IsPeriodic.eq_coeff_zero (periodic : IsPeriodic F) (hF : Continuous F)
    (zero : ∀ n ≠ 0, coeff F n = 0) (t : ι → ℝ) : F t = coeff F 0 := by
  simpa using (periodic.hasSum_coeff hF (hasSum_single 0 zero).summable t).unique
    (hasSum_single 0 (by simpa using zero))

end TorusFourier

end
