import New.ModP.DigitProfile.Window

/-!
# Inner product, mass and Lebesgue weight of digit profiles

This file defines the three integrals in which later steps express inner products, dimensions and
degrees of digit filtrations. A digit profile is a decreasing sequence of bounded measurable
`aᵢ(μ) ≥ 0`, one for each digit. Its inner product with `b` is `∑ᵢ ∫ aᵢ bᵢ dμ / μ` (`logInner`;
"log" refers to `dμ / μ = d log μ`), its *mass* `∑ᵢ ∫ aᵢ dμ / μ` (`logMass`) and its *Lebesgue
weight* `∑ᵢ ∫ aᵢ dμ` (`lebesgueWeight`), all over `μ > 0`. If `a` is supported on the digits `i < n`
and the interval `(1 / h, p / h]` of a spectral measure, its filtration has
`⟪ζ(a), ζ(b)⟫ = logInner a b` and `⟪ζ(a), 𝓘⟫ = logMass a` (`SpectralMeasure.inner_filtration`). Mass
and Lebesgue weight become the factors `∫ f dμ / μ` and `∫ f dμ` in the Castelnuovo–Severi
inequality (step 7), like the two degrees in Weil's `D · D ≤ 2 d₁ d₂`.

The integrals are bilinear and monotone for compact supports, where they are finite sums of
integrals of bounded functions for a finite measure (`exists_profileInner_eq`).
Main computation (`IsPeriodSum.logMass_eq`): if `f` is a sum of `r` indicators of intervals
`(t, p t]`, `p` prime, the indicator of the digits `i < f μ` has mass `r log p`. For tuples,
`profileInner` and `profileMass` sum `logInner` and `logMass`. Read by
`SpectralMeasure.OsculatingCurve`, `Lift.DigitPoint.DigitFiltration` and
`Zeta.PrimeSide.WindowStack`.
-/

open MeasureTheory Set
open scoped NNReal

noncomputable section

namespace ModP

/-- The inner product `∑ᵢ ∫ aᵢ bᵢ dμ / μ` of two digit profiles; `Real.mulHaar` is the measure
`dμ / μ` on `μ > 0`. A divergent sum or integral has the value `0` in Lean; this is why many lemmas
assume compact support. -/
def logInner (a b : DigitProfile) : ℝ := ∫ μ, ∑' i, (a i μ * b i μ : ℝ) ∂Real.mulHaar

/-- The mass `∑ᵢ ∫ aᵢ dμ / μ` of a digit profile, over `μ > 0`: its inner product with the constant
digit profile `1`. -/
def logMass (a : DigitProfile) : ℝ := logInner a 1

/-- The Lebesgue weight `∑ᵢ ∫ aᵢ dμ` of a digit profile, over `μ > 0`. As `μ` acts like a slope,
this is a degree where the mass is a dimension. Example: the indicator of `j` digits times
`(lo, hi]`, `0 < lo ≤ hi`, has the Lebesgue weight `j (hi - lo)` and the mass `j log (hi / lo)`. -/
def lebesgueWeight (a : DigitProfile) : ℝ := ∫ μ in Ioi 0, ∑' i, (a i μ : ℝ)

namespace DigitProfile

variable {a b : DigitProfile} {n j : ℕ} {lo hi : ℝ}

/-! ### Identities that hold at each parameter -/

theorem logInner_comm (a b : DigitProfile) : logInner a b = logInner b a := by
  simp only [logInner, mul_comm]

theorem logInner_smul_right (a b : DigitProfile) (c : ℝ≥0) :
    logInner a (c • b) = c * logInner a b := by
  simp [logInner, ← integral_const_mul, ← tsum_mul_left, mul_left_comm]

/-- If `b` equals the parameter `μ` on the support of `a`, their inner product is the Lebesgue
weight of `a`. -/
theorem logInner_eq_lebesgueWeight (h : ∀ j μ, a j μ ≠ 0 → (b j μ : ℝ) = μ) :
    logInner a b = lebesgueWeight a := by
  have mul_eq (j μ) : (a j μ * b j μ : ℝ) = a j μ * μ := by
    by_cases zero : a j μ = 0 <;> simp [zero, h j μ]
  simp only [logInner, mul_eq, tsum_mul_right, Real.integral_mulHaar]
  exact setIntegral_congr_fun measurableSet_Ioi fun μ pos => mul_div_cancel_right₀ _ (ne_of_gt pos)

/-- On the support of a digit profile that vanishes off the digits below `n` and off `(lo, hi]`,
`lo > 0`, the profile `Profile.ramp hi`, which is `μ` cut off at `0` and `hi`, equals `μ`. As `μ`
itself is unbounded and so not a profile, this is what takes its place in
`logInner_eq_lebesgueWeight`. -/
theorem IsSupportedIn.ramp_eq (h : a.IsSupportedIn (window n lo hi)) (pos : 0 < lo) (j μ)
    (ne : a j μ ≠ 0) :
    (Profile.ramp hi.toNNReal μ : ℝ) = μ := by
  obtain ⟨-, lt, le⟩ := h.mem_box ne
  simp [Profile.ramp, le, (pos.trans lt).le]

/-- The inner product of the weight `γ` on the first `j` digits with `b` is the integral of `γ`
times the sum of the first `j` weights of `b`. -/
theorem logInner_onLowDigits (j : ℕ) (γ : Profile) (b : DigitProfile) :
    logInner (onLowDigits j γ) b = ∫ μ, γ μ * ∑ i ∈ .range j, (b i μ : ℝ) ∂Real.mulHaar := by
  refine integral_congr_ae (.of_forall fun μ => (tsum_eq_sum (s := .range j) ?_).trans ?_)
  · simp +contextual [not_lt.2]
  · simp +contextual [Finset.mul_sum, Finset.sum_congr rfl]

/-- For `0 < lo ≤ hi` the window, the indicator of `j` digits times `(lo, hi]`, has mass
`j log (hi / lo)`. -/
theorem logMass_window (hlo : 0 < lo) (hhi : lo ≤ hi) :
    logMass (window j lo hi) = j * Real.log (hi / lo) := by
  simp [logMass, window, logInner_onLowDigits, integral_mul_const, integral_indicator, Measure.real,
    Real.mulHaar_Ioc hlo (hlo.trans_le hhi), Real.log_nonneg ((one_le_div hlo).2 hhi),
    mul_comm (j : ℝ)]

/-! ### The mass of a count

A *count* `f` stacks `f μ` digits over each `μ`; its digit profile is `ofCount f`. -/

section Stack

variable {p r : ℕ} {f : ℝ → ℕ}

/-- The weights of `ofCount f` at `μ` add up to `f μ`. So its integrals are those of `f`. -/
theorem tsum_ofCount (hf : Measurable f) (μ : ℝ) : ∑' i, (ofCount f hf i μ : ℝ) = f μ := by
  rw [tsum_eq_sum (s := .range (f μ)) (by simp [ofCount_apply])]
  simp +contextual [ofCount_apply, apply_ite NNReal.toReal, Finset.filter_true_of_mem]

/-- **Mass of a sum of periods.** Let `p` be prime, and take `r` intervals `(t, p t]` with `t > 0`,
the periods. At each `μ` let `a` be one on as many low digits as there are periods that contain `μ`,
and zero on the others (`IsPeriodSum p r a`). Then the mass `∑ᵢ ∫ aᵢ dμ / μ` is `r log p`. -/
theorem _root_.FiltrationCone.IsPeriodSum.logMass_eq (h : FiltrationCone.IsPeriodSum p r a) :
    logMass a = r * Real.log p := by
  -- The mass is the integral of the count, and each period has the measure `log p`.
  obtain @⟨_, s, t, prime, pos⟩ := h
  have measure (i) : Real.mulHaar (Ioc (t i) (p * t i)) = .ofReal (Real.log p) := by
    rw [Real.mulHaar_Ioc (pos i) (by positivity [pos i, prime.pos]),
      mul_div_cancel_right₀ _ (pos i).ne']
  calc _ = ∫ μ, ∑ i ∈ s, (Ioc (t i) (p * t i)).indicator (fun _ => (1 : ℝ)) μ ∂Real.mulHaar := by
        simp [logMass, logInner, tsum_ofCount, indicator_apply]
    _ = _ := by
        rw [integral_finsetSum _ fun i _ =>
          (integrableOn_const (by simp [measure])).integrable_indicator measurableSet_Ioc]
        simp [Measure.real, measure, Real.log_natCast_nonneg]

end Stack

/-! ### Compact supports -/

/-- If `a` is supported on the digits below `n` and on `(lo, hi]`, the inner product is the integral
over this interval of the sum over these digits. -/
theorem IsSupportedIn.logInner_eq_setIntegral (h : a.IsSupportedIn (window n lo hi))
    (b : DigitProfile) :
    logInner a b = ∫ μ in Ioc lo hi, ∑ i ∈ .range n, (a i μ * b i μ : ℝ) ∂Real.mulHaar := by
  have zero (μ) (off : μ ∉ Ioc lo hi) (i) : a i μ = 0 := by_contra fun ne => off (h.mem_box ne).2
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by simp +contextual [zero, -mem_Ioc])]
  exact integral_congr_ae (.of_forall fun μ =>
    tsum_eq_sum (by simp +contextual [h.apply_eq_zero_of_le]))

/-- If moreover the measure of the interval is finite, as for `lo > 0`, the inner product is the sum
over the digits of the integrals. -/
theorem IsSupportedIn.logInner_eq_sum (h : a.IsSupportedIn (window n lo hi))
    [IsFiniteMeasure (Real.mulHaar.restrict (Ioc lo hi))] (b : DigitProfile) :
    logInner a b = ∑ i ∈ .range n, ∫ μ in Ioc lo hi, (a i μ * b i μ : ℝ) ∂Real.mulHaar := by
  rw [h.logInner_eq_setIntegral, integral_finsetSum _ fun i _ => (a i).integrable_mul _ _]

end DigitProfile

end ModP

/-! ### Tuples of digit profiles

The index set `κ` is later that of the coordinates of a random vector. -/

namespace FiltrationCone

open ModP DigitProfile

variable {κ : Type} [Fintype κ] {a b v : κ → DigitProfile}

/-- The inner product of two finite tuples of digit profiles: the sum of the inner products
`logInner` of corresponding members. -/
def profileInner (a b : κ → DigitProfile) : ℝ := ∑ k, logInner (a k) (b k)

/-- The norm `‖a‖` of a finite tuple of digit profiles for the inner product `profileInner`. -/
abbrev profileNorm (a : κ → DigitProfile) : ℝ := √(profileInner a a)

/-- The mass of a finite tuple of digit profiles: the sum of the masses `logMass` of its members. -/
def profileMass (a : κ → DigitProfile) : ℝ := ∑ k, logMass (a k)

theorem profileInner_comm (a b : κ → DigitProfile) : profileInner a b = profileInner b a :=
  Finset.sum_congr rfl fun k _ => logInner_comm (a k) (b k)

theorem profileInner_nonneg (a b : κ → DigitProfile) : 0 ≤ profileInner a b := by
  unfold profileInner logInner
  positivity

@[simp] theorem profileInner_zero_left : profileInner 0 a = 0 := by simp [profileInner, logInner]

@[simp] theorem profileInner_zero_right : profileInner a 0 = 0 := by simp [profileInner, logInner]

theorem profileNorm_sq : profileNorm a ^ 2 = profileInner a a :=
  Real.sq_sqrt (profileInner_nonneg a a)

/-- **Inner products below a compactly supported tuple.** For all `c ≤ a` the inner product of `c`
and `b` is one additive and monotone function `L` of the products `c k i * b k i`, a finite sum of
integrals for a finite measure. As profiles are bounded, no question of convergence remains. -/
theorem exists_profileInner_eq (ha : IsCompactlySupported a) : ∃ L : (κ → ℕ → Profile) →+o ℝ,
    ∀ c ≤ a, ∀ b, profileInner c b = L fun k i => c k i * b k i :=
  let @IsCompactlySupported.mk _ _ n lo hi pos inside := ha
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc pos hi
  ⟨{ toFun γ := ∑ k, ∑ i ∈ .range n, ∫ μ in Ioc lo hi, (γ k i μ : ℝ) ∂Real.mulHaar
     map_zero' := by simp
     map_add' := by simp [integral_add, Profile.integrable, Finset.sum_add_distrib]
     monotone' _ _ le := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ =>
      integral_mono (Profile.integrable ..) (Profile.integrable ..) (le k i) },
    fun _ le b => Finset.sum_congr rfl fun k _ => ((inside k).of_le (le k)).logInner_eq_sum (b k)⟩

/-- Additivity on the right, if the left tuple is compactly supported. -/
theorem profileInner_add_right (ha : IsCompactlySupported a) :
    profileInner a (b + v) = profileInner a b + profileInner a v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  simp [eq _ le_rfl, mul_add, ← map_add, Pi.add_def]

/-- Additivity on the left, if the sum is compactly supported. -/
theorem profileInner_add_left (h : IsCompactlySupported (a + b)) :
    profileInner (a + b) v = profileInner a v + profileInner b v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq h
  rw [eq _ le_rfl, eq a (by simp), eq b (by simp), ← map_add]
  simp [add_mul, Pi.add_def]

theorem profileInner_sum_left {ι : Type*} {S : Finset ι} {a : ι → κ → DigitProfile}
    (h : IsCompactlySupported (∑ i ∈ S, a i)) :
    profileInner (∑ i ∈ S, a i) b = ∑ i ∈ S, profileInner (a i) b := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons i S _ ih =>
    simp only [Finset.sum_cons] at h ⊢
    rw [profileInner_add_left h, ih (h.of_le (by simp))]

theorem profileInner_smul_right {c : ℝ≥0} : profileInner a (c • b) = c * profileInner a b := by
  simp [profileInner, logInner_smul_right, Finset.mul_sum]

theorem profileInner_smul_left {c : ℝ≥0} : profileInner (c • a) b = c * profileInner a b := by
  rw [profileInner_comm, profileInner_smul_right, profileInner_comm]

theorem profileInner_smul_smul {c : ℝ≥0} :
    profileInner (c • a) (c • b) = c ^ 2 * profileInner a b := by
  rw [profileInner_smul_left, profileInner_smul_right, sq, mul_assoc]

theorem profileNorm_smul {c : ℝ≥0} : profileNorm (c • a) = c * profileNorm a := by
  simp [profileNorm, profileInner_smul_smul]

/-- The inner product with the constant tuple `1` is the mass. -/
theorem profileInner_one_right : profileInner a 1 = profileMass a := rfl

@[simp] theorem profileInner_sumElim {κ' : Type} [Fintype κ'] (a' b' : κ' → DigitProfile) :
    profileInner (Sum.elim a a') (Sum.elim b b') = profileInner a b + profileInner a' b' :=
  Fintype.sum_sum_type _

/-! ### Inequalities and limits for tuples -/

/-- Monotonicity in both tuples, if the larger left tuple is compactly supported. -/
theorem profileInner_mono {a' : κ → DigitProfile} (ha : IsCompactlySupported a)
    (le : a' ≤ a) (le' : b ≤ v) : profileInner a' b ≤ profileInner a v := by
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  rw [eq a' le, eq a le_rfl]
  exact L.monotone' fun k j μ => mul_le_mul' (le k j μ) (le' k j μ)

/-- A tuple below `s` times a compactly supported tuple `v` has the squared norm at most
`s² ‖v‖²`. -/
theorem profileInner_self_le_of_le_smul {s : ℝ≥0} (hv : IsCompactlySupported v)
    (le : a ≤ s • v) : profileInner a a ≤ s ^ 2 * profileInner v v :=
  (profileInner_mono (hv.smul s) le le).trans_eq profileInner_smul_smul

/-- Let `c ≤ a`, with `a` compactly supported, and let `b ≤ v` wherever `a ≠ c`. Then
`⟨a - c, b⟩ ≤ ⟨a - c, v⟩`, written without subtracting digit profiles. -/
theorem profileInner_sub_le_sub {c : κ → DigitProfile} (ha : IsCompactlySupported a)
    (hc : c ≤ a) (le : ∀ k j μ, a k j μ ≠ c k j μ → b k j μ ≤ v k j μ) :
    profileInner a b - profileInner c b ≤ profileInner a v - profileInner c v := by
  -- The inequality `a b + c v ≤ a v + c b` holds at each point.
  obtain ⟨L, eq⟩ := exists_profileInner_eq ha
  simp only [eq _ le_rfl, eq _ hc, sub_le_sub_iff, ← map_add]
  refine L.monotone' fun k j μ => ?_
  obtain same | ne := eq_or_ne (a k j μ) (c k j μ)
  · simp [same, add_comm]
  · simpa [add_comm] using mul_add_mul_le_mul_add_mul (hc k j μ) (le k j μ ne)

/-- If `b ≤ v` on the support of the compactly supported tuple `a`, then `⟨a, b⟩ ≤ ⟨a, v⟩`. -/
theorem profileInner_le_profileInner_of_le_on_support (ha : IsCompactlySupported a)
    (le : ∀ k j μ, a k j μ ≠ 0 → b k j μ ≤ v k j μ) :
    profileInner a b ≤ profileInner a v := by
  simpa using profileInner_sub_le_sub ha zero_le le

open Filter Topology in
/-- **Dominated convergence.** If `a' n, b' n ≤ v` tend to `a ≤ v` and `b` at almost all `μ`, with
`v` compactly supported, their inner products tend to that of `a` and `b`. The limits are along a
countably generated filter, such as that of a sequence. -/
theorem tendsto_profileInner {ι : Type} {l : Filter ι} [l.IsCountablyGenerated]
    {a' b' : ι → κ → DigitProfile} (hv : IsCompactlySupported v)
    (a_le : a ≤ v) (le : ∀ n, a' n ≤ v) (le' : ∀ n, b' n ≤ v)
    (lim : ∀ᵐ μ, ∀ k i, Tendsto (a' · k i μ) l (𝓝 (a k i μ)))
    (lim' : ∀ᵐ μ, ∀ k i, Tendsto (b' · k i μ) l (𝓝 (b k i μ))) :
    Tendsto (fun n => profileInner (a' n) (b' n)) l (𝓝 (profileInner a b)) := by
  -- Each term is a finite sum of integrals for a finite measure. Dominate by `v k i * v k i`.
  refine tendsto_finsetSum _ fun k _ => ?_
  obtain @⟨n, lo, hi, pos, inside⟩ := hv
  have := Real.isFiniteMeasure_mulHaar_restrict_Ioc pos hi
  have dominated (i n μ) : ‖(a' n k i μ * b' n k i μ : ℝ)‖ ≤ v k i μ * v k i μ := by
    simpa using mod_cast mul_le_mul' (le n k i μ) (le' n k i μ)
  have limit (i) : ∀ᵐ μ ∂Real.mulHaar,
      Tendsto (fun n => (a' n k i μ * b' n k i μ : ℝ)) l (𝓝 (a k i μ * b k i μ)) := by
    filter_upwards [Real.mulHaar_absolutelyContinuous.ae_le (lim.and lim')] with μ ⟨left, right⟩
    exact_mod_cast (left k i).mul (right k i)
  simp only [((inside k).of_le (le _ k)).logInner_eq_sum,
    ((inside k).of_le (a_le k)).logInner_eq_sum]
  exact tendsto_finsetSum _ fun i _ => tendsto_integral_filter_of_dominated_convergence _
    (.of_forall (by fun_prop)) (.of_forall fun n => .of_forall (dominated i n))
    (Profile.integrable_mul ..) (ae_restrict_of_ae (limit i))

/-! ### Tuples whose inner product is a mass -/

/-- The inner product with `a` sees the other factor only on the support of `a`. -/
theorem profileInner_congr (h : ∀ k j μ, a k j μ ≠ 0 → b k j μ = v k j μ) :
    profileInner a b = profileInner a v := by
  have mul_eq (k j μ) : (a k j μ * b k j μ : ℝ) = a k j μ * v k j μ := by
    by_cases zero : a k j μ = 0 <;> simp [zero, h k j μ]
  simp only [profileInner, logInner, mul_eq]

/-- If `b` is one on the support of `a`, their inner product is the mass of `a`. -/
theorem profileInner_eq_profileMass (h : ∀ k, (a k).IsSupportedIn (b k)) :
    profileInner a b = profileMass a :=
  profileInner_congr h

/-- Profiles below `s` times a period sum of `r` periods have the squared norm at most
`s² r log p` times the number of coordinates. -/
theorem IsPeriodSum.profileInner_self_le {p r θ} {s : ℝ≥0} (h : IsPeriodSum p r θ)
    (le : a ≤ s • fun _ => θ) :
    profileInner a a ≤ s ^ 2 * (Fintype.card κ * (r * Real.log p)) := by
  simpa [profileInner_eq_profileMass fun _ => h.eq_one, profileMass, h.logMass_eq] using
    profileInner_self_le_of_le_smul (isCompactlySupported_of_isPeriodSum fun _ => h) le

end FiltrationCone

