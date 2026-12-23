import Lib.Analysis.Integral.Profile

/-!
# Digit profiles

This is the first and main file of the folder `DigitProfile`, in the mod `p` part of the proof (step
5, *Digits*). A uniform residue `E` modulo `p ^ n` has an *information point* `𝓘(E)`, a filtration
whose squared norm is the entropy `n log p`. Step 5 spreads it over the pairs of a base-`p` digit
`i < n` and a real `μ` in an interval of ratio `p`, with the measure `dμ / μ` (`SpectralMeasure`).
Functions `aᵢ(μ) ≥ 0` on these pairs then select filtrations `ζ(a)`, with `ζ(1) = 𝓘` and
`⟪ζ(a), ζ(b)⟫ = ∑ᵢ ∫ aᵢ bᵢ dμ / μ` (`SpectralMeasure.inner_filtration`). The parameter `μ` acts like
a Harder–Narasimhan slope, so `dμ / μ` counts dimension and `dμ` degree. The folder is the
elementary calculus of these `a` and uses no filtrations. Read `Basic` (algebra), `Window` (supports
and indicators), `Integral` (inner product, mass, Lebesgue weight), `DigitWeight` (multiples of one
profile, for `WittVanishing`).

A *profile* (`Profile`) is a bounded measurable function `ℝ → ℝ≥0` of `μ`; it is not the partition
profile of the Gaussian model. A *digit profile* is a sequence `a₀ ≥ a₁ ≥ ⋯` of profiles. The number
`aᵢ(μ)` is the *weight* of the digit `i` at `μ`; it is not a parabolic weight, which is a
filtration. The sequence decreases because the quotients of `ℤ / p ^ n` are the `ℤ / p ^ j`: a digit
is read only together with all lower ones. On `ℤ / p²` the constants `(1, 0)` give `𝓘(E mod p)`,
`(1, 1)` give `𝓘(E)`, `(2, 1)` give the sum `𝓘(E) ∔ 𝓘(E mod p)` of these filtrations, and `(0, 1)`
does not occur. This file makes digit profiles an ordered module over `ℝ≥0` and a module over the
profiles, and defines interlaced pairs.

## Glossary

* `onAllDigits γ = (γ, γ, …)`, `onLowDigits j γ = (γ, …, γ, 0, …)` with `j` entries `γ` (this
  file).
* `Interlaced A C`: `A₀ ≥ C₀ ≥ A₁ ≥ C₁ ≥ ⋯` pointwise, as for interlacing partitions (this file).
* box: the digits below `n` times an interval `(lo, hi]`; `window n lo hi` is its indicator
  (`Window`).
* `ofCount f`: the indicator of the pairs `(i, μ)` with `i < f μ` (`Window`).
* `IsPeriodSum p r θ`: `p` is prime and `θ = ofCount f`, where `f` counts `r` intervals `(t, p t]`
  with `t > 0` (`Window`).
* `logInner a b = ∑ᵢ ∫ aᵢ bᵢ dμ / μ`, mass `logMass a = ∑ᵢ ∫ aᵢ dμ / μ`,
  `lebesgueWeight a = ∑ᵢ ∫ aᵢ dμ`; `profileInner` and `profileMass` sum the first two over a tuple
  of digit profiles (`Integral`).
* `band`: the profile `μ` on `(1 / 2, 3 / 2]`; a *digit weight* is a digit profile that is the band
  times numbers `a₀ ≥ a₁ ≥ ⋯` that vanish from the digit `n` on (`DigitWeight`).
-/

open Set NNReal MeasureTheory

noncomputable section

namespace ModP

/-! ### Digit profiles -/

/-- A digit profile: a sequence `a₀ ≥ a₁ ≥ ⋯` of bounded measurable functions `ℝ → ℝ≥0`. The value
`aᵢ(μ)` is the weight of the base-`p` digit `i` at the parameter `μ`; for fixed `μ` the sequence is
like a partition with real entries. The type is a submodule, over the profiles, of all
sequences of profiles. -/
def DigitProfile : Type :=
  ({ carrier := {a | Antitone a}
     zero_mem' := antitone_const
     add_mem' ha hb _ _ h μ := add_le_add (ha h μ) (hb h μ)
     smul_mem' γ _ ha _ _ h μ := mul_le_mul_right (ha h μ) (γ μ) } :
    Submodule Profile (ℕ → Profile))
deriving AddCommMonoid, Module Profile, Module ℝ≥0, IsScalarTower ℝ≥0 Profile

namespace DigitProfile

instance : FunLike DigitProfile ℕ Profile := ⟨Subtype.val, Subtype.val_injective⟩

@[ext] theorem ext {a b : DigitProfile} (h : ∀ i, a i = b i) : a = b := DFunLike.ext _ _ h

@[simp] theorem coe_mk (f : ℕ → Profile) (hf) : DFunLike.coe (F := DigitProfile) ⟨f, hf⟩ = f := rfl

/-- The weight decreases with the digit. -/
theorem antitone (a : DigitProfile) : Antitone a := a.2

/-- The digit profile `(γ, γ, …)`, the same profile on all digits. -/
def onAllDigits (γ : Profile) : DigitProfile := ⟨fun _ => γ, antitone_const⟩

instance : One DigitProfile := ⟨onAllDigits 1⟩

instance : Min DigitProfile :=
  ⟨fun a b => ⟨fun i => a i ⊓ b i, fun _ _ h μ => min_le_min (a.antitone h μ) (b.antitone h μ)⟩⟩

instance : PartialOrder DigitProfile :=
  .lift (fun a => (a : ℕ → Profile)) DFunLike.coe_injective

variable (a b : DigitProfile) (γ : Profile) (i : ℕ)

@[simp] theorem coe_onAllDigits : ⇑(onAllDigits γ) = fun _ => γ := rfl

/-- Zero is taken digit by digit: `0 i = 0`. -/
instance : IsZeroApply DigitProfile where

/-- One has the constant weight `1` on each digit: `1 i = 1`. -/
instance : IsOneApply DigitProfile where

/-- Sums are taken digit by digit: `(a + b) i = a i + b i`. -/
instance : IsAddApply DigitProfile where

/-- Numbers `t ≥ 0` act digit by digit: `(t • a) i = t • a i`. -/
instance : IsSMulApply ℝ≥0 DigitProfile where

@[simp] theorem inf_apply : (a ⊓ b) i = a i ⊓ b i := rfl

theorem le_def {a b : DigitProfile} : a ≤ b ↔ ∀ i μ, a i μ ≤ b i μ := Iff.rfl

/-- To prove `a ≤ b` it suffices to compare the weights on the support of `a`. -/
theorem le_of_forall_ne_zero {a b : DigitProfile} (h : ∀ i μ, a i μ ≠ 0 → a i μ ≤ b i μ) : a ≤ b :=
  fun i μ => le_of_not_gt fun lt => (h i μ lt.ne_zero).not_gt lt

instance : IsOrderedCancelAddMonoid DigitProfile where
  add_le_add_left _ _ h _ i μ := add_le_add_left (le_def.1 h i μ) _
  le_of_add_le_add_left _ _ _ h := le_def.2 fun i μ => le_of_add_le_add_left (le_def.1 h i μ)

instance : IsOrderedModule ℝ≥0 DigitProfile where
  smul_le_smul_of_nonneg_left t _ _ _ h i μ := mul_le_mul_right (le_def.1 h i μ) t
  smul_le_smul_of_nonneg_right a _ _ _ h i μ := mul_le_mul_left h (a i μ)

instance : IsBotZeroClass DigitProfile := ⟨fun _ => le_def.2 fun _ _ => zero_le⟩

/-- Profiles act on digit profiles: `γ • a` is `γ μ * aᵢ(μ)`. -/
instance : IsSMulApply Profile DigitProfile where

instance : SMulPosMono Profile DigitProfile :=
  ⟨fun a _ _ _ h i μ => mul_le_mul_left (h μ) (a i μ)⟩

/-- Finitely many digit profiles are bounded by one constant `s`, on all digits and at all
parameters. -/
theorem _root_.ModP.exists_le_smul_one {κ : Type*} [Finite κ] (a : κ → DigitProfile) :
    ∃ s : ℝ≥0, a ≤ s • 1 := by
  obtain ⟨s, le⟩ := Profile.exists_uniform_bound_of_finite fun k => a k 0
  exact ⟨s, fun k i μ => by simpa using ((a k).antitone i.zero_le μ).trans (le k μ)⟩

/-! ### Operations -/

/-- The digit profile of the positive parts `max (aᵢ - γ) 0`; subtraction in `ℝ≥0` is truncated. It
serves to cut `a` at the height `γ` (`inf_add_excessOver`). -/
def excessOver : DigitProfile :=
  ⟨fun i => a i - γ, fun _ _ h μ => tsub_le_tsub_right (a.antitone h μ) _⟩

@[simp] theorem excessOver_apply : a.excessOver γ i = a i - γ := rfl

/-- A digit profile is the sum of its part up to the height `γ` and its excess over `γ`. -/
theorem inf_add_excessOver : a ⊓ onAllDigits γ + a.excessOver γ = a := by
  ext i μ : 2
  simp [add_comm (min _ _), tsub_add_min]

/-- The digit profile equal to `γ` on the digits below `j` and zero from `j` on. -/
def onLowDigits (j : ℕ) (γ : Profile) : DigitProfile :=
  ⟨fun i => if i < j then γ else 0, fun _ _ _ μ => by grind [zero_le]⟩

@[simp] theorem onLowDigits_apply (j : ℕ) : onLowDigits j γ i = if i < j then γ else 0 := rfl

theorem onLowDigits_le_onAllDigits (j : ℕ) : onLowDigits j γ ≤ onAllDigits γ :=
  le_def.2 fun i μ => by by_cases i < j <;> simp [*]

theorem monotone_onLowDigits : Monotone (onLowDigits · γ) :=
  fun _ _ _ => le_def.2 fun i μ => by grind [onLowDigits_apply, zero_le]

theorem onLowDigits_smul (j : ℕ) (t : ℝ≥0) : onLowDigits j (t • γ) = t • onLowDigits j γ := by
  ext
  simp [apply_ite]

/-! ### Interlaced pairs -/

/-- The inequalities `A 0 ≥ C 0 ≥ A 1 ≥ C 1 ≥ ⋯` at every parameter, as for interlacing partitions:
`C` lies between `A` and its shift by one digit. An example is `γ` on `j + 1` and on `j` digits
(`interlaced_onLowDigits`).

This is the condition on the digit profiles of consecutive Taylor coefficients of a polynomial. For
`A = (1, 1, 0, …)` and `C = (1, 0, …)`, record the value `E₀ + s E₁` of `E₀ + E₁ X` at an integer
`s` modulo `p²` and the derivative `E₁` modulo `p`. The information recorded does not change if a
multiple of the value is added to the derivative, as `C ≤ A`. And it depends only on `s mod p`, as
`A 1 ≤ C 0`: the error `p E₁` modulo `p²` is known from `E₁ mod p`.
So there is one filtration for each point of `ℙ¹(𝔽_p)`, and
`SpectralMeasure.OsculatingCurve` interpolates these along `ℙ¹`. -/
structure Interlaced (A C : DigitProfile) : Prop where
  /-- `C i ≤ A i` for each digit `i`. -/
  le : C ≤ A
  /-- `A (i + 1) ≤ C i` for each digit `i`. -/
  succ_le : ∀ i μ, A (i + 1) μ ≤ C i μ

theorem Interlaced.smul {a c : DigitProfile} (h : Interlaced a c) (t : ℝ≥0) :
    Interlaced (t • a) (t • c) where
  le := smul_le_smul_of_nonneg_left h.le zero_le
  succ_le i μ := mul_le_mul_right (h.succ_le i μ) t

/-- **Stairs.** Let a chain of profiles rise from `G 0 = 0` by interlaced steps. The ends `G n` and
`0` need not be interlaced, but they are once the *stairs* `N = ∑_{t < n} G t ≤ n G n` are added to
both. -/
theorem interlaced_add_sum_range {G : ℕ → DigitProfile} (zero : G 0 = 0)
    (step : ∀ t, Interlaced (G (t + 1)) (G t)) (n : ℕ) : letI N := ∑ t ∈ .range n, G t
    Interlaced (G n + N) N ∧ N ≤ (n : ℝ≥0) • G n := by
  refine ⟨⟨by simp, fun j μ => ?_⟩, ?_⟩
  · -- `G n + N` is the sum of the `G (t + 1)`, which the shift takes below the `G t`.
    have shifted : ∑ t ∈ .range n, G (t + 1) (j + 1) μ ≤ ∑ t ∈ .range n, G t j μ :=
      Finset.sum_le_sum fun t _ => (step t).succ_le j μ
    rw [← Finset.sum_range_succ_comm, Finset.sum_range_succ', zero, add_zero]
    simpa using shifted
  · have mono : Monotone G := monotone_nat_of_le_succ fun t => (step t).le
    simpa [Nat.cast_smul_eq_nsmul] using
      Finset.sum_le_card_nsmul (.range n) _ _ fun t mem => mono (Finset.mem_range_le mem)

/-- For `j ≤ i ≤ j + 1` the profiles `γ` on `i` and on `j` low digits are interlaced. -/
theorem interlaced_onLowDigits {i j : ℕ} (le : j ≤ i) (le_succ : i ≤ j + 1) :
    Interlaced (onLowDigits i γ) (onLowDigits j γ) where
  le := monotone_onLowDigits γ le
  succ_le l μ := by grind [onLowDigits_apply, zero_le]

end DigitProfile

end ModP
