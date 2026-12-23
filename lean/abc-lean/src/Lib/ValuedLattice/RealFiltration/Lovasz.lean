import Lib.ValuedLattice.RealFiltration.Basic

/-!
# The Lovász extension and the inner product of filtrations

This file extends functions from subspaces to filtrations, and so defines the inner product of
filtrations. (The height of a filtration in step 4 of the overview is minus the extension of the
degree.) Here `L` is a complete metric lattice, with the dimension `val`, and a filtration `x` is a
decreasing family of steps `x_a ∈ L`, like the events `{X ≥ a}` of a random variable; `0_a` is `⊤`
for `a ≤ 0` and `⊥` for `a > 0`. The *Lovász extension* `lovasz χ x` of `χ : L → ℝ` is the integral
`∫ (χ x_a - χ 0_a) da`.

The inner product `⟪x, y⟫` is the extension of `val (S ⊓ T)` in both variables. For two flags with
the jumps `aᵢ`, `bᵢ` in a common adapted basis it is `∑ aᵢ bᵢ`, and for the indicators `1_S`, `1_T`
it is `val (S ⊓ T)`. Main result: `⟪x, y⟫` is the extension at `x` of `S ↦ ⟪1_S, y⟫`
(`inner_eq_lovasz`). The law of cosines is proved in `RealFiltration.Metric`.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.10, 2.3.1, 2.3.6; Lovász 1983;
Hoeffding 1940.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

namespace RealFiltration

variable {L : Type*} [CompleteMetricLattice L] {x y : RealFiltration L} {χ ψ : L → ℝ}

/-! ### Integrability -/

/-- At a finite filtration the integral that defines the Lovász extension converges for every
function. -/
theorem IsFinite.integrable_sub (h : x.IsFinite) (χ : L → ℝ) :
    Integrable fun a => χ (x.step a) - χ (step 0 a) := by
  -- On a finite set `χ` is Lipschitz, so there it agrees with a Lipschitz function `ψ` on `L`.
  obtain ⟨𝒟, finite, top, bot, steps⟩ := h.exists_stepsIn
  have locally : LocallyLipschitzOn 𝒟 χ := fun S mem =>
    ⟨0, {S}, by simp [finite.isDiscrete.nhdsWithin S mem], by simp⟩
  obtain ⟨C, lipschitzOn⟩ := locally.exists_lipschitzOnWith_of_compact finite.isCompact
  obtain ⟨ψ, lipschitz, eqOn⟩ := lipschitzOn.extend_real
  simpa only [eqOn (steps _), eqOn (stepsIn_zero top bot _)] using
    x.integrable_sub_of_lipschitzWith 0 lipschitz

/-! ### Dependence on the function -/

/-- Multiplying the function by a real constant multiplies its Lovász extension by that constant. -/
theorem lovasz_const_mul (c : ℝ) (χ : L → ℝ) (x : RealFiltration L) :
    lovasz (fun a => c * χ a) x = c * lovasz χ x := by
  simp only [lovasz, ← integral_const_mul, mul_sub]

namespace IsFinite

variable (fin : x.IsFinite)
include fin

/-- At a finite filtration the Lovász extension commutes with finite sums of functions. -/
theorem lovasz_sum {ι : Type*} (s : Finset ι) (χ : ι → L → ℝ) :
    lovasz (fun S => ∑ i ∈ s, χ i S) x = ∑ i ∈ s, lovasz (χ i) x := by
  simp only [lovasz, ← integral_finsetSum s fun i _ => fin.integrable_sub (χ i),
    Finset.sum_sub_distrib]

theorem lovasz_add (χ ψ : L → ℝ) : lovasz (χ + ψ) x = lovasz χ x + lovasz ψ x := by
  simpa using! fin.lovasz_sum .univ ![χ, ψ]

/-- Let `χ` and `ψ` agree at `⊥` and at `⊤`. If `χ ≤ ψ` on the steps of a finite filtration `x`,
then `lovasz χ x ≤ lovasz ψ x`. -/
theorem lovasz_mono (bot : χ ⊥ = ψ ⊥) (top : χ ⊤ = ψ ⊤) (le : ∀ a, χ (x.step a) ≤ ψ (x.step a)) :
    lovasz χ x ≤ lovasz ψ x :=
  integral_mono (fin.integrable_sub χ) (fin.integrable_sub ψ) fun a =>
    sub_le_sub (le a) (by grind [step_zero])

/-- At a finite filtration the Lovász extension is continuous in the function, for pointwise
convergence. -/
theorem continuous_lovasz : Continuous (lovasz · x) := by
  -- It is a linear form `φ` that reads only the values on a finite set `𝒟`. So it factors through
  -- the finite-dimensional space of functions on `𝒟`, by restriction and extension by zero.
  obtain ⟨𝒟, finite, top, bot, steps⟩ := fin.exists_stepsIn
  have finite : Finite 𝒟 := finite
  let φ : (L → ℝ) →ₗ[ℝ] ℝ := ⟨⟨(lovasz · x), fin.lovasz_add⟩, (lovasz_const_mul · · x)⟩
  let ψ := φ ∘ₗ Function.ExtendByZero.linearMap ℝ ℝ ((↑) : 𝒟 → L)
  have factors (χ) : ψ (𝒟.domRestrict χ) = lovasz χ x := by
    -- The integrands agree, as the steps of `x` and `0` lie in `𝒟`.
    simp [ψ, φ, lovasz, Function.extend_val_apply, steps _, stepsIn_zero top bot _]
  exact (ψ.continuous_on_pi.comp (Pi.continuous_domRestrict 𝒟)).congr factors

end IsFinite

/-! ### The inner product -/

variable (x y) (S : L)

/-- The inner product of two filtrations is the Lovász extension of `val (S ⊓ T)` in both variables,
the integral over `(a, b)` of
`val (x_a ⊓ y_b) - val (x_a ⊓ 0_b) - val (0_a ⊓ y_b) + val (0_a ⊓ 0_b)`. It imitates Hoeffding's
formula for `E XY`. -/
@[irreducible] noncomputable instance : Inner ℝ (RealFiltration L) :=
  ⟨fun x y => lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x⟩

unseal instInnerReal

theorem inner_eq_lovasz_lovasz : ⟪x, y⟫ = lovasz (fun S => lovasz (fun T => val (S ⊓ T)) y) x := rfl

/-- The inner product `⟪1_S, x⟫` is the Lovász extension of `U ↦ val (S ⊓ U)` at `x`, that is, the
mean of the filtration that `x` induces on `S`. -/
theorem inner_indicator_eq_lovasz_val_inf : ⟪indicator S, x⟫ = lovasz (fun U => val (S ⊓ U)) x :=
  (lovasz_indicator ..).trans (by simp [lovasz])

/-- **The inner product is a Lovász extension**: `⟪x, y⟫` is the value at `x` of the extension of
`S ↦ ⟪1_S, y⟫`. So inner products are determined by those with indicators. -/
theorem inner_eq_lovasz : ⟪x, y⟫ = lovasz (fun S => ⟪indicator S, y⟫) x := by
  simp only [inner_eq_lovasz_lovasz x, inner_indicator_eq_lovasz_val_inf]

/-- The inner product with `1_⊤` is the mean. -/
theorem inner_indicator_top : ⟪indicator (⊤ : L), x⟫ = x.mean := by
  simp [inner_indicator_eq_lovasz_val_inf, mean]

theorem inner_indicator_bot : ⟪indicator (⊥ : L), x⟫ = 0 := by
  simp [inner_indicator_eq_lovasz_val_inf, lovasz]

/-- The inner product is positively homogeneous in its first variable. -/
protected theorem inner_smul_left (t : ℝ≥0) : ⟪t • x, y⟫ = t * ⟪x, y⟫ := lovasz_smul ..

/-- The integral that gives `⟪1_S, x⟫` converges. -/
theorem integrable_val_inf_sub : Integrable fun a => val (S ⊓ x.step a) - val (S ⊓ step 0 a) :=
  (x.integrable_sub_of_lipschitzWith 0 (lipschitzWith_val.comp (lipschitzWith_inf S)) :)

end RealFiltration
