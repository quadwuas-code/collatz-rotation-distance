import New.ModP.Family.Entropy
import New.ModP.SpectralMeasure.Defs
import New.ModP.Arc.ArcPart

/-!
# Existence of spectral measures

This is the main file of the part `New.ModP`, step 5 of the overview (*Digits*): the information in
a random residue modulo `p ^ n` has a spectral decomposition, so each digit can be weighted by a
function of a real `μ`.

Two levels share the words *filtration* and *step*. A *family* `x`, such as `ζ(a)`, is a rule: its
value `x E` at a uniform `E` is a filtration of `W`, with jumps of both signs, like a Gaussian
variable of mean zero. The weights `≥ 0` are factors of such variables, not jumps, and the step
`x.step θ` is a family again, not a subspace of `W`. A picture: take a white noise `B` of intensity
`dμ / μ` on each digit. Then `ζ(a)(E)` plays `∫ a dB`, an *indicator* plays the noise summed over a
region, its dimension `val` the measure of the region, and `ζ(a).step θ` the region `{a ≥ θ}`.

## The argument of the part

1. Let `W` be a Gaussian model over `K = 𝔽̄_p`. A random variable `Z` that reads finitely many sites
   has a filtration `𝓘(Z)` of `W` whose squared norm is its entropy (`norm_info_sq`; folders
   `Family`, `CenteredPoint`).
2. A *family* gives a filtration for each uniform residue `E`. The families `𝓘(E mod H)` behave like
   the groups of characters trivial on `H`. They lie in a lattice of *indicators*, whose dimension
   takes all values from `0` to `n log p`.
3. Filtrations placed at points of `ℙ¹(K)` as parabolic weights have a Harder–Narasimhan (HN)
   filtration (`isGradientOn_hnFiltration`). The squared norm of its fibres is superadditive in
   the weights, up to their inner products (folder `Plane`).
4. Let `f` be self-absorbing (`IsSelfAbsorbing`: `f ≤ f`, where `≤` is absorption, not reflexive:
   `f (E + D) ∔ f D = f E ∔ f D` for independent uniform `E`, `D`; and `f` is below a multiple of
   `𝓘`). Place `f(E + a D)` at `a ∈ 𝔽_p`, and ask for the least such weight `⌈f⌉(D)` at `∞` that
   pays for the degree of one filtration by subbundles through them (`isLeast_leastSaturating`).
   Finite case: in `𝒪²` put the weight `t` on the line of `(1, a)` at each `a`, and `w` on that of
   `(0, 1)` at `∞`.
   For `q = p ^ j` the subbundle `(1, T ^ q)` costs `q` and meets each line to the order `q`. Its
   parabolic degree `p min t q + min w q - q` is the full `p t` if and only if `t ≤ q ≤ w`, so among
   these the least `w` is `t` rounded up to a power of `p`. The code says *pays* by a norm
   (`Saturates`): the slopes of line and quotient add up to `p t + w`, so for `w ≤ p t` the sum of
   their squares is the largest possible, `(p t)² + w²`, just when the line has `p t`.
5. One has `f ≤ ⌈f⌉`, as HN fibres grow with the weights, and `⌈f⌉ ≤ p f`, as `p f` saturates `f`.
   Frobenius fixes `𝔽_p` and multiplies degrees by `p`, so `⌈p f⌉ = p ⌈f⌉`. These are the laws of
   rounding up to a class in the circle `ℝ₊ / p ^ ℤ`; the finite case is the class of `1`.
6. The characters split over arcs of this circle (`Saturation.PencilFibre`, `Arc.KeepArc`). Scaling
   the Gaussian variables rotates the circle and keeps dimensions, so dimension is proportional to
   length (`val_outerPart_arcPart`).
7. This file unrolls the circle by `μ = p ^ u / 𝔥` (`exists_spectralMeasure`): for each `𝔥 > 0` the
   characters split into parts over the subsets of `(1 / 𝔥, p / 𝔥]`, with dimension `n dμ / μ`, and
   on characters killed by `p` the rounding turns the weight `1` into `𝔥 μ` over `μ`.
8. Weights `a₀ ≥ a₁ ≥ ⋯`, functions of `μ`, give digit filtrations `ζ(a)` with
   `⟪ζ(a), ζ(b)⟫ = ∑ᵢ ∫ aᵢ bᵢ dμ / μ`, over `i < n` and `μ` in `(1 / 𝔥, p / 𝔥]`
   (`inner_filtration` in `Laws`).
9. The Witt vectors `W(K)` act on the characters for a weight that is `0` or `𝔥 μ / p ^ k` at each
   `μ` (`exists_isTeichmullerAction`). So for interlaced
   weights the digit filtrations of the Taylor coefficients of a random polynomial at `s` are, after
   scaling, fibres of one limit of filtrations by subbundles, of bounded degree. This bounds their
   inner products with HN fibres from below (`le_inner_taylorFlag_fibre_hnFiltration` in
   `OsculatingCurve`).

## Taken from earlier parts

* `GaussianModel`: filtrations `F(ξ)` of a rank module that are additive and positively homogeneous
  in real coefficients `ξ` on sites; a fair bit has squared norm `log 2`.
* `isSelfSimilar_ray`: an isometry takes `F(ξ)` to the sum of `F(a ξ)` and `F(b ξ)` on two copies of
  the sites, if `a, b ≥ 0` and `a² + b² = 1`.
* `condProj`: the nearest point that depends only on a variable, like a conditional expectation.
* `harderNarasimhanFiltration` (`Foundations.Sections`): HN filtrations for integer weights.

## Standing letters

`p` is the characteristic, the large prime `P` of `New.Lift`; `n` the number of digits; `W` or `G`
the model; `E`, `D` independent uniform variables; `𝔥` the unit of `μ`, later `k!`. The family `𝓘`
is `1` in statements. A *weight* is a number `aᵢ(μ)`; a *parabolic weight* is a filtration placed at
a point of `ℙ¹`. *Degree* is counted on quotients (`LimitBundleFiltration.degree`), so it is `≥ 0`
and the subbundle `𝒪(-q)` counts `q`. The *mass* of `x` is `⟪𝓘, x⟫`, for `ζ(a)` the integral
`∑ᵢ ∫ aᵢ dμ / μ`. A *window* is the weight one on a box of digits and `μ` (`window`), and the *band*
is the function `μ` on `(1 / 2, 3 / 2]` (`band`). Glossaries: `Family.EntropyCone`,
`DigitProfile.Basic`, `SpectralMeasure.Defs`.
-/

open Set MetricLattice CompleteMetricLattice
open scoped NNReal

namespace ModP

open Indicator

variable {p : ℕ} [Fact p.Prime] (W : GaussianModel 𝔽̄_[p]) (𝔥 : ℝ≥0) [NeZero 𝔥]

-- The map `u ↦ p ^ u / 𝔥`, which takes `[0, 1]` onto `[1 / 𝔥, p / 𝔥]`.
local notation "φ" => fun u : ℝ => NNReal.toReal (p ^ u / 𝔥)

/-- **Existence of spectral measures.** Let `W` be a Gaussian model (a module whose subspaces have a
real dimension, with a filtration for each profile) over the algebraic closure of `𝔽_p`, and
let `𝔥 > 0`. There is a `SpectralMeasure` with the unit `𝔥`: for each `n` a homomorphism of bounded
lattices `U ↦ e(n, U)` from the measurable subsets of `ℝ` to the indicators on `ℤ / p ^ n`
(`Indicator`, which imitate groups of characters), with three properties.

* `val_part`: the dimension of `e(n, U)` is `n ∫ dμ / μ`, taken over `U ∩ (1 / 𝔥, p / 𝔥]`.
* `restrict_part_le`: for the reduction `g : ℤ / p ^ n → ℤ / p ^ k`, the map `x ↦ x ∘ g` on
  characters (`restrict g`) takes `e(k, U)` into `e(n, U)`.
* `step_leastSaturating`: for an indicator `Y` killed by `p`, the rounding `⌈Y⌉` (`leastSaturating`)
  is `Y` weighted by `𝔥 μ`; for `θ > 0` its step `{⌈Y⌉ ≥ θ}` (`CenteredFamily.step`) is
  `e(n, U) ⊓ Y` for the half-line `U` where `𝔥 μ ≥ θ`. -/
theorem exists_spectralMeasure : Nonempty (SpectralMeasure W 𝔥) := by
  -- Let `e_U` be the part over the set of the `u` in `[0, 1]` with `φ(u) ∈ U`.
  have one_lt : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt
  have measurable : Measurable φ := by fun_prop
  refine ⟨{
    part n := {
      toFun U := outerPart (arcPart W n) (φ ⁻¹' U)
      map_sup' _ _ := by simp [outerPart_union]
      map_inf' U V := by simpa using outerPart_arcPart_inter (measurable U.2) (measurable V.2)
      map_top' := outerPart_arcPart_univ
      map_bot' := by simp [outerPart] }
    val_part n U := ?_
    restrict_part_le _ _ := restrict_outerPart_le ..
    step_leastSaturating {n θ Y} pos killed := ?_ }⟩
  · -- All characters together have the dimension `n log p`, and `dμ / μ = log p du`.
    have substitution := Real.measurePreserving_rpow_div (b := 𝔥) one_lt (NeZero.pos 𝔥)
    calc val (outerPart (arcPart W n) (φ ⁻¹' U))
      _ = n * (Real.log p * MeasureTheory.volume.real (φ ⁻¹' U ∩ Icc 0 1)) := by
        rw [val_outerPart_arcPart (measurable U.2)]
        simp [val_eq_norm_sq, norm_one_sq, mul_assoc]
      _ = n * (periodMeasure p 𝔥).real U := by
        rw [← substitution.measureReal_preimage U.2.nullMeasurableSet]
        simp [Real.log_nonneg one_lt.le]
  · -- The step `θ = p ^ s` of the least saturating family is what is kept over the arc from `s` to
    -- `1`.
    obtain ⟨s, rfl⟩ : ∃ s : ℝ, p ^ s = θ :=
      ⟨_, NNReal.eq (Real.rpow_logb (one_pos.trans one_lt) one_lt.ne' pos)⟩
    have half : φ ⁻¹' {μ | (p ^ s : ℝ≥0) ≤ 𝔥 * μ} = Ici s := Set.ext fun u => by
      simp [mul_div_cancel₀, NeZero.ne, Real.rpow_le_rpow_left_iff one_lt]
    calc Y.family.leastSaturating.step (p ^ s)
      _ = keepArc s 1 Y := by simp [keepArc]
      _ = outerPart (arcPart W n) (Ici s) ⊓ Y := keepArc_eq_outerPart_inf killed
      _ = outerPart (arcPart W n) (φ ⁻¹' {μ | (p ^ s : ℝ≥0) ≤ 𝔥 * μ}) ⊓ Y := by rw [half]

end ModP
