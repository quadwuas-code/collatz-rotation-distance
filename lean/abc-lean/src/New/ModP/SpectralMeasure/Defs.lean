import New.ModP.DigitProfile.Basic
import New.ModP.Family.Steps
import New.ModP.Saturation.Least
import New.ModP.SpectralMeasure.ResidueReduction

/-!
# Spectral measures and digit filtrations

This folder holds the output of step 5 of the overview (Digits): filtrations `ζ(a)` of a Gaussian
model `W` in characteristic `p` in which the base-`p` digit `i` of a uniform random residue mod
`p ^ n` has its own weight `aᵢ(μ)`, where `a₀ ≥ a₁ ≥ ⋯` (`DigitProfile`). The real parameter `μ` is
like a Harder–Narasimhan slope, a degree per dimension (see `SpectralMeasure`). With the `ζ(a)` the
low digits of integers are lifted to a number field (`New.Lift`) and paired with polynomials in Witt
coordinates (`WittVanishing.JetDuality`). Read `ResidueReduction` (elementary), `Defs`, `Main` (the
main theorem `exists_spectralMeasure`), `Laws`, `Vector` (tuples), the folder `Orbit` (an action of
the Witt vectors) and `OsculatingCurve` (a lower bound for Harder–Narasimhan filtrations).

Dictionary: an `Indicator` is a rule `e` that gives each uniform `E` a filtration `e E` of `W`, with
`e ≤ e ≤ 𝓘` and `⟪𝓘, e⟫ = ‖e‖²`; this number is `val`. The example is `E ↦ 𝓘(E mod H)`, with `val`
the logarithm of the index of `H`, but the model has many more. An indicator plays a subgroup of
characters, `val` the logarithm of its order, `p ^ i ⋆ e` its image under `pⁱ` and `preimage` a
preimage; there are no elements in the code, and `val` fills an interval. A `SpectralMeasure` cuts
the characters of `ℤ / p ^ n` into parts `e_U` of dimension `n ∫_U dμ / μ`, for the measurable sets
`U` in an interval of ratio `p`. The step `θ` of `ζ(a)` (`filtration`) holds the `x` with
`pⁱ x ∈ e_{Uᵢ}` for all `i`, where `Uᵢ = {aᵢ ≥ θ}` (`superlevel`); its dimension is
`∑_{i < n} ∫_{Uᵢ} dμ / μ` (`val_digitPart`). For `n = 2` the weights `(1, 1)` give `𝓘(E)`, and
`(1, 0)` give `𝓘(E mod p)`.

## Glossary

* *Family* (`CenteredFamily`): a filtration of `W` for each uniform random residue `E`. The family
  `𝓘`, written `1`, *records* `E`: the squared norm of `𝓘(E)` is the entropy of `E`.
* *Character*: a metaphor, not an element of the finite dual group. The families called indicators
  (`Indicator`) play subgroups of characters, and `𝓘(E mod H)` plays those trivial on `H`. Their
  dimension `val` takes every value from `0` to `n log p`. What is said here of elements `x`
  abbreviates a statement about the lattice of indicators. `Orbit.Characters` later builds a module
  with elements; its subspaces are the self-absorbing families below a given weight.
* `restrict g`, `preimage g`: image and preimage under `x ↦ x ∘ g`. The image of `e` under the
  multiplication `P k` by `p ^ k` is `p ^ k ⋆ e`, and `e.kernel (P k)` is what `p ^ k` kills in `e`.
* *Step* `x.step θ` of a family: the indicator of the characters of weight at least `θ`, a
  superlevel set of the weights. It is a family, not a step (subspace) of a filtration `x E` of `W`;
  the head of `Main` sets the two side by side.
-/

open Function Topology Discrete CatZeroCone MetricLattice CompleteMetricLattice
  MeasureTheory
open Filter hiding map_inf map_sup map_bot map_top
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

/-! ### Torsion -/

namespace Indicator

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {p : ℕ} [Fact p.Prime]
  {n k : ℕ} {e : Indicator X (ZMod (p ^ n))}

-- The multiplication by `p ^ k`.
local notation "P" k:max => nsmulAddMonoidHom (p ^ k)

theorem restrict_pow_eq_bot (le : n ≤ k) : p ^ k ⋆ e = ⊥ :=
  restrict_eq_bot fun _ => by simp [ZMod.natCast_pow_eq_zero_of_le p le]

open CenteredFamily in
/-- The characters of `ℤ / p ^ n` that `p ^ k` kills are those of the quotient `ℤ / p ^ k`. This is
the family `𝓘(E mod p ^ k)`, which reads the `k` lowest digits. -/
theorem preimage_bot_pow (le : k ≤ n) :
    (preimage ⊥ (P k) : Indicator X (ZMod (p ^ n))) = restrict ⊤ (reductionHom le) := by
  -- The multiples of `p ^ k` are the kernel of the reduction, and `𝓘(E)` projects to
  -- `𝓘(E mod p ^ k)`.
  have onto := isBalanced_reduction (p := p) le
  ext1
  calc _ = comap (map 1 _ onto) _ onto := kernel_eq_comap_map onto (exact_nsmul_reductionHom le)
    _ = _ := by rw [one_map, ← restrict_eq_comap]; rfl

end Indicator

/-! ### Spectral measures -/

open Indicator

theorem DigitProfile.antitone_superlevel (a : DigitProfile) (θ : ℝ≥0) :
    Antitone fun i => (a i).superlevel θ :=
  fun _ _ le => Profile.superlevel_mono (a.antitone le) le_rfl

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The measure `dμ / μ` on the interval `(1 / 𝔥, p / 𝔥]`, of total mass `log p` if `𝔥 > 0`. -/
abbrev periodMeasure (𝔥 : ℝ≥0) : MeasureTheory.Measure ℝ :=
  Real.mulHaar.restrict (.Ioc (1 / 𝔥) (p / 𝔥))

instance {𝔥 : ℝ≥0} : MeasureTheory.IsFiniteMeasure (periodMeasure p 𝔥) := by
  obtain rfl | pos := eq_zero_or_pos 𝔥
  · exact ⟨by simp⟩
  · exact Real.isFiniteMeasure_mulHaar_restrict_Ioc (by simpa) _

/-- For each `n`, a lattice homomorphism `U ↦ e_U` from the measurable sets of reals to the
indicators on `ℤ / p ^ n` of the Gaussian model `W` (`Indicator`, analogues of groups of
characters), with `e_U` of dimension `n ∫ dμ / μ` over `U ∩ (1 / 𝔥, p / 𝔥]`, compatible in `n`. It
imitates the projection-valued measure of a self-adjoint operator, here the rounding `Y ↦ ⌈Y⌉` of
`leastSaturating` divided by `𝔥`; the last field says this. It lets different base-`p` digits carry
different weights (`filtration`). The number `𝔥` fixes the unit of `μ`; it is kept free
because `Lift.DigitPoint.DigitFiltration` lets `𝔥 = k!` and `p` grow, so that the intervals
exhaust `(0, ∞)`.

A finite group has a continuum of parts because `𝓘(E)` is a filtration of `W`, whose subspaces have
a real dimension; there is no finite-dimensional example. The parts differ by a slope. For `n = 1`
and independent uniform residues `E`, `D` the filtrations `e_U(E + s D)`, `s ∈ 𝔽_p`, are fibres of
one limit of filtrations of the trivial bundle `O ⊗ W` on `ℙ¹` (`O` is the structure sheaf)
of degree at most `𝔥 ∫_U dμ` (`OsculatingCurve`), against the dimension `∫_U dμ / μ`. So `𝔥 μ`
plays the degree per dimension, like `d` for `O(-d)`.
Frobenius fixes the points of `𝔽_p` and pulls `O(-d)`
back to `O(-p d)`. Hence only the class `d p ^ ℤ` matters, and an interval of ratio `p` holds one
member of each class. For the class of `1` alone there is a finite case, the line subbundle
`(1, T ^ p ^ j)` of `𝒪²` (see `leastSaturating`). All classes occur with the same dimension, because
dilation (`CenteredFamily.dilate`) moves classes and keeps dimensions; this gives `dμ / μ`. -/
structure SpectralMeasure (W : GaussianModel 𝔽̄_[p]) (𝔥 : ℝ≥0) where
  /-- The part `e_U` of the characters of `ℤ / p ^ n` over a measurable set `U`. It respects unions,
  intersections, `∅` and `ℝ`. -/
  part (n : ℕ) :
    BoundedLatticeHom {U : Set ℝ // MeasurableSet U} (Indicator W.M.Filtration (ZMod (p ^ n)))
  /-- Its dimension is `n ∫ dμ / μ`, taken over the points of `U` in `(1 / 𝔥, p / 𝔥]`. -/
  val_part n U : val (part n U) = n * (periodMeasure p 𝔥).real U
  /-- A character of `ℤ / p ^ k` over `U`, composed with the reduction `ℤ / p ^ n → ℤ / p ^ k`, is
  a character of `ℤ / p ^ n` over `U`. -/
  restrict_part_le {k n} (le : k ≤ n) U : (part k U).restrict (reductionHom le) ≤ part n U
  /-- The meaning of the parameter: if `p` kills `Y`, then `⌈Y⌉` is `Y` with the weight `𝔥 μ` over
  the point `μ`, as in `⌈Y⌉ = ∫ 𝔥 μ d(e_μ ⊓ Y)`. That is, its step `θ > 0` is the part of `Y` over
  the half-line `𝔥 μ ≥ θ`. Picture `Y` as a sum of lines, each with a class in `ℝ₊ / p ^ ℤ`, whose
  weight `1` is rounded up to the next member of the class: for `p = 5` a line of the class of `10`
  gets the weight `2` and lies over `μ = 2 / 𝔥`.

  By definition `⌈Y⌉` (`leastSaturating`) is the least self-absorbing `w` such that, for independent
  uniform `E, D`, the Harder–Narasimhan filtration on `ℙ¹` of `w(D)` at `∞` and `Y(E + a D)` at
  `a ∈ 𝔽_p` has the largest possible squared norm `‖w‖² + p² ‖Y‖²`. Its weights on `Y` lie between
  `1` and `p`, whence the interval for `μ`. -/
  step_leastSaturating {n θ} {Y : Indicator W.M.Filtration (ZMod (p ^ n))} (pos : 0 < θ)
    (killed : p ⋆ Y = ⊥) : Y.family.leastSaturating.step θ =
      part n ⟨{μ | θ ≤ 𝔥 * μ}, by measurability⟩ ⊓ Y

namespace SpectralMeasure

variable {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0} (S : SpectralMeasure W 𝔥) {i j k n : ℕ}
  {U U' : ℕ → {U : Set ℝ // MeasurableSet U}} {V : {U : Set ℝ // MeasurableSet U}}

-- The multiplication by `p ^ k`, and the measure of a set of parameters.
local notation "P" k:max => nsmulAddMonoidHom (p ^ k)
local notation "ℓ" => MeasureTheory.Measure.real (periodMeasure p 𝔥)

/-- For `k ≤ n` the characters over `U` that `p ^ k` kills are those of `ℤ / p ^ k` over `U`. -/
theorem kernel_part (le : k ≤ n) (U) :
    (S.part n U).kernel (P k) = (S.part k U).restrict (reductionHom le) := by
  -- The torsion is spanned by its parts `e U` and `e Uᶜ`, and the second one misses `e_U`.
  let e (V) := (S.part k V).restrict (reductionHom le)
  have torsion : preimage ⊥ (P k) = e U ⊔ e Uᶜ := by
    rw [← restrict_sup, ← map_sup, sup_compl_eq_top, map_top, preimage_bot_pow le]
  have disjoint : Disjoint (e Uᶜ) (S.part n U) :=
    (disjoint_compl_left.map (S.part n)).mono_left (S.restrict_part_le le Uᶜ)
  rw [Indicator.kernel, torsion, inf_comm, sup_inf_assoc_of_le _ (S.restrict_part_le le U),
    disjoint.eq_bot, sup_bot_eq]

/-- For `k ≤ n` the characters over `U` that `p ^ k` kills have the dimension `k ∫_U dμ / μ`. -/
theorem val_kernel_part (le : k ≤ n) (U) : val ((S.part n U).kernel (P k)) = k * ℓ U := by
  rw [S.kernel_part le, val_restrict (isBalanced_reduction le), S.val_part]

/-- The part `e_U` over a set `U` is like a free `ℤ / p ^ n`-module: for `j + k ≤ n` the image under
`p ^ j` (written `p ^ j ⋆ ·`) of the kernel of `p ^ (j + k)` in `e_U` is the kernel of `p ^ k`. -/
theorem restrict_part_pow (le : j + k ≤ n) (U) :
    p ^ j ⋆ (S.part n U).kernel (P (j + k)) = (S.part n U).kernel (P k) := by
  -- The image lies in the second kernel. By rank and nullity its dimension is at least `k ℓ(U)`.
  set e := (S.part n U).kernel (P (j + k))
  have killed : p ^ k ⋆ p ^ j ⋆ e = ⊥ := by
    rw [restrict_nsmul_restrict_nsmul, ← pow_add, restrict_kernel]
  have small : val (e.kernel (P j)) ≤ j * ℓ U :=
    (val_mono (inf_le_inf_right _ inf_le_left)).trans_eq (S.val_kernel_part (by omega) U)
  have nullity : (j + k : ℕ) * ℓ U ≤ j * ℓ U + val (p ^ j ⋆ e) := by
    grw [← small, val_kernel_add, S.val_kernel_part le]
  exact eq_of_le_of_val_le (le_kernel_iff.2 ⟨(restrict_nsmul_le _).trans inf_le_left, killed⟩)
    (by simpa [S.val_kernel_part (le_add_self.trans le), add_mul] using nullity)

/-! ### One set for each digit -/

variable (n U) in
/-- For a sequence of sets `U 0, U 1, …`, one for each digit, the characters `x` with `p ^ i x` in
the part over `U i` for all `i`; only `i < n` matters. For decreasing sets this is a staircase: over
the parameters that lie in exactly `k` of the sets it keeps what `p ^ k` kills, the characters that
read the `k` lowest digits. For `n = 2` these are both digits over `U 1`, the digit `0` over
`U 0 \ U 1`, and nothing off `U 0`. -/
def digitPart : Indicator W.M.Filtration (ZMod (p ^ n)) :=
  ⨅ i, (S.part n (U i)).preimage (P i)

/-- An indicator `e` lies in the staircase if and only if each `p ^ i e` lies over `U i`. -/
theorem le_digitPart_iff {e} : e ≤ S.digitPart n U ↔ ∀ i : ℕ, p ^ i ⋆ e ≤ S.part n (U i) := by
  simp only [digitPart, le_iInf_iff, (gc_restrict_preimage _ _).le_iff_le]

/-- The image of the staircase under `p ^ i` lies over any set that contains `U i`. -/
theorem restrict_digitPart_le (le : U i ≤ V) : p ^ i ⋆ S.digitPart n U ≤ S.part n V :=
  (S.le_digitPart_iff.1 le_rfl i).trans (OrderHomClass.mono _ le)

/-- The staircase lies over any set that contains `U 0`. -/
theorem digitPart_le_part (le : U 0 ≤ V) : S.digitPart n U ≤ S.part n V := by
  simpa using S.restrict_digitPart_le (n := n) le

/-- For what `p ^ k` kills only the sets `U 0, …, U (k - 1)` matter. -/
theorem le_digitPart_iff_of_killed {e} (killed : p ^ k ⋆ e = ⊥) :
    e ≤ S.digitPart n U ↔ ∀ i < k, p ^ i ⋆ e ≤ S.part n (U i) := by
  refine S.le_digitPart_iff.trans ⟨fun le i _ => le i, fun low i => ?_⟩
  obtain lt | ⟨l, rfl⟩ := (lt_or_ge i k).imp_right exists_add_of_le
  · exact low i lt
  · -- The higher powers of `p` kill `e` too.
    grw [pow_add, ← restrict_nsmul_restrict_nsmul, restrict_nsmul_le, killed, bot_le]

/-- Two staircases meet in the staircase of the intersections of their sets. -/
theorem digitPart_inf : S.digitPart n (U ⊓ U') = S.digitPart n U ⊓ S.digitPart n U' :=
  eq_of_forall_le_iff fun e => by
    simp only [le_inf_iff, le_digitPart_iff, Pi.inf_apply, map_inf, forall_and]

variable (n) in
/-- Let `U 0 ⊇ U 1 ⊇ ⋯`. The characters `x` with `p ^ i x` over `U i` for all `i` (`digitPart`) have
the dimension (`val`) `∑_{i < n} ∫_{U i} dμ / μ`. -/
theorem val_digitPart (anti : Antitone U) :
    val (S.digitPart n U) = ∑ i ∈ .range n, ℓ (U i) := by
  -- Filter `L` by the multiples `p ^ k L`. On `p ^ k L` the multiplication by `p` has the image
  -- `p ^ (k + 1) L`, and its kernel is the lowest digit over `U k`.
  set L := S.digitPart n U
  let v (k : ℕ) := val (p ^ k ⋆ L)
  have step (k) (lt : k < n) : v k = ℓ (U k) + v (k + 1) := by
    let e := S.part n (U k)
    -- What `p ^ (k + 1)` kills over `U k` lies in `L`, as `U k ⊆ U i` for `i ≤ k`. Apply `p ^ k`.
    have torsion : e.kernel (P (k + 1)) ≤ L :=
      (S.le_digitPart_iff_of_killed restrict_kernel).2 fun i lt => by
        grw [restrict_nsmul_le, Indicator.kernel, inf_le_left, ← anti (by omega : i ≤ k)]
    have lower : e.kernel (P 1) ≤ p ^ k ⋆ L :=
      (S.restrict_part_pow lt _).ge.trans (restrict_mono torsion)
    have kernel : (p ^ k ⋆ L).kernel (P 1) = e.kernel (P 1) :=
      (inf_le_inf_right _ (S.restrict_digitPart_le le_rfl)).antisymm (le_inf lower inf_le_right)
    calc _ = val (e.kernel (P 1)) + val (p ^ 1 ⋆ p ^ k ⋆ L) := by rw [← kernel, val_kernel_add]
      _ = _ := by
        rw [S.val_kernel_part (by omega), restrict_nsmul_restrict_nsmul, ← pow_add]
        simp [v]
  -- The sum telescopes, and `p ^ n L = 0`.
  calc val L = v 0 - v n := by simp [v, restrict_pow_eq_bot, val_bot]
    _ = ∑ k ∈ .range n, (v k - v (k + 1)) := (Finset.sum_range_sub' v n).symm
    _ = _ := Finset.sum_congr rfl fun k mem => by simp [step k (Finset.mem_range.1 mem)]

/-! ### Digit filtrations -/

variable (n)

/-- **Existence of digit filtrations.** Let `a₀ ≥ a₁ ≥ ⋯` be weights, functions of a real `μ`, and
`e_U = S.part n U`. There is a bounded filtration of the characters of `ℤ / p ^ n`, that is, a
family `x` with `x ≤ x ≤ ϱ 𝓘` for some `ϱ` (`IsSelfAbsorbing`), with the following steps. For each
`θ` the subgroup of weight at least `θ` (`step`) consists of the characters `χ` with `p ^ i χ ∈ e_U`
for `U = {aᵢ ≥ θ}` and all `i < n` (`digitPart`). -/
theorem exists_step_eq_digitPart (a : DigitProfile) :
    ∃ (x : CenteredFamily W.M.Filtration (ZMod (p ^ n))) (_ : x.IsSelfAbsorbing),
      x.step = fun θ => S.digitPart n fun i => (a i).superlevel θ := by
  -- These subgroups decrease from `⊤` to `⊥`, and their dimension is continuous from the left.
  let Z (θ) := S.digitPart n fun i => (a i).superlevel θ
  have anti : Antitone Z := fun _ _ le =>
    S.le_digitPart_iff.2 fun i => S.restrict_digitPart_le (by gcongr)
  have left (θ) : Tendsto Z (𝓝[<] θ) (𝓝 (Z θ)) := by
    simp only [anti.tendsto_iff_val, Z, comp_def, S.val_digitPart n (a.antitone_superlevel _)]
    exact tendsto_finsetSum _ fun i _ => (a i).tendsto_measureReal_superlevel _ θ
  have top : Z 0 = ⊤ := top_unique (S.le_digitPart_iff.2 (by simp [Profile.superlevel_eq_top]))
  obtain ⟨ϱ, le⟩ := (a 0).exists_upper_bound
  have empty : (a 0).superlevel (ϱ + 1) = ⊥ :=
    Profile.superlevel_eq_bot fun μ => (le μ).trans_lt (by simp)
  have zero : Z (ϱ + 1) = ⊥ := bot_unique ((S.digitPart_le_part empty.le).trans_eq (map_bot _))
  exact CenteredFamily.exists_step_eq anti left top zero

/-- The digit filtration `ζ(a)` on `ℤ / p ^ n`, in which the digit `i` at the parameter `μ` has the
weight `a i μ`. Its step `θ` consists of the characters `x` with `p ^ i x` over `{aᵢ ≥ θ}` for
all `i` (`step_filtration`). -/
@[irreducible] def filtration (a : DigitProfile) :
    CenteredFamily W.M.Filtration (ZMod (p ^ n)) := (S.exists_step_eq_digitPart n a).choose

/-- `ζ(a)` is self-absorbing, that is, a bounded filtration by subgroups of characters. -/
instance isSelfAbsorbing_filtration (a : DigitProfile) : (S.filtration n a).IsSelfAbsorbing := by
  unfold filtration
  exact (S.exists_step_eq_digitPart n a).choose_spec.1

theorem step_filtration (a : DigitProfile) (θ) :
    (S.filtration n a).step θ = S.digitPart n fun i => (a i).superlevel θ := by
  unfold filtration
  exact congrFun (S.exists_step_eq_digitPart n a).choose_spec.2 θ

variable {σ : Type} [Fintype σ] (A : σ → DigitProfile)

/-- The digit filtration `ζ(A)` of a tuple `A` of digit profiles. To a uniform random vector `E` in
`(ℤ / p ^ n) ^ σ` it attaches the sum of the filtrations `ζ(A α)(E α)` of `W` over the coordinates;
the sum `∔` adds the weights of flags split by one basis. -/
def piFiltration : CenteredFamily W.M.Filtration (σ → ZMod (p ^ n)) :=
  coneSum .univ fun α => (S.filtration n (A α)).comap _ (isBalanced_eval α)

/-- At a uniform variable `E` the filtration `ζ(A)(E)` is the finite sum under `∔` of the
`ζ(A α)(E α)`. -/
theorem piFiltration_eq_coneSum {E : SampleSpace → σ → ZMod (p ^ n)} (hE : Uniform E) :
    S.piFiltration n A E = coneSum Finset.univ fun α => S.filtration n (A α) (E · α) := by
  simp [piFiltration, CenteredFamily.coneSum_apply, hE, comp_def]

end SpectralMeasure

end ModP
