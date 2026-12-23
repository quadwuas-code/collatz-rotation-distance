import Lib.Polynomial.Homogeneous.FormRing
import New.WittVanishing.JetElimination.Line
import New.WittVanishing.OneDenominator.ReductionToForms

/-!
# Negligible ideals of jet polynomials

This file gives the proof of the Witt vanishing theorem for one denominator (step 8 of the overview;
statement and reading order in `OneDenominator.Defs`) its tool: rules, among them Liouville's
inequality, for proving that forms (homogeneous polynomials over `𝔽̄_p` in Witt coordinates) vanish
at the solution point `z`. `OneDenominator.Rounds` applies them. Witt coordinates exist only modulo
`p`, so these polynomials have no height. The substitute is dual, and four facts about it are used.
* A filtration `U` mod `p` plays a space of distributions: it annihilates a space of jet polynomials
  (`JetDuality`). The model on a line is a span of derivatives `∂ⁱ δ_y` of Dirac masses; `∂ⁱ δ_y`
  annihilates the polynomials of order above `i` at `y` and those of degree below `i`.
* `distributionsAt y T θ` plays the distributions of order at most `θ` at `y`, and `weightGE ω θ`
  those that annihilate the polynomials of `ω`-weighted degree below `θ`.
* A family `U`, with a term for each prime, can have small height (`HasSmallHeight`): it comes from
  a limit of filtrations over the number field `F` of small Arakelov height. Bounds add under `⊔`
  and `⊓`. The `weightGE ω θ` have small height, and so have the `distributionsAt y T θ` if `y` has
  small integer coordinates.
* If such a family nearly contains the Dirac mass at `z` (`NearlyContains`), what it annihilates
  vanishes at `z`.

A multiple of an annihilated polynomial need not be annihilated. So fix one large degree `L`, and
let `U` kill an ideal if it annihilates the components of degree `L` of all members (`killedIdeal`).
An ideal is `IsNegligible` if a family that nearly contains the Dirac mass kills it. If the error
exponent is at most `10 𝔟 - 2`, for `𝔟` Witt coordinates, then at almost all stages (large
primes) its forms of degree `L` vanish at `z` (`eventually_mem_pointIdeal`). Main results: sums of
negligible ideals are negligible (`sup`), and so are high order along a graph
(`isNegligible_graphIdeal`) and, modulo a negligible ideal, the multiples of a power of the
numerator `ζ` with a smaller denominator (`liouville`).
-/

open MvPolynomial WittJet NumberField Finset GradedAlgebra FiltrationCone
open scoped NNReal

noncomputable section

namespace WittVanishing.PolynomialSystem

variable {F ι : Type} [Field F] [NumberField F] {n s k : ℕ} {D : PolynomialSystem F ι n s k}
  [Fintype ι] {R : Subring (𝓞 F)} (S : ScaledSolution D R) {i j : ℕ}

/-! ### Setting

Think of one large prime `p` and one ideal. Families are needed only as heights are defined for
limits `p → ∞`.
* The coordinates have `n` Witt coordinates each, `𝔟` in all. After `i` rounds `Z` and the copies
  `0, …, i` are in use (`activeBlocks`).
* A stage `st` is an exponent, which sets the scale, with a much larger prime `p` of degree one;
  "almost all stages" refers to an ultrafilter. Filtrations are indexed by stages.
* `P st` is the data from which `distributionsAt` and `weightGE` are made
  (`JetScales.distributionFiltrations`).
* Ideals are indexed by stages `Y` at which jet duality holds (`SolutionWithDuality`), each with a
  natural number `unit`. Duality covers degrees up to about `N unit` and loses multiples of `𝔟 unit`
  in degree or order at each use. -/

local notation "𝔟" => Fintype.card (WittIndex (Coordinate D) n)

variable (D) in
/-- The number `(20 β + 3) ^ i · 2 k²`, for `β = formDegree`. Times the `unit` of degrees
(`SolutionWithDuality.unit`) it is the exponent `mᵢ` of the ideal `(η 𝔳 i) ^ mᵢ` after `i` rounds
(`powerIdeal` in `OneDenominator.Rounds`). It starts from twice the order `k²` (`graphOrder`), once
for each graph (`D.graph`). A round passes from `m` to `a + 3 m` and splits off `a = 20 β m` factors
`T̄ δ⁴`, each of which gains the degree one of `T̄` (section "One round" of `Rounds`). -/
def roundExponent (i : ℕ) : ℕ := (20 * D.formDegree + 3) ^ i * (2 * k ^ 2)

omit [NumberField F] [Fintype ι] in
theorem le_roundExponent (i) : 2 * k ^ 2 ≤ D.roundExponent i :=
  Nat.le_mul_of_pos_left _ (by positivity)

omit [NumberField F] [Fintype ι] in
theorem roundExponent_succ (i) :
    D.roundExponent (i + 1) = 20 * D.formDegree * D.roundExponent i + 3 * D.roundExponent i := by
  simp only [roundExponent]
  ring

namespace ScaledSolution

/-- The degree `11 β mᵢ` of the generators of the `i`-th ideal (`topDegree` for `i = s`) plus the
loss in jet duality, ten for each of the `𝔟` Witt coordinates, is at most the bound
`N = errorRatio / 2 ^ 30` (`JetScales.N`) for the degrees that duality serves. All three are counted
in units of degrees. -/
theorem roundExponent_mul_add_le_N (hi : i ≤ s) :
    D.roundExponent i * (11 * D.formDegree) + 10 * 𝔟 ≤ S.N := by
  -- The left side is at most `22 K + K` for `K = k ^ (4 s + 5)`, and `errorRatio ≥ K k ^ 6`.
  let K := k ^ (4 * s + 5)
  have large : 2 ^ 6 ≤ k := by lia [S.mul_card_le, S.card_pos]
  have ratio_le : 20 * D.formDegree + 3 ≤ k ^ 4 := by nlinarith [pow_pos D.k_pos 3]
  have level_le : D.roundExponent i * (11 * D.formDegree) ≤ 22 * K := by
    grw [roundExponent, ratio_le, Nat.pow_le_pow_right (by positivity) hi]
    exact le_of_eq (by ring)
  have loss_le : 10 * 𝔟 ≤ K := by lia [S.mul_card_le, Nat.le_self_pow (n := 4 * s + 5) (by lia) k]
  have le := calc (D.roundExponent i * (11 * D.formDegree) + 10 * 𝔟) * 2 ^ 30
    _ ≤ (22 * K + K) * 2 ^ 30 := by gcongr
    _ ≤ K * (2 ^ 6) ^ 6 := by lia
    _ ≤ K * k ^ 6 := by gcongr
    _ = k ^ (4 * s + 11) := by ring
    _ ≤ S.errorRatio := S.le_errorRatio
  exact (le_div_iff₀ (by positivity)).2 (mod_cast le)

end ScaledSolution

variable [DecidableEq ι]

/-- A stage with an image of the solution in `ℤ_p` and a duality between filtrations and polynomials
modulo `p` that detects nonzero values at the solution point (`JetDuality`). -/
structure SolutionWithDuality extends SolutionAtPrime S where
  /-- The unit of degrees; each use of duality loses ten for each Witt coordinate. Orders and
  weights `θ` of filtrations correspond to orders and degrees `θ * unit` of polynomials. -/
  unit : ℕ
  unit_pos : 0 < unit
  /-- At most `unit` factors are lost in passing from the integral closure of the ideal
  `𝔳 i + (T̄ δ⁴)` (`dependenceIdeal`) to this ideal. -/
  integralClosure_pow_le : ∀ i < s, letI W := toSolutionAtPrime.dependenceIdeal i
    ∀ l : ℕ, W.integralClosure ^ (l + unit) ≤ W ^ l
  /-- Duality holds for polynomials of degree up to `N * unit`. -/
  jetDuality : JetDuality unit (S.distributionFiltrations stage) (S.solutionPoint stage)

/-- Almost all stages (`stageUltrafilter`) have an image of the solution, a unit of degrees and a
jet duality as `SolutionWithDuality` asks. -/
theorem ScaledSolution.eventually_exists_solutionWithDuality :
    ∀ᶠ st in stageUltrafilter F, ∃ Y : SolutionWithDuality S, Y.stage = st := by
  filter_upwards [S.eventually_exists_solutionAtPrime, S.eventually_jetDuality]
  rintro _ ⟨Y, rfl⟩ dual
  -- The finitely many ideals do not depend on the unit, so all large units serve them.
  have large : ∀ᶠ r in .atTop, ∀ i < s, letI W := Y.dependenceIdeal i
      ∀ l : ℕ, W.integralClosure ^ (l + r) ≤ W ^ l :=
    (Set.finite_lt_nat s).eventually_all.2 fun _ _ ↦ Ideal.eventually_integralClosure_pow_le _
  obtain ⟨unit, duality, pos, power⟩ :=
    (dual.and_eventually ((Filter.eventually_gt_atTop 0).and large)).exists
  exact ⟨⟨Y, unit, pos, power, (duality _).some⟩, rfl⟩

namespace SolutionWithDuality

open SolutionAtPrime JetScales

variable {S} (Y : SolutionWithDuality S)

local notation "P" => S.distributionFiltrations
local notation "𝒜" => forms (toSolutionAtPrime Y)

/-! ### Ideals killed by a filtration -/

/-- The degree `L`. Ideals are tested by the components of this degree of their members. It is the
degree of the generators of the last ideal in `OneDenominator.Rounds`, products of
`roundExponent s * unit` forms of degree `11 formDegree`, and it is within the range of jet
duality. -/
abbrev topDegree : ℝ := (D.roundExponent s * Y.unit) • (11 * D.formDegree)

local notation "L" => topDegree Y

/-- The order `r = k² unit` of vanishing along either graph (`D.graph b`) from which a form can be
treated as zero at the solution point (`isNegligible_graphIdeal`). It is far above the losses in the
uses of jet duality, which are of order `𝔟² unit`. -/
def graphOrder : ℕ := k ^ 2 * Y.unit

/-- The largest ideal whose components of degree `L` have the order `graphOrder` along the graph
`b`, in the coordinates in use after `i` rounds. It holds all forms of this order. -/
abbrev graphIdeal (b i) := coreIdeal 𝒜 L (Y.orderAlongGraph b i Y.graphOrder)

/-- The ideal of Liouville's inequality (`IsNegligible.liouville`). Its members are congruent modulo
`I` to a multiple of `ζ ^ G`, for the form `ζ = numeratorForm` with a pole of order one. They are
also congruent to a member of the largest ideal whose components of degree `L` have a pole of the
smaller order `G - graphOrder`, counted in the coordinates in use after `i` rounds (`poleLE`). -/
abbrev liouvilleIdeal (I) (i G : ℕ) :=
  (I ⊔ coreIdeal 𝒜 L (Y.poleLE i (G - Y.graphOrder))) ⊓ (I ⊔ .span {Y.numeratorForm ^ G})

/-- The largest ideal `𝔞 U` that the filtration `U` kills: it annihilates the components of degree
`L` of all members. -/
abbrev killedIdeal (U) := coreIdeal 𝒜 L (Y.jetDuality.annihilator U)

local notation "𝔞" => killedIdeal Y

/-- A sum of filtrations kills what both kill. -/
theorem killedIdeal_sup (U U') : 𝔞 (U ⊔ U') = 𝔞 U ⊓ 𝔞 U' := by
  rw [killedIdeal, JetDuality.annihilator_sup, coreIdeal_inf]

theorem killedIdeal_anti : Antitone 𝔞 := fun U U' le ↦ by
  rw [← sup_eq_right.2 le, killedIdeal_sup]
  exact inf_le_left

variable {Y} in
/-- A meet of two filtrations kills the sum of ideals that they kill. -/
theorem sup_le_killedIdeal_inf {I J U V} (kills : I ≤ 𝔞 U) (kills' : J ≤ 𝔞 V) : I ⊔ J ≤ 𝔞 (U ⊓ V) :=
  (sup_le_sup kills kills').trans (Y.killedIdeal_anti.le_map_inf ..)

/-- A finite sum of families kills an ideal that each term kills. -/
theorem le_killedIdeal_sup' {α : Type} {A : Finset α} (ne : A.Nonempty)
    {V : α → S.FiltrationsModP} {I} (kills : ∀ a, I ≤ 𝔞 (V a Y.stage)) :
    I ≤ 𝔞 (A.sup' ne V Y.stage) :=
  sup'_induction ne V (p := fun W ↦ I ≤ 𝔞 (W Y.stage))
    (fun _ h _ h' ↦ (le_inf h h').trans_eq (Y.killedIdeal_sup ..).symm) fun a _ ↦ kills a

/-- For weights `ω ≤ 1` the forms of degree `L` have `ω`-weighted degree at most `(N - 10 𝔟) unit`,
since the weights that grade the forms are at least one. So jet duality applies to them. -/
theorem forms_le {ω : _ → ℝ} (hω : ω ≤ 1) :
    𝒜 L ≤ weightLE _ (normalizedWeight Y.prime.p ω) ((S.N - 10 * 𝔟) * Y.unit) := by
  have degree_le : L ≤ (S.N - 10 * 𝔟) * Y.unit := by
    -- Here `L = roundExponent s * (11 formDegree) * unit`.
    grw [← S.roundExponent_mul_add_le_N le_rfl]
    simp [mul_right_comm]
  exact (Y.forms_le_weightLE (a := 1) fun c ↦
    (hω c).trans (by simpa using (D.weight_mem c).1)).trans
    (weightLE_mono (by simpa using degree_le))

/-- Distributions of `ω`-weight at least `N` kill everything, if the weights `ω` are at most one and
their sum over the Witt coordinates is at least one. -/
theorem le_killedIdeal_weightGE {ω : _ → ℝ≥0} (hω : ω ≤ 1)
    (one_le : 1 ≤ ∑ β : WittIndex D.Coordinate n, ω β.1) (I) :
    I ≤ 𝔞 ((P Y.stage).weightGE (ω ·.1) S.N) := fun _ _ _ ↦
  Y.jetDuality.le_annihilator_weightGE hω one_le _
    ⟨Y.forms_le hω (Subtype.prop _), Y.forms_le le_rfl (Subtype.prop _)⟩

/-- Let `T` be a lower set (with a Witt coordinate it holds the earlier ones of the same variable),
and let the members of `C` vanish at `y` to the order `(#T θ + 10 𝔟) unit` in `T`. The distributions
at `y` of order at most `θ` in `T` kill each ideal whose components of degree `L` lie in `C`. -/
theorem coreIdeal_le_killedIdeal {T : Finset _}
    (lower : IsLowerSet (T : Set (WittIndex D.Coordinate n))) {C y} {θ : ℝ}
    (order : C ≤ orderGEAt _ y T ((#T * θ + 10 * 𝔟) * Y.unit)) :
    coreIdeal 𝒜 L C ≤ 𝔞 ((P Y.stage).distributionsAt y T θ) :=
  coreIdeal_mono fun _ ⟨form, mem⟩ ↦
    Y.jetDuality.le_annihilator_distributionsAt y θ lower ⟨order mem, Y.forms_le le_rfl form⟩

/-- Let `v = Z₀` be the first Witt coordinate of the first `Z`, so that `ζ = v ^ p ^ (n - 1)`. The
distributions at `0` of order at most `g - 10 𝔟` (a real number) in `v` kill the multiples of
`ζ ^ (g unit)`. Orders are normalized so that `ζ` has the order one on `v = 0` (`orderGEAt`), and
`10 𝔟` is the loss in jet duality. -/
theorem span_pow_le_killedIdeal (g : ℕ) : .span {Y.numeratorForm ^ (g * Y.unit)} ≤
    𝔞 ((P Y.stage).distributionsAt 0 {S.firstWittCoord (.inr none)} (g - 10 * 𝔟)) := by
  -- On `v = 0` the variable `X v` has the order `1 / p ^ (n - 1)`, so `ζ` has the order one.
  set v := S.firstWittCoord (.inr none)
  have order : X v ∈ orderGEAt Y.prime.p 0 {v} (normalizedWeight Y.prime.p 1 v) := by
    -- The order at the origin is the least weight of a monomial; only `v` has a weight.
    simpa [mem_vanishingOrderGE, ← Pi.zero_def] using
      X_mem_weightGE (w := Set.indicator {v} (normalizedWeight Y.prime.p 1)) v
  have mem : Y.numeratorForm ∈ orderGEAt _ 0 {v} 1 := by
    rw [numeratorForm, ghostComponent_genericCoord]
    exact pow_prime_pow_mem_graded v.2.2 order
  -- So the multiples of `ζ ^ G` have the order `G`.
  have multiples (G : ℕ) : .span {Y.numeratorForm} ^ G ≤ coreIdeal 𝒜 L (orderGEAt _ 0 {v} G) :=
    span_pow_le_coreIdeal mem_orderGEAt_zero (by simpa using Y.numeratorForm_mem) (by simpa) G
  -- No Witt coordinate lies below a first one, so `{v}` is a lower set.
  have first : IsMin v := by
    unfold v
    rintro _ ⟨⟩
    exact Sigma.mk_le_mk_iff.2 (Nat.zero_le _)
  have lower : IsLowerSet {v} := first.Iic_eq ▸ .Iic v
  -- Duality asks for the order `((g - 10 𝔟) + 10 𝔟) unit = g unit`.
  grw [← Ideal.span_singleton_pow, multiples]
  exact Y.coreIdeal_le_killedIdeal (mod_cast lower) (by simp)

omit [DecidableEq ι] in
/-- The order `2 (#ι + 1)` of the distributions over the grid, two for each homogeneous variable, is
at most the number of Witt coordinates. -/
theorem card_mul_le (S : ScaledSolution D R) : (Fintype.card (Option ι) * 2 : ℝ) ≤ 𝔟 := mod_cast by
  grw [D.card_wittIndex, ← Nat.le_mul_of_pos_right _ S.depth_pos]
  lia

/-- The distributions of order at most `2 (#ι + 1)` at a point of a graph kill the ideal of the
order `graphOrder` along it. -/
theorem graphIdeal_le_killedIdeal (b y) : Y.graphIdeal b i ≤
    𝔞 ((P Y.stage).distributionsAt (D.graphPoint _ b y) (D.activeBlocks i)
      (Fintype.card (Option ι) * 2)) := by
  -- In units, `graphOrder` covers the total order of the distributions and the loss in duality.
  have lower : IsLowerSet (D.activeBlocks i : Set (WittIndex D.Coordinate n)) := by
    rintro _ _ ⟨⟩
    simp
  have order_le := calc
    ((#(D.activeBlocks i) * (Fintype.card (Option ι) * 2) + 10 * 𝔟) * Y.unit : ℝ)
      ≤ (𝔟 * 𝔟 + 10 * 𝔟) * Y.unit := by grw [card_mul_le S, card_le_univ]
    _ ≤ Y.graphOrder := mod_cast Nat.mul_le_mul_right _ (by nlinarith [S.mul_card_le, S.card_pos])
  -- The order along the graph is the least order at its points.
  exact Y.coreIdeal_le_killedIdeal lower (iInf_le_of_le y (vanishingOrderGE_anti order_le))

/-! ### Rules for negligible ideals -/

variable (i j) (I I' : ∀ Y : SolutionWithDuality S, Ideal (JetRing Y.ConstantField _ n))

/-- A certificate that the forms of degree `L` in `I Y` vanish at the solution point `z`, at almost
all stages: an approximation of small height to the Dirac mass at `z`, taken in the coordinates in
use after `i` rounds, kills the ideal. Precisely (`NearlyContains`, with the error exponent `j` and
`ρ = errorRatio`), the family `U` has height at most `ρ ^ j J`, and the Dirac mass has
`relVal ≤ ρ ^ j J / log (t ^ β)` modulo `U`; if `j + 2 ≤ 10 𝔟`, duality gives vanishing, as this
is below its lower bound.
The model: let `z` lie on a line in the projective plane, and let `I` be the ideal of the
line. The span `U` of the Dirac masses at `L + 1` small points of the line annihilates `I`, and in
degree `L` it contains the Dirac mass at `z` by Lagrange interpolation. This is a property of
ideals; `HasNegligibleHeight`, for points of the cone, is another notion. -/
def IsNegligible : Prop :=
  ∃ U, S.NearlyContains S.solutionPoint (D.activeBlocks i) j U ∧
    ∀ Y, I Y ≤ Y.killedIdeal (U Y.stage)

namespace IsNegligible

variable {i j I I'} (h : IsNegligible i j I)
include h

/-- An ideal is negligible if its components of degree `L` lie in a negligible ideal. -/
theorem of_le_coreIdeal
    (le : ∀ Y, I' Y ≤ coreIdeal Y.forms Y.topDegree ((I Y).restrictScalars _)) :
    IsNegligible i j I' :=
  h.imp fun _ ↦ .imp_right fun kills Y ↦ (le Y).trans <|
    coreIdeal_mono fun _ ⟨form, mem⟩ ↦ mem_of_mem_coreIdeal form (kills Y mem)

/-- An ideal inside a negligible ideal is negligible. -/
theorem mono (le : I' ≤ I) : IsNegligible i j I' :=
  h.imp fun _ ↦ .imp_right fun kills Y ↦ (le Y).trans (kills Y)

/-- A negligible ideal stays negligible in the next round. -/
theorem succ : IsNegligible (i + 1) j I :=
  h.imp fun _ ↦ .imp_left fun near ↦ near.mono (monotone_filter_right _ fun _ _ ↦ Nat.le_succ_of_le)

/-- The sum of two negligible ideals is negligible, with the error exponent raised by one: the meet
of the two filtrations kills it. -/
theorem sup (h' : IsNegligible i j I') : IsNegligible i (j + 1) (I ⊔ I') :=
  have ⟨⟨_, near, kills⟩, _, near', kills'⟩ := And.intro h h'
  ⟨_, near.inf near', fun Y ↦ sup_le_killedIdeal_inf (kills Y) (kills' Y)⟩

/-- **Negligible forms vanish.** Let `I` be negligible with an error exponent `j ≤ 10 𝔟 - 2`. At
almost all stages its forms of degree `L` vanish at the solution point. -/
theorem eventually_mem_pointIdeal (hj : j + 2 ≤ 10 * 𝔟) : ∀ᶠ st in stageUltrafilter F,
    ∀ Y, Y.stage = st → ∀ f ∈ I Y, f ∈ Y.forms Y.topDegree → f ∈ Y.pointIdeal := by
  obtain ⟨U, near, kills⟩ := h
  filter_upwards [(near.mono (Finset.subset_univ _)).relVal_lt hj] with st lt Y eq f mem form
  subst eq
  by_contra ne_zero
  exact lt.not_ge (Y.jetDuality.le_relVal ne_zero (mem_of_mem_coreIdeal form (kills Y mem)))

/-- **An inequality of Liouville type for ideals.** Let `I` be negligible with the error exponent
`j`. Let `G = g unit` and `r = graphOrder = k² unit`. Take the largest ideal whose components of
degree `L` have a pole of order at most `G - r` (`poleLE`; the order plays the exponent of `t ^ β`
in the denominator at the solution). What is congruent modulo `I` to a member of it and to a
multiple of `ζ ^ G` (`liouvilleIdeal`) is negligible with the error exponent `j + 6`, if `k² ≤ g`,
`g` is at most the bound `N` of jet duality, and `j ≥ 3 𝔟` for `𝔟` Witt coordinates. The numbers
`3 𝔟` and `6` come from the inequality for filtrations (`NearlyContains.cut`); the gap `r` covers
the losses there and in jet duality.

The model over `ℤ`: at the solution point `z` a form of weight `e` in the coordinates with a
denominator has the denominator `t ^ e`, and `ζ = w / t ^ β` is a reduced fraction near one. Let `A`
have the weight `β γ`, let `ζ ^ G` divide `B`, and let `A(z) = B(z)`. Then `t ^ (β γ) A(z)` is an
integer of size about `t ^ (β γ)` and divisible by `w ^ G`, of size `t ^ (β G)`; so it is zero if
`γ < G`. -/
theorem liouville (hj : 3 * 𝔟 ≤ j) {g : ℕ} (le : k ^ 2 ≤ g) (small : g ≤ S.N) :
    IsNegligible i (j + 6) fun Y ↦ Y.liouvilleIdeal (I Y) i (g * Y.unit) := by
  -- Cut at the weight `γ` and the order `g - 10 𝔟`, as duality loses `10 𝔟`.
  obtain ⟨U, near, kills⟩ := h
  have poles := S.hasPolesAndNumerator i
  let γ : ℝ := g - k ^ 2 + 10 * 𝔟
  have margin : (20 * 𝔟 + 2 : ℝ) ≤ k ^ 2 := mod_cast by
    nlinarith [S.mul_card_le, S.card_pos]
  have gap : γ + 2 ≤ g - 10 * 𝔟 := by linarith
  have nonneg : 0 ≤ γ := add_nonneg (sub_nonneg.2 (mod_cast le)) (by positivity)
  -- Add the distributions of weight at least `N` to `U` and cut by the window to get `W`. The sum
  -- of its parts of large weight and of small order still nearly contains the Dirac mass.
  let Z (t : ℝ) (st) := (P st).weightGE (D.activePoleWeight i ·.1) t
  let O (st) := (P st).distributionsAt 0 {S.firstWittCoord (.inr none)} (g - 10 * 𝔟)
  let W := (U ⊔ Z S.N) ⊓ fun st ↦ (P st).window
  refine ⟨W ⊓ Z γ ⊔ W ⊓ O,
    near.cut poles gap nonneg ((sub_le_self _ (by positivity)).trans small) hj, fun Y ↦ ?_⟩
  -- Both `U` and `Z N` kill `I`, hence so does the part `W` of their sum.
  have kills_W : I Y ≤ Y.killedIdeal (W Y.stage) := by
    refine le_trans ?_ (Y.killedIdeal_anti inf_le_left)
    rw [Pi.sup_apply, killedIdeal_sup]
    exact le_inf (kills Y) (Y.le_killedIdeal_weightGE poles.weight_le_one poles.one_le_sum _)
  -- Distributions of large weight kill the forms of small weight.
  have light : coreIdeal Y.forms Y.topDegree (Y.poleLE i ((g * Y.unit : ℕ) - Y.graphOrder)) ≤
      Y.killedIdeal (Z γ Y.stage) := coreIdeal_mono fun _ ⟨form, pole⟩ ↦
    Y.jetDuality.le_annihilator_weightGE poles.weight_le_one poles.one_le_sum γ
      ⟨by simpa [γ, graphOrder, sub_mul] using pole, Y.forms_le le_rfl form⟩
  -- So each part kills one of the two sums whose meet is `liouvilleIdeal`.
  calc Y.liouvilleIdeal (I Y) i (g * Y.unit)
    _ ≤ Y.killedIdeal (W Y.stage ⊓ Z γ Y.stage) ⊓ Y.killedIdeal (W Y.stage ⊓ O Y.stage) :=
        inf_le_inf (sup_le_killedIdeal_inf kills_W light)
          (sup_le_killedIdeal_inf kills_W (Y.span_pow_le_killedIdeal g))
    _ = _ := (Y.killedIdeal_sup ..).symm

end IsNegligible

/-! ### Interpolation from the grid -/

section

variable {B : ℕ} (many : (n * (6 * D.formDegree * S.errorRatio) + 2) ^ (n + 2) < B)
  (le_prime : B ≤ Y.prime.p)
include many le_prime

/-- **Interpolation on a line.** Let `U` contain the distributions of weight at least `N`, and those
of order at most `θ + 2` at the points of a graph over `y` with `l`-th entry replaced by
`0, …, B - 1`; these are many (`many`) and distinct modulo `p` (`le_prime`). Then `U` contains those
of order at most `θ` over `y`. -/
theorem distributionsAt_le_of_line (b) {y l T θ U} (heavy : (P Y.stage).weightGE 1 S.N ≤ U)
    (line : ∀ a : Fin B, (P Y.stage).distributionsAt
      (D.graphPoint _ b (Function.update y l (a : ℕ))) T (θ + 2) ≤ U) :
    (P Y.stage).distributionsAt (D.graphPoint _ b y) T θ ≤ U := by
  -- Read the graph `Ξ`, of degree `d`, and its points in `W(𝔽̄_p)`.
  let d := 6 * D.formDegree
  let Ξ := map Y.prime.toWittVector ∘ D.graph b
  have degree_le (c) : (Ξ c).totalDegree ≤ d := (totalDegree_map_le ..).trans
    (Size.totalDegree_le_of_mem_smallPolysOver (S.graph_mem b c).2)
  have point (z) :
      .ofPadicInt _ _ ∘ D.graphPoint _ b z = fun c ↦ (Ξ c).eval (.ofPadicInt _ _ ∘ z) :=
    funext fun c ↦ (eval₂_comp_left _ _ z (D.graph b c)).trans (eval_map ..).symm
  -- By duality it is enough to show `G(Ξ(y)) = 0` for each polynomial `G` of weight at most
  -- `N unit` (`degree`) and of order `unit` at the points `Ξ(update y l a)`, `a < B` (`order`).
  refine Y.jetDuality.distributionsAt_le (fun G degree order ↦ ?_) heavy line
  simp only [padicEval, point, Function.comp_update, map_natCast] at order ⊢
  -- This is the zero estimate on a line: the ratio `N` of weight to order is at most `errorRatio`.
  have weight_le : G ∈ weightLE _ (normalizedWeight _ 1) (S.errorRatio * Y.unit : ℕ) :=
    weightLE_mono (by grw [Nat.cast_mul, div_le_self (by positivity) (by norm_num)]) degree
  exact eval_eq_zero_of_vanishingOrderGE_on_line S.depth_pos
    (by positivity [D.k_pos, S.thousand_le_errorRatio]) Y.unit_pos (many.trans_le le_prime)
    degree_le weight_le fun a ha ↦ order ⟨a, ha.trans_lt many⟩

/-- **Interpolation from a grid.** Let `U` contain the distributions of weight at least `N`, and
those of order at most `2 (#ι + 1)` at the points of a graph (`D.graph b`) over the grid with
entries in `{0, …, B - 1}`, where `B` is large (`many`) and at most `p` (`le_prime`). Then `U`
contains the Dirac mass at each point of the graph. -/
theorem distributionsAt_le_of_grid (b) {T U} (heavy : (P Y.stage).weightGE 1 S.N ≤ U)
    (grid : ∀ a : Option ι → Fin B, (P Y.stage).distributionsAt
      (D.graphPoint _ b fun l ↦ (a l : ℕ)) T (Fintype.card (Option ι) * 2) ≤ U) (y) :
    (P Y.stage).distributionsAt (D.graphPoint _ b y) T 0 ≤ U := by
  -- Free the entries one by one: let those outside `A` lie in the grid, and induct on `A`. Each
  -- new free entry lowers the order of the distributions by two.
  suffices ∀ (A : Finset _) (y : _ → ℤ_[_]), (∀ l ∉ A, ∃ a : Fin B, y l = (a : ℕ)) →
      (P Y.stage).distributionsAt (D.graphPoint _ b y) T ((Fintype.card (Option ι) - #A) * 2) ≤ U by
    simpa using this univ y (by simp)
  intro A
  induction A using Finset.induction with
  | empty =>
    intro y hy
    choose a eq using (hy · (notMem_empty _))
    simpa [funext eq] using grid a
  | insert l A hl ih =>
    refine fun y hy ↦ Y.distributionsAt_le_of_line many le_prime b heavy (l := l) fun a ↦ ?_
    rw [card_insert_of_notMem hl, Nat.cast_succ, ← sub_sub, sub_one_mul, sub_add_cancel]
    exact ih _ fun o _ ↦ by by_cases o = l <;> simp [Fin.val_inj, *]

end

variable {i j}

/-- The distributions of order at most `2 (#ι + 1)` at a point of a graph over natural numbers below
`W` have small height, as the point has small integer coordinates. -/
theorem hasSmallHeight_distributionsAt_graphPoint (b T) {y : Option ι → ℕ} (lt : ∀ l, y l < S.W) :
    S.HasSmallHeight (3 * 𝔟) fun st ↦
      (P st).distributionsAt (D.graphPoint st.2 b (y ·)) T (Fintype.card (Option ι) * 2) := by
  have order_le : (Fintype.card (Option ι) * 2 : ℝ) ≤ S.N := by
    grw [card_mul_le S, ← S.roundExponent_mul_add_le_N le_rfl]
    exact mod_cast by lia
  exact hasSmallHeight_distributionsAt (fun _ _ ↦ S.hasDenominatorLE_graphPoint b lt _)
    ⟨by positivity, order_le⟩ le_rfl

/-- For `ρ = errorRatio`, the grid of side `ρ ^ (2 (n + 2))` has less than `ρ ^ (3 𝔟 + 1)`
points. -/
theorem card_grid_lt (S : ScaledSolution D R) :
    Fintype.card (Option ι → Fin ((S.errorRatio ^ 2) ^ (n + 2))) < S.errorRatio ^ (3 * 𝔟 + 1) := by
  -- Compare exponents: for `c` variables, `𝔟 = (s + 2) c n` and `2 (n + 2) ≤ 6 n` as `n ≥ 1`.
  set c := Fintype.card (Option ι)
  have exponent_le : 2 * (n + 2) * c ≤ 3 * ((s + 2) * c * n) := by
    lia [Nat.le_mul_of_pos_right c S.depth_pos]
  rw [D.card_wittIndex]
  calc _ = S.errorRatio ^ (2 * (n + 2) * c) := by simp [pow_mul, c]
    _ < _ := Nat.pow_lt_pow_right (by linarith [S.thousand_le_errorRatio]) (by lia)

open DistributionFiltrations in
/-- **High order along a graph is negligible.** The forms that vanish to the order `graphOrder`
along `D.graph b` vanish approximately at the solution point (`IsNegligible` for `graphIdeal`). Any
error exponent `j > 6 𝔟` will do, for `𝔟` Witt coordinates, as the grid has less than
`errorRatio ^ (3 𝔟 + 1)` points. This starts the induction of `Rounds` and disposes of the error
terms of each step. -/
theorem isNegligible_graphIdeal (b) (hj : 6 * 𝔟 < j) :
    IsNegligible i j fun Y : SolutionWithDuality S ↦ Y.graphIdeal b i := by
  -- The side `B` of the grid is at most `W` and as large as interpolation on a line asks.
  let B := (S.errorRatio ^ 2) ^ (n + 2)
  have B_le : B ≤ S.W :=
    (pow_mul ..).ge.trans (S.errorRatio_pow_le (by lia [D.n_le_card_wittIndex, S.depth_pos]))
  have many : (n * (6 * D.formDegree * S.errorRatio) + 2) ^ (n + 2) < B := Nat.pow_lt_pow_left
    (by nlinarith [S.mul_degree_lt_errorRatio, S.thousand_le_errorRatio]) (by simp)
  -- Let `U` be the sum of the distributions of weight at least `N` and of those of low order at the
  -- points `a` of the grid. All terms `V a` kill the ideal.
  have := S.nonempty_wittIndex
  let V : Option (Option ι → Fin B) → S.FiltrationsModP
    | none, st => (P st).weightGE 1 S.N
    | some a, st => (P st).distributionsAt (D.graphPoint st.2 b fun l ↦ (a l : ℕ))
      (D.activeBlocks i) (Fintype.card (Option ι) * 2)
  let U := univ.sup' univ_nonempty V
  have kills (Y : SolutionWithDuality S) :
      Y.graphIdeal b i ≤ Y.killedIdeal (U Y.stage) := by
    apply Y.le_killedIdeal_sup'
    rintro (_ | a)
    · exact Y.le_killedIdeal_weightGE (ω := 1) le_rfl one_le_sum_one _
    · exact Y.graphIdeal_le_killedIdeal b _
  -- The height is small: there are at most `ρ ^ (3 𝔟 + 1)` terms, of height at most `ρ ^ (3 𝔟) J`,
  -- for `ρ = errorRatio`.
  have low : ∀ a, S.HasSmallHeight (3 * 𝔟) (V a)
    | none => hasSmallResidualHeight_weightGE one_le_sum_one N_mem (by lia [S.card_pos])
    | some a => hasSmallHeight_distributionsAt_graphPoint b _ fun l ↦ (a l).2.trans_le B_le
  have small : S.HasSmallHeight (3 * 𝔟 + 1 + 3 * 𝔟) U :=
    .sup' _ low (Fintype.card_option.trans_le (card_grid_lt S))
  refine ⟨U, .of_le (small.mono (by omega)) ?_, kills⟩
  -- At a stage with duality and `B ≤ p`, `U` contains the Dirac mass by interpolation.
  filter_upwards [S.eventually_exists_solutionWithDuality, eventually_le_prime fun _ ↦ B]
  rintro _ ⟨Y, rfl⟩ le_prime
  have term_le (a) : V a Y.stage ≤ U Y.stage := le_sup' V (mem_univ a) _
  let z := S.solutionPoint Y.stage ∘ D.copy 0
  have dirac_le :
      (P Y.stage).distributionsAt (D.graphPoint Y.prime b z) (D.activeBlocks i) 0 ≤ U Y.stage :=
    Y.distributionsAt_le_of_grid many (mod_cast le_prime) b (term_le none) (term_le <| some ·) z
  -- The point of the graph over `z` is the solution point.
  rwa [S.graphPoint_solutionPoint] at dirac_le

end SolutionWithDuality

end WittVanishing.PolynomialSystem
