import Lib.Valuation.AbsoluteValue.ValuativeCriteria
import New.WittVanishing.OneDenominator.SolutionAtPrime

/-!
# From fractions to forms

This file reduces the Witt vanishing theorem for one denominator (`HasVanishing`), a common zero mod
`p` of fractions, to the vanishing of forms at one point; `OneDenominator.Rounds` proves that
vanishing. The model identity `ζ² P = υ Q` in the head of `SolutionAtPrime` shows what the forms
`υ`, `δ`, `ζ` are for. The idea: write all functions of degree `k` over one denominator as `f / δ`
with forms `f`, and record the rounds by ideals `𝔳 0 ≤ 𝔳 1 ≤ …` of numerators (`clearedIdeal`). The
sets of valuations of the chain are those at which `𝔳 i / δ` is small (`Tube`), and a round adds the
numerators of the functions cleared on the tube (`ClearsPoles`). Main results, with the letters
listed below: if the numerators of `s` rounds vanish at the solution point, there is a vanishing
chain (`hasVanishingChain_of_eval_eq_zero`); and for the numerators `f` of the next round `δ³ υ f`
is integral over `𝔳 i + (T̄ δ⁴)` (`mem_clearedIdeal_succ`). For by the valuative criterion, what is
bounded by a member of an ideal at each valuation is integral over it.
High powers turn this into congruences, in which `ζ ≡ υ + δ` cancels the denominator
(`exists_eq_pow_mul_add_of_mem_pow`).
-/

open MvPolynomial WittJet Valuation Filter NumberField Ideal
open WittVector (ghostComponent ghostComponent_eq_pow)
open scoped NNReal Pointwise

noncomputable section

/-- **Euclid's lemma, in homogeneous form.** If an ideal holds `u ^ a`, `v ^ b w` and
`(z - (u + v)) ^ c`, then it holds `z ^ G w` for `G ≥ a + b + c`. For `z = u + v = 1`: if `u ^ a`
divides `(1 - u) ^ b w`, it divides `w`. -/
theorem Ideal.pow_mul_mem_of_sub_pow_mem {R : Type*} [CommRing R] {J : Ideal R} {u v z w : R}
    {a b c G : ℕ} (le : a + b + c ≤ G) (hu : u ^ a ∈ J) (hv : v ^ b * w ∈ J)
    (hz : (z - (u + v)) ^ c ∈ J) : z ^ G * w ∈ J := by
  -- Expand `(u + v + (z - (u + v))) ^ G` in the ideal of all factors that take `w` into `J`.
  have sum : (u + v) ^ (a + b) ∈ J.colon {w} :=
    add_pow_mem_of_pow_mem_of_le _ (le_colon hu) (Submodule.mem_colon_singleton.2 hv) le_self_add
  simpa using add_pow_mem_of_pow_mem_of_le _ sum (le_colon hz) le.step

namespace WittVanishing.PolynomialSystem

variable {F ι : Type} [Field F] [NumberField F] {n s k : ℕ} {D : PolynomialSystem F ι n s k}

/-! ### Letters

The system has relations `ρ`, a denominator `d`, a variable `u` of weight one, the multiplier
`u ^ k`, Witt length `n`, degree `k` and `s` rounds (`OneDenominator.Defs`). Its variables are the
fractions `y_l = X_l / T ^ c_l`. Forms are jet polynomials over `𝔽̄_p`, homogeneous for the weights
(`forms`), and `f̄` is the `p ^ (n - 1)`-th power of the first Witt coordinate of `f` (`toJetRing`).
* `υ` (upsilon), `δ`, `ζ`, all of degree `β = k³`: the forms of `X_u ^ β`, of the power `d' ^ k²` of
  the common denominator `d'` (`projCoord none`, a multiple of `T d(X)`) and of the first `Z`.
* `T̄` divides `δ`. The model's `υ f = T δ P` gives `δ³ υ f = T̄ δ⁴ P`, which becomes an integral
  dependence. The three further factors `δ` come from the exponent in `Tube`.
* `η = ζ⁶ δ³ υ`, of degree `10 β`: a factor for numerators (`clearingFactor`). -/

namespace SolutionAtPrime

variable [Fintype ι] {R : Subring (𝓞 F)} {S : ScaledSolution D R}
  (Y : SolutionAtPrime S) {i : ℕ}

-- The field `𝔽̄_p`, the forms, `p ^ (n - 1)` and `k³`.
local notation "𝕜" => ConstantField Y
local notation "𝒜" => forms Y
local notation "𝐩" => IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y))
local notation "q" => (𝐩 : ℝ) ^ (n - 1)
local notation "β" => formDegree D

/-! ### Three forms of degree `β` -/

/-- The form `υ = X̄_u ^ β` of degree `β` (`toJetRing`), a multiple of the multiplier `X̄_u ^ k` of
the chart. It has the value one at the solution point, so it serves as the equation of the divisor
at infinity. -/
abbrev multiplierForm := Y.toJetRing (X (some D.u)) ^ β

/-- The form `δ` of degree `β`, the `k²`-th power of the form of the common denominator
`d' = projCoord none`. Each function of degree `k` is a form over `δ` (`exists_form_eq_pow_mul`). -/
abbrev denominatorForm := Y.toJetRing (D.projCoord none) ^ k ^ 2

/-- The form `ζ = Z̄ = Z₀ ^ p ^ (n - 1)` of degree `β`, for the first coordinate `Z` (index
`inr none`) and the Witt length `n`. Both graphs (`D.graph`) set `Z = X_u ^ β + d' ^ k²`, so
`ζ = υ + δ` there. At the solution, where `u` and `d` have the values `t` and `M` (`denValue`), `Z`
is the fraction `(t ^ β + M ^ k²) / t ^ β`; `IsNegligible.liouville` uses its large numerator. -/
abbrev numeratorForm := ghostComponent (n - 1) (Y.genericCoord (.inr none))

-- The three forms, and the form of `T`, of degree one.
local notation "υ" => multiplierForm Y
local notation "δ" => denominatorForm Y
local notation "ζ" => numeratorForm Y
local notation "T̄" => toJetRing Y (X none)

theorem multiplierForm_mem : υ ∈ 𝒜 β := by
  simpa [D.denomExponent_u] using
    SetLike.pow_mem_graded β (Y.toJetRing_mem (isWeightedHomogeneous_X _ _ (some D.u)))

/-- The form `υ` has no pole, as it is a power of a Witt coordinate of the first copy of `X_u`. -/
theorem multiplierForm_mem_poleLE : υ ∈ Y.poleLE i 0 := by
  have free := Y.X_mem_poleLE (i := i) (v := S.firstWittCoord (D.copy 0 D.u))
    (by simp [activePoleWeight])
  simpa [multiplierForm, toJetRing, ghostComponent_genericCoord, ← pow_mul] using
    SetLike.pow_mem_graded _ free

theorem denominatorForm_mem : δ ∈ 𝒜 β := by
  rw [denominatorForm, ← map_pow]
  exact Y.toJetRing_mem ((D.isWeightedHomogeneous_projCoord none).pow _)

theorem numeratorForm_mem : ζ ∈ 𝒜 β := by
  simpa [weight, mul_div_cancel₀, NeZero.ne] using
    (Y.isIsobaricBelow_genericCoord (.inr none)).ghostComponent_mem S.depth_pos (n - 1)

/-- The form `T̄` divides `δ`, as `T` divides `d'`. -/
theorem toJetRing_X_dvd : T̄ ∣ δ :=
  have dvd_coord : X none ∣ D.projCoord none := (dvd_mul_right ..).mul_right _
  (map_dvd _ dvd_coord).pow (by positivity [D.k_pos])

/-! ### Fractions -/

/-- The prime ideal of the jet polynomials that vanish at the Witt coordinates of the solution point
modulo `p` (`padicEval`). -/
abbrev pointIdeal := Ideal.comap (padicEval 𝕜 n (S.solutionPoint Y.stage)) ⊥

/-- The local ring at the solution point: the fractions of jet polynomials whose denominator does
not vanish there. It is the ring of functions of the vanishing chain. -/
abbrev JetLocalization : Type := Localization.AtPrime Y.pointIdeal

instance : CharP Y.JetLocalization Y.prime.p :=
  charP_of_injective_algebraMap (algebraMap 𝕜 _).injective _

-- The map to the local ring, on jet polynomials, on spaces of them and on Witt vectors; constants.
local notation "φ" => algebraMap (JetRing 𝕜 (Coordinate D) n) (JetLocalization Y)
local notation "φₐ" => IsScalarTower.toAlgHom 𝕜 (JetRing 𝕜 (Coordinate D) n) (JetLocalization Y)
local notation "φ𝒲" => WittVector.map (p := 𝐩) φ
local notation "κ" => baseChange (JetLocalization Y) (PadicIntPoint.toWittVector (prime Y))

/-- The *homogeneous variables* `T`, `X_l` as Witt vectors over the local ring (the copy `0` among
the coordinates). -/
def homogeneousVar (o : Option ι) := φ𝒲 (Y.genericCoord (D.copy 0 o))

local notation "𝐱" => homogeneousVar Y

theorem eval₂_homogeneousVar (f) : eval₂ κ 𝐱 f = φ𝒲 (Y.evalCopy 0 f) := by
  refine .trans ?_ (eval₂_comp_left ..).symm
  congr 1

theorem algebraMap_toJetRing (f) : φ (Y.toJetRing f) = ghostComponent (n - 1) (eval₂ κ 𝐱 f) := by
  rw [eval₂_homogeneousVar]
  simp only [toJetRing, RingHom.comp_apply, ghostComponent_eq_pow, WittVector.map_coeff, map_pow]

-- The common denominator `d'` of the fractions.
local notation "𝐝" => eval₂ κ 𝐱 (projCoord D none)

/-- The form `δ` is a power of the first component of the common denominator. -/
theorem algebraMap_denominatorForm : φ δ = ((𝐝).coeff 0 ^ k) ^ (k * Y.prime.p ^ (n - 1)) := by
  rw [map_pow, algebraMap_toJetRing, ghostComponent_eq_pow]
  ring

/-- The form `δ` does not vanish at the point, so it is a unit of the local ring. -/
theorem isUnit_denominatorForm : IsUnit (φ δ) :=
  IsLocalization.map_units _
    (⟨_, pow_mem Y.padicEval_toJetRing_ne_zero _⟩ : Y.pointIdeal.primeCompl)

/-- The common denominator is a unit over the local ring, since its first component is. -/
theorem isUnit_projCoord : IsUnit 𝐝 := by
  -- The unit `δ` is a positive power of the first component.
  have power := Y.isUnit_denominatorForm
  rw [algebraMap_denominatorForm, ← pow_mul,
    isUnit_pow_iff (by positivity [D.k_pos, NeZero.pos Y.prime.p])] at power
  exact (WittVector.mkUnit power.unit_spec.symm).isUnit

/-- The vectors for `T` and `Γ` divide the common denominator, so they are units. -/
theorem isUnit_homogeneousVar : IsUnit (𝐱 none) ∧ IsUnit (𝐱 (D.proj none)) := by
  have unit := Y.isUnit_projCoord
  simp only [projCoord, paddedDen, homogenizedDen, map_mul, rename_X, eval₂_mul, eval₂_X,
    IsUnit.mul_iff] at unit
  obtain ⟨⟨T_unit, -⟩, Γ_unit, -⟩ := unit
  exact ⟨T_unit, Γ_unit⟩

/-- The generic point of the system (`D.atlas`), in Witt vectors over the local ring, made from the
indeterminate vectors `T`, `X_l`; functions are polynomials in its Witt coordinates. Its entries are
the fractions `y_l = X_l / T ^ c_l` with the weights `c_l = denomExponent l`, the ratios
`x_l = X_(proj (some l)) / Γ` with `Γ = X_(proj none)`, and the inverses of the polynomials `D.den`
at `x`. All that is inverted is a unit (`isUnit_homogeneousVar`, `isPoint`). -/
def universalPoint : D.Entry → WittVector 𝐩 Y.JetLocalization :=
  let z := Sum.elim (fun l ↦ Ring.inverse (𝐱 none ^ D.denomExponent l) * 𝐱 (some l))
    fun l ↦ 𝐱 (D.proj (some l)) * Ring.inverse (𝐱 (D.proj none))
  Sum.elim z fun i ↦ Ring.inverse (eval₂ κ z (D.atlas.den i))

theorem homogeneousVar_some (l) :
    𝐱 (some l) = 𝐱 none ^ D.denomExponent l * Y.universalPoint (.inl (.inl l)) :=
  (Ring.mul_inverse_cancel_left _ _ (Y.isUnit_homogeneousVar.1.pow _)).symm

theorem homogeneousVar_proj (l) :
    𝐱 (D.proj (some l)) = Y.universalPoint (.inl (.inr l)) * 𝐱 (D.proj none) :=
  (Ring.inverse_mul_cancel_right _ _ Y.isUnit_homogeneousVar.2).symm

/-- The universal point is a point of the atlas, as the values of the inverted polynomials divide
the unit `𝐝`. -/
theorem isPoint : D.atlas.IsPoint κ Y.universalPoint := fun i ↦ by
  have dvd : eval₂ κ (Y.universalPoint ∘ .inl) (D.atlas.den i) ∣ 𝐝 := by
    rw [projCoord, S.eval₂_paddedDen Y.homogeneousVar_proj, ← mul_assoc, ← mul_assoc]
    exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _
  exact Ring.mul_inverse_cancel _ (isUnit_of_dvd_unit dvd Y.isUnit_projCoord)

/-- The unit `𝐝` is a common denominator of the entries, with forms as numerators. -/
theorem eval₂_projCoord_some (o) : eval₂ κ 𝐱 (D.projCoord (some o)) = Y.universalPoint o * 𝐝 :=
  S.eval₂_projCoord_some Y.homogeneousVar_proj Y.homogeneousVar_some Y.isPoint o

/-- **Common denominator.** In the local ring at the solution point, let `G` be a polynomial of
degree at most `k` (`valuesDegreeLE`) in the Witt coordinates of the fractions
`y_l = X_l / T ^ c_l`, `x` and the inverses (`universalPoint`). Then `G = f / δ` for a form `f` of
degree `β = k³`, where `δ` is a power of the form of their common denominator
(`denominatorForm`). -/
theorem exists_form_eq_pow_mul {G} (hG : G ∈ valuesDegreeLE n k Y.universalPoint) :
    ∃ f ∈ 𝒜 β, φ f = φ δ * G := by
  -- In the family `𝒜'` of the images of forms, numerators and denominator have the weight `a`.
  let 𝒜' (γ) := (𝒜 γ).map (φₐ).toLinearMap
  have : SetLike.GradedMonoid 𝒜' := .map _
  change φ δ * G ∈ 𝒜' β
  let a := k / q
  have coord_mem (o) : (eval₂ κ 𝐱 (D.projCoord o)).IsIsobaricBelow 𝒜' n a := by
    rw [eval₂_homogeneousVar]
    exact fun j hj ↦ ⟨_, Y.isIsobaricBelow_forms (D.isWeightedHomogeneous_projCoord o) 0 j hj, rfl⟩
  have point_mem (o) : (𝐝 ^ 1 * Y.universalPoint o).IsIsobaricBelow 𝒜' n a := by
    simpa [eval₂_projCoord_some, mul_comm] using coord_mem (some o)
  -- In depth `n ≤ k` the Teichmüller vector of `s = 𝐝₀ ^ k` is a multiple of `𝐝`, so it is a common
  -- denominator too, of weight `k a`. For `n = 2`: if `z = d y`, then `z₁ = d₀ ^ p y₁ + d₁ y₀ ^ p`,
  -- so `d₀ ^ (2 p) y₁ = d₀ ^ p z₁ - d₁ z₀ ^ p`.
  let s := (𝐝).coeff 0 ^ k
  have s_mem : s ∈ 𝒜' (k • a) :=
    SetLike.pow_mem_graded k ((coord_mem none).coeff_zero_mem S.depth_pos)
  have divided (o) : (.teichmuller _ s * Y.universalPoint o).IsIsobaricBelow 𝒜' n (k • a) := by
    -- For `k = 1 + m` the weight is `m a + a`.
    obtain ⟨m, rfl⟩ := exists_add_of_le D.k_pos.nat_succ_le
    rw [add_nsmul, one_nsmul, add_comm a]
    exact (coord_mem none).teichmuller_pow_mul (by lia [S.mul_n_le]) (point_mem o)
  -- As `G` has the weight `N = k q` and `δ = s ^ N`, the weight of `δ G` is `N k a = β`.
  let N := k * Y.prime.p ^ (n - 1)
  have degree_eq : (β : ℝ) = N * k • a := by simp [N, a, field]
  rw [algebraMap_denominatorForm, degree_eq]
  exact pow_mul_mem_of_mem_valuesWeightLE s_mem divided hG

/-! ### Numerators -/

/-- The ideals `𝔳 0 ≤ 𝔳 1 ≤ …`, generated by forms of degree `β`, that record the equations of the
two graphs (`D.graph`) and the numerators of the functions whose poles were cleared in the first `i`
rounds. They are to be shown to vanish at the solution point for `i ≤ s`. The generators of `𝔳 0`
are the forms of order at least one along one of the graphs (`orderAlongGraph`); the graphs meet
over the zeros of the relations `ρ`. Those of `𝔳 (i + 1)` are the forms `f` such that `δ³ υ f` is
integral over `𝔳 i + (T̄ δ⁴)`, where `T̄` is the form of `T`. The simplest case is `υ f = T̄ δ P`,
times the `δ³` of `Tube`: the multiplier `υ` clears the denominator of `G = f / δ` with a factor
`T̄` to spare. It is enough that `|υ G| ≤ |T̄|` near the zeros of `𝔳 i` (`mem_clearedIdeal_succ`).
Example: for `n = 1` and `ρ = u ^ j x - z` in variables `u`, `x`, `z`, with `c_z < j < k`, take the
fraction `G = y_x`. Then `X_u ^ j G = T · X_z T ^ (j - 1 - c_z) + T ^ j ρ(y)`, and `δ ρ(y)` is the
difference of the equations of the two graphs; so `f = δ G` lies in `𝔳 1`. -/
def clearedIdeal : ℕ → Ideal (JetRing 𝕜 D.Coordinate n)
  | 0 => span {f ∈ 𝒜 β | ∃ b, f ∈ Y.orderAlongGraph b 0 1}
  | i + 1 =>
    span {f ∈ 𝒜 β | δ ^ 3 * υ * f ∈ (clearedIdeal i ⊔ span {T̄ * δ ^ 4}).integralClosure}

local notation "𝔳" => clearedIdeal Y

/-- Each `𝔳 i` is generated by its forms of degree `β`. -/
theorem clearedIdeal_eq_span (i) : 𝔳 i = span {f ∈ 𝒜 β | f ∈ 𝔳 i} := by
  refine le_antisymm ?_ (span_le.2 fun _ ↦ And.right)
  -- In both cases of the definition the generators are forms of degree `β`.
  cases i <;> exact span_mono fun _ mem ↦ ⟨mem.1, subset_span mem⟩

/-- A form `f` in `𝔳 i` is a generator of `𝔳 (i + 1)`, as `δ³ υ f` lies in `𝔳 i` itself. -/
theorem monotone_clearedIdeal : Monotone 𝔳 :=
  monotone_nat_of_le_succ fun i ↦ (Y.clearedIdeal_eq_span i).trans_le <| span_mono fun _ mem ↦
    ⟨mem.1, le_integralClosure (mem_sup_left (mul_mem_left _ _ mem.2))⟩

/-- Let `ε = Z - e(X)`, where `e` is the value of the coordinate `Z` on the graph (`graphError`).
The powers `ε_j ^ (q / p ^ j)` of its components lie in every `𝔳 i`, being forms of degree `β` that
vanish to order one along the graph `b`. -/
theorem graphError_pow_mem (b o) {j} (hj : j < n) :
    (Y.graphError b 0 (.inr o)).coeff j ^ Y.prime.p ^ (n - 1 - j) ∈ 𝔳 i :=
  have form := pow_prime_pow_mem_graded hj
    (Y.isIsobaricBelow_forms_graphError b 0 (.inr o) j hj)
  have order := pow_prime_pow_mem_graded hj
    (Y.isIsobaricBelow_graphError b 0 (c := .inr o) le_rfl j hj)
  Y.monotone_clearedIdeal i.zero_le (subset_span ⟨form, b, order⟩)

/-- On the graphs `ζ = υ + δ`: the difference lies in every `𝔳 i`. -/
theorem numeratorForm_sub_mem : ζ - (υ + δ) ∈ 𝔳 i := by
  -- The value of the first `Z` on the graph has the form `υ + δ`. So this is `ε₀ ^ q` for its
  -- error.
  have value : υ + δ = Y.toJetRing (D.graph true (.inr none)) := by simp [graph]
  have error : ζ - (υ + δ) = ghostComponent (n - 1) (Y.graphError true 0 (.inr none)) :=
    value ▸ (RingHom.map_sub ..).symm
  rw [error, ghostComponent_eq_pow]
  exact Y.graphError_pow_mem true none (j := 0) S.depth_pos

/-- The ideal `𝔴 i = 𝔳 i + (T̄ δ⁴)`, for `𝔳 i = clearedIdeal i`, the denominator `δ` and the form
`T̄` of the homogenizing variable. By definition `δ³ υ f` lies in its integral closure for each
generator `f` of `𝔳 (i + 1)`. -/
abbrev dependenceIdeal (i : ℕ) := 𝔳 i ⊔ span {T̄ * δ ^ 4}

local notation "𝔴" => dependenceIdeal Y

/-- The form `η = ζ⁶ δ³ υ` by which numerators are multiplied. The form `δ³ υ f` is integral over
`𝔳 i + (T̄ δ⁴)`, and `ζ⁶` makes up for cancelling `T̄ δ⁴`, a divisor of `δ⁵`, against `υ`. -/
abbrev clearingFactor := ζ ^ 6 * (δ ^ 3 * υ)

open SetLike in
/-- The product of `η` and a form of degree `β` has eleven factors of degree `β`. -/
theorem clearingFactor_mul_mem {f} (hf : f ∈ 𝒜 β) : Y.clearingFactor * f ∈ 𝒜 (11 * β) := by
  convert mul_mem_graded (mul_mem_graded (pow_mem_graded 6 Y.numeratorForm_mem)
    (mul_mem_graded (pow_mem_graded 3 Y.denominatorForm_mem) Y.multiplierForm_mem)) hf using 2
  ring

/-- The form `η` does not vanish at the solution point. -/
theorem clearingFactor_notMem : Y.clearingFactor ∉ Y.pointIdeal := by
  -- The coordinate `Z` has the value `(t ^ β + M ^ k²) / t ^ β`, a unit, so `ζ` does not vanish.
  have unit : IsUnit (S.solutionPoint Y.stage (.inr none)) :=
    (Y.isUnit_t.ringInverse.pow _).mul Y.isUnit_numerator
  have numerator : padicEval 𝕜 n (S.solutionPoint Y.stage) ζ ≠ 0 :=
    (Y.padicEval_genericCoord ..).trans_ne ((unit.map _).map _).ne_zero
  -- The coordinate `X_u` has the value one, and so has its power `υ`.
  have multiplier : padicEval 𝕜 n (S.solutionPoint Y.stage) υ = 1 := by
    simp [padicEval_toJetRing, S.solutionPoint_copy_u Y.isUnit_t]
  -- The form `δ` is a power of that of `d'`. So no factor of `η = ζ⁶ δ³ υ` vanishes.
  simp [numerator, multiplier, Y.padicEval_toJetRing_ne_zero]

/-- **Cancelling the denominator in high powers.** Let `e ≥ m + a` be so large that the `e`-th power
of the integral closure of `𝔴 i = 𝔳 i + (T̄ δ⁴)` lies in `𝔴 i ^ (m + a)`. Modulo `𝔳 i ^ m`,
each member of `(η 𝔳 (i + 1)) ^ e` is `(T̄ δ⁴) ^ a w`,
where `w` is a multiple of `ζ ^ (6 e)`, and of `υ ^ e` modulo `𝔳 i ^ m`. Such a `w` falls under
Liouville's inequality: `ζ` has a large numerator and `υ` no denominator. The simplest case: if
`υ f = T̄ δ P` and `ζ = υ + δ`, then `ζ² υ f = T̄ δ w` for `w = ζ² P`, a multiple of `υ`. -/
theorem exists_eq_pow_mul_add_of_mem_pow {m a e : ℕ} (le : m + a ≤ e)
    (large : (𝔴 i).integralClosure ^ e ≤ 𝔴 i ^ (m + a)) {z}
    (mem : z ∈ (span {Y.clearingFactor} * 𝔳 (i + 1)) ^ e) :
    ∃ w ∈ span {ζ ^ (6 * e)} ⊓ (span {υ ^ e} ⊔ 𝔳 i ^ m), ∃ x ∈ 𝔳 i ^ m,
      z = (T̄ * δ ^ 4) ^ a * w + x := by
  -- Write `z = ζ ^ (6 e) g` with `g ∈ Q ^ e`. The members of `Q` are multiples of `υ`.
  let Q := span {δ ^ 3 * υ} * 𝔳 (i + 1)
  have split : span {Y.clearingFactor} * 𝔳 (i + 1) = span {ζ ^ 6} * Q := by
    rw [← mul_assoc, span_singleton_mul_span_singleton]
  obtain ⟨g, hg, rfl⟩ : ∃ g ∈ Q ^ e, (ζ ^ 6) ^ e * g = z := by
    rwa [split, mul_pow, span_singleton_pow, mem_span_singleton_mul] at mem
  have Q_le : Q ≤ span {υ} :=
    mul_le_left.trans (span_singleton_le_span_singleton.2 (dvd_mul_left ..))
  have multiple : g ∈ span {υ ^ e} := span_singleton_pow υ e ▸ pow_right_mono Q_le e hg
  -- The generators `δ³ υ f` of `Q` are integral over `𝔳 i + (T̄ δ⁴)`, so `g = w (T̄ δ⁴) ^ a + x`.
  have integral : Q ≤ (𝔴 i).integralClosure := by
    simp only [Q, clearedIdeal, span_mul_span, Set.singleton_mul, span_le]
    rintro _ ⟨f, ⟨-, hf⟩, rfl⟩
    exact hf
  have binomial := calc Q ^ e
    _ ≤ 𝔴 i ^ (m + a) := (pow_right_mono integral e).trans large
    _ ≤ span {(T̄ * δ ^ 4) ^ a} ⊔ 𝔳 i ^ m := by
        grw [sup_pow_add_le_pow_sup_pow, span_singleton_pow, sup_comm]
  obtain ⟨w, x, hx, rfl⟩ := mem_span_singleton_sup.1 (binomial hg)
  -- So `J` holds `(T̄ δ⁴) ^ a w = g - x` and its multiple `δ ^ (5 a) w`. Apply Euclid's lemma.
  let J := span {υ ^ e} ⊔ 𝔳 i ^ m
  have factor : (T̄ * δ ^ 4) ^ a * w ∈ J := by
    simpa [mul_comm w] using Submodule.sub_mem_sup multiple hx
  have dvd : T̄ * δ ^ 4 ∣ δ ^ 5 := by grw [Y.toJetRing_X_dvd, ← pow_succ']
  have denominator : δ ^ (5 * a) * w ∈ J := mem_of_dvd _ (by grw [dvd, ← pow_mul]) factor
  have error : (ζ - (υ + δ)) ^ m ∈ J := mem_sup_right (pow_mem_pow Y.numeratorForm_sub_mem m)
  have euclid : ζ ^ (6 * e) * w ∈ J := pow_mul_mem_of_sub_pow_mem (by lia)
    (mem_sup_left (mem_span_singleton_self _)) denominator error
  exact ⟨_, ⟨mem_span_singleton.2 (dvd_mul_right ..), euclid⟩,
    ζ ^ (6 * e) * x, mul_mem_left _ _ hx, by ring⟩

/-! ### Tubes -/

/-- The valuations of the local ring that are at most one on jet polynomials and at most `|δ| ^ 3`
on `𝔳 i`. They form a tube around the zeros of `𝔳 i`, as in rigid geometry, which is thin where
the denominator `δ` is small. The exponent `3` makes the fractions `f / δ`, `f ∈ 𝔳 i`, and the
relations decay. With a bound for the point (`Tube.boundedValuation`), the tubes are the sets `T i`
of the vanishing chain. -/
structure Tube (i : ℕ) where
  /-- The valuation. -/
  v : Valuation Y.JetLocalization ℝ≥0
  le_one (f) : v (φ f) ≤ 1
  le_pow {f} : f ∈ 𝔳 i → v (φ f) ≤ v (φ δ) ^ 3

/-- **Integral dependence of the numerators.** Let `f` be a form of degree `β` with `|υ f| ≤ |T̄ δ|`
on the tube `i`: there `υ G`, for the fraction `G = f / δ`, is bounded like `T̄` times a form of
degree `β - 1`. Then `δ³ υ f` is integral over `𝔳 i + (T̄ δ⁴)`, so `f ∈ 𝔳 (i + 1)`. -/
theorem mem_clearedIdeal_succ {f} (hf : f ∈ 𝒜 β)
    (cleared : ∀ w : Y.Tube i, w.v (φ (υ * f)) ≤ w.v (φ (T̄ * δ))) : f ∈ 𝔳 (i + 1) := by
  -- By the valuative criterion it is enough to bound `δ³ υ f` by a member of the ideal at each `v`
  -- that is at most one on jet polynomials.
  refine subset_span
    ⟨hf, mem_integralClosure_of_forall_valuation Y.JetLocalization fun v integral ↦ ?_⟩
  rw [mul_assoc, map_mul, map_mul]
  by_cases! small : ∀ a ∈ 𝔳 i, v (φ a) ≤ v (φ δ) ^ 3
  · -- In the tube `T̄ δ⁴` is a bound.
    use T̄ * δ ^ 4, mem_sup_right (mem_span_singleton_self _)
    calc _ ≤ v (φ (δ ^ 3)) * v (φ (T̄ * δ)) := by grw [cleared ⟨v, integral, small _⟩]
      _ = _ := by rw [← map_mul, ← map_mul, mul_left_comm, ← pow_succ]
  · -- Outside it some `a ∈ 𝔳 i` is larger than `δ³`.
    obtain ⟨a, ha, large⟩ := small
    use a, mem_sup_left ha
    grw [integral (υ * f), mul_one, map_pow, map_pow, large]

namespace Tube

variable {Y} (w : Y.Tube i)

/-- In a tube, polynomials in `T` and `X` are integral. -/
theorem wittSizeLE_zero (f) : w.v.WittSizeLE 𝕜 n 0 (eval₂ κ 𝐱 f) := fun _ _ ↦ by
  simpa [mem_ball, eval₂_homogeneousVar] using w.le_one _

theorem apply_projCoord_ne_zero : w.v ((𝐝).coeff 0) ≠ 0 :=
  ((Y.isUnit_projCoord.map WittVector.constantCoeff).map w.v).ne_zero

/-- The number `h = -k log v(𝐝₀)`, for the valuation `v` of the member `w` of the tube and the
first component `𝐝₀` of the common denominator `𝐝`. Division by `𝐝` raises the logarithmic size of
a Witt vector by at most `h`, as its length `n` is at most `k` (`wittSizeLE_of_pow_mul`). -/
abbrev divisionCost : ℝ := k * -Real.log (w.v ((𝐝).coeff 0))

local notation "𝗁" => divisionCost w

theorem divisionCost_nonneg : 0 ≤ 𝗁 := mul_nonneg k.cast_nonneg <| neg_nonneg.2 <|
  log_le_of_mem_ball w.apply_projCoord_ne_zero ((w.wittSizeLE_zero _).coeff_zero_mem S.depth_pos)

/-- Division by `𝐝 ^ e` raises the size by at most `m h` if `e + n - 1 ≤ m k`. -/
theorem wittSizeLE_of_pow_mul {e m : ℕ} (le : e + (n - 1) ≤ m * k) {c z}
    (size : w.v.WittSizeLE 𝕜 n c (𝐝 ^ e * z)) : w.v.WittSizeLE 𝕜 n (c + m * 𝗁) z := by
  -- Divide with the loss `l = m k - e ≥ n - 1`.
  obtain ⟨l, eq⟩ := exists_add_of_le (le_of_add_le_left le)
  have divided : w.v.WittSizeLE 𝕜 n (c + l * 0 - (e + l) * Real.log (w.v ((𝐝).coeff 0))) z :=
    (w.wittSizeLE_zero _).of_pow_mul (by lia) w.apply_projCoord_ne_zero size
  rw [show (e + l : ℝ) = m * k from mod_cast eq.symm] at divided
  exact divided.mono (by linarith)

/-- The valuation of `w` together with the bound `h = divisionCost w` for the size of the universal
point. The bound holds as the entries are integral vectors divided by `𝐝`. -/
def boundedValuation : BoundedValuation n Y.universalPoint where
  v := w.v
  bound := .mk 𝗁 w.divisionCost_nonneg
  le o := by
    have numerator : w.v.WittSizeLE 𝕜 n 0 (𝐝 ^ 1 * Y.universalPoint o) := by
      simpa only [pow_one, eval₂_projCoord_some, mul_comm] using
        w.wittSizeLE_zero (D.projCoord (some o))
    simpa using w.wittSizeLE_of_pow_mul (m := 1) (by lia [S.depth_pos, S.mul_n_le]) numerator

/-- The denominator `δ` decays to the order `k` exactly. -/
theorem apply_denominatorForm : w.v (φ δ) = Real.exp (-(k * 𝗁) * q) := by
  -- `δ` is the `k² q`-th power of the zeroth Witt coordinate of `𝐝`, which has size `exp (-𝗁 / k)`.
  rw [algebraMap_denominatorForm, ← pow_mul, map_pow, NNReal.coe_pow,
    ← Real.exp_log (NNReal.coe_pos.2 w.apply_projCoord_ne_zero.pos), ← Real.exp_nat_mul]
  push_cast [divisionCost]
  ring_nf

/-- The fractions `f / δ` with `f ∈ 𝔳 i` decay to the order `k` in the tube. -/
theorem mem_decayGE {f G} (mem : f ∈ 𝔳 i) (eq : φ f = φ δ * G) :
    G ∈ w.boundedValuation.decayGE k := by
  have pos : 0 < w.v (φ δ) := (Y.isUnit_denominatorForm.map w.v).ne_zero.pos
  have le := calc w.v (φ δ) * w.v G
    _ ≤ w.v (φ δ) ^ 3 := by grw [← map_mul, ← eq, w.le_pow mem]
    _ ≤ w.v (φ δ) * w.v (φ δ) := by grw [pow_three', mul_le_of_le_one_right' (w.le_one δ)]
  exact (NNReal.coe_le_coe.2 (le_of_mul_le_mul_left le pos)).trans_eq w.apply_denominatorForm

/-- The universal point nearly solves the relations: in a tube the `j`-th Witt coordinate of the
value of `D.relation l` has `log v ≤ -k h p ^ j` for `j < n`. -/
theorem wittSizeLE_relation (l) :
    w.v.WittSizeLE 𝕜 n (-(k * 𝗁)) (eval₂ κ Y.universalPoint (D.relation l)) := by
  -- The errors along both graphs have size at most `-3 k h`.
  have error (b) : w.v.WittSizeLE 𝕜 n (3 * -(k * 𝗁)) (φ𝒲 (Y.graphError b 0 (.inr l))) := by
    refine wittSizeLE_iff_coeff_pow_mem_ball.2 fun j hj ↦ ?_
    grw [WittVector.map_coeff, ← map_pow, mem_ball, w.le_pow (Y.graphError_pow_mem b l hj),
      NNReal.coe_pow, apply_denominatorForm, ← Real.exp_nat_mul, mul_assoc, Nat.cast_ofNat]
  -- Their difference is `𝐝 ^ k² ρ`, and the division costs at most `2 k h`.
  set ρ := eval₂ κ Y.universalPoint (D.relation l)
  have difference : φ𝒲 (Y.graphError false 0 (.inr l)) - φ𝒲 (Y.graphError true 0 (.inr l)) =
      𝐝 ^ k ^ 2 * ρ := by
    rw [← S.eval₂_graph_true Y.eval₂_projCoord_some, eval₂_homogeneousVar]
    simp [graph]
  have size : w.v.WittSizeLE 𝕜 n (3 * -(k * 𝗁) + (2 * k : ℕ) * 𝗁) ρ :=
    w.wittSizeLE_of_pow_mul (by lia [S.mul_n_le, Nat.le_self_pow two_ne_zero k])
      (difference ▸ (error false).sub (error true))
  exact size.mono (by push_cast; linarith)

/-- At a valuation of a tube let `ȳ_u ^ k G` be bounded like a polynomial of weight `k - 1` in the
fractions `y_l = X_l / T ^ c_l`, each counted with the weight `c_l + n`, which is the condition
`ClearsPoles` for `D.atlas`. Then
`|υ G| ≤ |T̄|`; so `|υ f| ≤ |T̄ δ|` if `G = f / δ`. -/
theorem apply_mul_le_of_clearsPoles {f G} (eq : φ f = φ δ * G) (clears :
    (D.atlas.chartFamily ()).ClearsPoles n k Y.prime.toWittVector Y.universalPoint w.v G) :
    w.v (φ (υ * f)) ≤ w.v (φ (T̄ * δ)) := by
  -- The vector `T` is a denominator of the `y_l`, and it has size at most zero like the numerators
  -- `X_l = T ^ c_l y_l`.
  have size (o) : w.v.WittSizeLE 𝕜 n 0 (𝐱 o) := by simpa using w.wittSizeLE_zero (X o)
  let y := Y.universalPoint ∘ .inl ∘ .inl
  have numerators (l) : w.v.WittSizeLE 𝕜 n 0 (𝐱 none ^ D.denomExponent l * y l) :=
    Y.homogeneousVar_some l ▸ size (some l)
  -- Let `k = e + 1`. For `r = 0` the hypothesis bounds `a = ȳ_u ^ k G` like a polynomial of weight
  -- `e` in the `y_l`, which are the coordinates of the one chart.
  obtain ⟨e, e_eq⟩ : ∃ e : ℕ, k = e + 1 := Nat.exists_eq_add_one.2 D.k_pos
  let a := ghostComponent (n - 1) (y D.u ^ k) * G
  have bounded (α) (hα : α ≥ 0) :
      (∀ l, w.v.WittSizeLE 𝕜 n ((D.denomExponent l + n) * α) (y l)) →
        a ∈ w.v.ball 𝕜 (e * α * q) := by
    simpa [a, y, e_eq, mul_comm α] using clears () α hα 0 le_rfl
  -- Clear the denominator `T`, of size `c = 0`, with the offsets `τ = γ = 0`. The bound
  -- `(γ + e c) q` is zero, so `T̄ ^ e a` is integral.
  let T := ghostComponent (n - 1) (𝐱 none)
  have cleared : T ^ e * a ∈ w.v.ball 𝕜 ((0 + e * 0) * q) := by
    apply (size none).mem_ball_of_clear_denominator (τ := 0) S.depth_pos
    case he => lia [S.mul_n_le, S.depth_pos]
    case hz => simpa using numerators
    case ha => simpa using bounded
  have integral : w.v (T ^ e * a) ≤ 1 := by simpa [mem_ball, -map_mul] using cleared
  -- As `U = X̄_u = T̄ ȳ_u` and `f = δ G`, the product `U ^ k f` has the further factor `T̄ δ`.
  let U := Y.toJetRing (X (some D.u))
  have U_eq : φ U = T * ghostComponent (n - 1) (y D.u) := by
    simp [U, T, y, algebraMap_toJetRing, homogeneousVar_some, D.denomExponent_u]
  have product_eq : φ (U ^ k * f) = φ (T̄ * δ) * (T ^ e * a) := by
    rw [map_mul, map_mul, eq, algebraMap_toJetRing, eval₂_X]
    simp only [a, map_pow, U_eq, e_eq]
    ring
  -- Finally `υ = U ^ β`, where `β ≥ k` and `|U| ≤ 1`.
  calc w.v (φ (U ^ β * f))
    _ ≤ w.v (φ (U ^ k * f)) := by
      simp only [map_mul, map_pow]
      grw [pow_le_pow_of_le_one zero_le (w.le_one U) D.le_formDegree]
    _ ≤ w.v (φ (T̄ * δ)) := by grw [product_eq, map_mul w.v, integral, mul_one]

end Tube

/-! ### The vanishing chain -/

/-- **Reduction to forms.** Let the members of `𝔳 s` (`clearedIdeal`, for the number `s` of rounds)
vanish at the solution point modulo `p`, and let `N < p`. Then there is a vanishing chain at a prime
above `N` (`HasVanishingChain N`): sets `T i` of valuations, on which the relations are small, such
that a function of degree at most `k` whose poles are cleared on `T i` (`ClearsPoles`) decays on
`T (i + 1)`, and all such functions for `i < s` have a common zero. -/
theorem hasVanishingChain_of_eval_eq_zero (zero : 𝔳 s ≤ Y.pointIdeal) {N : ℕ}
    (hN : N < Y.prime.p) : D.HasVanishingChain N := by
  -- Build the chain at `p` itself, on the local ring at the solution point.
  -- The value `π` at the point extends to fractions, and `T i` is the tube around `𝔳 i`.
  let z := S.solutionPoint Y.stage
  have unit (f : Y.pointIdeal.primeCompl) : IsUnit (padicEval _ _ z f.1) := Ne.isUnit f.2
  let π : Y.JetLocalization →ₐ[𝕜] 𝕜 := IsLocalization.liftAlgHom unit
  have π_eq (f) : π (φ f) = padicEval _ _ z f := IsLocalization.lift_eq unit f
  let T (i) := Set.range (Tube.boundedValuation : Y.Tube i → _)
  have cleared (i G) (hG : G ∈ valuesDegreeLE n k Y.universalPoint) (clears : ∀ w ∈ T i,
      (D.atlas.chartFamily ()).ClearsPoles n k Y.prime.toWittVector Y.universalPoint w.v G) :
      (∀ w ∈ T (i + 1), G ∈ w.decayGE k) ∧ (i < s → π G = 0) := by
    -- A function cleared on `T i` is `f / δ` with `f ∈ 𝔳 (i + 1)`.
    obtain ⟨f, hf, eq : φ f = φ δ * G⟩ := Y.exists_form_eq_pow_mul hG
    have mem : f ∈ 𝔳 (i + 1) :=
      Y.mem_clearedIdeal_succ hf fun w ↦ w.apply_mul_le_of_clearsPoles eq (clears _ ⟨w, rfl⟩)
    constructor
    · -- So it decays on the next tube.
      rintro _ ⟨w, rfl⟩
      exact w.mem_decayGE mem eq
    · -- For `i < s` the form `f` lies in `𝔳 s`, so `π δ * π G = 0`, and `δ` is a unit.
      intro lt
      have mem_point : f ∈ Y.pointIdeal := zero (Y.monotone_clearedIdeal lt mem)
      have vanish : π (φ δ) * π G = 0 := by rwa [← map_mul, ← eq, π_eq]
      exact (Y.isUnit_denominatorForm.map π).mul_right_eq_zero.1 vanish
  let 𝒯 : D.atlas.VanishingChain n s k :=
    { p := Y.prime.p
      S := Y.JetLocalization
      σ := Y.prime.toWittVector
      x := Y.universalPoint
      isPoint := Y.isPoint
      T
      π
      cleared _ := cleared }
  exact ⟨𝒯, hN, fun l _ ↦ Set.forall_mem_range.2 (·.wittSizeLE_relation l)⟩

end SolutionAtPrime

end WittVanishing.PolynomialSystem

