import New.ModP.SpectralMeasure.Main
import New.ModP.SpectralMeasure.OsculatingCurve
import New.ModP.DigitProfile.DigitWeight
import New.ModP.NearlyUniform.Extension
import New.Lift.FiltrationCone.CenteredPoints

/-!
# Digit filtrations of random integers that need not be uniform

This folder, in step 6 (Lift) of the overview, attaches to a fixed random vector `V` of integers of
a number field `F`, with weights on its digits, a point of the filtration cone `A`. The digits are
read modulo `P ^ k`, for a prime `P` of degree one that tends to infinity. There `V` is far from
uniform, while the part `ModP` weighs digits of uniform residues only. Read `DigitFiltration` (this
file: the limit `τ a V` modulo large primes), `Basic` (the main file: the digit point `ζ a V`, its
nearest lift to `F`), `ParabolicDegree` (digit points of Taylor coefficients as weights on `ℙ¹`),
`Sheets` (ring elements with their conjugates), `SmallIntegers` (large boxes act as uniform
residues), and `Periods`, `DigitPoint.Frobenius` (the setting at one fixed prime `p`). The letters
of the part are listed in `FullNorm.Main`.

*What to keep.* No expansion of `V` is taken. The weights `b` are functions of a digit `j` and a
real `μ > 0`, and they give points `ζ b V` of `A`. If `V` has *full norm* for `a`, as when `a` is a
sum of `r` periods `(t, p t]` and `V` in `ℤ` is uniform modulo `p ^ r`, then `b ↦ ζ b V` is
additive and
isometric on `b ≤ a`, like the integral of `b` against a white noise of intensity `dμ / μ` on each
digit. The weight one on `n` digits over `(t, p t]` gives `𝓘(V)` for `V` uniform on `[0, p ^ n)`,
and for any `V` in `ℤ` with a uniform residue it reduces at a prime over `p` like `𝓘(V mod p ^ n)`.
On `ℙ¹` a digit at `μ` costs the degree `μ` (fact 3). Steps 7 and 8 of the overview calculate with
these rules, listed with their names in the head of `FullNorm.Main`; a first reading may take them
as axioms and skip the construction that follows.

*Digits.* For `E` uniform in `ℤ / P ^ k` the digit `j` is what `E mod P ^ (j + 1)` adds to
`E mod P ^ j`, an entropy `log P`. The spectral measure (`SpectralMeasure`) cuts this entropy into
parts of any real size, indexed by `μ > 0` in an interval of ratio `P` with the measure `dμ / μ`.
The digit filtration `x = ζ_P(a)`, the `ζ(a)` of `ModP` for the prime `P`, gives the digit `j` of
the coordinate `i` the weight `a i j μ`. It is never computed. `Lift` chiefly uses three facts.
1. Inner products are `⟨a, b⟩ = ∑ ∫ a b dμ / μ` (`profileInner`, `eventually_inner_sum_eq`), and the
   weight one everywhere gives the information point `𝓘(E)`.
2. Heavier weights determine lighter ones, also along linear maps (`digitFiltrationModP_leAlong`).
3. For independent uniform `E`, `D` the filtrations that weigh the digit `0` of `E + s D` by `a`,
   `s ∈ 𝔽_P`, are up to scaling fibres of one limit of filtrations by subbundles on `ℙ¹`. Its part
   at `μ` acts like a line subbundle `𝒪(-μ)`, counted as degree `μ`, that meets the line at each `s`
   to the order `μ`; so a parabolic weight `t` gains `min t μ` on it (`degree_orbitHNFiltration_le`,
   `le_inner_taylorFlag_fibre_hnFiltration`).

Fact 3 is all that `μ` means. Its finite case: in `𝒪²` over `𝔽̄_P` let the line of `(1, s)` play
`E + s D`. For a power `m` of `P` the subbundle spanned by `(1, T ^ m)` is `𝒪(-m)`, with a quotient
of degree `m` (the sign that `degree` takes), and `T ^ m - s = (T - s) ^ m`. Other values of `μ`
have no finite model; the docstring of `SpectralMeasure` says why they occur, with the measure
`dμ / μ`. Degrees are counted in the unit `h = k!` of the cone: `m = h μ`. At a fixed prime `p`
pull-back by Frobenius takes `μ` to `p μ`; this is how `p` acts in the terms `∫ f(p μ) f(μ) dμ` of
step 7.

*Digits of a small `V`.* The limit `τ a V` compares `E + V` with `E` (`limitDigitFiltration`). For
the weight one on the whole digits up to `j` this records the values `χ(V)` of the characters `χ` of
`ℤ / P ^ (j + 1)`, that is, all of `V` once `P` is large. The weight one on the digit `0` for
`μ ∈ (l, 3 l]` only is no set of characters, as `ℤ / P` has no proper subgroup but zero. It is an
`Indicator` (`ModP.Family.Indicator`) of dimension `log 3` out of `log P`, so it can hold at most
the entropy `log 3` of `V`.

*Smallest case: this weight `a`.* If `V mod 3` is uniform, `‖τ a V‖² = log 3` (`HasFullNorm`). For
`V` uniform on `{0, 1, 2}` this forces `τ a V` to be the reduction of `𝓘(V)`, of the same norm. For
`V` uniform on `{0, …, 5}`, of entropy `log 6`, the lift `ζ a V` holds `log 3` of it; at a prime
over `3` it reduces like `𝓘(V mod 3)`, and the lift for `μ ∈ (l, 2 l]` reduces at a prime over `2`
like `𝓘(V mod 2)`. Why the prime is the ratio of the interval: lift fact 3 to `F`, for a large
independent `Y`, and put `l 𝓘(V + s Y)` at `s = 0, 1, 2` and `3 l 𝓘(Y)` at `∞`, like the zeros and
the pole of `T ^ 3 - T`. At `μ` the parabolic degree is `3 min l μ + min (3 l) μ - μ ≤ 3 l`, with
equality exactly for `l ≤ μ ≤ 3 l`. So the count has no slack, and modulo `3` no point may lose
anything. There all `s ≡ 0` fall on one point, whose fibre is then seen in full by each of these
`V + s Y`, hence by what they share, `V mod 3`. The head of `Residue.Main` has the steps.

Main results, for weights of compact support and `V` on finitely many sites: the *absorption bound*
`⟨b, a⟩ ≤ ⟪τ b V, ξ⟫ + ε ‖a‖`, where `‖b‖ ^ 2 ≤ ‖τ b V‖ ^ 2 + ε ^ 2`, if `ξ` absorbs `V` in `a`
(`AbsorbsTranslation.profileInner_le_inner`); and if `‖τ a V‖ = ‖a‖` (*full norm*), then `b ↦ τ b V`
is isometric and additive on `b ≤ a` (`HasFullNorm.inner_limitDigitFiltration`,
`limitDigitFiltration_add`).

## Glossary

* `∔`, *site*, *local permutation*, *depends only on*, *centered*, *stage*: see
  `FiltrationCone.Defs`. The *pattern* on a finite set `I` of sites (`pattern I`) is the tuple of
  the symbols there, a uniform variable.
* *family* (`CenteredFamily`): a map `E ↦ x E` from uniform variables to centered points.
* *absorbs*: `y` absorbs `V` in `x` if `x (E + V) ∔ y = x E ∔ y` for independent uniform `E`, as if
  `y` determined the digits of `V` that `x` weighs (`LeAlong`; for limits `AbsorbsTranslation`).
* *digit profile* (`DigitProfile`): weights `a₀ ≥ a₁ ≥ ⋯ ≥ 0` of digits, functions of `μ`; its
  *mass* is `∑ ∫ a dμ / μ`. A *window* is an interval `(lo, hi]` of `μ`, or the weight one on the
  digits below `j` over it (`window`).
* *digit point* `ζ a V` (`digitPoint`): the nearest lift of `τ a V`; no zeta function is meant, and
  this `τ` is not the Galois element of `New.Zeta`.
* *local degree condition* (`IsLocalDegreeCondition`): a point with a lower bound, modulo large
  primes, for its local parabolic degree against the filtration by Taylor coefficients.
* *sheets* (`SplittingHoms`): the indices of ring maps to `𝓞 F`, such as the Galois conjugates.
* *period*: a window `(t, p t]` of ratio the fixed prime `p`, of measure `log p`.
-/

open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile Filter Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ κ' α β : Type}
  [Fintype κ] [Fintype κ'] {a b c : κ → DigitProfile}
  {d : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F} {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ' → 𝓞 F}
  {Z : SampleSpace → β} {ϱ ε : ℝ≥0} {ξ ξ' : A.LimitFiltrationModP} {Θ : Type} [Finite Θ]
  [Nonempty Θ] {u : Θ → κ → 𝓞 F} {W : SampleSpace → Θ}

local notation "𝒰" => FiltrationCone.stageUltrafilter F

namespace FiltrationCone

/-! ### Digit filtrations at a stage -/

section Stage

/-- Reduction of vectors of integers of `F` modulo `P ^ k.1`, coordinate by coordinate. At the stage
`k` the exponent is `k.1`, and the prime `k.2` of degree one over the large prime `P = k.2.p` gives
the map `𝓞 F → ℤ_P → ℤ / P ^ k.1`. -/
abbrev Stage.residue (k : Stage F) : (κ → 𝓞 F) →+* κ → ZMod (k.2.p ^ k.1) :=
  (k.2.toZModPow k.1).compLeft κ

variable (A) (k : Stage F)

/-- A choice, made once for each exponent `k.1` and prime `k.2` over `P`, of a spectral measure
(`SpectralMeasure`) for the reduction of `A` at `k.2`, with the unit `h = (k.1)!`. It cuts the
filtration of a uniform residue into parts indexed by a base-`P` digit and a real
`μ ∈ (1 / h, P / h]`. These intervals exhaust `(0, ∞)`. -/
def spectralMeasure : SpectralMeasure (A.fibre k.2.ideal) k.1.factorial :=
  (exists_spectralMeasure ..).some

/-- The *digit filtration* `x = ζ_P(a)` modulo the prime of the stage `k`: the map `E ↦ x E` from
uniform random vectors of residues modulo `P ^ k.1` to filtrations over `𝔽̄_P` that gives the
base-`P` digit `j` of the coordinate `E i` the weight `a i j μ` at `μ`. The filtrations of the
coordinates (`SpectralMeasure.filtration`) are added by `∔`. For compact supports, inner products of
digit filtrations are the `L²(dμ / μ)` products of the weights at almost all stages
(`eventually_inner_sum_eq`). Example: the weight one on one digit for `μ ∈ (t, 3 t]` gives the
squared norm `log 3`. -/
abbrev digitFiltrationModP (a : κ → DigitProfile) :
    CenteredFamily (A.fibre k.2.ideal).M.Filtration (κ → ZMod (k.2.p ^ k.1)) :=
  (A.spectralMeasure k).piFiltration k.1 a

open scoped Classical

variable (T) in
/-- The linear map on residues whose matrix is the reduction of the matrix of `T`. -/
def Stage.linearMap : (κ → ZMod (k.2.p ^ k.1)) →+ κ' → ZMod (k.2.p ^ k.1) :=
  (T.toMatrix'.map (k.2.toZModPow k.1)).toLin'.toAddMonoidHom

omit [Fintype κ'] in
/-- Reduction modulo `P ^ k.1` commutes with a linear map `T`. -/
theorem residue_comp (V : α → κ → 𝓞 F) : k.residue ∘ T ∘ V = k.linearMap T ∘ k.residue ∘ V :=
  funext₂ fun o i => by simpa using! (k.2.toZModPow k.1).map_mulVec T.toMatrix' (V o) i

omit [Fintype κ'] in
/-- The map of a matrix acts on residues by the reduced matrix. -/
theorem linearMap_toLin' [DecidableEq κ] (M : Matrix κ' κ (𝓞 F)) :
    ⇑(k.linearMap M.toLin') = (M.map (k.2.toZModPow k.1)).mulVec := by
  ext
  simp [Stage.linearMap, Matrix.mulVec, dotProduct, Pi.single_apply]

omit [Fintype κ'] in
/-- Selecting coordinates of integers selects coordinates of residues. -/
theorem linearMap_funLeft (e : κ' → κ) : ⇑(k.linearMap (.funLeft _ _ e)) = (· ∘ e) := by
  ext
  simp [Stage.linearMap, Matrix.mulVec, dotProduct, Pi.single_apply]

/-- Let the coordinate `i` of `T` involve only coordinates `j` with `d i ≤ a j`, and let `x`, `y` be
the digit filtrations of `d`, `a`. Then `x (E + T D) ∔ y D = x E ∔ y D` for independent uniform `E`,
`D`. -/
theorem digitFiltrationModP_leAlong (graded : DependsOnHeavier T d a) :
    (A.digitFiltrationModP k d).LeAlong (k.linearMap T) (A.digitFiltrationModP k a) := by
  refine SpectralMeasure.piFiltration_leAlong _ fun i j ne => graded i j ?_
  rw [LinearMap.toMatrix'_toLin'] at ne
  exact ne_zero_of_map (f := k.2.toZModPow k.1) ne

end Stage

variable (F) in
/-- The exponent `k.1`, the number of digits of the residues, is at least `n` at almost all stages.
-/
theorem eventually_le_depth (n : ℕ) : ∀ᶠ k : Stage F in 𝒰, n ≤ k.1 :=
  tendsto_fst_stageUltrafilter.eventually (Nat.hyperfilter_le_atTop (eventually_ge_atTop n))

/-- A linear map of nonzero determinant is onto on the residues at almost all stages. -/
theorem eventually_surjective_linearMap {g : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (det : g.det ≠ 0) :
    ∀ᶠ k : Stage F in 𝒰, Surjective (k.linearMap g) := by
  classical
  filter_upwards [eventually_isUnit det] with k unit
  have invertible : IsUnit (g.toMatrix'.map (k.2.toZModPow k.1)).det := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, LinearMap.det_toMatrix']
    exact unit.map (PadicInt.toZModPow k.1)
  exact Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 invertible)

variable (A)

omit [Fintype κ] in
/-- Weights that vanish off finitely many digits and a compact set of parameters `μ > 0` vanish, for
almost all exponents `k.1` and primes `k.2` over `P`, off the digits below `k.1` and the interval
`(1 / h, P / h]`, `h = (k.1)!`. -/
theorem eventually_isInRange (ha : IsCompactlySupported a) :
    ∀ᶠ k : Stage F in 𝒰, ∀ i, SpectralMeasure.IsInRange k.2.p k.1.factorial k.1 (a i) := by
  obtain @⟨n, lo, hi, pos, inside⟩ := ha
  filter_upwards [eventually_le_depth F n, eventually_le_prime (·.factorial * hi),
    (tendsto_factorial_stageUltrafilter.atTop_mul_const pos).eventually_ge_atTop 1]
    with k deep le_p one_le i
  have scale_pos : (0 : ℝ) < k.1.factorial := mod_cast k.1.factorial_pos
  exact (inside i).mono deep ((div_le_iff₀' scale_pos).2 one_le) ((le_div_iff₀' scale_pos).2 le_p)

/-! ### The limit digit filtration -/

-- The family whose value at `W` is the projection of `x E ∔ x (E + u(W))`, for the digit
-- filtration `x` of `a`.
local notation "𝐞" k:max a:max u:max =>
  CenteredFamily.restrict (digitFiltrationModP A k a) (Stage.residue k ∘ u)

/-- For weights at most `ϱ` the values at `V = u(W)` and `V' = u'(W)` of the digit filtration at a
stage are within `2 ϱ √H(V - V')`, as a family of norm at most `ϱ √H(V - V')` absorbs `V - V'`. -/
theorem dist_restrict_apply_le (hW : Uniform W) (le : a ≤ ϱ • 1) (k : Stage F)
    (u u' : Θ → κ → 𝓞 F) :
    dist ((𝐞 k a u) W) ((𝐞 k a u') W) ≤ 2 * ϱ * √(entropy ((u - u') ∘ W)) := by
  obtain ⟨y, absorbs, short⟩ := CenteredFamily.exists_leAlong_norm_le
    ((A.spectralMeasure k).piFiltration_le_smul_one le) k.residue (u - u') hW
  rw [map_comp_sub] at absorbs
  calc _ ≤ 2 * ‖y‖ := (CenteredFamily.dist_apply ..).trans_le absorbs.dist_restrict_restrict_le
    _ ≤ _ := by grw [short, mul_assoc]

open Classical in
variable (a V) in
/-- **The limit digit filtration** `τ a V` of a fixed random vector `V` of integers. The digit
filtration `x` is defined only at uniform residues, and those of `V` need not be uniform. So write
`V = u(W)` as a function of a uniform `W` (a pattern) and take independent uniform residues `E`.
Both `E` and `E + V` are uniform, and the sum `x E ∔ x (E + V)` holds what `x` reads of the two: for
a character `χ` it knows `χ(E)` and `χ(E + V)`, that is, `χ(E)` and `χ(V)`. To remove `E`, take the
nearest point among those that depend only on `W`, as in a conditional expectation
(`CenteredFamily.restrict`). Toy case at one stage: if all weights are one, `x` is the information
point `𝓘`; for `V` a uniform residue `𝓘(E) ∔ 𝓘(E + V) = 𝓘(E, V) = 𝓘(E) ∔ 𝓘(V)`, which projects to
`𝓘(V)`. For constant `V` the projection is zero. Then `τ a V` is the ultralimit over the stages. It
is zero by definition if `V` depends on infinitely many sites. -/
def limitDigitFiltration : A.LimitFiltrationModP :=
  if h : DependsOnFinite V then ofFamily 𝒰 fun k => (𝐞 k a (V ∘ ofPattern h.choose)) (pattern _)
  else 0

variable (a u) in
/-- Write `V = u(W)` in any way with `W` uniform. The values at `V` of the digit filtrations of `a`
(the projections of `x E ∔ x (E + V)`), one for each stage, are bounded, and their limit is
`τ a V`. -/
theorem represents_limitDigitFiltration (hW : Uniform W) :
    Represents (fun k => (𝐞 k a u) W) (A.limitDigitFiltration a (u ∘ W)) where
  bounded := by
    -- The value at `V` is within `2 ϱ √H(V)` of the value at zero, which is zero.
    obtain ⟨ϱ, le⟩ := exists_le_smul_one a
    refine isBoundedUnder_of ⟨2 * ϱ * √(entropy (u ∘ W)), fun k => ?_⟩
    calc _ = dist ((𝐞 k a u) W) ((𝐞 k a 0) W) := by simp [norm_def]
      _ ≤ _ := by simpa using A.dist_restrict_apply_le hW le k u 0
  ofFamily_eq := by
    -- The definition writes `V` as a function of a pattern. At each stage the value does not depend
    -- on how `V` is written.
    have hV := hW.dependsOnFinite.comp u
    have same : u ∘ W = ((u ∘ W) ∘ ofPattern hV.choose) ∘ pattern _ :=
      (comp_ofPattern_comp_pattern hV.choose_spec).symm
    rw [limitDigitFiltration, dite_eq_left hV]
    congr with k : 1
    exact CenteredFamily.restrict_apply_eq hW (uniform_pattern _) congr(k.residue ∘ $same)

/-- Homogeneity in the weights: `τ (t a) V = t τ a V` for `t ≥ 0`. -/
theorem limitDigitFiltration_smul (t : ℝ≥0) :
    A.limitDigitFiltration (t • a) V = t • A.limitDigitFiltration a V := by
  by_cases hV : DependsOnFinite V
  · -- The identity holds at each stage, and both sides are limits over the stages.
    obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
    have stage (k) : 𝐞 k (t • a) u = t • 𝐞 k a u := by
      rw [CenteredFamily.smul_joinAlong, smul_zero, ← SpectralMeasure.piFiltration_smul]
    have limit (a) := A.represents_limitDigitFiltration a u (uniform_pattern I)
    exact (limit (t • a)).unique ((limit a).smul t) (by simp [stage])
  · simp [limitDigitFiltration, hV]

@[simp] theorem limitDigitFiltration_zero : A.limitDigitFiltration 0 V = 0 := by
  rw [← zero_smul ℝ≥0 (0 : κ → DigitProfile), limitDigitFiltration_smul, zero_smul]

/-- A local permutation `g` (a permutation of the sample space) takes `τ a V` to `τ a (V ∘ g⁻¹)`. -/
theorem smul_limitDigitFiltration (g : LocalPerm) :
    g • A.limitDigitFiltration a V = A.limitDigitFiltration a (g • V) := by
  by_cases hV : DependsOnFinite V
  · obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
    have hW := uniform_pattern I
    exact ((A.represents_limitDigitFiltration a u hW).group_smul g).unique
      (A.represents_limitDigitFiltration a u (hW.smul g))
      fun _ => CenteredFamily.smul_apply_eq_apply_smul _ g hW
  · have hgV : ¬DependsOnFinite (g • V) :=
      fun h => hV (by simpa only [inv_smul_smul] using h.smul g⁻¹)
    rw [limitDigitFiltration, limitDigitFiltration, dite_eq_right hV,
      dite_eq_right hgV, group_smul_zero]

/-- If at almost all stages the digit filtration of `d` at `T E` is that of `a` at `E`, for uniform
`E`, then `τ d (T V) = τ a V` for `V` on finitely many sites. -/
theorem limitDigitFiltration_linearMap (hV : DependsOnFinite V)
    (same : ∀ᶠ k in 𝒰, ∃ h, (A.digitFiltrationModP k d).comap (Stage.linearMap T k) h =
      A.digitFiltrationModP k a) :
    A.limitDigitFiltration d (T ∘ V) = A.limitDigitFiltration a V := by
  -- Write `V` as a function `u` of a uniform pattern. The families that represent the two limits
  -- agree at almost all stages, as reduction modulo `P ^ k.1` commutes with `T`.
  obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
  have hW := uniform_pattern I
  refine ((A.represents_limitDigitFiltration d (T ∘ u) hW).congr ?_).unique
    (A.represents_limitDigitFiltration a u hW) fun _ => rfl
  filter_upwards [same] with k ⟨_, eq⟩
  rw [← eq, CenteredFamily.restrict_comap, residue_comp]

/-- For local `V`, dropping coordinates of weight zero does not change the limit digit
filtration. -/
theorem limitDigitFiltration_comp (e : κ' ↪ κ) (hV : DependsOnFinite V)
    (zero : ∀ i ∉ Set.range e, a i = 0) :
    A.limitDigitFiltration (a ∘ e) (V · ∘ e) = A.limitDigitFiltration a V := by
  -- At each stage the filtration of `a` reads only the coordinates in the range of `e`.
  refine A.limitDigitFiltration_linearMap (T := .funLeft _ _ e) hV (.of_forall fun k => ?_)
  rw [linearMap_funLeft]
  exact ⟨_, (A.spectralMeasure k).piFiltration_comp_comap e zero⟩

variable (a V) in
/-- **Full norm.** The vector `V` has full norm for the weights `a` if the limit digit filtration
`τ a V` has the `L²` norm of `a`, the largest possible. Such a `V` acts like a uniform residue for
these weights, at all large primes at once. Example: a rational integer that is uniform modulo
`3 ^ n`, for weights on `n` digits and an interval `(l, 3 l]`
(`IsPeriodSum.hasFullNorm_hom`); the entropy `n log 3` of the residue is the measure of
this region for `dμ / μ`, and any prime may replace `3`. A constant `V` has `τ a V = 0`, so it has
full norm only if `‖a‖ = 0`. *Full norm up to* `ε` allows the loss `ε ^ 2` in the squared norm; it
measures how far `V` is from a uniform residue, and `ε` is the error of the absorption bound. -/
structure HasFullNorm (ε : ℝ≥0 := 0) : Prop where
  /-- The weights vanish off finitely many digits and an interval `(lo, hi]` with `lo > 0`. -/
  isCompactlySupported : IsCompactlySupported a
  /-- The vector depends on finitely many sites. -/
  dependsOnFinite : DependsOnFinite V
  /-- The limit digit filtration has the squared norm of the weights, up to `ε ^ 2`. -/
  le_norm_sq_add : profileInner a a ≤ ‖A.limitDigitFiltration a V‖ ^ 2 + ε ^ 2

/-- Let `Z` depend on finitely many sites, and let `info _ Z` be its information point, of squared
norm the entropy of `Z`. The reduction of this point of `A` is the limit of the information points
of `Z` modulo the primes. -/
theorem reduce_info (hZ : DependsOnFinite Z) :
    Represents (fun _ => info _ Z) (A.reduce (info _ Z)) := by
  -- All these points have the norm `r = √H(Z)`. The limit `τ` and its nearest lift `y` depend only
  -- on `Z`.
  obtain ⟨I, hI⟩ := id hZ
  let x : A.FiltrationsModP := fun _ => info _ Z
  let r := ‖info A Z‖
  have norm_eq (k) : ‖x k‖ = r :=
    (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ((norm_info_sq hZ).trans (norm_info_sq hZ).symm)
  let τ := ofFamily 𝒰 x
  have limit : Represents x τ := ⟨isBoundedUnder_of ⟨r, (norm_eq · |>.le)⟩, rfl⟩
  have short : ‖τ‖ ≤ r := le_of_tendsto' limit.tendsto_norm (norm_eq · |>.le)
  have embeds := A.isConeEmbedding_reduce
  let y := embeds.nearest τ
  have on_Z : DependsOnVar y Z := .nearest embeds reduce_smul fun g hg =>
    (limit.group_smul g).unique limit fun _ => dependsOnVar_info g hg
  -- Let the pattern on `I` determine `Z`. In each cone `𝓘(Z)` is the projection of the point
  -- `f = F(I)`, which is known to reduce. So `y` pairs fully with `𝓘(Z)`.
  let f : A := EntropyCone.point _ (.block 1 I)
  have stage (k) : ⟪EntropyCone.point _ (.block 1 I), x k⟫ = r ^ 2 := by
    simp only [← norm_eq k, x, info_eq_condProj hI, inner_condProj_self]
  have seen := calc r ^ 2
    _ ≤ ⟪A.reduce f, τ⟫ := ge_of_tendsto' ((reduce_point _).tendsto_inner limit) (stage · |>.ge)
    _ ≤ ⟪f, y⟫ := by grw [inner_comm, embeds.inner_le_inner_nearest, inner_comm]
    _ ≤ ⟪condProj Z f, y⟫ := on_Z.inner_le_inner_condProj ..
    _ = ⟪info A Z, y⟫ := by rw [info_eq_condProj hI]
  -- Hence `y = 𝓘(Z)`, and a projection that loses no norm does not move the point.
  have lift : info A Z = y :=
    eq_of_norm_le_of_sq_le_inner le_rfl ((embeds.norm_nearest_le τ).trans short) seen
  have long : ‖τ‖ ≤ ‖y‖ := lift ▸ short
  have unmoved : A.reduce y = τ := embeds.apply_nearest_of_norm_le long
  rwa [lift, unmoved]

/-- If `Z` is independent of `V`, the reduction of `ϱ • info _ Z` is orthogonal to `τ a V`. -/
theorem inner_limitDigitFiltration_info (indep : Independent Z V) :
    ⟪A.reduce (ϱ • info _ Z), A.limitDigitFiltration a V⟫ = 0 := by
  -- Write `Z = f E` and `V = u W` for a uniform pair. The inner product is a limit over the stages,
  -- where one point depends only on `Z` and the other only on `W`.
  obtain ⟨_, _, E, W, f, u, joint, rfl, rfl⟩ := indep
  obtain ⟨_, _⟩ := And.intro joint.snd.finite joint.snd.nonempty
  have apart : Independent (f ∘ E) W := joint.independent.comp_left f
  have stage (k) : ⟪info _ (f ∘ E), (𝐞 k a u) W⟫ = 0 :=
    apart.inner_eq_zero dependsOnVar_info (CenteredFamily.dependsOnVar _ joint.snd)
  have limit : ⟪A.reduce (info _ (f ∘ E)), A.limitDigitFiltration a (u ∘ W)⟫ = 0 := by
    simpa [stage, eq_comm] using
      (A.reduce_info apart.left).tendsto_inner (A.represents_limitDigitFiltration a u joint.snd)
  rw [A.isConeEmbedding_reduce.map_smul, CatZeroCone.inner_smul_left, limit, mul_zero]

section Compact

variable (ha : IsCompactlySupported a)
include ha

/-- If `a` has compact support, then at almost all stages the digit filtrations of `a` and `b` have
the inner product `profileInner a b`. -/
theorem eventually_inner_sum_eq (b : κ → DigitProfile) :
    ∀ᶠ k in 𝒰, ⟪A.digitFiltrationModP k a, A.digitFiltrationModP k b⟫ = profileInner a b :=
  (eventually_isInRange ha).mono fun _ => SpectralMeasure.inner_piFiltration_eq

/-- For `a` of compact support, at almost all stages the digit filtration of `a` has the norm
`‖a‖`. -/
theorem eventually_norm_sum_eq : ∀ᶠ k in 𝒰, ‖A.digitFiltrationModP k a‖ = profileNorm a :=
  (eventually_isInRange ha).mono fun _ => SpectralMeasure.norm_piFiltration_eq

/-- For `a` of compact support and `W` uniform, the losses in the squared norm from the digit
filtrations to the terms of `τ a (u W)` tend to `‖a‖ ^ 2 - ‖τ a (u W)‖ ^ 2`. -/
theorem tendsto_norm_sq_sub (hW : Uniform W) :
    Tendsto (fun k => ‖A.digitFiltrationModP k a‖ ^ 2 - ‖𝐞 k a u‖ ^ 2) 𝒰
      (𝓝 (profileInner a a - ‖A.limitDigitFiltration a (u ∘ W)‖ ^ 2)) := by
  refine (((A.represents_limitDigitFiltration a u hW).tendsto_norm.pow 2).const_sub _).congr' ?_
  filter_upwards [A.eventually_inner_sum_eq ha a] with k inner_eq
  rw [← inner_eq, inner_self, CenteredFamily.norm_apply]

/-- For weights of compact support, the limit digit filtration has norm at most `‖a‖`. -/
theorem norm_limitDigitFiltration_le : ‖A.limitDigitFiltration a V‖ ≤ profileNorm a := by
  by_cases hV : DependsOnFinite V
  · obtain ⟨I, u, rfl⟩ := hV.exists_eq_comp_pattern
    refine le_of_tendsto (A.represents_limitDigitFiltration a u (uniform_pattern I)).tendsto_norm
      ((A.eventually_norm_sum_eq ha).mono fun k norm_eq => ?_)
    grw [CenteredFamily.norm_apply, CenteredFamily.norm_restrict_le, norm_eq]
  · simp [limitDigitFiltration, hV]

/-- For weights of compact support, `‖τ a V‖ ^ 2 ≤ ‖a‖ ^ 2`. -/
theorem norm_limitDigitFiltration_sq_le : ‖A.limitDigitFiltration a V‖ ^ 2 ≤ profileInner a a := by
  grw [A.norm_limitDigitFiltration_le ha, profileNorm_sq]
  exact CatZeroCone.norm_nonneg _

end Compact

variable {A} in
/-- If `u W` has full norm up to `ε`, the roots of the losses in the squared norm at the stages have
a limit `δ ≤ ε`. -/
theorem HasFullNorm.exists_tendsto_sqrt_norm_sq_sub (h : A.HasFullNorm a (u ∘ W) ε)
    (hW : Uniform W) : ∃ δ ≤ (ε : ℝ),
      Tendsto (fun k => √(‖A.digitFiltrationModP k a‖ ^ 2 - ‖𝐞 k a u‖ ^ 2)) 𝒰 (𝓝 δ) :=
  ⟨_, Real.sqrt_le_iff.2 ⟨ε.2, sub_le_iff_le_add'.2 h.le_norm_sq_add⟩,
    (A.tendsto_norm_sq_sub h.isCompactlySupported hW).sqrt⟩

variable {A} in
/-- The absorption bound in a general form, for arbitrary families `m` on the residues: lower bounds
for inner products pass from uniform residues `E` to a vector `V = u(W)` of integers. Let `z k` be
families on the values of `W`. At almost all stages let `m` and `y = z k W` satisfy
`m (E + V) ∔ y = m E ∔ y` for independent `E` (`LeAlong`), `‖m‖ ≤ r` and `γ ≤ ⟪x E, m E⟫`, where `x`
is the digit filtration of `a`. If `V` has full norm up to `ε`, the limit `ξ` of the `y` has
`γ ≤ ⟪τ a V, ξ⟫ + ε r`. -/
theorem HasFullNorm.le_inner_limitDigitFiltration (h : A.HasFullNorm a V ε) (hW : Uniform W)
    (eq : u ∘ W = V) {z : ∀ _, CenteredFamily ..} {γ r : ℝ} (limit : Represents (z · W) ξ)
    (absorbs : ∀ᶠ k in 𝒰, ∃ m, LeAlong (k.residue ∘ u) m (z k) ∧
      γ ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧ ‖m‖ ≤ r) :
    γ ≤ ⟪A.limitDigitFiltration a V, ξ⟫ + ε * r := by
  -- The law holds at each stage, and both terms of the right side converge. In the limit the loss
  -- `δ` of norm is at most `ε`.
  subst eq
  obtain ⟨δ, δ_le, loss⟩ := h.exists_tendsto_sqrt_norm_sq_sub hW
  have r_nonneg : 0 ≤ r :=
    absorbs.exists.elim fun _ ⟨_, _, _, short⟩ => (CatZeroCone.norm_nonneg _).trans short
  have stage : ∀ᶠ k in 𝒰, γ ≤ ⟪(𝐞 k a u) W, z k W⟫ +
      √(‖A.digitFiltrationModP k a‖ ^ 2 - ‖𝐞 k a u‖ ^ 2) * r := by
    filter_upwards [absorbs] with k ⟨m, le, large, short⟩
    grw [large, le.inner_le_inner_restrict, short, CenteredFamily.inner_apply]
  have inner := (A.represents_limitDigitFiltration a u hW).tendsto_inner limit
  calc γ ≤ ⟪A.limitDigitFiltration a (u ∘ W), ξ⟫ + δ * r :=
        ge_of_tendsto (inner.add (loss.mul_const r)) stage
    _ ≤ _ := by grw [δ_le]

/-! ### Points that absorb a translation -/

variable (a V ξ) in
/-- The point `ξ` *absorbs* `V` in `a`: adding it makes the digit filtrations `x` of `a` invariant
under translation by `V`. It imitates "`ξ` determines the digits of `V` that `a` weighs". Precisely:
let `W` be the pattern on any large finite set `I` of sites. There are families `z k` on the values
of `W`, one for each stage, such that `ξ` is the limit of the `y = z k W` and
`x (E + V) ∔ y = x E ∔ y` for independent uniform residues `E` (`LeAlong`). Example: the reduction
of `info _ V` if `V` is local and `a ≤ 1`, as `(E + V, V)` and `(E, V)` determine each other. -/
def AbsorbsTranslation : Prop :=
  ∀ᶠ I in atTop, ∃ z : ∀ _, CenteredFamily .., Represents (z · (pattern I)) ξ ∧
    ∀ k : Stage F, LeAlong (k.residue ∘ V ∘ ofPattern I) (A.digitFiltrationModP k a) (z k)

/-- For local `V` the point `τ a V` absorbs `V` in `a` (`AbsorbsTranslation`). -/
theorem absorbsTranslation_limitDigitFiltration (hV : DependsOnFinite V) :
    A.AbsorbsTranslation a V (A.limitDigitFiltration a V) := by
  filter_upwards [hV.eventually_comp_pattern] with I eq
  refine ⟨_, ?_, fun _ => CenteredFamily.leAlong_joinAlong_left (z := 0)⟩
  simpa only [eq] using A.represents_limitDigitFiltration a (V ∘ ofPattern I) (uniform_pattern I)

/-- The basic example of `AbsorbsTranslation`, used to bound inner products with information points.
Let `Z` depend on finitely many coordinates of the sample, let `info _ Z` be its point of `A`, of
squared norm the entropy of `Z`, and let `V` be a function of `Z`. If all weights `a` are at most
`ϱ`, then adding the image of `ϱ • info _ Z` modulo large primes makes the digit filtrations of `a`
invariant under translation by `V`. The reason is that `(E + V, Z)` and `(E, Z)` determine each
other. -/
theorem absorbsTranslation_info (hZ : DependsOnFinite Z) (factors : V.FactorsThrough Z)
    (le : a ≤ ϱ • 1) :
    A.AbsorbsTranslation a V (A.reduce (ϱ • info _ Z)) := by
  obtain ⟨f, rfl⟩ := (factorsThrough_iff _).1 factors
  -- Write `Z = ψ W` for the pattern `W`, and take at each stage the family `E ↦ ϱ 𝓘(ψ E)`.
  filter_upwards [hZ.eventually_comp_pattern] with I eq
  let ψ := Z ∘ ofPattern I
  refine ⟨fun _ => ϱ • infoComp _ ψ, ?_, fun k => CenteredFamily.leAlong_infoComp
    ((A.spectralMeasure k).piFiltration_le_smul_one le) (k.residue ∘ f) ψ⟩
  -- Its value at `W` is `ϱ 𝓘(Z)`.
  suffices Represents (fun _ => ϱ • info _ Z) (ϱ • A.reduce (info _ Z)) by
    simpa [infoComp_apply _ (uniform_pattern I), ψ, eq, A.isConeEmbedding_reduce.map_smul]
  exact (A.reduce_info hZ).smul ϱ

namespace AbsorbsTranslation

variable {A} (h : A.AbsorbsTranslation a V ξ)
include h

/-- If `ξ` absorbs `V` in `a`, then `t • ξ` absorbs `V` in `t • a`. -/
theorem smul (t : ℝ≥0) : A.AbsorbsTranslation (t • a) V (t • ξ) :=
  h.mono fun _ ⟨z, hz, le⟩ => ⟨(t • z ·), by simpa using hz.smul t,
    fun k => by simpa only [SpectralMeasure.piFiltration_smul] using (le k).smul t⟩

/-- If `ξ` absorbs `V` and `ξ'` absorbs `V'` in `a`, then `ξ ∔ ξ'` absorbs `V + V'` in `a`. -/
theorem coneAdd (h' : A.AbsorbsTranslation a V' ξ') : A.AbsorbsTranslation a (V + V') (ξ ∔ ξ') := by
  filter_upwards [h, h'] with I ⟨z, hz, le⟩ ⟨z', hz', le'⟩
  exact ⟨fun k => z k ∔ z' k, by simpa using hz.coneAdd hz', fun k =>
    ((le k).add_coneAdd (le' k)).congr fun _ => (map_add ..).symm⟩

/-- Only coordinates of nonzero weight matter: let each such coordinate of `W` be a coordinate of
`V` of the same weight. If `ξ` absorbs `V`, it absorbs `W`. -/
theorem of_forall_eq {W : SampleSpace → κ' → 𝓞 F}
    (among : ∀ j, d j ≠ 0 → ∃ i, d j = a i ∧ (W · j) = (V · i)) : A.AbsorbsTranslation d W ξ := by
  -- The same families serve.
  filter_upwards [h] with I ⟨z, hz, le⟩
  refine ⟨z, hz, fun k => (le k).piFiltration_of_forall_eq fun j ne => ?_⟩
  obtain ⟨i, weight, entry⟩ := among j ne
  exact ⟨i, weight, fun _ => congrArg (k.2.toZModPow k.1) (congrFun entry _).symm⟩

variable (T) in
/-- If `ξ` absorbs `V` in `a`, it absorbs `T V` in `d`, provided the coordinate `i` of `T` involves
only coordinates `j` with `d i ≤ a j`. -/
theorem comp (graded : DependsOnHeavier T d a) : A.AbsorbsTranslation d (T ∘ V) ξ :=
  h.mono fun _ ⟨z, hz, le⟩ => ⟨z, hz, fun k => by
    simpa only [comp_assoc, residue_comp] using
      (A.digitFiltrationModP_leAlong k graded).trans (le k)⟩

/-- If `ξ` absorbs some vector, it absorbs the vector zero in all weights. -/
theorem zero : A.AbsorbsTranslation d 0 ξ := h.comp 0 (by simp)

/-- If `ξ` absorbs `V` in `a`, it absorbs `V` in all `b ≤ a`. -/
theorem of_le (le : b ≤ a) : A.AbsorbsTranslation b V ξ := h.comp .id (by simp [le _])

/-- If `ξ` absorbs `V` in `a`, it absorbs `-V`. -/
theorem neg : A.AbsorbsTranslation a (-V) ξ := (h.comp (d := a) (-.id) (by simp) :)

/-- **The absorption bound** for digit filtrations. If `ξ` absorbs `V` in weights `a` of compact
support and `V` has full norm for `b` up to `ε`, then `profileInner b a ≤ ⟪τ b V, ξ⟫ + ε ‖a‖`. -/
theorem profileInner_le_inner (ha : IsCompactlySupported a)
    (hb : A.HasFullNorm b V ε) :
    profileInner b a ≤ ⟪A.limitDigitFiltration b V, ξ⟫ + ε * profileNorm a := by
  -- Take sites `I` that determine `V`, with families `z k` that absorb `V` in `a` and tend to `ξ`.
  obtain ⟨I, ⟨z, limit : Represents (z · (pattern I)) ξ, absorbs⟩,
      determined : (V ∘ ofPattern I) ∘ pattern I = V⟩ :=
    (h.and hb.dependsOnFinite.eventually_comp_pattern).exists
  -- In the general bound let `m` be the digit filtration of `a`: its norm is `‖a‖`, and its inner
  -- product with that of `b` is `⟨b, a⟩`.
  refine hb.le_inner_limitDigitFiltration (uniform_pattern I) determined limit ?_
  filter_upwards [A.eventually_inner_sum_eq hb.isCompactlySupported a, A.eventually_norm_sum_eq ha]
    with k inner_eq norm_eq
  exact ⟨A.digitFiltrationModP k a, absorbs k, inner_eq.ge, norm_eq.le⟩

end AbsorbsTranslation

/-! ### Projections beside noise

Tools for `HasFullNorm.inner_limitDigitFiltration` and for the uniform model: two maps that do not
increase distances and exchange two pairs of points keep their distance. -/

section Noise

variable {γ : Stage F → Type} {Y : ∀ k, SampleSpace → γ k} {x x' : A.FiltrationsModP}
  {η : A.LimitFiltrationModP}

variable (V) in
/-- *Noise* for the random vector `V`: uniform residues `B k`, one vector for each stage `k`, that
are independent of the restriction `W` of the outcome to finitely many sites that determine `V`. -/
structure Noise where
  /-- The finite set of sites; `W` is `pattern sites`. -/
  sites : Finset Site
  /-- The vector `V` is a function of `W`. -/
  determines : V.FactorsThrough (pattern sites)
  /-- The residues `B k`. -/
  residues (k : Stage F) : SampleSpace → κ → ZMod (k.2.p ^ k.1)
  /-- The residues `B k` are uniform and independent of `W`. -/
  uniform_pair (k : Stage F) : Uniform (pair (residues k) (pattern sites))

/-- A vector that depends on finitely many sites has noise. -/
theorem _root_.Discrete.DependsOnFinite.nonempty_noise (hV : DependsOnFinite V) :
    Nonempty (Noise V) :=
  have ⟨I, hI⟩ := hV
  ⟨I, hI, _, fun _ => ((uniform_pattern I).exists_uniform_pair _).choose_spec⟩

variable (N : Noise V)

/-- The *uniform model* `B k + V` of `V` at the stage `k`. It is a uniform vector of residues, and
its digit filtrations stand in for those at `V`
(`HasFullNorm.exchangedByNoise_limitDigitFiltration`). -/
def Noise.uniformModel (k : Stage F) := N.residues k + k.residue ∘ V

omit [Fintype κ] in
/-- The sum of the residues of `V` and independent uniform residues is uniform. -/
theorem Noise.uniform_uniformModel (k : Stage F) : Uniform (N.uniformModel k) := by
  obtain ⟨I, hI, B, joint⟩ := N
  obtain ⟨u, rfl⟩ := (factorsThrough_iff _).1 hI
  exact ((joint k).shear (k.residue ∘ u)).fst

variable {A} (η Y) in
/-- Add the point `η`, then take the conditional expectation given `Y`: the map
`ξ ↦ lim P_{Y k} (η ∔ ξ)`, where `P_Y` is the projection to the points that depend only on `Y`
(`condProj`). In use `η` is the limit of digit filtrations at noise `B k`. For `Y = B + V` and
`Y = W` such maps carry digit filtrations from a vector `V = u(W)` to the uniform residues `B k + V`
and back (`ExchangedByNoise`). -/
def projBesideNoise (ξ : A.LimitFiltrationModP) : A.LimitFiltrationModP :=
  (η ∔ ξ).map fun k => condProj (Y k)

/-- Adding a point and projecting does not increase distances. -/
theorem dist_projBesideNoise_le :
    dist (projBesideNoise Y η ξ) (projBesideNoise Y η ξ') ≤ dist ξ ξ' := by
  grw [projBesideNoise, projBesideNoise, dist_map_le (fun _ => lipschitzWith_condProj _)
    fun _ => (DependsOnVar.zero _).condProj_eq_self, dist_coneAdd_coneAdd_le]
  simp

variable {A} in
theorem represents_projBesideNoise (hη : Represents x' η) (hx : Represents x ξ) :
    Represents (fun k => condProj (Y k) (x' k ∔ x k)) (projBesideNoise Y η ξ) :=
  (hη.coneAdd hx).map (fun _ => lipschitzWith_condProj _)
    fun _ => (DependsOnVar.zero _).condProj_eq_self

-- The limit of the digit filtrations of `a` at the noise, and the map that adds it and projects to
-- the functions of `B k + V`.
local notation "𝐧" => ofFamily 𝒰 fun k => digitFiltrationModP A k a (Noise.residues N k)
local notation "toSum" => projBesideNoise (Noise.uniformModel N) 𝐧

variable (a) in
/-- The family `x` of filtrations modulo primes and the limit `ξ` are *exchanged by noise*. Add the
digit filtrations of `a` at the noise `B` and project (`projBesideNoise`): the map for `B + V` takes
`ξ` to the limit of `x`, and that for the pattern `W` that determines `V` takes it back.
Example: the digit filtrations at the uniform residues `B + V` and the limit digit filtration at a
vector `V` of full norm (`HasFullNorm.exchangedByNoise_limitDigitFiltration`). -/
structure ExchangedByNoise (x : A.FiltrationsModP) (ξ : A.LimitFiltrationModP) : Prop where
  /-- Adding the noise and projecting to the functions of `B + V` takes `ξ` to the limit of `x`. -/
  forth : Represents x (toSum ξ)
  /-- Adding the noise and projecting to the functions of `W` takes this limit back to `ξ`. -/
  back : projBesideNoise (fun _ => pattern N.sites) 𝐧 (toSum ξ) = ξ

variable {A N}

namespace ExchangedByNoise

variable (h : A.ExchangedByNoise a N x ξ) (h' : A.ExchangedByNoise a N x' ξ')
include h h'

/-- The limits of `x`, `x'` are as far apart as `ξ`, `ξ'`, as neither map increases distances. -/
theorem dist_eq : dist (toSum ξ) (toSum ξ') = dist ξ ξ' :=
  le_antisymm A.dist_projBesideNoise_le
    ((congrArg₂ dist h.back h'.back).ge.trans A.dist_projBesideNoise_le)

/-- **Exchange by noise keeps distances**: that of `x k` and `x' k` tends to that of `ξ` and
`ξ'`. -/
theorem tendsto_dist : Tendsto (fun k => dist (x k) (x' k)) 𝒰 (𝓝 (dist ξ ξ')) :=
  h.dist_eq h' ▸ h.forth.tendsto_dist h'.forth

/-- If the maps also fix `0`, inner products are kept, by polarisation. -/
theorem tendsto_inner (zero : A.ExchangedByNoise a N 0 0) :
    Tendsto (fun k => ⟪x k, x' k⟫) 𝒰 (𝓝 ⟪ξ, ξ'⟫) := by
  simpa only [CatZeroCone.inner_def, CatZeroCone.norm_def] using!
    ((((h.tendsto_dist zero).pow 2).add ((h'.tendsto_dist zero).pow 2)).sub
      ((h.tendsto_dist h').pow 2)).div_const 2

end ExchangedByNoise

end Noise

/-! ### Vectors of full norm -/

variable {A}

namespace HasFullNorm

variable (h : A.HasFullNorm a V)
include h

/-- At full norm the limit digit filtration has the norm of the weights. -/
theorem norm_limitDigitFiltration_sq : ‖A.limitDigitFiltration a V‖ ^ 2 = profileInner a a :=
  (A.norm_limitDigitFiltration_sq_le h.isCompactlySupported).antisymm
    (by simpa using h.le_norm_sq_add)

/-- The absorption bound without error. Let `V` have full norm for `a`, and let adding `ξ` make the
digit filtrations of `b` invariant under translation by `V` (`AbsorbsTranslation`); the weights `b`
need not have compact support. Then the limit digit filtration `τ a V` has at least the inner
product `⟨a, b⟩` with `ξ`. -/
theorem profileInner_le_inner (absorbs : A.AbsorbsTranslation b V ξ) :
    profileInner a b ≤ ⟪A.limitDigitFiltration a V, ξ⟫ := by
  -- Cut `b ≤ s` off outside the box of `a`. This gives `c ≤ b` of compact support, with `c = b`
  -- wherever `a ≠ 0`.
  obtain @⟨n, lo, hi, pos, inside⟩ := h.isCompactlySupported
  obtain ⟨s, le⟩ := exists_le_smul_one b
  let c (k) := b k ⊓ s • window n lo hi
  have compact : IsCompactlySupported c :=
    ⟨pos, fun k => ((isSupportedIn_window ..).smul s).of_le fun _ _ => min_le_right ..⟩
  have cut : A.AbsorbsTranslation c V ξ := absorbs.of_le fun _ _ _ => min_le_left ..
  calc profileInner a b = profileInner a c :=
        profileInner_congr fun k j μ ne => by simpa [c, inside k ne] using le k j μ
    _ ≤ _ := by simpa using cut.profileInner_le_inner compact h

/-- **A vector of full norm acts like a uniform residue.** Let the random integers `V` have full
norm for the weights `a` (`HasFullNorm`), and let the `B k` be uniform residues independent of `V`
(`Noise`). Let `T` be onto modulo almost all primes, its coordinate `i` involving only coordinates
`j` with `d i ≤ a j`. Weigh digits by `d`, at the uniform residues `T (B k + V)`
(`digitFiltrationModP`) and at the integers `T V` (`limitDigitFiltration`). Then two maps that do
not increase distances exchange the two results (`ExchangedByNoise`): add the filtrations for `a` at
the `B k`, and take the conditional expectation given `B k + V`, or given a uniform variable that
determines `V`. The maps do not depend on `d` and `T`, so distances computed for uniform residues
hold for `V`. -/
theorem exchangedByNoise_limitDigitFiltration (N : Noise V)
    (onto : ∀ᶠ k in 𝒰, Surjective (Stage.linearMap T k)) (graded : DependsOnHeavier T d a) :
    A.ExchangedByNoise a N (fun k => A.digitFiltrationModP k d (k.linearMap T ∘ N.uniformModel k))
      (A.limitDigitFiltration d (T ∘ V)) := by
  -- Write `V = u W` and `S k = B k + V`. Let `n k`, `e k` and `s k` be the filtrations at the
  -- noise, at `T V` and at `T (S k)`.
  obtain ⟨I, hI, B, joint⟩ := N
  obtain ⟨u, rfl⟩ := (factorsThrough_iff _).1 hI
  set S := Noise.uniformModel ⟨I, hI, B, joint⟩
  let n (k) := A.digitFiltrationModP k a (B k)
  let e (k) := (𝐞 k d (T ∘ u)) (pattern I)
  let s (k) := A.digitFiltrationModP k d (k.linearMap T ∘ S k)
  let η := ofFamily 𝒰 n
  set τ := A.limitDigitFiltration d (T ∘ u ∘ pattern I)
  have norms : ∀ᶠ k in 𝒰, ‖A.digitFiltrationModP k a‖ = profileNorm a :=
    A.eventually_norm_sum_eq h.isCompactlySupported
  have hn : Represents n η := ⟨⟨_, by simpa [n] using norms.mono fun _ => Eq.le⟩, rfl⟩
  have he : Represents e τ := A.represents_limitDigitFiltration d _ (uniform_pattern I)
  -- At a stage the two maps exchange `e k` and `s k` up to an error `δ k`, which comes from the
  -- loss of norm `ε k`. At full norm it tends to zero.
  let ε (k) := √(‖A.digitFiltrationModP k a‖ ^ 2 - ‖𝐞 k a u‖ ^ 2)
  let δ (k) := √(ε k * (ε k + 2 * profileNorm a))
  have exchange : ∀ᶠ k in 𝒰, dist (condProj (S k) (n k ∔ e k)) (s k) ≤ δ k ∧
      dist (condProj (pattern I) (n k ∔ s k)) (e k) ≤ δ k := by
    filter_upwards [onto, norms] with k onto norm_eq
    -- Pull the filtration for `d` back along `T`. This family `m` lies below the filtration for
    -- `a`, and its values at `S k` and at `V` are `s k` and `e k`.
    have balanced := IsBalanced.of_surjective_addMonoidHom (k.linearMap T) onto
    let m := (A.digitFiltrationModP k d).comap _ balanced
    have below : m ≤ A.digitFiltrationModP k a :=
      (A.digitFiltrationModP_leAlong k graded).comap_left _ balanced rfl
    have at_S : m (S k) = s k := CenteredFamily.comap_apply _ _ _ (Noise.uniform_uniformModel _ k)
    have at_V : m.restrict (k.residue ∘ u) (pattern I) = e k := by
      simp only [m, e, CenteredFamily.restrict_comap, residue_comp]
    simp only [δ, ← at_S, ← at_V, ← norm_eq]
    exact below.dist_condProj_coneAdd_le (joint k)
  have loss : Tendsto ε 𝒰 (𝓝 0) := by
    simpa [h.norm_limitDigitFiltration_sq] using
      (A.tendsto_norm_sq_sub (u := u) h.isCompactlySupported (uniform_pattern I)).sqrt
  have error : Tendsto δ 𝒰 (𝓝 0) := by simpa using (loss.mul (loss.add_const _)).sqrt
  -- So the first map takes `τ` to the limit of the `s k`, and the second takes this to that of the
  -- `e k`, which is `τ`.
  have forth : Represents s (projBesideNoise S η τ) :=
    (represents_projBesideNoise hn he).congr_dist (exchange.mono fun _ => And.left) error
  have back : Represents e (projBesideNoise (fun _ => pattern I) η (projBesideNoise S η τ)) :=
    (represents_projBesideNoise hn forth).congr_dist (exchange.mono fun _ => And.right) error
  exact ⟨forth, back.unique he fun _ => rfl⟩

/-- The case of the weights zero: at full norm both maps of `ExchangedByNoise` fix `0`. -/
theorem exchangedByNoise_zero (N : Noise V) : A.ExchangedByNoise a N 0 0 := by
  simpa [SpectralMeasure.piFiltration_zero] using! h.exchangedByNoise_limitDigitFiltration N
    (T := .id) (d := 0) (eventually_surjective_linearMap (by simp)) (by simp)

/-- **Full norm keeps inner products.** Let `V` have full norm for `a`, and let `U = (V (e j))ⱼ`
consist of some of its coordinates. Then `⟪τ b U, τ c U⟫` is the `L²` product of `b` and `c` for all
`b, c ≤ a ∘ e`, as for uniform residues. -/
theorem inner_limitDigitFiltration_comp {e : κ' → κ} (he : Injective e) {b c} (le : b ≤ a ∘ e)
    (le' : c ≤ a ∘ e) : ⟪A.limitDigitFiltration b (V · ∘ e), A.limitDigitFiltration c (V · ∘ e)⟫ =
      profileInner b c := by
  -- Let `B` be noise for `V`, and `U = T V`. The digit filtrations at `T (B + V)`
  -- have these products, and noise exchanges them with the limit digit filtrations at `U`.
  obtain ⟨N⟩ := h.dependsOnFinite.nonempty_noise
  let T : (κ → 𝓞 F) →ₗ[𝓞 F] κ' → 𝓞 F := .funLeft _ _ e
  have onto (k : Stage F) : Surjective (k.linearMap T) :=
    linearMap_funLeft k e ▸ he.surjective_comp_right
  let x (d) (k) := A.digitFiltrationModP k d (k.linearMap T ∘ N.uniformModel k)
  let τ (d) := A.limitDigitFiltration d (T ∘ V)
  have exchange {d} (le : d ≤ a ∘ e) : A.ExchangedByNoise a N (x d) (τ d) :=
    h.exchangedByNoise_limitDigitFiltration N (.of_forall onto)
      (by simpa [T, Pi.single_apply] using! le)
  have limit : Tendsto (fun k => ⟪x b k, x c k⟫) 𝒰 (𝓝 ⟪τ b, τ c⟫) :=
    (exchange le).tendsto_inner (exchange le') (h.exchangedByNoise_zero N)
  have gram : ∀ᶠ k in 𝒰, ⟪x b k, x c k⟫ = profileInner b c := by
    simpa [x] using A.eventually_inner_sum_eq ((h.isCompactlySupported.comp e).of_le le) c
  exact tendsto_nhds_unique limit (tendsto_nhds_of_eventually_eq gram)

/-- The case of all coordinates: `⟪τ b V, τ c V⟫` is the product of `b` and `c` for `b, c ≤ a`. -/
theorem inner_limitDigitFiltration (le : b ≤ a) (le' : c ≤ a) :
    ⟪A.limitDigitFiltration b V, A.limitDigitFiltration c V⟫ = profileInner b c :=
  h.inner_limitDigitFiltration_comp injective_id le le'

/-- Full norm passes to subfamilies of coordinates and to smaller weights: if `e` is injective, the
vector `(V (e j))ⱼ` has full norm for all weights `d j ≤ a (e j)`. -/
theorem comp_of_le {e : κ' → κ} (he : Injective e) (le : d ≤ a ∘ e) : A.HasFullNorm d (V · ∘ e) :=
  ⟨(h.isCompactlySupported.comp e).of_le le, h.dependsOnFinite.comp (· ∘ e),
    by simpa [inner_self] using (h.inner_limitDigitFiltration_comp he le le).ge⟩

/-- Full norm passes to smaller weights. -/
theorem of_le (le : b ≤ a) : A.HasFullNorm b V := h.comp_of_le injective_id le

omit h in
/-- Full norm passes to weights below a multiple. -/
theorem of_le_smul (h : A.HasFullNorm b V) {c : ℝ≥0} (le : ∀ k, a k ≤ c • b k) :
    A.HasFullNorm a V := by
  refine of_le (a := c • b) ⟨h.isCompactlySupported.smul c, h.dependsOnFinite, ?_⟩ le
  simp [limitDigitFiltration_smul, CatZeroCone.norm_smul, mul_pow, h.norm_limitDigitFiltration_sq,
    profileInner_smul_smul]

omit h in
/-- **Additivity.** If `V` has full norm for `a + b`, then `τ (a + b) V = τ a V ∔ τ b V`. -/
theorem limitDigitFiltration_add (h : A.HasFullNorm (a + b) V) :
    A.limitDigitFiltration (a + b) V = A.limitDigitFiltration a V ∔ A.limitDigitFiltration b V := by
  -- The product with each `τ c V`, `c ≤ a + b`, is additive, as it is for the profiles.
  have additive {c} (le : c ≤ a + b) :
      ⟪A.limitDigitFiltration c V, A.limitDigitFiltration (a + b) V⟫ =
        ⟪A.limitDigitFiltration c V, A.limitDigitFiltration a V⟫ +
          ⟪A.limitDigitFiltration c V, A.limitDigitFiltration b V⟫ := by
    simp [h.inner_limitDigitFiltration le,
      profileInner_add_right (h.isCompactlySupported.of_le le)]
  exact eq_coneAdd_of_inner_eq_add (additive le_rfl) (additive (by simp)) (additive (by simp))

end HasFullNorm

end FiltrationCone

