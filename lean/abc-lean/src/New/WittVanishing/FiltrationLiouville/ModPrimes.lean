import New.WittVanishing.FiltrationLiouville.OneDigit
import New.WittVanishing.FiltrationLiouville.Fractions

/-!
# The Liouville inequality modulo primes

This file gives `OneDenominator`, in step 8, its two main inputs on filtrations modulo primes: that
jet duality holds at almost all stages (`eventually_jetDuality`), and the Liouville inequality
for these filtrations (`NearlyContains.liouville`, used as `NearlyContains.cut`), which itself
does not use duality. The glossary is in `Main`; `X` is the record of constants
`ρ ≪ W ≪ U ≪ J ≈ W⁴ log t₀` (`JetScales`), and `t₀` is the base of the denominators. The model is
the span of the derivatives of Dirac masses: on a line, `∂ⁱ δ_z` has order `i` at `z` and weight
`i`, as it annihilates the polynomials of degree below `i`. For each block take the filtrations `x`,
`y` by the low digits of `X β + z V β` and `V β` (`distributionFiltrations`). They act as minus the
order at `z` and as the weight only on a small region of values, and are counted from its *corner*
`(A, B)`: the order is `A - ρ x` and the weight `ρ y - B`.

Take a point with denominators `t₀ ^ i` and numerators not much larger, one coordinate of which is a
reduced fraction near one with the largest denominator (`HasPolesAndNumerator`). The inequality
says: if `Y` nearly contains the Dirac mass `E` at this point, so does the span `K` of the parts of
`Y` of weight at least `γ` or of order at most `g` at `0`. Here `0 ≤ γ` and `γ + 2 ≤ g ≤ N`, and
`Y` has small height, lies in the window (all weights are nonnegative) and contains its part of
weight at least `N`, a constant of `X`. The dual picture, which needs jet duality and is not stated
in this file: if the polynomials of the annihilator `𝒦` of such a `Y` vanish at the point, so do
those that are congruent modulo `𝒦` to one of low degree and to one of high order at
`0`. Proof: these filtrations are meets of translates of `x` and `y`, so points over `F` whose
heights are due to denominators stand for them (`hasSmallResidualHeight_distributionsAt`), and there
`liouville_inequality_filtration` applies.
-/

open Discrete NumberField DigitHeight DigitWeight WittJet Finset FiltrationCone
  RealFiltration MetricLattice Filter Topology CatZeroCone ModP
open LocalComparison (Margins gridValue abs_gridValue_le)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  (X : JetScales R n C)

local notation "𝒰" => stageUltrafilter F
local notation "𝔟" => Fintype.card (WittIndex C n)

namespace JetScales

open HeightScales

/-! ### The corner and jet duality -/

/-- The degree scale `N = ρ / 2 ^ 30`: jet duality concerns polynomials of degree at most `N δ`,
where `δ` is the unit of the losses. -/
abbrev N : ℝ := X.errorRatio / 2 ^ 30

-- Uniform residues `X β`, `V β` at the stage `k`: the small integers plus independent noise.
local notation "𝐄" => X.smallIntegers.noise.uniformModel

section

variable [DecidableEq C]

/-- **Jet duality at almost all stages.** The filtrations by digits (`distributionFiltrations`)
annihilate polynomials in the Witt coordinates as derivatives of Dirac masses do, up to a loss
`10 δ` in order and degree for each coordinate (`JetDuality`), if orders and weights are counted
from suitable base values, the *corner*. One corner, of size at most `U`, serves almost all stages
`k` (an exponent with a much larger prime `p` of degree one), arbitrarily large units `δ` of
degrees, and all points `z` of `ℤ_p ^ C`. -/
theorem exists_corner_eventually_jetDuality : ∃ c : _ → ℝ, (∀ α, |c α| ≤ X.U) ∧
    ∀ᶠ k : Stage F in 𝒰, ∃ᶠ δ : ℕ in atTop, ∀ z, Nonempty (JetDuality δ
      ((X.spectralMeasure k).distributionFiltrations (𝐄 k) c X.errorRatio) z) := by
  -- Take the corner on the grid `gridValue`, whose values are at most `ρ² ≤ U`. The grid is finite,
  -- so the corner may depend on the stage and on the unit.
  suffices stages : ∀ᶠ k : Stage F in 𝒰, ∀ a : ℕ, ∃ δ ≥ a, ∃ c : _ → Fin (X.errorRatio ^ 2), ∀ z,
      Nonempty (JetDuality δ ((X.spectralMeasure k).distributionFiltrations (𝐄 k)
        (gridValue X.errorRatio <| c ·) X.errorRatio) z) by
    obtain ⟨c, duality⟩ := Ultrafilter.eventually_exists_iff.1 <|
      stages.mono fun k h => frequently_exists.1 (frequently_atTop.2 h)
    exact ⟨_, fun α => (abs_gridValue_le Fin.is_le').trans X.scales.le_monomial, duality⟩
  -- At almost all stages the scale `(k.1)!` is a large multiple of `ρ`, and `p` is much larger.
  filter_upwards [eventually_le_depth F n, eventually_le_depth F X.errorRatio,
    eventually_le_depth F (X.errorRatio * (12 * n)),
    eventually_le_prime (X.errorRatio ^ (10 * 𝔟) * ·.factorial), X.eventually_hasStandardDigit]
    with k n_le ρ_le mul_le le_p standard a
  have ρ_pos : 0 < X.errorRatio := by positivity [X.thousand_le_errorRatio]
  -- Write the scale as `ρ Δ₀`. The two inequalities become those that `Margins` asks for.
  obtain ⟨Δ₀, scale⟩ : X.errorRatio ∣ k.1.factorial := Nat.dvd_factorial ρ_pos ρ_le
  have le_Δ₀ : 12 * n ≤ Δ₀ :=
    Nat.le_of_mul_le_mul_left ((mul_le.trans k.1.self_le_factorial).trans_eq scale) ρ_pos
  replace le_p : X.errorRatio ^ (10 * 𝔟) * (X.errorRatio * Δ₀) ≤ k.2.p := by
    rw [← scale]
    exact_mod_cast le_p
  -- These are the constants of jet duality. The exponent is free, and the unit `Δ` is at least as
  -- large; take `n + a`.
  let P : Margins k.2.p C n :=
    { nonempty := X.nonempty_wittIndex
      ρ := X.errorRatio
      mul_le_ρ := X.mul_le_errorRatio
      Δ₀
      le_Δ₀
      le_p
      a := n + a
      n_le := le_self_add }
  have large : a ≤ P.Δ := le_add_self.trans (P.a_le_Δ (Nat.Prime.one_lt Fact.out))
  have σ_eq : P.σ = k.2.p ^ P.a * k.1.factorial := by rw [P.σ_eq, scale]
  exact ⟨P.Δ, large, (X.spectralMeasure k).exists_jetDuality P σ_eq n_le standard
    (X.smallIntegers.noise.uniform_uniformModel k)⟩

/-- The *corner*: two real numbers for each block `β`, called `A β` (at `.inl β`) and `B β` (at
`.inr β`), from which the order and the weight are counted. They are chosen once so that jet duality
holds. The values of the two filtrations by digits behave like independent Gaussian variables, and
they imitate an order and a weight only in a small triangle (`JetDuality.Cell`); `(A β, B β)` is its
vertex. -/
def corner : WittIndex C n ⊕ WittIndex C n → ℝ := X.exists_corner_eventually_jetDuality.choose

theorem abs_corner_le (α) : |X.corner α| ≤ X.U :=
  X.exists_corner_eventually_jetDuality.choose_spec.1 α

/-- The filtrations by digits modulo the prime of the stage `k`, counted from the corner
(`SpectralMeasure.distributionFiltrations`). -/
abbrev distributionFiltrations (k : Stage F) :=
  (X.spectralMeasure k).distributionFiltrations (𝐄 k) X.corner X.errorRatio

end

local notation "P" => X.distributionFiltrations

/-- At almost all stages the filtrations `P k` with this corner have jet duality, for arbitrarily
large units. -/
theorem eventually_jetDuality [DecidableEq C] :
    ∀ᶠ k in 𝒰, ∃ᶠ δ : ℕ in atTop, ∀ z, Nonempty (JetDuality δ (P k) z) :=
  X.exists_corner_eventually_jetDuality.choose_spec.2

variable {X} {θ γ : ℝ}

theorem N_mem : X.N ∈ Set.Icc 0 X.N := ⟨by positivity, le_rfl⟩

/-! ### Points over `F` stand for filtrations modulo primes

At a stage `k` the prime `p` of degree one is given by the ring map `k.2.toPadicInt : 𝓞 F → ℤ_p`.
The *shear* at a `p`-adic point `z` is the map `(X, V) ↦ (X + z V, V)`. -/

section

variable {k : Stage F} {z : C → ℤ_[k.2.p]} {b : WittIndex C n → ℝ≥0} {β : WittIndex C n}

variable (X k z) in
/-- The random tuple of the pairs `(X β + z c V β, V β)` of residues modulo `p ^ k.1`, one for each
block `β` over a variable `c`. It is the image of the uniform residues `𝐄 k = (X β, V β)` of the
stage `k` (`Noise.uniformModel`) under `shear`, with the `p`-adic point `z` reduced modulo
`p ^ k.1`. -/
abbrev shearedModel := shear (PadicInt.toZModPow k.1 <| z ·.1) ∘ 𝐄 k

theorem uniform_shearedModel : Uniform (X.shearedModel k z) :=
  (X.smallIntegers.noise.uniform_uniformModel k).comp_equiv _

/-- Let `E` be a uniformly distributed tuple of pairs of residues modulo `p ^ k.1`. Give the `n`
lowest digits of the second entry of the pair `β` the weight `b β`, and the first entries none
(`rightWeight`). The digit filtration of `E` for these weights (`digitFiltrationModP`) is the sum
`∔` over `β` of `b β` times the filtration by the `n` lowest digits of that second entry. -/
theorem digitFiltrationModP_weight {E} (hE : Uniform E) :
    X.digitFiltrationModP k (rightWeight (n := n) (σ := WittIndex C n) b ·) E =
      coneSum univ fun β => b β •
        (X.spectralMeasure k).filtration k.1 (low n n) (E · (.inr β)) := by
  let S := X.spectralMeasure k
  calc S.piFiltration k.1 (rightWeight b ·) E
    _ = S.piFiltration k.1 ((rightWeight b ·) ∘ .inr) (E · ∘ .inr) := by
        -- The first entries have the weight zero, so only the second entries are read.
        rw [← S.piFiltration_comp_comap .inr (by simp [-Sigma.exists])]
        exact CenteredFamily.comap_apply _ _ _ hE
    _ = coneSum univ fun β => S.filtration k.1 (b β • low n n) (E · (.inr β)) :=
        S.piFiltration_eq_coneSum _ _ (hE.subfamily Sum.inr_injective)
    _ = _ := by simp [S, S.filtration_smul]

variable [DecidableEq C]

/-- The filtration by the digits of `X β + z V β` is one of the tuple `(X + z V, V)`. -/
theorem digitFiltrationModP_single :
    X.digitFiltrationModP k (lineWeight β ·) (X.shearedModel k z) = (P k).x β (z β.1) :=
  (SpectralMeasure.piFiltration_eq_filtration _ (.inl β) (fun _ ne => by simp [lineWeight, ne])
    uniform_shearedModel).trans (by simp [lineWeight])

/-- Let the `p`-adic integers `z k` be the fraction `M / t₀ ^ i` at almost all stages `k`. Then the
point over `F` of the lowest digits of `t₀ ^ i X β + M V β` (`linePoint`), for the random integers
`X β`, `V β` of `smallIntegers`, stands for the filtrations `(P k).x β (z k)` modulo the primes of
the stages (`ReducesWithNoise`, which keeps inner products, joins and meets). These filter by the
lowest digits of `X β + z k V β` for uniform residues `X β`, `V β` (`distributionFiltrations`). -/
theorem reducesWithNoise_linePoint {i : ℕ} {M : 𝓞 F} {z : ∀ k : Stage F, ℤ_[k.2.p]}
    (eq : ∀ᶠ k in 𝒰, X.t₀ ^ i * z k = k.2.toPadicInt M) :
    X.smallIntegers.ReducesWithNoise (fun k => (P k).x β (z k)) (X.linePoint β i M) := by
  -- Put `c = t₀ ^ i`. The point stands for the filtrations `ζ k` by the digits of `c X + M V`.
  let ζ (k) := X.digitFiltrationModP k (lineWeight β ·)
  suffices agree : ∀ᶠ k in 𝒰, ζ k (k.linearMap (X.lineMap i M) ∘ 𝐄 k) = (P k).x β (z k) from
    (X.smallIntegers.reducesWithNoise_point isModerate_lineWeight.le).congr agree
  -- The map `(Y, V) ↦ (c Y, V)` has a diagonal matrix, so it fixes `ζ k` at almost all stages.
  have diagonal :
      DependsOnHeavier (ω := DigitProfile) (X.lineMap i 0) (lineWeight β ·) (lineWeight β ·) := by
    rintro (α | α) (γ | γ) <;> simp +contextual [Matrix.diagonal_apply, Matrix.one_apply]
  filter_upwards [eq, X.eventually_comap_linearMap_eq (X.det_lineMap_ne_zero i 0) diagonal]
    with k eq ⟨balanced, fixed⟩
  -- As `c z = M`, it sends the shear `(X + z V, V)` to `(c X + M V, V)`.
  let sheared := X.shearedModel k fun _ => z k
  have factor : k.linearMap (X.lineMap i M) ∘ 𝐄 k = k.linearMap (X.lineMap i 0) ∘ sheared := by
    ext ω (α | α) <;> simp [sheared, linearMap_toLin', Matrix.fromBlocks_map,
      Matrix.fromBlocks_mulVec, PadicIntPoint.toZModPow, ← eq, mul_add, mul_assoc]
  calc _ = ζ k sheared := by
        rw [factor, ← CenteredFamily.comap_apply _ _ balanced uniform_shearedModel, fixed]
    _ = _ := digitFiltrationModP_single

/-- The limit over `F` that weighs the low digits of the integers `V β` by `b β ≤ maxExponent`
stands for the filtrations modulo primes that so weigh the low digits of uniform residues
(`ReducesWithNoise`). -/
theorem reducesWithNoise_weightPoint (hb : ∀ β, b β ≤ X.maxExponent) :
    X.smallIntegers.ReducesWithNoise (fun k => coneSum univ fun β => b β • (P k).y β)
      (X.weightPoint b) := by
  -- This is `reducesWithNoise_point` for the identity map.
  have uniform := X.smallIntegers.noise.uniform_uniformModel
  simpa [Stage.linearMap, ← digitFiltrationModP_weight (uniform _)]
    using! X.smallIntegers.reducesWithNoise_point (g := .id) (det := by simp)
      (isModerate_weight hb).le

omit [DecidableEq C] in
/-- The weights of a weighted mean are at most one, hence at most `maxExponent`. -/
theorem div_sum_le_maxExponent (β) : b β / ∑ β, b β ≤ X.maxExponent :=
  (div_le_one_of_le₀ (single_le_sum (fun _ _ => zero_le) (mem_univ β)) zero_le).trans
    X.one_le_maxExponent

/-- The distributions of `b`-weight at least `t` are a translate of the `b`-weighted mean of the
filtrations by the digits of the `V β`. So the same translate of `weightPoint` stands for them. -/
theorem reducesWithNoise_weightGE (t : ℝ) :
    let s := ∑ β, b β
    let B := ∑ β, b β * X.corner (.inr β)
    X.smallIntegers.ReducesWithNoise (fun k => (P k).weightGE b t)
      ((X.weightPoint (b · / s)).shift (-(B + t) / s / X.errorRatio)) := by
  intro s B
  exact (reducesWithNoise_weightPoint div_sum_le_maxExponent).shift (-(B + t) / s / X.errorRatio)

end

/-! ### Heights of families modulo primes

Heights and errors are bounded by the numbers `ε j = ρ ^ j J`, where `ρ` is the error ratio and `J`
the unit of heights, and only the *error exponent* `j` is
recorded. A rule that adds a few bounds `ε j` raises it by one. -/

variable {κ b : WittIndex C n → ℝ≥0} {η T : X.toFiltrationCone} {i j : ℕ} {E E' : X.FiltrationsModP}
  {o z : ∀ k : Stage F, C → ℤ_[k.2.p]}

local notation "ε" j:max => (X.errorRatio ^ j * X.J : ℝ)

theorem le_errorRatio : (1000 : ℝ) ≤ X.errorRatio := mod_cast X.thousand_le_errorRatio

theorem error_mono (le : i ≤ j) : ε i ≤ ε j := by
  have J_pos := X.J_pos
  grw [pow_le_pow_right₀ (by linarith [X.le_errorRatio]) le]

/-- One more factor `ρ ≥ 1000` absorbs a small constant. -/
theorem mul_error_le (c : ℝ) (le : c ≤ 1000 := by norm_num) : c * ε j ≤ ε (j + 1) := by
  have J_pos := X.J_pos
  grw [le, X.le_errorRatio, pow_succ', mul_assoc]

variable (η j E) in
/-- Some point `T` over `F` reduces with noise to the family `E` of filtrations modulo primes
(`ReducesWithNoise`), and its height, less the part due to the denominators at `t₀` that `η` allows,
is at most `ρ ^ j J` (`residualHeight`). An example is the filtration of `X β + (N / t₀ ^ i) V β`
for a weight at least `i` on `V β` (`residualHeight_linePoint_le`). -/
def HasSmallResidualHeight : Prop :=
  ∃ T, X.smallIntegers.ReducesWithNoise E T ∧ residualHeight X.t₀ η T ≤ ε j

variable (X) in
/-- Some point over `F` whose height, plus a small multiple of the norm, is at most `ρ ^ j J`
reduces with noise to the family: the case of `HasSmallResidualHeight` without denominators. -/
abbrev HasSmallHeight := HasSmallResidualHeight (X := X) 0

theorem HasSmallResidualHeight.mono (h : HasSmallResidualHeight η i E) (le : i ≤ j) :
    HasSmallResidualHeight η j E :=
  h.imp fun _ => .imp_right (·.trans (error_mono le))

/-- Let `T` have residual height at most `m J`, where `J` is the unit of heights and `m + 1` is at
most the error ratio `ρ`. A condition on an order or a weight `l` is a translate by `l / ρ`. This
translation adds at most `J` if `|l| ≤ N + U`, the degree scale plus the bound for the corner; so
the translate has residual height at most `ρ J`. -/
theorem residualHeight_shift_div_le {m : ℝ} (tight : residualHeight X.t₀ η T ≤ m * X.J)
    (le : m + 1 ≤ X.errorRatio) {l : ℝ} (hl : |l| ≤ X.N + X.U) :
    residualHeight X.t₀ η (T.shift (l / X.errorRatio)) ≤ ε 1 := by
  have J_pos := X.J_pos
  have index : |l / X.errorRatio| ≤ X.U ^ 2 := by
    grw [abs_div, Nat.abs_cast, div_le_self (abs_nonneg l) (by linarith [X.le_errorRatio]), hl]
    exact X.scales.le_monomial
  calc _ ≤ m * X.J + X.J := by grw [residualHeight_shift_le index, tight]
    _ ≤ ε 1 := by grw [← add_one_mul, le, pow_one]

/-- In a join of families of small height the bounds add. -/
theorem HasSmallHeight.sup (h : X.HasSmallHeight j E) (h' : X.HasSmallHeight j E') :
    X.HasSmallHeight (j + 1) (E ⊔ E') :=
  have ⟨⟨_, name, low⟩, _, name', low'⟩ := And.intro h h'
  ⟨_, name.sup name',
    by grw [residualHeight_sup_and_inf_le.1, low, low', ← two_mul, mul_error_le 2]⟩

/-- In a meet of families of small height the bounds add. -/
theorem HasSmallHeight.inf (h : X.HasSmallHeight j E) (h' : X.HasSmallHeight j E') :
    X.HasSmallHeight (j + 1) (E ⊓ E') :=
  have ⟨⟨_, name, low⟩, _, name', low'⟩ := And.intro h h'
  ⟨_, name.inf name',
    by grw [residualHeight_sup_and_inf_le.2, low, low', ← two_mul, mul_error_le 2]⟩

/-- A join of at most `ρ ^ i` families of height at most `ρ ^ j J` has height at most
`ρ ^ (i + j) J`. -/
theorem HasSmallHeight.sup' {α : Type} {s : Finset α} (ne : s.Nonempty) {V : α → X.FiltrationsModP}
    (h : ∀ a, X.HasSmallHeight j (V a)) (card_le : #s ≤ X.errorRatio ^ i) :
    X.HasSmallHeight (i + j) (s.sup' ne V) := by
  -- The join of the points that stand for the terms stands for the join, and heights add.
  choose T name low using h
  have join : X.smallIntegers.ReducesWithNoise (s.sup' ne V) (s.sup' ne T) ∧
      residualHeight X.t₀ 0 (s.sup' ne T) ≤ #s * ε j := by
    clear card_le
    induction ne using Finset.Nonempty.cons_induction with
    | singleton a => simpa using ⟨name a, low a⟩
    | cons a s _ ne ih =>
      rw [sup'_cons ne, sup'_cons ne, card_cons, Nat.cast_succ, add_one_mul, add_comm]
      exact ⟨(name a).sup ih.1, by grw [residualHeight_sup_and_inf_le.1, low a, ih.2]⟩
  have J_pos := X.J_pos
  exact ⟨_, join.1, by grw [join.2, card_le, Nat.cast_pow, pow_add, mul_assoc]⟩

/-- A meet raises the error exponent of the residual height by one. Let the point `η`, which
allows for the denominators, have height at most `J / U ^ 24` and norm at most `U²`, where `J` is
the unit of heights (`HasNegligibleHeight`). Let it stand for the family `y` of filtrations modulo
primes (`ReducesWithNoise`). Let `E` and `E'` have residual heights at most `ρ ^ j J`. Then that of
`E ⊓ E'` is at most `ρ ^ (j + 1) J`, if the inner product with `y k` is additive on the sum `∔` of
`E k` and `E' k` in the cone of filtrations. -/
theorem HasSmallResidualHeight.inf {y} (low : HasNegligibleHeight η)
    (η_name : X.smallIntegers.ReducesWithNoise y η) (h : HasSmallResidualHeight η j E)
    (h' : HasSmallResidualHeight η j E')
    (additive : ∀ k, ⟪y k, E k ∔ E' k⟫ = ⟪y k, E k⟫ + ⟪y k, E' k⟫) :
    HasSmallResidualHeight η (j + 1) (E ⊓ E') := by
  -- Modulo primes the meet and the join have the sum `E k ∔ E' k`, so the inner product with `y k`
  -- is submodular. Reduction with noise keeps joins, meets and inner products.
  obtain ⟨⟨T, name, tight⟩, T', name', tight'⟩ := And.intro h h'
  have stage (k) : ⟪y k, E k ⊓ E' k⟫ + ⟪y k, E k ⊔ E' k⟫ ≤ ⟪y k, E k⟫ + ⟪y k, E' k⟫ := by
    grw [RealFiltration.inner_add_inner_le, inf_coneAdd_sup, additive]
  have inner {V S} (name : X.smallIntegers.ReducesWithNoise V S) :
      Tendsto (fun k => ⟪y k, V k⟫) 𝒰 (𝓝 ⟪η, S⟫) := η_name.tendsto_inner name
  have limit : ⟪η, T ⊓ T'⟫ + ⟪η, T ⊔ T'⟫ ≤ ⟪η, T⟫ + ⟪η, T'⟫ := le_of_tendsto_of_tendsto'
    ((inner (name.inf name')).add (inner (name.sup name'))) ((inner name).add (inner name')) stage
  have gap_nonneg : 0 ≤ submodularGap (⟪·, η⟫) T T' := by
    simp only [submodularGap, inner_comm _ η]
    linarith
  -- So denominators cost nothing in the bound for a meet, used with the numerator `w = 1`.
  let c := residualHeight X.t₀ η
  refine ⟨T ⊓ T', name.inf name', ?_⟩
  calc c (T ⊓ T')
    _ ≤ c (T ⊓ T') + Real.log X.t₀ * submodularGap (⟪·, η⟫) T T' :=
        le_add_of_nonneg_right (by positivity)
    _ ≤ 2 * (c T + c T') := by
        simpa [submodularGap, BusemannPairing.zero_right] using
          residualHeight_inf_add_le X.normalizedLogAbsNorm_t₀_le low isCoprime_one_right
            (by simp [X.J_pos])
            (ξ := 0) (by simp)
    _ ≤ 4 * ε j := by linarith
    _ ≤ ε (j + 1) := mul_error_le 4

variable (X) in
/-- The `p`-adic integers `z k` have a *denominator* of order at most `κ`, that is, one
dividing `t₀ ^ κ`: for some `i ≤ κ` almost all are the images of one fraction `M / t₀ ^ i`, where
the house of `M ∈ R` has `log⁺` at most `i log t₀ + J`. For `κ = 0` this is a small element of `R`.
-/
def HasDenominatorLE (z : ∀ k : Stage F, ℤ_[k.2.p]) (κ : ℝ≥0) : Prop :=
  ∃ i : ℕ, i ≤ κ ∧ ∃ N ∈ R.logHouseBall (i * Real.log X.t₀ + X.J),
    ∀ᶠ k in 𝒰, X.t₀ ^ i * z k = k.2.toPadicInt N

variable (X) in
/-- The images of an element of `R` of logarithmic house at most `J` have the denominator
`t₀ ^ 0`, so one of order at most `κ` for each `κ`. -/
theorem hasDenominatorLE_of_eq {z κ N} (mem : N ∈ R.logHouseBall X.J)
    (eq : ∀ᶠ k in 𝒰, z k = k.2.toPadicInt N) : X.HasDenominatorLE z κ :=
  ⟨0, by simp, N, by simpa, by simpa⟩

variable [DecidableEq C]

/-- **Distributions of large weight have small height.** Give the blocks weights `b` with a sum of
at least one, and let `0 ≤ γ ≤ N`. The distributions of `b`-weight at least `γ` have height at most
`ρ ^ j J`, for any `j > 0` (the proof gives `3 J`). The same bound holds for their residual height,
which is the height less the part due to the denominators that `η` allows
(`HasSmallResidualHeight`). -/
theorem hasSmallResidualHeight_weightGE (hb : 1 ≤ ∑ β, b β) (hγ : γ ∈ Set.Icc 0 X.N)
    (hj : 0 < j) : HasSmallResidualHeight (X := X) η j fun k => (P k).weightGE b γ := by
  -- They are a translate of the mean of the digits of `V`, by a level at most `N + U` over `ρ`.
  let s := ∑ β, b β
  let B := ∑ β, b β * X.corner (.inr β)
  have one_le : (1 : ℝ) ≤ s := hb
  have B_le : |B| ≤ X.U * s := by
    grw [abs_sum_le_sum_abs, NNReal.coe_sum, mul_sum]
    gcongr with β
    grw [abs_mul, NNReal.abs_eq, abs_corner_le, mul_comm]
  have level : |-(B + γ) / s| ≤ X.N + X.U :=
    calc _ ≤ (X.U * s + X.N * s) / s := by
          grw [abs_div, abs_neg, NNReal.abs_eq, abs_add_le, B_le, abs_of_nonneg hγ.1, hγ.2,
            ← le_mul_of_one_le_right N_mem.1 one_le]
      _ = _ := by field
  -- The mean comes from a point `ζ` of negligible height, so the term in the norm decides.
  let ζ := X.weightPoint (b · / s)
  have low : HasNegligibleHeight ζ := hasNegligibleHeight_weightPoint div_sum_le_maxExponent
  have J_pos := X.J_pos
  have tight := calc residualHeight X.t₀ η ζ
    _ ≤ X.ht ζ + X.J / X.U ^ 2 * ‖ζ‖ :=
      residualHeight_le_residualHeight_zero.trans_eq residualHeight_zero
    _ ≤ X.J / X.U ^ 24 + X.J / X.U ^ 2 * X.U ^ 2 := by grw [low.ht_le, low.norm_le]
    _ ≤ 2 * X.J := X.scales.le_monomial
  have translate : residualHeight X.t₀ η (ζ.shift (-(B + γ) / s / X.errorRatio)) ≤ ε 1 :=
    residualHeight_shift_div_le tight (by linarith [X.le_errorRatio]) level
  exact ⟨_, reducesWithNoise_weightGE γ, translate.trans (error_mono hj)⟩

/-- **Distributions have small residual height.** Under the blocks `β` of `I` let `z` be fractions
`M / t₀ ^ i` with `i ≤ κ β` and `M ∈ R` of house at most `t₀ ^ i e ^ J` (`HasDenominatorLE`), with
`κ` at most the largest exponent. Take the distributions at `z` of order at most `θ` in these
blocks, with `θ` between `0` and the degree scale `N`. Their height, less the part that these
denominators explain (`HasSmallResidualHeight`), is at most `ρ ^ j` times the unit `J` of heights
for `j ≥ 3 b`, where `ρ` is the error ratio and `b` the number of blocks. -/
theorem hasSmallResidualHeight_distributionsAt (hκ : ∀ β, κ β ≤ X.maxExponent) {I}
    (poles : ∀ β ∈ I, X.HasDenominatorLE (z · β.1) (κ β)) (hθ : θ ∈ Set.Icc 0 X.N)
    (hj : 3 * 𝔟 ≤ j) :
    HasSmallResidualHeight (X.weightPoint κ) j fun k => (P k).distributionsAt (z k) I θ := by
  -- The distributions are a meet of at most `1 + 2 b` translates of the filtrations `x`, `y` by
  -- digits of `(X + z V, V)`. These have steps in one lattice `D k`, where inner products are
  -- additive.
  choose D _ flat steps using fun k => IsFlat.exists_isDistributive <|
    (X.spectralMeasure k).isFlat_range_piFiltration (X.shearedModel k (z k))
  have x_steps (k β) : ((P k).x β (z k β.1)).StepsIn (D k) :=
    steps k _ ⟨_, digitFiltrationModP_single⟩
  have y_steps (k) (b : _ → ℝ≥0) : (coneSum univ fun β => b β • (P k).y β).StepsIn (D k) :=
    steps k _ ⟨_, digitFiltrationModP_weight uniform_shearedModel⟩
  -- So among the families with steps in `D` each meet raises the error exponent by one.
  let Small (i E) := HasSmallResidualHeight (X.weightPoint κ) i E ∧ ∀ k, (E k).StepsIn (D k)
  have meet {i E E'} : Small i E → Small i E' → Small (i + 1) (E ⊓ E') := by
    rintro ⟨low, mem⟩ ⟨low', mem'⟩
    refine ⟨?_, fun k t => (D k).inf_mem (mem k t) (mem' k t)⟩
    exact low.inf (hasNegligibleHeight_weightPoint hκ) (reducesWithNoise_weightPoint hκ) low'
      fun k => (flat k).additive (y_steps k κ) (mem k) (mem' k)
  have meets {i E} {s : Finset (WittIndex C n)} {V : _ → X.FiltrationsModP} (hi : 0 < i)
      (h : Small i E) (h' : ∀ β ∈ s, Small 1 (V β)) :
      Small (i + #s) fun k => s.fold (· ⊓ ·) (E k) (V · k) := by
    induction s using Finset.cons_induction with
    | empty => exact h
    | cons β s _ ih =>
      obtain ⟨new, others⟩ := (forall_mem_cons ..).1 h'
      have raised : Small (i + #s) (V β) := ⟨new.1.mono (by omega), new.2⟩
      simpa only [fold_cons, card_cons] using! meet raised (ih others)
  -- Each condition on a weight is a translate of a weighted mean of the `y β`.
  have weight (ω) (hω : 1 ≤ ∑ β, ω β) : Small 1 fun k => (P k).weightGE ω 0 :=
    ⟨hasSmallResidualHeight_weightGE hω ⟨le_rfl, N_mem.1⟩ one_pos,
      fun k => (y_steps k (ω · / ∑ β, ω β)).shift _⟩
  -- Each condition on the order is a translate of the digits of `X + z V`, with `z = N / t₀ ^ i`.
  have order (β) (hβ : β ∈ I) : Small 1 fun k =>
      ((P k).x β (z k β.1)).shift ((θ - X.corner (.inl β)) / (P k).ρ) := by
    obtain ⟨i, hi, N, hN, eq⟩ := poles β hβ
    let l := θ - X.corner (.inl β)
    have level : |l| ≤ X.N + X.U := by
      grw [abs_sub, abs_of_nonneg hθ.1, hθ.2, abs_corner_le]
    have lt : 16 * (𝔟 * n) + 2 < X.errorRatio := by
      lia [X.mul_le_errorRatio, X.thousand_le_errorRatio]
    refine ⟨⟨_, (reducesWithNoise_linePoint eq).shift (l / X.errorRatio), ?_⟩,
      fun k => (x_steps k β).shift _⟩
    exact residualHeight_shift_div_le (residualHeight_linePoint_le hκ hi hN) (mod_cast lt) level
  -- The window is the meet of the conditions on the mean weight and on the `b` single weights.
  have := X.nonempty_wittIndex
  have window : Small (1 + 𝔟) fun k => (P k).window := by
    unfold DistributionFiltrations.window
    exact meets one_pos (weight 1 DistributionFiltrations.one_le_sum_one)
      fun β _ => weight (Pi.single β 1) (by simp)
  -- The distributions are the meet of the window and the `#I ≤ b` conditions on the order.
  have distributions : Small (1 + 𝔟 + #I) fun k => (P k).distributionsAt (z k) I θ := by
    unfold DistributionFiltrations.distributionsAt
    exact meets (by omega) window order
  exact distributions.1.mono (by lia [card_le_univ I, X.card_pos])

/-- The distributions of order at most `θ`, `0 ≤ θ ≤ N`, at points whose coordinates under the
blocks of `I` are small elements of `R` have small height: at most `ρ ^ j J` for `j ≥ 3 b`, as
above. -/
theorem hasSmallHeight_distributionsAt {I} (small : ∀ β ∈ I, X.HasDenominatorLE (z · β.1) 0)
    (hθ : θ ∈ Set.Icc 0 X.N) (hj : 3 * 𝔟 ≤ j) :
    X.HasSmallHeight j fun k => (P k).distributionsAt (z k) I θ := by
  have zero : X.weightPoint 0 = 0 := by
    simpa using! weightPoint_mul (X := X) 0 0
  rw [HasSmallHeight, ← zero]
  exact hasSmallResidualHeight_distributionsAt (fun _ => zero_le) small hθ hj

/-! ### The hypothesis of the Liouville inequality -/

variable (X z) in
/-- The hypothesis of the Liouville inequality on `p`-adic points `z`. Let `r = maxExponent`. For
each block `(c, i)` in the set `T` the coordinate `z c` is a fraction with the denominator `t₀ ^ j`,
`j ≤ r ω c` (`HasDenominatorLE`). The coordinate `z c₀` is a reduced fraction near one with the
largest denominator `t₀ ^ r`, so that its numerator is as large as this. -/
structure HasPolesAndNumerator (T : Finset (WittIndex C n)) (ω : C → ℝ≥0) (c₀ : C) : Prop where
  /-- Under a block `(c, i) ∈ T` the denominator of `z c` has order at most `r ω c`. -/
  hasDenominatorLE : ∀ β ∈ T, X.HasDenominatorLE (z · β.1) (X.maxExponent * ω β.1)
  /-- So the denominators divide `t₀ ^ r`. -/
  weight_le_one : ω ≤ 1
  /-- The coordinate `c₀` has the largest denominator. -/
  weight_eq_one : ω c₀ = 1
  /-- The block of depth one over `c₀` belongs to `T`. -/
  first_mem : X.firstWittCoord c₀ ∈ T
  /-- The coordinate `z c₀` is `1 + M / t₀ ^ r`, with `M` prime to `t₀` and of house at most
  `t₀ ^ r / 2`. -/
  exists_numerator : ∃ M : 𝓞 F, HasDominantDenominator M (X.t₀ ^ X.maxExponent) ∧
    ∀ᶠ k in 𝒰, X.t₀ ^ X.maxExponent * z k c₀ = k.2.toPadicInt (X.t₀ ^ X.maxExponent + M)

omit [DecidableEq C] in
/-- The weights are not all small, so that a weighted mean (`weightGE`) is defined. -/
theorem HasPolesAndNumerator.one_le_sum {T ω c₀} (x : X.HasPolesAndNumerator z T ω c₀) :
    1 ≤ ∑ β : WittIndex C n, ω β.1 :=
  x.weight_eq_one.ge.trans
    (single_le_sum (f := fun β => ω β.1) (by simp) (mem_univ (X.firstWittCoord c₀)))

omit [DecidableEq C] in
/-- The allowed orders `r ω c` of denominators are at most `r = maxExponent`. -/
theorem HasPolesAndNumerator.mul_weight_le {T ω c₀} (x : X.HasPolesAndNumerator z T ω c₀)
    (β : WittIndex C n) : X.maxExponent * ω β.1 ≤ X.maxExponent :=
  mul_le_of_le_one_right' (x.weight_le_one β.1)

-- The logarithm of the largest denominator.
local notation "D" => (X.maxExponent * Real.log X.t₀ : ℝ)

omit [DecidableEq C] in
/-- Let `D` be the logarithm of the largest denominator, `ν ≥ D - 1` that of the numerator,
`0 ≤ g ≤ N` and `γ + 2 ≤ g`. Then the gain `g ν` from divisibility exceeds the cost `γ D` of
denominators by at least `D`. -/
theorem le_gain_sub_cost {ν g : ℝ} (le_ν : D - 1 ≤ ν) (hg : g ∈ Set.Icc 0 X.N) (gap : γ + 2 ≤ g) :
    D ≤ g * ν - γ * D := by
  have g_le := calc g
    _ ≤ X.N := hg.2
    _ ≤ X.J := X.scales.le_monomial
    _ ≤ D := by simpa using X.pow_mul_J_le zero_le
  linear_combination g_le + D * gap + mul_le_mul_of_nonneg_left le_ν hg.1

/-! ### Approximations to a Dirac mass and the Liouville inequality -/

variable (X o) in
/-- The family `U` is an approximation of small height to the Dirac mass at `o` in the blocks of
`I`. (The Dirac mass itself has large height if `o` has.) The error exponent `j` grows with each
use of a rule below, and what `U` annihilates vanishes at `o` as long as `j + 2 ≤ 10 b`
(`relVal_lt`). -/
structure NearlyContains (I : Finset (WittIndex C n)) (j : ℕ) (U : X.FiltrationsModP) : Prop where
  /-- The height is at most `ρ ^ j J`. -/
  hasSmallHeight : X.HasSmallHeight j U
  /-- Let `E` be the Dirac mass. The integral over `a` of the dimension of `E_a` modulo `U_a`, which
  is zero if `E ≤ U`, is at most `ρ ^ j J / D` at almost all stages, where `D` is the logarithm of
  the largest denominator. -/
  relVal_le : ∀ᶠ k in 𝒰, D * relVal ((P k).distributionsAt (o k) I 0) (U k) ≤ ε j

namespace NearlyContains

open DistributionFiltrations

variable {I I' : Finset (WittIndex C n)} {U U' : X.FiltrationsModP}

/-- A family of small height that contains the Dirac mass nearly contains it. -/
theorem of_le (low : X.HasSmallHeight j U)
    (le : ∀ᶠ k in 𝒰, (P k).distributionsAt (o k) I 0 ≤ U k) : X.NearlyContains o I j U :=
  ⟨low, le.mono fun k le => by
    rw [relVal_of_le le, mul_zero]
    positivity [X.J_pos]⟩

variable (h : X.NearlyContains o I j U)
include h

/-- The Dirac mass in more blocks is smaller. -/
theorem mono (subset : I ⊆ I') : X.NearlyContains o I' j U :=
  ⟨h.hasSmallHeight, h.relVal_le.mono fun k rel_le => by
    grw [relVal_mono (distributionsAt_anti subset) le_rfl, rel_le]⟩

/-- In a join with a family of small height the heights add, and the error does not grow. -/
theorem sup (low : X.HasSmallHeight j U') : X.NearlyContains o I (j + 1) (U ⊔ U') :=
  ⟨h.hasSmallHeight.sup low, h.relVal_le.mono fun k rel_le => by
    grw [relVal_mono le_rfl (le_sup_left (b := U') k), rel_le, error_mono j.le_succ]⟩

/-- In a meet the heights and the errors add. -/
theorem inf (h' : X.NearlyContains o I j U') : X.NearlyContains o I (j + 1) (U ⊓ U') := by
  refine ⟨h.hasSmallHeight.inf h'.hasSmallHeight, ?_⟩
  filter_upwards [h.relVal_le, h'.relVal_le] with k rel_le rel_le'
  grw [Pi.inf_apply, relVal_inf_le, mul_add, rel_le, rel_le', ← two_mul, mul_error_le 2]

/-- **The error is below what jet duality detects.** Let `d` be the integral over `a` of the
dimension of the step `a` of the Dirac mass modulo `U_a` (`relVal`). If `U` annihilates a polynomial
that does not vanish at `o`, then `d ≥ 1 / (8 ρ ^ (10 b + 1))` (`JetDuality.le_relVal`, for all `b`
blocks). For `j + 2 ≤ 10 b` the number `d` is smaller at almost all stages, as
`d ≤ ρ ^ j J / D` and `D ≥ ρ ^ (20 b) J`. -/
theorem relVal_lt (hj : j + 2 ≤ 10 * 𝔟) :
    ∀ᶠ k in 𝒰, relVal ((P k).distributionsAt (o k) I 0) (U k) <
      1 / (8 * X.errorRatio ^ (10 * 𝔟 + 1)) := by
  filter_upwards [h.relVal_le] with k rel_le
  have J_pos := X.J_pos
  have le_ρ := X.le_errorRatio
  have le_D : ε (j + (10 * 𝔟 + 2)) ≤ D := X.pow_mul_J_le (by lia)
  have D_pos : (0 : ℝ) < D := le_D.trans_lt' (by positivity)
  calc relVal ((P k).distributionsAt (o k) I 0) (U k)
    _ ≤ ε j / D := (le_div_iff₀' D_pos).2 rel_le
    _ ≤ ε j / ε (j + (10 * 𝔟 + 2)) := by gcongr
    _ = 1 / (X.errorRatio * X.errorRatio ^ (10 * 𝔟 + 1)) := by field
    _ < 1 / (8 * X.errorRatio ^ (10 * 𝔟 + 1)) := by
        -- It remains to see that `8 < ρ`.
        gcongr
        linarith

variable {ω : C → ℝ≥0} {c₀ : C} (x : X.HasPolesAndNumerator o I ω c₀) {g : ℝ} (gap : γ + 2 ≤ g)
include x gap

-- The window, where all weights are nonnegative; the distributions of `ω`-weight at least `t`; and
-- those of order at most `g` at `0` in the first Witt coordinate of `c₀`.
local notation "𝒲" => fun k => DistributionFiltrations.window (P k)
local notation "Z" t:max => fun k => DistributionFiltrations.weightGE (P k) (ω ∘ Sigma.fst) t
local notation "O" => fun k =>
  DistributionFiltrations.distributionsAt (P k) 0 {firstWittCoord X c₀} g

omit h in
/-- The Liouville inequality over `F` (`liouville_inequality_filtration`) for the points that stand
for families modulo primes (`ReducesWithNoise`). Let `U` lie in the window and contain its part of
weight at least `N`, and let `0 ≤ g ≤ N`, `γ + 2 ≤ g`. Let `o` satisfy `HasPolesAndNumerator`: under
the blocks of `I` its coordinates are fractions whose denominators divide `t₀ ^ r`, and one is a
reduced fraction near one with this denominator. Let `T` stand for the Dirac mass at `o`, `U₀`
for `U`, and `K₀` for the span of the parts of `U` of weight at least `γ` and of order at most `g`
at `0`. Let `ρ ^ j J` bound the heights of `U₀` and `K₀`, and that of `T` less the part due to the
denominators of `o`, each increased by `J / U²` times the norm (`residualHeight`; this `U` is the
scale). Write `d(T, Y)` for the integral over `a` of the dimension
of `T_a` modulo `Y_a` and `D` for the logarithm of the largest denominator. Then
`D d(T, K₀) ≤ (1 + 3 N) D d(T, U₀) + 15 ρ ^ (j + 1) J`. -/
theorem mul_relVal_le_of_reducesWithNoise (hg : g ∈ Set.Icc 0 X.N)
    (U_mem : U ∈ Set.Icc (Z X.N ⊓ 𝒲) 𝒲) {U₀ K₀ : X.toFiltrationCone}
    (E_name : X.smallIntegers.ReducesWithNoise (fun k => (P k).distributionsAt (o k) I 0) T)
    (U_name : X.smallIntegers.ReducesWithNoise U U₀)
    (K_name : X.smallIntegers.ReducesWithNoise (U ⊓ Z γ ⊔ U ⊓ O) K₀)
    (tight : residualHeight X.t₀ (X.weightPoint fun β => X.maxExponent * ω β.1) T ≤ ε j)
    (U_low : residualHeight X.t₀ 0 U₀ ≤ ε j) (K_low : residualHeight X.t₀ 0 K₀ ≤ ε j) :
    D * relVal T K₀ ≤ (1 + 3 * X.N) * (D * relVal T U₀) + 15 * ε (j + 1) := by
  -- Check the hypotheses of `liouville_inequality_filtration`, under their names there. Each
  -- inclusion of points comes from the same inclusion of families (`ReducesWithNoise.le`).
  -- The weight `t` lies at the index `l - t / s / ρ` of the mean `ζ` of the `V`.
  let ρ : ℝ := X.errorRatio
  let s := ∑ β : WittIndex C n, ω β.1
  let ζ := X.weightPoint (ω ·.1 / s)
  let B := ∑ β : WittIndex C n, ω β.1 * X.corner (.inr β)
  let l := -B / s / ρ
  have Z_name (t) : X.smallIntegers.ReducesWithNoise (Z t) (ζ.shift (l - t / s / ρ)) := by
    rw [show l - t / s / ρ = -(B + t) / s / ρ by ring]
    exact reducesWithNoise_weightGE t
  -- The Dirac mass `E` lies in the window, so it has weight `≥ 0`.
  let E (k) := (P k).distributionsAt (o k) I 0
  have E_le : E ≤ 𝒲 := fun _ => (le_distributionsAt_iff.1 le_rfl).1
  have weights : T ≤ ζ.shift l := by
    simpa using E_name.le (Z_name 0) fun k => (E_le k).trans (window_le x.one_le_sum)
  have heavy : (T ⊔ U₀) ⊓ ζ.shift (l - X.N / s / ρ) ≤ U₀ :=
    ((E_name.sup U_name).inf (Z_name X.N)).le U_name <|
      calc (E ⊔ U) ⊓ Z X.N ≤ Z X.N ⊓ 𝒲 := by grw [sup_le E_le U_mem.2, inf_comm]
        _ ≤ U := U_mem.1
  have K_le : K₀ ≤ U₀ := K_name.le U_name (by simp)
  have heavy' : U₀ ⊓ ζ.shift (l - γ / s / ρ) ≤ K₀ :=
    (U_name.inf (Z_name γ)).le K_name le_sup_left
  -- The order `θ` in `c₀` lies at the index `a θ` of `ξ'` at `o c₀ = w / t₀ ^ r`, of `ξ` at `0`.
  -- The Dirac mass has order `0` at `o`. In `U` the bound on the order at `0` needs no window.
  obtain ⟨M, far, fraction⟩ := x.exists_numerator
  let w := X.t₀ ^ X.maxExponent + M
  let β := X.firstWittCoord c₀
  let ξ' := X.linePoint β X.maxExponent w
  let ξ := X.linePoint β 0 0
  let a (θ : ℝ) := (θ - X.corner (.inl β)) / ρ
  have ξ'_name : X.smallIntegers.ReducesWithNoise (fun k => (P k).x β (o k c₀)) ξ' :=
    reducesWithNoise_linePoint fraction
  have ξ_name : X.smallIntegers.ReducesWithNoise (fun k => (P k).x β 0) ξ :=
    reducesWithNoise_linePoint (by simp)
  have below : T ≤ ξ'.shift (a 0) := E_name.le (ξ'_name.shift (a 0))
    fun _ => (le_distributionsAt_iff.1 le_rfl).2 β x.first_mem
  have low_order : (U ⊓ fun k => ((P k).x β 0).shift (a g)) ≤ U ⊓ O :=
    le_inf inf_le_left fun k =>
      le_distributionsAt_iff.2 ⟨inf_le_of_left_le (U_mem.2 k), by simp [a, ρ, β]⟩
  have order : U₀ ⊓ ξ.shift (a 0 + g / ρ) ≤ K₀ := by
    rw [show a 0 + g / ρ = a g by ring]
    exact (U_name.inf (ξ_name.shift (a g))).le K_name (le_sup_of_le_right low_order)
  -- The denominators are `s r ζ`, and the factor `s` cancels in the cost of a weight `t`.
  have s_ne : s ≠ 0 := (one_pos.trans_le x.one_le_sum).ne'
  have η_eq : (X.weightPoint fun β => X.maxExponent * ω β.1) = (s * X.maxExponent) • ζ := by
    simp [ζ, ← weightPoint_mul, mul_comm s, mul_assoc, s_ne]
  have cost (t) :
      t / s / ρ * ((s * X.maxExponent : ℝ≥0) * normalizedLogAbsNorm ((X.t₀ : 𝓞 F) : F)) =
      t / ρ * D := by
    simp only [NNReal.coe_mul, NNReal.coe_natCast, map_natCast, normalizedLogAbsNorm_natCast]
    field
  -- The numerator `w` has a mean log norm `ν ≥ D - 1`, so the slope is at least `D / ρ`.
  let ν := normalizedLogAbsNorm ((w : 𝓞 F) : F)
  obtain ⟨coprime, le_ν : D - 1 ≤ ν, ν_le : ν ≤ X.U * X.J⟩ :=
    isCoprime_and_normalizedLogAbsNorm_mem far
  have gain : D ≤ g * ν - γ * D := le_gain_sub_cost le_ν hg gap
  have slope := calc D / ρ
    _ ≤ (g * ν - γ * D) / ρ := by grw [← gain]
    _ = g / ρ * ν - γ / ρ * D := by ring
  -- The lattices of `ξ'` and `ξ` nearly agree at `w`, so the inequality over `F` applies.
  have congruent : (X.divisorPairing w).defect ξ' ξ ≤ X.J / X.U ^ 7 := defect_linePoint_le far rfl
  have low' : HasNegligibleHeight ξ := hasNegligibleHeight_linePoint
  have bound :
      D / ρ * (relVal T K₀ - relVal T U₀) ≤ 3 * (X.N / ρ * D) * relVal T U₀ + 15 * ε j := by
    rw [← cost γ] at slope
    rw [← cost X.N]
    exact liouville_inequality_filtration X.normalizedLogAbsNorm_t₀_le
      (hasNegligibleHeight_weightPoint x.mul_weight_le)
      coprime ν_le η_eq low' congruent weights below heavy K_le heavy' order slope tight U_low K_low
  have le_ρ : 1000 ≤ ρ := le_errorRatio
  calc _ = D * relVal T U₀ + ρ * (D / ρ * (relVal T K₀ - relVal T U₀)) := by field
    _ ≤ D * relVal T U₀ + ρ * (3 * (X.N / ρ * D) * relVal T U₀ + 15 * ε j) := by grw [bound]
    _ = _ := by field

/-- **Liouville inequality for filtrations modulo primes.** Let `U` be an approximation of small
height to the Dirac mass at `o` in the blocks of `I`, with the error exponent `j`
(`NearlyContains`). Then so is the span of the parts of `U` of `ω`-weight at least `γ` and of order
at most `g` at `0` in `c₀`, with the error exponent `j + 4`. The `ω`-weight gives a block over the
variable `c` the weight `ω c` (`weightGE`). The hypotheses, with `r = maxExponent`:
* under the blocks of `I` the coordinates are `o c = M / t₀ ^ i`, with `i ≤ r ω c` and `M ∈ R` of
  house at most `t₀ ^ i e ^ J`; `o c₀ = w / t₀ ^ r` with `w` prime to `t₀` and
  `house (w - t₀ ^ r) ≤ t₀ ^ r / 2`; `ω ≤ 1 = ω c₀`; and the first block of `c₀` lies in `I`
  (`HasPolesAndNumerator`);
* the order exceeds the weight: `0 ≤ γ` and `γ + 2 ≤ g ≤ N`, the degree scale;
* `j ≥ 3 b` for `b` blocks, so that `ρ ^ j J` bounds the residual height of the Dirac mass
  (`hasSmallResidualHeight_distributionsAt`);
* `U` lies in the window (all weights are nonnegative) and contains the part of the window of
  `ω`-weight at least `N`. -/
theorem liouville (hγ : 0 ≤ γ) (hg : g ≤ X.N) (hj : 3 * 𝔟 ≤ j)
    (U_mem : U ∈ Set.Icc (Z X.N ⊓ 𝒲) 𝒲) : X.NearlyContains o I (j + 4) (U ⊓ Z γ ⊔ U ⊓ O) := by
  -- For the polynomials that the filtrations annihilate this imitates Liouville's argument. Let
  -- `A`, `B` be small integral polynomials with `A(o) = B(o)`, where `A` has `ω`-weighted degree
  -- `γ` and `B` has order `g` at `0` in `c₀`. Then `t₀ ^ (r γ) A(o)` is an integer of size about
  -- `t₀ ^ (r γ)` divisible by `w ^ g`, of size about `t₀ ^ (r g)`, so it is zero if `γ < g`.
  -- Bound the height of the span `K` directly, and the size of the Dirac mass modulo `K` over `F`.
  have Z_low : X.HasSmallHeight j (Z γ) :=
    hasSmallResidualHeight_weightGE x.one_le_sum ⟨hγ, by linarith⟩ (by lia [X.card_pos])
  have g_mem : g ∈ Set.Icc 0 X.N := ⟨by linarith, hg⟩
  have O_low : X.HasSmallHeight j O := hasSmallHeight_distributionsAt
    (fun _ _ => X.hasDenominatorLE_of_eq R.zero_mem_logHouseBall (by simp)) g_mem hj
  have hK : X.HasSmallHeight (j + 2) (U ⊓ Z γ ⊔ U ⊓ O) :=
    (h.hasSmallHeight.inf Z_low).sup (h.hasSmallHeight.inf O_low)
  refine ⟨hK.mono (by omega), ?_⟩
  -- Points over `F` reduce with noise to `U`, to `K` and to the Dirac mass, whose height is due to
  -- denominators. Relative means are limits, so their bounds pass between `F` and almost all
  -- stages.
  obtain ⟨T, E_name, tight⟩ := hasSmallResidualHeight_distributionsAt (j := j + 2) x.mul_weight_le
    x.hasDenominatorLE ⟨le_rfl, N_mem.1⟩ (by omega)
  obtain ⟨U₀, U_name, U_low⟩ := h.hasSmallHeight.mono (j.le_add_right 2)
  obtain ⟨K₀, K_name, K_low⟩ := hK
  have near : D * relVal T U₀ ≤ ε j :=
    le_of_tendsto ((E_name.tendsto_relVal U_name).const_mul _) h.relVal_le
  refine ((E_name.tendsto_relVal K_name).const_mul _).eventually_le_const ?_
  have factor : 1 + 3 * X.N < X.errorRatio := by
    unfold N
    linarith [X.le_errorRatio]
  calc D * relVal T K₀
    _ ≤ (1 + 3 * X.N) * (D * relVal T U₀) + 15 * ε (j + 3) :=
        mul_relVal_le_of_reducesWithNoise x gap g_mem U_mem E_name U_name K_name tight U_low K_low
    _ < ε (j + 1) + 15 * ε (j + 3) := by
        grw [near, pow_succ' _ j, mul_assoc]
        gcongr
        positivity [X.J_pos, X.thousand_le_errorRatio]
    _ ≤ 16 * ε (j + 3) := by linarith [X.error_mono (show j + 1 ≤ j + 3 by omega)]
    _ ≤ ε (j + 4) := mul_error_le 16

/-- **Cutting by weight and order.** This is `liouville` for any approximation `U` of small height
to the Dirac mass at `o` (`NearlyContains`). Add the distributions of `ω`-weight at least `N` and
take the part `Y` in the window, where all weights are nonnegative; under jet duality it
annihilates the polynomials of degree at most `N - 10 b` that `U` does. If `0 ≤ γ`,
`γ + 2 ≤ g ≤ N` and `j ≥ 3 b`, the sum of the parts
of `Y` of `ω`-weight at least `γ` and of order at most `g` at `0` in `c₀` is such an approximation
too, with the error exponent raised by six. -/
theorem cut (hγ : 0 ≤ γ) (hg : g ≤ X.N) (hj : 3 * 𝔟 ≤ j) :
    let Y := (U ⊔ Z X.N) ⊓ 𝒲
    X.NearlyContains o I (j + 6) (Y ⊓ Z γ ⊔ Y ⊓ O) := by
  -- The window contains the Dirac mass, and it is `distributionsAt o ∅`.
  have window : X.NearlyContains o I (j + 1) 𝒲 :=
    of_le (hasSmallHeight_distributionsAt (z := o) (I := ∅) (by simp) N_mem (by omega))
      (.of_forall fun _ => (le_distributionsAt_iff.1 le_rfl).1)
  have heavy : X.NearlyContains o I (j + 1) (U ⊔ Z X.N) :=
    h.sup (hasSmallResidualHeight_weightGE x.one_le_sum N_mem (by lia [X.card_pos]))
  exact (heavy.inf window).liouville x gap hγ hg (by omega)
    ⟨inf_le_inf_right _ le_sup_right, inf_le_right⟩

end NearlyContains

end JetScales

end WittVanishing
