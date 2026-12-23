import New.WittVanishing.Atlas.Basic
import New.WittVanishing.Gluing.PartitionOfUnity
import New.WittVanishing.Range

/-!
# The numbers that glue the charts

This folder reduces the Witt vanishing theorem (step 8) for many charts to its case of one chart
(`OneDenominator`). A point `x` over a number field `F` is integral at each place in a chart that
depends on the place. A partition of unity into integers turns these local conditions into equations
between algebraic integers, which become the variables of a single chart. Read this file (the
integers, by `PartitionOfUnity`), `GluedSystem` (the single chart), then `Pullback` (back to the
atlas). `WittVanishing.Main` draws the conclusion (`Atlas.exists_vanishingChain`).

The case of one denominator (`HasVanishing`) allows only powers of one integer `M` as denominators,
and has a single multiplier, a power of a number `t ∈ ℕ` that it supplies for `M` (in the proof
prime to `M`). So `M` is made a multiple of all denominators in use, and `t ^ c`, `c = Y¹⁶`, is
split into terms `N_f = K_f λ_f / ϑ`, one for each chart `f` of a family, with `λ_f` its multiplier
and `K_f` an integer of bounded house. Bounds for all `λ_f G` then bound `ϑ t ^ c G = ∑ K_f λ_f G`.
Here `ϑ ∈ F` is a multiple of the multipliers place by place: `ϑ / λ` is integral at a prime, and
small at infinity, for the chart chosen there. Example: `y = a / b` in lowest terms, `|a| > |b|`,
multipliers `y ^ m` (at `∞` and the primes of `b`) and `1`. One may take `ϑ = 1 / b ^ m` and for
`M` a power of `b`; then `t ^ c = K₁ a ^ m + K₂ b ^ m`.

The hypotheses come first (`Gluing`): an atlas, a point `x` over `F` with large
multipliers, an order `R` with modulus `I` (think of `𝓞 F` and `1`); `Y` bounds degrees and counts,
`H` heights. A table of the numbers follows them. Main result (`nonempty_partition`, at the
end): `∑ N_f = t ^ c` with `K_f`, `N_f` and `N_f z_f` in `R` and bounded, `z_f` the coordinates
of the chart. `GluedSystem` takes these integers as variables.
-/

open MvPolynomial NumberField Real Size Fintype

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) (R : OrderWithModulus F) (a s n Y : ℕ) (Λ H : ℝ) (x : ι ⊕ δ → F)

/-- The hypotheses under which the charts of the atlas `𝒜` are glued, by a partition of unity at the
point `x`, into one polynomial system: `H` is large, so that the case of one denominator holds
(`InVanishingRange`), the polynomials of `𝒜` have small degree and norm, and the multipliers `λ`
(common denominators of the charts) are large at `x` on average over the places. The point `x` has
coordinates indexed by `ι` and inverses of the inverted polynomials `𝒜.den` indexed by `δ`; `𝒜.J`
indexes the chart families. All numbers of this file are built from these data. They are the
hypotheses of the Witt vanishing theorem (`Atlas.exists_vanishingChain`). -/
structure Gluing : Prop extends InVanishingRange R a s n Y Λ H where
  /-- The width counts the variables, charts and coordinates of the atlas. -/
  width_le : 𝒜.width ≤ a
  /-- The polynomials of the atlas have degree at most `Y` and `ℓ¹`-norm at most `2 ^ Y` in the
  variables and the elements of `R` of log house at most `Λ` (`smallPolysOver`; in short, they have
  size `Y`). -/
  size : 𝒜.SizeLE Y (R.logHouseBall Λ)
  /-- The coordinates of `x` have height at most `H`, and in each chart family the average of
  `log |λ|_v` exceeds `γ`, the family's bound for weighted degrees in the coordinates of a chart
  (`ChartFamily.γ`), by at least `H / Y ^ 2`. -/
  hasLargeMultipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x

/-! ### The numbers, in the order of construction

| letter | name | meaning | bound |
| --- | --- | --- | --- |
| `ϑ` | `commonMultiple` | one for each family, by Minkowski | `h(ϑ) ≤ 4 Y⁵ H` |
| `Γ` | `projectiveCoord` | `Γ`, `Γ x`, `Γ ϑ` lie in `R` | log house `≤ 5 Y⁶ H` |
| `M` | `integralDenProduct` | `Γ ^ (Y² + 1) ∏ ϑ ∏ den(x)` | log house `< Y¹² H` |
| `t` | `denomBase` | from `HasVanishing` for `M` | `log t` about `H / Y⁸` |
| `K_f`, `N_f`, … | `Partition.term` | `N_f` times `ϑ / λ_f`, `1`, `z_f` | see `Partition.mem` |

The three kinds of numbers of a chart are indexed by `Option (Option CoordIndex)`: `none` for
`ϑ / λ` and `K`, `some none` for `1` and `N`, `some (some i)` for `z_i` and `N z_i`. A polynomial
has *size* `Y` if it is a sum of at most `2 ^ Y` signed products of at most `Y` variables and
elements of `R` of log house at most `Λ` (`smallPolysOver`); numbers are measured by height or log
house. -/

namespace Gluing

/-- The polynomials that the glued chart inverts, in the coordinates `ι` and one more variable for
each chart family `j`, which stands for the common multiple `ϑ_j` of its multipliers. At `i : δ` it
is `𝒜.den i`, and at `j : 𝒜.J` it is that variable, as the partition `N_f = K_f λ_f / ϑ_j` divides
by `ϑ_j`. -/
def extendedDen : δ ⊕ 𝒜.J → MvPolynomial (ι ⊕ 𝒜.J) (𝓞 F) :=
  Sum.elim (fun i ↦ rename .inl (𝒜.den i)) fun j ↦ X (.inr j)

variable {𝒜} {j : 𝒜.J}

/-- Upper bounds for `log |·|_v` at infinite places `v` of the numbers of a chart (`chartValue`). At
`none`, for `ϑ / λ`, it is `-γ - H / Y ^ 2 / 2`, with `γ` the family's bound for weighted degrees;
at `some none`, for `1`, it is `0`; at `some (some i)`, for the coordinate `z_i`, it is the
logarithmic bound `τ` that the family allows it (`coordWeight`). Raised by `Y ^ 16 log t + 1`, they
bound the log houses of the integers `N ϑ / λ`, `N`, `N z` (`Partition.mem`). -/
def logQuotientBound : Option (Option (𝒜.chartFamily j).CoordIndex) → ℝ
  | none => -((𝒜.chartFamily j).γ + H / Y ^ 2 / 2)
  | some o => o.elim 0 (𝒜.chartFamily j).coordWeight

variable {R a s n Y Λ H x} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢

/-! ### Counts

Inequalities between monomials in `Y` and `H` are decided by `InVanishingRange.magnitudes`. -/

/-- The inverses, coordinates and chart families are together at most `Y` in number. -/
theorem card_le : card δ + card ι + card 𝒜.J ≤ Y := by
  grind [𝒢.width_le, 𝒢.width_mem.2, Atlas.width]

variable (j) in
/-- The numbers `ϑ / λ`, `1`, `z_i` of all charts of a family are at most `Y` in number. -/
theorem card_prod_le :
    card ((𝒜.chartFamily j).ChartIndex × Option (Option (𝒜.chartFamily j).CoordIndex)) ≤ Y := by
  grw [card_prod, card_option, card_option, ← 𝒢.width_mem.2, ← 𝒢.width_le, Atlas.width,
    ← Finset.single_le_sum_of_canonicallyOrdered (Finset.mem_univ j), ← le_add_self]

variable (j) in
theorem card_chartIndex_le : card (𝒜.chartFamily j).ChartIndex ≤ Y :=
  (Fintype.card_le_of_surjective _ Prod.fst_surjective).trans (𝒢.card_prod_le j)

/-- The polynomial `1` and the coordinates of a chart have size `Y`. -/
theorem coord_mem_smallPolysOver (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o : Option _, o.elim 1 ((𝒜.chartFamily j).coord f) ∈ smallPolysOver Y (R.logHouseBall Λ) _
  | none => one_mem_smallPolyValues
  | some i => 𝒢.size.coord j f i

/-! ### The common multiples `ϑ` -/

local notation "λ(" f ")" => aeval x (ChartFamily.multiplier (Atlas.chartFamily 𝒜 j) f)

omit 𝒢 in
variable (x) in
/-- The numbers of the chart `f` that are asked to be local integers, for a number `ϑ`: the quotient
`ϑ / λ` at `none`, the number `1` at `some none`, and the coordinate `i` of the chart at
`some (some i)`. -/
def chartValue (ϑ : F) (f : (𝒜.chartFamily j).ChartIndex) :
    Option (Option (𝒜.chartFamily j).CoordIndex) → F
  | none => ϑ / λ(f)
  | some o => aeval x (o.elim 1 ((𝒜.chartFamily j).coord f))

variable (j) in
/-- There is `ϑ ≠ 0` such that each place `v` has a chart of the family `j`, with multiplier
`λ ≠ 0`, in which the numbers `ϑ / λ`, `1` and `z` are near `R`: congruent to an element of `R`
modulo `I` if `v` is a prime, and bounded by `logQuotientBound` if `v` is infinite. In particular
`log |ϑ / λ|_v ≤ -γ - H / Y ^ 2 / 2` at infinity, for the bound `γ` of the family. -/
theorem exists_ne_zero_isNear_chartValue : ∃ ϑ ≠ 0, ∀ v : Place F, ∃ f, λ(f) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x ϑ f o) v := by
  -- Take the charts with large multipliers. Apply Minkowski's theorem to the log radii
  -- `log |λ|_v`, lowered at the infinite places by `γ` and half of the surplus. The other half
  -- reaches the threshold.
  obtain ⟨chart, near, multiplier_ne, le_mean⟩ := 𝒢.hasLargeMultipliers.exists_chart j
  let r (v : Place F) := log (v.abs λ(chart v)) + v.arch * logQuotientBound Y H (j := j) none
  have finite := hasFiniteSupport_log_abs_apply (λ(·)) chart
  have volume : R.minkowskiThreshold ≤ placeAverage r := by
    rw [placeAverage_add, placeAverage_arch_mul, logQuotientBound]
    linarith [le_mean, 𝒢.minkowskiThreshold_le]
  obtain ⟨ϑ, ne_zero, ϑ_le⟩ : ∃ ϑ ≠ 0, ∀ v : Place F, v.abs ϑ ≤ exp (r v - R.modulusSize v) :=
    R.exists_ne_zero_abs_le (by fun_prop) (by simp [r, add_mem]) volume
  refine ⟨ϑ, ne_zero, fun v ↦ ⟨chart v, multiplier_ne v, fun
    | none => .of_abs_le ?_
    | some none => ?_
    | some (some i) => near v i⟩⟩
  · -- The quotient `ϑ / λ` lies locally in the modulus at a prime, and is small at infinity.
    have pos := v.abs.pos (multiplier_ne v)
    grw [chartValue, map_div₀, div_le_iff₀' pos, ϑ_le, add_sub_assoc, exp_add, exp_log pos]
  · simpa [chartValue] using! R.isNear_one v

variable (j) in
/-- The common multiple `ϑ` of the chart family `j`: a nonzero element of `F`, not an integer in
general, such that each place has a chart, of multiplier `λ`, in which the coordinates and `ϑ / λ`
are near `R`, with `ϑ / λ` at most `exp (-γ - H / Y ^ 2 / 2)` at infinity. It turns the large mean
of `log |λ|_v` into one more local integer `ϑ / λ`, whose bound at infinity more than offsets the
bound `γ` for `λ G`. -/
def commonMultiple : F := (𝒢.exists_ne_zero_isNear_chartValue j).choose

local notation "ϑ" => commonMultiple j 𝒢

theorem commonMultiple_ne_zero : ϑ ≠ 0 :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.1

variable (j) in
theorem exists_isNear_chartValue (v : Place F) : ∃ f, λ(f) ≠ 0 ∧
    ∀ o, R.IsNear (logQuotientBound Y H o) (chartValue x ϑ f o) v :=
  (𝒢.exists_ne_zero_isNear_chartValue j).choose_spec.2 v

/-- The coordinates of `x` followed by the numbers `ϑ` of the families (`commonMultiple`). The `ϑ`
join the point as functions are multiplied and divided by them. -/
def extendedPoint : ι ⊕ 𝒜.J → F := Sum.elim (x ∘ .inl) (𝒢.commonMultiple ·)

/-- The extended denominators are invertible at the extended point. -/
theorem extendedDen_mul_inv : ∀ i, aeval 𝒢.extendedPoint (extendedDen 𝒜 i) *
    Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹ i = 1
  | .inl i => by simpa [extendedDen, aeval_rename] using! 𝒢.hasLargeMultipliers.isPoint i
  | .inr j => by simp [extendedDen, extendedPoint, 𝒢.commonMultiple_ne_zero]

/-- The bounds at infinity for `ϑ / λ`, `1` and `z_i` are at most `2 H` in absolute value, as `γ`
and the weights are at most `H`. -/
theorem abs_logQuotientBound_le :
    ∀ o : Option (Option (𝒜.chartFamily j).CoordIndex), |logQuotientBound Y H o| ≤ 2 * H
  | none => by
    grw [logQuotientBound, abs_neg, abs_add_le, 𝒢.hasLargeMultipliers.abs_γ_le]
    exact 𝒢.magnitudes.le_monomial
  | some none => abs_zero.trans_le 𝒢.magnitudes.pos_of_isMonomial.le
  | some (some i) => (𝒢.hasLargeMultipliers.abs_coordWeight_le j i).trans 𝒢.magnitudes.le_monomial

/-! ### Heights -/

/-- The point `x`, with the inverses of the inverted polynomials, has height at most `2 Y ^ 3 H`. -/
theorem affineAbsLogHeight_point_le : affineAbsLogHeight x ≤ Y * (2 * Y ^ 2 * H) := by
  -- There are at most `Y` entries, and an inverse has the height of the inverted polynomial.
  have card_le := 𝒢.card_le
  have pos := 𝒢.height_pos
  have coords_le : affineAbsLogHeight (fun l ↦ x (.inl l)) ≤ Y * H :=
    affineAbsLogHeight_le_mul (by grind [card_sum]) 𝒢.hasLargeMultipliers.height_le
  have entry_le : ∀ l, absLogHeight₁ (x l) ≤ 2 * Y ^ 2 * H
    | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
    | .inr i => calc absLogHeight₁ (x (.inr i))
      _ = absLogHeight₁ (aeval (fun l ↦ x (.inl l)) (𝒜.den i)) := by
          rw [eq_inv_of_mul_eq_one_right (𝒢.hasLargeMultipliers.isPoint i), absLogHeight₁_inv]
          rfl
      _ ≤ Y * (affineAbsLogHeight (fun l ↦ x (.inl l)) + (Λ + 1)) :=
          absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg (𝒢.size.den i) _
      _ ≤ Y * (Y * H + H) := by grw [coords_le, 𝒢.add_one_le]
      _ ≤ _ := 𝒢.magnitudes.le_monomial
  exact affineAbsLogHeight_le_mul (by grind [card_sum]) entry_le

/-- The value at `x` of a polynomial of size `Y` has height at most `3 Y ^ 4 H`. -/
theorem absLogHeight₁_aeval_le {P : MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (hP : P ∈ smallPolysOver Y (R.logHouseBall Λ) _) :
    absLogHeight₁ (aeval x P) ≤ 3 * Y ^ 4 * H := by
  grw [absLogHeight₁_aeval_le_of_mem_smallPolysOver 𝒢.coeffSize_nonneg hP,
    𝒢.affineAbsLogHeight_point_le, 𝒢.add_one_le]
  exact 𝒢.magnitudes.le_monomial

variable (j) in
/-- The common multiple `ϑ` has height at most `4 Y ^ 5 H`. -/
theorem absLogHeight₁_commonMultiple_le : absLogHeight₁ ϑ ≤ 4 * Y ^ 5 * H := by
  -- At each place `ϑ / λ` is near `R` for some multiplier `λ`. So `ϑ` is at most `λ`, up to a
  -- factor `exp (2 H)` at infinity.
  have pos := 𝒢.height_pos
  have local_le (v : Place F) : v.abs ϑ ≤ exp (v.arch * (2 * H) + log⁺ (⨆ f, v.abs λ(f))) := by
    obtain ⟨f, ne, near⟩ := 𝒢.exists_isNear_chartValue j v
    have quotient_le : v.abs (ϑ / λ(f)) ≤ exp (v.arch * (2 * H)) := by
      grw [← le_of_abs_le (𝒢.abs_logQuotientBound_le none)]
      exact (near none).abs_le
    grw [← div_mul_cancel₀ ϑ ne, map_mul, quotient_le, v.abs_le_exp_posLog_iSup (λ(·)), exp_add]
  -- There are at most `Y` multipliers.
  have multipliers_le : affineAbsLogHeight (λ(·)) ≤ Y * (3 * Y ^ 4 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_chartIndex_le j) fun f ↦
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)
  grw [absLogHeight₁_le_placeAverage
      (fun _ ↦ add_nonneg (by positivity) posLog_nonneg) local_le, placeAverage_add,
    placeAverage_arch_mul, ← affineAbsLogHeight_eq_placeAverage, multipliers_le]
  exact 𝒢.magnitudes.le_monomial

/-- In each chart the quotient `ϑ / λ` of the common multiple by the multiplier, the number `1` and
the coordinates (`chartValue`) have height at most `7 Y ^ 5 H`. -/
theorem absLogHeight₁_chartValue_le (f : (𝒜.chartFamily j).ChartIndex) :
    ∀ o, absLogHeight₁ (chartValue x ϑ f o) ≤ 7 * Y ^ 5 * H
  | none => by
    grw [chartValue, absLogHeight₁_div_le, 𝒢.absLogHeight₁_commonMultiple_le,
      𝒢.absLogHeight₁_aeval_le (𝒢.size.mult j f)]
    exact 𝒢.magnitudes.le_monomial
  | some o =>
    (𝒢.absLogHeight₁_aeval_le (𝒢.coord_mem_smallPolysOver f o)).trans 𝒢.magnitudes.le_monomial

/-! ### The common denominator `Γ` and the integer `M` -/

/-- The coordinates of `x` and the common multiples `ϑ` have a common denominator `Γ ≠ 0` such that
`Γ` (at `none`), `Γ x` and `Γ ϑ` lie in `R` and have log house at most `5 Y ^ 6 H`, for the bounds
`Y` for degrees and `H` for heights. -/
theorem exists_projectiveCoord : ∃ y : Option (ι ⊕ 𝒜.J) → 𝓞 F, y none ≠ 0 ∧
    (∀ l, y (some l) = 𝒢.extendedPoint l * y none) ∧
    ∀ o, y o ∈ R.logHouseBall (5 * Y ^ 6 * H) := by
  have pos := 𝒢.height_pos
  have height_le : affineAbsLogHeight 𝒢.extendedPoint ≤ Y * (4 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (by grind [𝒢.card_le, card_sum]) fun
      | .inl l => (𝒢.hasLargeMultipliers.height_le l).trans 𝒢.magnitudes.le_monomial
      | .inr j => 𝒢.absLogHeight₁_commonMultiple_le j
  refine R.exists_projective_coordinates _ ?_
  grw [height_le, 𝒢.minkowskiThreshold_le]
  exact 𝒢.magnitudes.le_monomial

/-- Small projective coordinates `(Γ : Γ x : Γ ϑ)` in `R` for the coordinates of `x` and the common
multiples `ϑ`: a common denominator `Γ ≠ 0` at `none`, and at `some l` its product with the entry
`l`. Through these integers the point `x` enters the glued system. -/
def projectiveCoord : Option (ι ⊕ 𝒜.J) → 𝓞 F := 𝒢.exists_projectiveCoord.choose

theorem projectiveCoord_none_ne_zero : 𝒢.projectiveCoord none ≠ 0 :=
  𝒢.exists_projectiveCoord.choose_spec.1

theorem projectiveCoord_some (l) :
    𝒢.projectiveCoord (some l) = 𝒢.extendedPoint l * 𝒢.projectiveCoord none :=
  𝒢.exists_projectiveCoord.choose_spec.2.1 l

theorem projectiveCoord_mem (o) : 𝒢.projectiveCoord o ∈ R.logHouseBall (5 * Y ^ 6 * H) :=
  𝒢.exists_projectiveCoord.choose_spec.2.2 o

theorem prod_extendedDen_mem (I : Finset (δ ⊕ 𝒜.J)) :
    ∏ i ∈ I, extendedDen 𝒜 i ∈ smallPolysOver (Y ^ 2) (R.logHouseBall Λ) _ :=
  have den_mem : ∀ i, extendedDen 𝒜 i ∈ smallPolysOver Y (R.logHouseBall Λ) _
    | .inl i => rename_mem_smallPolysOver (𝒢.size.den i) _
    | .inr _ => smallPolysOver_mono 𝒢.size_pos subset_rfl (X_mem_smallPolysOver _)
  have card_le : card (δ ⊕ 𝒜.J) ≤ Y := by grind [𝒢.card_le, card_sum]
  smallPolysOver_mono (by grw [I.card_le_univ, card_le, sq]) subset_rfl
    (prod_mem_smallPolyValues_mul fun i _ ↦ den_mem i)

/-- The integer `M`: the product of all numbers that must stay invertible, namely the common
multiples `ϑ` and the values at `x` of the inverted polynomials, made integral by the factor
`Γ ^ (Y ^ 2 + 1)`. It is a nonzero element of `R`. It is a common denominator of `x`, the `ϑ` and
all inverses (`homogenizedDen`). -/
def integralDenProduct : 𝓞 F :=
  eval 𝒢.projectiveCoord (homogenizedDen (Y ^ 2) (extendedDen 𝒜) none .univ)

theorem integralDenProduct_ne_zero : 𝒢.integralDenProduct ≠ 0 := by
  -- It is `Γ ^ (Y ^ 2 + 1)` times the product of the extended denominators, which are invertible.
  have Γ_ne : (𝒢.projectiveCoord none : F) ≠ 0 := mod_cast 𝒢.projectiveCoord_none_ne_zero
  rw [← RingOfIntegers.coe_ne_zero_iff, integralDenProduct, eval₂_comp,
    eval₂_homogenizedDen (𝒢.prod_extendedDen_mem _) _ 𝒢.projectiveCoord_some]
  exact mul_ne_zero Γ_ne <| mul_ne_zero (pow_ne_zero _ Γ_ne) <|
    Finset.prod_ne_zero_iff.2 fun i _ ↦ left_ne_zero_of_mul_eq_one (𝒢.extendedDen_mul_inv i)

/-- The integer `M` lies in `R` and has `log⁺` house at most `Y ^ 12 H - 1`, the bound under
which `InVanishingRange.exists_hasVanishing` supplies a number `t` for `M`. -/
theorem integralDenProduct_mem_logHouseBall :
    𝒢.integralDenProduct ∈ R.logHouseBall (Y ^ 12 * H - 1) := by
  -- It is a polynomial of size `1 + 2 Y ^ 2` in constants and coordinates of log house at most
  -- `B = 5 Y ^ 6 H`.
  let B := 5 * Y ^ 6 * H
  have le : Λ ≤ B := (lt_add_one Λ).le.trans (𝒢.add_one_le.trans 𝒢.magnitudes.le_monomial)
  have value_mem : 𝒢.integralDenProduct ∈ R.logHouseBall ((1 + 2 * Y ^ 2 : ℕ) * (B + 1)) :=
    R.eval_mem_logHouseBall (homogenizedDen_mem (𝒢.prod_extendedDen_mem _) _)
      (𝒢.coeffSize_nonneg.trans le) le 𝒢.projectiveCoord_mem
  refine R.logHouseBall_mono ?_ value_mem
  push_cast
  exact le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial

/-! ### The number `t` and the partition of unity -/

/-- The natural number `t`, with `H / Y ^ 8 ≤ log t ≤ 2 H / Y ^ 8` (`log_mem`), whose powers bound
the integers of `GluedSystem`: their log houses are counted in units of `log t`. It is chosen after
`M`, so that equations solved by such integers with the denominator `M` have vanishing chains
(`hasVanishing`). -/
def denomBase : ℕ :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall 𝒢.integralDenProduct_ne_zero).choose

local notation "t" => denomBase 𝒢

/-- The theorem for one denominator holds for `M` and `t`, in degree `Y ^ 20`. -/
theorem hasVanishing :
    HasVanishing R.toSubring a s n (Y ^ 20) Λ 𝒢.integralDenProduct t :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.2

theorem log_mem : log t ∈ Set.Icc (H / Y ^ 8) (2 * (H / Y ^ 8)) :=
  (𝒢.exists_hasVanishing 𝒢.integralDenProduct_mem_logHouseBall
    𝒢.integralDenProduct_ne_zero).choose_spec.1

theorem log_pos : 0 < log t := 𝒢.magnitudes.pos_of_isMonomial.trans_le 𝒢.log_mem.1

/-- The unit `log t` is small against the surplus `H / Y ^ 2` of the multipliers: half of it covers
`(n + 1) log t` for each of `Y ^ 4` factors, and one more `log t`. This is the reason for the target
`H / Y ^ 8`. In `Gluing.Pullback` the first part pays for rounding exponents and for the carries of
Witt vectors, and the last `log t` is the gap that the theorem for one denominator requires. -/
theorem mul_log_le_surplus : ((n + 1) * Y ^ 4 + 1) * log t ≤ H / Y ^ 2 / 2 := by
  grw [𝒢.log_mem.2]
  exact 𝒢.magnitudes.le_monomial

/-- The number `t ^ c`, `c = Y ^ 16`, that is partitioned is large against all heights above. -/
theorem le_mul_log : Y ^ 8 * H ≤ Y ^ 16 * log t := by
  grw [← 𝒢.log_mem.1]
  exact 𝒢.magnitudes.le_monomial

variable (j) in
/-- A partition of unity `t ^ c = ∑ N_f`, `c = Y ^ 16`, over the charts `f` of the family `j`, with
multipliers `λ_f` and coordinates `z` evaluated at `x`. Each `N_f` is a common denominator in its
chart: it comes with the integers `K_f = N_f ϑ / λ_f` and `N_f z`, where `ϑ` is the common multiple
of the family. -/
structure Partition where
  /-- The integers `K_f` at `none`, `N_f` at `some none` and `N_f z_i` at `some (some i)`. -/
  term : (𝒜.chartFamily j).ChartIndex → Option (Option (𝒜.chartFamily j).CoordIndex) → 𝓞 F
  /-- The `N_f` add up to `t ^ c`. -/
  sum_eq : ∑ f, (term f (some none) : F) = t ^ Y ^ 16
  /-- The equations `K_f λ_f / ϑ = N_f` (for `o = none`) and `K_f λ_f z_i / ϑ = N_f z_i` (for
  `o = some i`), with the integers of `term` on the right. -/
  mul_eq (f o) : term f none * (ϑ⁻¹ * (λ(f) * chartValue x ϑ f (some o))) = term f (some o)
  /-- The integers lie in `R`. Up to `exp 1` their conjugates are at most `t ^ c` times the bounds
  for `ϑ / λ_f`, `1` and `z` at infinity (`logQuotientBound`). -/
  mem (f o) : term f o ∈ R.logHouseBall (Y ^ 16 * log t + logQuotientBound Y H o + 1)

variable (j) in
/-- **The partition of `t ^ c`**, for `t = denomBase` and `c = Y ^ 16`. Each family `j` of charts
has integers `K_f`, `N_f`, `N_{f,i}` in `R` with `∑ N_f = t ^ c`, `N_f = K_f λ_f / ϑ` and
`N_{f,i} = K_f λ_f z_{f,i} / ϑ`. With `B = c log t`, their log houses are at most
`B + 1 - γ - H / Y ^ 2 / 2`, `B + 1` and `B + 1 + τ_i`, for the weight `τ_i` of `z_{f,i}`. -/
theorem nonempty_partition : Nonempty (𝒢.Partition j) := by
  -- Apply `exists_partition_of_unity` to `t ^ c` and the numbers `ϑ / λ_f`, `1`, `z_{f,i}` of
  -- the charts. It needs that these are few, and that their heights are small against `c log t`.
  have pos := 𝒢.height_pos
  let Φ := (𝒜.chartFamily j).ChartIndex
  let η := Option (Option (𝒜.chartFamily j).CoordIndex)
  let z (i : Φ × η) := chartValue x ϑ i.1 i.2
  -- There are at most `Y` numbers, each of height at most `7 Y ^ 5 H`.
  have height_le : affineAbsLogHeight z ≤ Y * (7 * Y ^ 5 * H) :=
    affineAbsLogHeight_le_mul (𝒢.card_prod_le j) fun i ↦ 𝒢.absLogHeight₁_chartValue_le i.1 i.2
  -- The number `W = t ^ c` has log house at most `B`, and `B ≥ Y ^ 8 H` (`le_mul_log`).
  let W : 𝓞 F := t ^ Y ^ 16
  let B := Y ^ 16 * log t
  have W_mem : W ∈ R.logHouseBall B := by
    unfold B
    rw [← Nat.cast_pow]
    exact R.pow_mem_logHouseBall (R.natCast_mem_logHouseBall (le_exp_log _)) _
  have large (o : η) :
      card Φ + R.minkowskiThreshold + absLogHeight z ≤ B + logQuotientBound Y H o :=
    calc _ ≤ Y + H / Y ^ 2 / 2 + Y * (7 * Y ^ 5 * H) := by
          grw [𝒢.card_chartIndex_le, 𝒢.minkowskiThreshold_le, absLogHeight_le_affineAbsLogHeight,
            height_le]
      _ ≤ Y ^ 8 * H - 2 * H := le_sub_iff_add_le.2 𝒢.magnitudes.le_monomial
      _ ≤ B + logQuotientBound Y H o :=
          add_le_add 𝒢.le_mul_log (neg_le_of_abs_le (𝒢.abs_logQuotientBound_le o))
  -- Choose a chart for each place. The parts `N f` vanish for the charts that are not chosen, and
  -- their products with the numbers of the chart are small integers `term f o`.
  choose chart ne near using 𝒢.exists_isNear_chartValue j
  obtain ⟨N, sum_eq, unused, integral⟩ : ∃ N : Φ → F, ∑ f, N f = W ∧
      (∀ f ∉ Set.range chart, N f = 0) ∧ ∀ f o,
        ∃ y ∈ R.logHouseBall (B + logQuotientBound Y H o + 1), y = N f * chartValue x ϑ f o :=
    R.exists_partition_of_unity chart near W_mem large
  choose term mem term_eq using integral
  -- The integer `K_f = N_f ϑ / λ_f` gives back `N_f`.
  have cancel (f) : N f * (ϑ / λ(f)) * (ϑ⁻¹ * λ(f)) = N f := by
    obtain zero | ne_zero := eq_or_ne λ(f) 0
    · -- A chart with `λ = 0` is never chosen.
      have unchosen : f ∉ Set.range chart := fun ⟨v, hv⟩ ↦ ne v (by rwa [hv])
      simp [unused f unchosen]
    · field_simp [𝒢.commonMultiple_ne_zero]
  exact ⟨{
    term, mem
    sum_eq := by simpa [term_eq, chartValue, W] using sum_eq
    mul_eq f o := by
      rw [term_eq, term_eq, chartValue]
      linear_combination chartValue x ϑ f (some o) * cancel f }⟩

variable (j) in
/-- The partition of unity of the family `j`. -/
def partition : 𝒢.Partition j := (𝒢.nonempty_partition j).some

end Gluing

end WittVanishing
