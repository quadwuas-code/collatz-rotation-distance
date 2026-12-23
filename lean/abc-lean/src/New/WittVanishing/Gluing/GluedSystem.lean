import New.WittVanishing.Gluing.Defs

/-!
# The glued system

This file, in the gluing of charts in step 8 (Witt vanishing theorem; plan in `Gluing.Defs`),
makes one chart of many, with algebraic integers as new variables, and applies the theorem for one
denominator (`HasVanishing`). That theorem concerns polynomial equations with a solution in elements
of an order `R` that are bounded by powers of a natural number `t`, among them `t` itself; its one
multiplier is the power `t ^ Y ^ 20`. One chart is enough for this reason: each family of charts has
a partition `t ^ c = ∑ N_f`, `c = Y ^ 16`, over its charts `f`, where `N_f` is a common denominator
of the coordinates of `f` and `ϑ N_f` is a multiple of its multiplier, for a number `ϑ` of the
family. At a valuation `t ^ c` is at most the largest term, and `Y ^ 4` factors `N_f` clear the
coordinates of this chart and supply its multiplier (`Gluing.Pullback`).

The standing hypothesis `𝒢` and the numbers of `Gluing.Defs` are recalled below. Idea: these
integers are the new variables (table at `Coord`), beside the point `x`, the `ϑ_j` and all inverses
(`Entry`). The equations are the partitions and the products (`gluedSystem`). Main result
(`hasVanishingChain`): the system has vanishing chains at arbitrarily large primes.
`Gluing.Pullback` prepares the way back to the atlas.
-/

open MvPolynomial NumberField Real Size Fintype

noncomputable section

namespace WittVanishing.Gluing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  (𝒜 : Atlas (𝓞 F) ι δ) {R : OrderWithModulus F} {a s n : ℕ} (Y : ℕ) {Λ H : ℝ} {x : ι ⊕ δ → F}

/-! ### The data

The hypothesis `𝒢 : Gluing 𝒜 R a s n Y Λ H x` says that the atlas `𝒜` has large multipliers at the
point `x` over `F`, that its polynomials are small, and that `H` is so large that the theorem for
one denominator applies to the order `R` (`InVanishingRange`).
Here `ι` indexes the coordinates and `δ` the inverted polynomials `𝒜.den`; `a`
bounds the number of variables, `Y` degrees and counts, `Λ` the log house of constants, `H` heights;
`s` is the length of the vanishing chains and `n` that of the Witt vectors.

| letter | name | meaning |
| --- | --- | --- |
| `ϑ_j` | `commonMultiple` | locally a multiple of the multipliers `λ_f` of the family `j` |
| `Γ`, `Γ x_l`, `Γ ϑ_j` | `projectiveCoord` | projective coordinates in `R` |
| `M` | `integralDenProduct` | `Γ ^ (Y² + 1)` times the `ϑ_j` and the `𝒜.den` at `x` |
| `t` | `denomBase` | the natural number supplied for `M` |
| `K_f`, `N_f`, `N_f z_{f,i}` | `partition` | `∑ N_f = t ^ Y ^ 16`, `K_f = N_f ϑ_j / λ_f`, in `R` |

The *extended denominators* are the `𝒜.den` and the `ϑ_j`. -/

/-- Indices of the new variables in which all charts of the atlas `𝒜` become one chart. Each stands
for an element of `R` (`value`), which is at most about a power of `t` (`denomExponent`).

| variable | element of `R` | exponent of `t` |
| --- | --- | --- |
| `base`, written `u` | `t` | `1` |
| `clearedCoord` | `Γ`, `Γ x_l`, `Γ ϑ_j` | `Y ^ 16` |
| `partitionTerm` | `K_f`, `N_f`, `N_f z_{f,i}` | `⌈Y ^ 16 + b / log t⌉` |

Here `b` is the logarithmic bound at infinity for `ϑ_j / λ_f`, `1` or `z_{f,i}`
(`logQuotientBound`). For one variable `y` and one family with the multipliers `y ^ m` and `1` and
no coordinates, the elements are `t`, `Γ`, `Γ y`, `Γ ϑ`, `K₁`, `N₁`, `K₂`, `N₂`. -/
inductive Coord : Type
  /-- The variable `u` for `t`. -/
  | base
  /-- The variable for `Γ` at `none`, for `Γ x_l` at `some (inl l)`, and for `Γ ϑ_j` at
  `some (inr j)`. -/
  | clearedCoord (o : Option (ι ⊕ 𝒜.J))
  /-- For the chart `f` of the family `j`, the variable for `K_f = N_f ϑ_j / λ_f` at `none`, for
  `N_f` at `some none`, and for `N_f` times the coordinate `i` of the chart at `some (some i)`. -/
  | partitionTerm (j : 𝒜.J) (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex))

instance : Fintype (Coord 𝒜) := .ofEquiv _ (proxy_equiv% (Coord 𝒜))

open Coord

/-- Indices for all numbers that the equations between the integers read: the integers themselves
(`Coord`, at `inl (inl l)`), the coordinates of `x` and the common multiples `ϑ_j`, then the
inverses of the `𝒜.den i` and of the `ϑ_j` (at `inr (inr j)`). -/
abbrev Entry : Type := (Coord 𝒜 ⊕ ι ⊕ 𝒜.J) ⊕ δ ⊕ 𝒜.J

/-- The inclusion of the variables of the atlas `𝒜`, for the coordinates of `x` and the inverses of
the `𝒜.den i`, in the entries. -/
abbrev ofAtlas : ι ⊕ δ → Entry 𝒜 := Sum.map (.inr ∘ .inl) .inl

variable {𝒜 Y} (𝒢 : Gluing 𝒜 R a s n Y Λ H x)
include 𝒢

/-! ### Exponents of `t` -/

local notation "t" => denomBase 𝒢

/-- The weight `c_l` of the variable `l`: the integer for which it stands has house at most
`exp 1 * t ^ c_l` (`value_mem`), `t = denomBase`, and the theorem for one denominator divides it by
`t ^ c_l`. It is `1` for `t`. For `Γ`, `Γ x_l`, `Γ ϑ_j` it is the exponent `c = Y ^ 16` of the
partition, a crude bound. For `K_f`, `N_f`, `N_f z_{f,i}` it is `⌈c + b / log t⌉`, where `b` is the
bound for `log |ϑ_j / λ_f|`, `log |1|`, `log |z_{f,i}|` at infinite places (`logQuotientBound`). -/
def denomExponent : Coord 𝒜 → ℕ
  | base => 1
  | clearedCoord _ => Y ^ 16
  | partitionTerm _ _ o => ⌈Y ^ 16 + logQuotientBound Y H o / log t⌉₊

/-- The exponents satisfy `0 < c_l ≤ 2 Y ^ 16`. The upper bound gives
`c_l + (1 + Y ^ 2) Y ^ 16 ≤ Y ^ 20`, which `PolynomialSystem.add_le` asks of `gluedSystem`. -/
theorem denomExponent_mem : ∀ l, 𝒢.denomExponent l ∈ Set.Ioc 0 (2 * Y ^ 16)
  | base => ⟨one_pos, mod_cast (𝒢.magnitudes.le_monomial : (1 : ℝ) ≤ 2 * Y ^ 16)⟩
  | clearedCoord _ => ⟨pow_pos 𝒢.size_pos _, Nat.le_mul_of_pos_left _ two_pos⟩
  | partitionTerm _ _ o => by
    -- In units of `log t` the bound `b` at infinity is at most `Y ^ 16 / 2` in absolute value.
    let b := logQuotientBound Y H o
    have small : |b / log t| ≤ Y ^ 16 / 2 := by
      rw [abs_div, abs_of_pos 𝒢.log_pos, div_le_iff₀ 𝒢.log_pos]
      calc |b| ≤ 2 * H := 𝒢.abs_logQuotientBound_le o
        _ ≤ Y ^ 8 * H / 2 := 𝒢.magnitudes.le_monomial
        _ ≤ Y ^ 16 / 2 * log t := by linarith [𝒢.le_mul_log]
    have pos : (0 : ℝ) < Y ^ 16 := 𝒢.magnitudes.pos_of_isMonomial
    rw [Set.mem_Ioc, denomExponent, Nat.ceil_pos, Nat.ceil_le]
    push_cast
    constructor <;> linarith [abs_le.1 small]

/-- Rounding up adds at most `1` to the exponent. -/
theorem denomExponent_partitionTerm_le {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    𝒢.denomExponent (partitionTerm j f o) ≤ Y ^ 16 + logQuotientBound Y H o / log t + 1 :=
  (Nat.ceil_lt_add_one (Nat.ceil_pos.1 (𝒢.denomExponent_mem (partitionTerm j f o)).1).le).le

/-! ### Relations -/

omit 𝒢 in
/-- Polynomials whose values are the integers that the partition of unity attaches to the chart `f`.
Let `λ` be the multiplier and `z` the coordinates of the chart, `ϑ` the common multiple of its
family (`inr (inr j)` is the index of `1 / ϑ`) and `K` the variable for `N ϑ / λ`, where `N` is the
term of the partition. The polynomials are `K` at `none`, `K λ / ϑ` (for `N`) at `some none`, and
`K λ z_i / ϑ` (for `N z_i`) at `some (some i)`. -/
def chartProduct {j : 𝒜.J} (f : (𝒜.chartFamily j).ChartIndex)
    (o : Option (Option (𝒜.chartFamily j).CoordIndex)) : MvPolynomial (Entry 𝒜) (𝓞 F) :=
  X (.inl (.inl (partitionTerm j f none))) *
    match o with
    | none => 1
    | some o => X (.inr (.inr j)) *
        rename (ofAtlas 𝒜) ((𝒜.chartFamily j).multiplier f * o.elim 1 ((𝒜.chartFamily j).coord f))

omit 𝒢 in
variable (Y) in
/-- The equations that tie the new variables to the charts, indexed by the variables. The variable
for `K_f`, `N_f` or `N_f z_{f,i}` equals the product that gives this integer (`chartProduct`). For
each family `j` the power `u ^ Y ^ 16` (`base`) equals `∑ N_f`; this is the partition of unity, and
it is listed under the variable for `Γ ϑ_j`. The other equations are `0 = 0`. -/
def relation : Coord 𝒜 → MvPolynomial (Entry 𝒜) (𝓞 F)
  | clearedCoord (some (.inr j)) =>
      X (.inl (.inl base)) ^ Y ^ 16 - ∑ f : (𝒜.chartFamily j).ChartIndex, chartProduct f (some none)
  | partitionTerm j f o => X (.inl (.inl (partitionTerm j f o))) - chartProduct f o
  | _ => 0

/-- The glued system: one chart that replaces all charts of the atlas, for Witt vectors of length
`n`, chains of length `s` and the degree `Y ^ 20`. Its point is `x` with the `ϑ_j`. It inverts the
`𝒜.den i` and the `ϑ_j` (`extendedDen`), at most `Y` polynomials of degree at most `Y`, so their
product has degree at most `Y ^ 2`. Its variables `l` (`Coord`) have the weights `denomExponent l`
and satisfy `relation`. The multiplier (`PolynomialSystem.atlas`) is `u ^ Y ^ 20`, where
`u ^ Y ^ 16` has the value `∑ N_f` in each family: in `Gluing.Pullback` one of the `Y ^ 4` factors
`N_f = K_f λ_f / ϑ_j` supplies the multiplier `λ_f`, and the others clear the coordinates of the
chart `f`. -/
abbrev gluedSystem : PolynomialSystem F (Coord 𝒜) n s (Y ^ 20) where
  denomExponent := 𝒢.denomExponent
  u := base
  PointIndex := ι ⊕ 𝒜.J
  DenIndex := δ ⊕ 𝒜.J
  proj := clearedCoord
  den := extendedDen 𝒜
  denDegree := Y ^ 2
  relation := relation Y
  denomExponent_pos l := (𝒢.denomExponent_mem l).1
  denomExponent_u := rfl
  denomExponent_proj _ := rfl
  add_le l := by
    grw [(𝒢.denomExponent_mem l).2, denomExponent]
    rify
    exact 𝒢.magnitudes.le_monomial

omit [NumberField F] 𝒢 in
/-- The number of new variables is at most the count `Atlas.width`. -/
theorem card_coord_le : card (Coord 𝒜) ≤ 𝒜.width := by
  rw [← card_congr (proxy_equiv% (Coord 𝒜))]
  simp +arith [Atlas.width]

/-- The products `K`, `K λ / ϑ`, `K λ z_i / ϑ` of a chart (`chartProduct`) have degree at most
`k = 2 + 2 Y` and `ℓ¹`-norm at most `2 ^ k` in the entries and elements of `R` of log house at most
`Λ`, as sizes add in a product. -/
theorem chartProduct_mem_smallPolysOver {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
    chartProduct f o ∈ smallPolysOver (1 + (1 + (Y + Y))) (R.logHouseBall Λ) _ := by
  -- The first factor is the variable `K`.
  refine mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) ?_
  match o with
  | none => exact one_mem_smallPolyValues
  | some o =>
    -- The others are the entry `1 / ϑ` and `λ z`, with `z = 1` or a coordinate.
    let ρ := 𝒜.chartFamily j
    have product_mem :
        ρ.multiplier f * o.elim 1 (ρ.coord f) ∈ smallPolysOver (Y + Y) (R.logHouseBall Λ) _ :=
      mul_mem_smallPolyValues_add (𝒢.size.mult j f) (𝒢.coord_mem_smallPolysOver f o)
    exact mul_mem_smallPolyValues_add (X_mem_smallPolysOver _)
      (rename_mem_smallPolysOver product_mem _)

/-- Each equation of the glued system (`relation`) has degree at most `k = Y ^ 20`, the degree of
the system, and `ℓ¹`-norm at most `2 ^ k` in the entries and elements of `R` of log house at most
`Λ`, as `IsSolution` asks. -/
theorem relation_mem_smallPolysOver (l : Coord 𝒜) :
    relation Y l ∈ smallPolysOver (Y ^ 20) (R.logHouseBall Λ) _ := by
  -- Each equation is a difference of two polynomials of sizes below `Y ^ 20`.
  have size_le : Y ^ 16 + 3 * Y + 3 ≤ Y ^ 20 := by
    rify
    exact 𝒢.magnitudes.le_monomial
  fun_cases relation Y l with
  | case1 j =>
    -- The partition: `u ^ Y ^ 16` minus a sum of at most `Y` products.
    let Φ := (𝒜.chartFamily j).ChartIndex
    have sum_mem : ∑ f : Φ, chartProduct f (some none) ∈
        smallPolysOver (1 + (1 + (Y + Y)) + card Φ) (R.logHouseBall Λ) _ :=
      sum_mem_smallPolyValues_add_card fun f _ ↦ 𝒢.chartProduct_mem_smallPolysOver f _
    exact sub_mem_smallPolyValues_of_lt (X_pow_mem_smallPolysOver ..) sum_mem
      (by lia [𝒢.card_chartIndex_le j])
  | case2 j f o =>
    -- A variable, of size `1`, minus one product.
    exact sub_mem_smallPolyValues_of_lt (X_mem_smallPolysOver _)
      (𝒢.chartProduct_mem_smallPolysOver f o) (by lia)
  | case3 => exact zero_mem_smallPolyValues

/-! ### The point -/

/-- The element of `R` for which a new variable stands. For `base` it is the number `t`, for
`clearedCoord` a projective coordinate of the point, and for `partitionTerm` an integer of a
partition of unity. -/
def value : Coord 𝒜 → 𝓞 F
  | base => t
  | clearedCoord o => 𝒢.projectiveCoord o
  | partitionTerm j f o => (𝒢.partition j).term f o

/-- The integer for which the variable `l` stands has `log⁺` house at most
`denomExponent l * log t + 1`. -/
theorem value_mem : ∀ l, 𝒢.value l ∈ R.logHouseBall (𝒢.denomExponent l * log t + 1)
  | base => R.natCast_mem_logHouseBall ((le_exp_log t).trans (by simp [denomExponent]))
  | clearedCoord o => by
    refine R.logHouseBall_mono ?_ (𝒢.projectiveCoord_mem o)
    calc 5 * Y ^ 6 * H ≤ Y ^ 8 * H := 𝒢.magnitudes.le_monomial
      _ ≤ Y ^ 16 * log t := 𝒢.le_mul_log
      _ ≤ _ := by simp [denomExponent]
  | partitionTerm j f o => by
    -- The exponent is `Y ^ 16 + b / log t` rounded up.
    let b := logQuotientBound Y H o
    refine R.logHouseBall_mono ?_ ((𝒢.partition j).mem f o)
    calc Y ^ 16 * log t + b + 1 = (Y ^ 16 + b / log t) * log t + 1 := by field [𝒢.log_pos.ne']
      _ ≤ ⌈Y ^ 16 + b / log t⌉₊ * log t + 1 := by grw [← Nat.le_ceil]

/-- The solution of the glued system over `F`: the integers `value`, followed by `x`, the `ϑ_j` and
the inverses. -/
def point : Entry 𝒜 → F :=
  Sum.elim (Sum.elim (𝒢.value ·) 𝒢.extendedPoint) (Sum.elim (x ∘ .inr) (𝒢.commonMultiple ·)⁻¹)

/-- The relations vanish at the values over `F`. -/
theorem aeval_relation_eq_zero (l) : aeval 𝒢.point (relation Y l) = 0 := by
  -- The products have the values that their names say.
  have atlas_eq : 𝒢.point ∘ ofAtlas 𝒜 = x := by ext (_ | _) <;> rfl
  have product_eq {j} (f : (𝒜.chartFamily j).ChartIndex) (o) :
      aeval 𝒢.point (chartProduct f o) = (𝒢.partition j).term f o := by
    cases o with
    | none => simp [chartProduct, point, value]
    | some o =>
      -- This is `K λ z / ϑ = N z`, with `z = 1` or a coordinate.
      simpa only [chartProduct, map_mul, aeval_rename, atlas_eq, aeval_X] using!
        (𝒢.partition j).mul_eq f o
  fun_cases relation Y l with
  | case1 j =>
    -- This is `t ^ c - ∑ N_f = 0`.
    simp only [map_sub, map_sum, product_eq]
    simp [point, value, Partition.sum_eq]
  | case2 j f o =>
    -- The variable stands for the value of the product.
    rw [map_sub, product_eq]
    simp [point, value]
  | case3 => exact map_zero _

/-- The numbers `point` (the integers `value`, then `x`, the `ϑ_j` and the inverses) solve the
relations of `gluedSystem` in the sense of `IsSolution`: the integer for `l` lies in `R` and has
house at most `exp 1 * t ^ c_l`, the variable `u` has the value `t = denomBase`, the common
denominator has the value `M = integralDenProduct`, and constants have log house at most `Λ`. -/
theorem isSolution_gluedSystem :
    𝒢.gluedSystem.IsSolution R.toSubring t Λ 𝒢.integralDenProduct 𝒢.value 𝒢.point where
  den_mem := 𝒢.prod_extendedDen_mem
  relation_mem := 𝒢.relation_mem_smallPolysOver
  mem := 𝒢.value_mem
  isPoint i := by simpa only [eval₂_rename] using! 𝒢.extendedDen_mul_inv i
  apply_inl _ := rfl
  apply_proj := 𝒢.projectiveCoord_some
  eval_den := rfl
  aeval_relation := 𝒢.aeval_relation_eq_zero
  apply_u := rfl

/-- **The glued system has vanishing chains.** For each natural number `N` there is a prime `p > N`
with a vanishing chain of length `s` and degree `Y ^ 20` for the one chart of `gluedSystem`: a Witt
vector point mod `p`, sets `T i` of valuations and a point `π`, such that a polynomial of at most
this degree in the Witt coordinates whose poles `u ^ Y ^ 20` clears on `T i` is small on
`T (i + 1)` and, for `i < s`, vanishes at `π`. On all `T i` the relations of the system are small to
order `Y ^ 20` (`PolynomialSystem.HasVanishingChain`). -/
theorem hasVanishingChain : ∀ N, 𝒢.gluedSystem.HasVanishingChain N :=
  -- The number `t` was chosen to serve all systems with this length, depth and degree.
  𝒢.hasVanishing (Coord 𝒜) 𝒢.gluedSystem (by grw [card_coord_le, 𝒢.width_le]) _ _
    𝒢.isSolution_gluedSystem

end WittVanishing.Gluing
