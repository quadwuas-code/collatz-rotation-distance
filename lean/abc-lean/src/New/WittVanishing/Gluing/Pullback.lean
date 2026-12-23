import New.WittVanishing.Gluing.GluedSystem

/-!
# From the glued chart back to the atlas

This file transfers valuation bounds from many charts to the one chart that replaces them in the
Witt vanishing theorem (step 8). Over a number field `F`, an *atlas* `𝒜` consists of families of
*charts* `f`: polynomial coordinates with a *multiplier* `λ_f`, a common denominator. Each family
has a number `ϑ ≠ 0` and a partition `t ^ c = ∑ N_f`, `t ∈ ℕ`, with `N_f` and `N_f ϑ / λ_f`
integral. The *glued chart* (`GluedSystem`) has variables for such integers as coordinates, `u` for
`t`, and the multiplier `u ^ (E c)`, `E` large. Mod `p` these numbers become Witt vectors of length
`n` over an `𝔽̄_p`-algebra `S`, by a vanishing chain of the glued chart (recalled below);
`ȳ = y₀ ^ p ^ (n - 1)`. A family *clears the poles* of `G ∈ S` at a valuation if each `λ̄_f G` is
bounded there like a polynomial of given degree and weighted degree in the coordinates of `f`
(`ClearsPoles`). Main result (`clearsPoles_gluedSystem_of_clearsPoles`): at a valuation where the
equations of the glued chart have very small values, and for `G` of bounded degree, the glued chart
clears the poles of `G` if a family of `𝒜` clears those of `G / ϑ̄`. Idea: bound `N̄_f ^ E G` chart
by chart, then pass to `ū ^ (E c) G` by the ultrametric inequality. `WittVanishing.Main` deduces
that `𝒜` has vanishing chains.
-/

open MvPolynomial NumberField WittJet WittVector Valuation Real Size

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {a s n Y : ℕ} {Λ H : ℝ} {x : ι ⊕ δ → F}

namespace Gluing

open Coord

variable {𝒢 : Gluing 𝒜 R a s n Y Λ H x} (𝒯 : 𝒢.gluedSystem.atlas.VanishingChain n s (Y ^ 20))

/-! ### The glued system recalled

The hypothesis `𝒢` (`Gluing`) collects the assumptions of the Witt vanishing theorem at the point
`x` over `F`; `Y` bounds degrees and counts, `H` heights. A chart `f` of the family `j` has
coordinates `z_i` of weights `τ_i` and a multiplier `λ_f`, and `γ` is the family's bound for
weighted degrees. The mean of `log |λ(x)|_v` over the places exceeds `γ` by at least `H / Y ^ 2`,
the *surplus*. Half of it covers the Minkowski threshold `φ` of the order `R` in the choice of `ϑ`.
The numbers over `F` are these.

| letter | name | meaning |
| --- | --- | --- |
| `η` | `H / Y ^ 2 / 2` | the other half of the surplus |
| `ϑ` | `commonMultiple` | `ϑ / λ_f` is integral, or `≤ exp (-γ - η)` at `∞`, where `f` is chosen |
| `t` | `denomBase` | a natural number, with `log t` about `H / Y ^ 8` |
| `u`, `c` | `base`, `Y ^ 16` | the variable for `t`, and the exponent in `t ^ c = ∑ N_f` |
| `K_f`, `N_f`, `N_f z_i` | `partitionTerm j f o` | integers, with `K_f = N_f ϑ / λ_f` |
| `c_l` | `denomExponent` | the integer for the variable `l` is at most about `t ^ c_l` |

The index `o` is `none` for `K_f`, `some none` for `N_f` and `some (some i)` for `N_f z_i`. The new
variables `l` (`Coord`) stand for these integers, for `u` and for projective coordinates
`(Γ : Γ x : Γ ϑ)`. They are the coordinates of the glued chart, of weights `c_l + n`; its multiplier
is `u ^ (E c)` and its weight bound `E c - 1`. The equations (`relation`) say that
`u ^ c = ∑ K_f λ_f / ϑ` for each family and that the variables for `N_f` and `N_f z_i` equal
`K_f λ_f / ϑ` and `K_f λ_f z_i / ϑ` (`chartProduct`). A point of the glued chart lists the variables
(at `inl (inl l)`), then `x`, the `ϑ` and the inverses (`Entry`); so it contains a point of `𝒜`
(`ofAtlas`).

Example over `ℚ`: `x = A / B` in lowest terms, `|A| > |B|`, and two charts without coordinates, with
the multipliers `x ^ m` and `1`. For `ϑ = 1 / B ^ m` the terms are `N₁ = K₁ A ^ m` and
`N₂ = K₂ B ^ m`, and `u ^ c ϑ G = K₁ x ^ m G + K₂ G`: bounds for `λ₁ G` and `λ₂ G` bound
`u ^ c ϑ G`. Further factors `u ^ c` are needed only as denominators for the coordinates of the
charts.

The vanishing chain `𝒯` consists of a prime `p`, a Witt vector point over `S`, sets `T i` of
valuations and a map `π : S → 𝔽̄_p`: a function of bounded degree whose poles are cleared on `T i`
is very small on `T (i + 1)` and, for `i < s`, vanishes at `π`. Mod `p` the letters above stand for
the Witt vectors at this point, `q = p ^ (n - 1)` and `ȳ = y₀ ^ q` (`ghostComponent`). The set
`v.ball 𝔽̄_[𝒯.p] r` is where `log v ≤ r`, and `y` has *size* at most `r` if `log v (y_k) ≤ r p ^ k`
for `k < n` (`WittSizeLE`). In `V = (v, h)` the entries of the point have size at most `h` at the
valuation `v` (`BoundedValuation`). The *degree* of `G ∈ S` is that of a
polynomial in the Witt coordinates of the point, where the coordinate `k` counts `p ^ k / q`
(`valuesDegreeLE`). The chain `𝒯` has the degree `Y ^ 20 = E c`, and that of `𝒜` will have
`Y ^ 2`. -/

local notation "t" => denomBase 𝒢

local notation "q" => (Atlas.VanishingChain.p 𝒯 : ℝ) ^ (n - 1)

/-- The ring map `y ↦ ȳ = y₀ ^ q`. -/
local notation "bar" => ghostComponent (n - 1)

/-- The exponent of `u ^ c` in the multiplier of the glued chart. A family clears poles in degree
`Y ^ 2`, and division of Witt vectors takes `n + 1` factors `N_f` for each degree; so
`E - 1 ≥ (n + 1) Y ^ 2` factors are a denominator for polynomials in the coordinates of a chart. The
last factor `N_f = K_f λ_f / ϑ` supplies the multiplier. -/
local notation "E" => (Y ^ 4 : ℕ)

/-- The Witt vector that stands for `1 / ϑ` in the point `𝒯.x` of the vanishing chain `𝒯` of the
glued chart. Here `ϑ ≠ 0` is the number of the family `j` (`commonMultiple`): each place has a chart
with `ϑ / λ(x)` integral there, or small if the place is infinite. Below, `G / ϑ̄` means `G` times
`ȳ` for this vector `y`; poles of `G / ϑ̄` on the atlas are compared with those of `G` on the glued
chart. -/
abbrev commonMultipleInv (j : 𝒜.J) : WittVector 𝒯.p 𝒯.S := 𝒯.x (.inr (.inr j))

variable {𝒯} {j : 𝒜.J} {G : 𝒯.S} {V : BoundedValuation n 𝒯.x}

/-! ### From the charts of a family to the glued chart

Standing hypotheses at `V = (v, h)`. By `rel_le` the equations of the glued system have size at most
`-Y ^ 20 h`; the case of one denominator gives this on all sets `T i` of `𝒯` (`hasVanishingChain`).
By `cleared` the family `j` clears the poles of `G / ϑ̄` in degree `Y ^ 2` at the point of `𝒜`. The
argument has two steps.
1. In each chart `N̄_f ^ E G` is bounded like a polynomial of weight `E c - 1` in the new variables.
   The surplus is used here: it makes the weight less than the exponent `E c` in `u ^ (E c)`.
2. The ultrametric inequality passes from the `N̄_f` to `ū ^ c`.

The three theorems are step 2, the estimate behind step 1, and both steps together. -/

variable (rel_le : ∀ l,
  V.v.WittSizeLE 𝔽̄_[𝒯.p] n (-((Y ^ 20 : ℕ) * V.bound)) (𝒯.value (relation Y l)))
include rel_le

/-- The Witt vector for the term `N_f` of the partition (a summand, in the names below): the value
of the product `K_f λ_f / ϑ`. -/
local notation "N(" f ")" =>
  Atlas.VanishingChain.value 𝒯 (chartProduct (j := j) f (some none))

/-- **From the terms to the sum.** Let `G` have degree at most `Y ^ 20`, and let `r ≥ 0`. If
`log v (N̄_f ^ E G) ≤ r` for all charts `f` of the family `j`, then `log v (ū ^ (E c) G) ≤ r`. Over
`F` the power `u ^ c` of the variable `u` for `t` (`base`) is the sum of the `N_f`; for the Witt
vectors this is true up to an error `e` of size (`WittSizeLE`) at most `-Y ^ 20 h`, `h = V.bound`
(`rel_le`). Then `ē G` is integral at `v` by the bound for the degree. -/
theorem ghostComponent_base_pow_mul_mem_ball (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x)
    {r : ℝ} (hr : 0 ≤ r) (summand_mem : ∀ f, bar N(f) ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] r) :
    bar (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈ V.v.ball 𝔽̄_[𝒯.p] r := by
  -- The power `ū ^ c` is the value `error` of its relation plus the terms `N̄_f`. The relation
  -- `u ^ c = ∑ N_f` of the family `j` is listed under the variable `l` for `Γ ϑ`.
  let l : Coord 𝒜 := clearedCoord (some (.inr j))
  let error := bar (𝒯.value (relation Y l))
  let term (o : Option _) := o.elim error (bar N(·))
  have total_eq : bar (𝒯.x (.inl (.inl base))) ^ Y ^ 16 = ∑ o, term o := by
    simp [term, error, l, relation]
  -- The error is so small that one factor of it makes `G` integral.
  have error_mem : error ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] r := by
    have small : error ∈ V.decayGE (Y ^ 20) := (rel_le l).ghostComponent_mem_ball 𝒢.depth_pos
    refine ball_mono ?_ (mul_mem_ball (pow_mem_ball small E) (V.mem_ball hG))
    have one_le : (1 : ℝ) ≤ Y ^ 4 := 𝒢.magnitudes.le_monomial
    have nonneg : 0 ≤ Y ^ 20 * V.bound * q := by positivity
    push_cast
    linarith [le_mul_of_one_le_left nonneg one_le]
  -- By the ultrametric inequality the bound passes from the terms to their sum.
  have term_mem : ∀ o, term o ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] r := Option.rec error_mem summand_mem
  simpa only [← total_eq, ← pow_mul, ← pow_add] using sum_pow_mul_mem_ball term_mem

variable (cleared : (𝒜.chartFamily j).ClearsPoles n (Y ^ 2) 𝒯.σ (𝒯.x ∘ ofAtlas 𝒜) V.v
  (ghostComponent (n - 1) (commonMultipleInv 𝒯 j) * G))
include cleared

omit rel_le in
/-- **The estimate in one chart.** Let `α ≥ 0`, and let the Witt vectors for the three products of
the chart `f` (`chartProduct`) have sizes (`WittSizeLE`) at most
* `ν - α (γ + η)` for `K_f`,
* `ν` for `N_f`,
* `ν + α τ_i` for `N_f z_i`.

Here `γ` and `τ_i` are the weight bound and the weights of the family, and `η = H / Y ^ 2 / 2` is
half of the assumed excess of the mean of `log |λ(x)|_v` over `γ`; the factors of `α` are the
bounds for `log |ϑ / λ_f|`, `log |1|` and `log |z_i|` at infinite places of `F`
(`logQuotientBound`). If the family clears the poles of `G / ϑ̄` (`cleared`), then
`log v (N̄_f ^ E G) ≤ (E ν - α η) q` for the power `N̄_f = (N_f)₀ ^ q`. This saves `α η q` over the
bound `E ν q` for `N̄_f ^ E` alone. -/
theorem ghostComponent_summand_pow_mul_mem_ball {α ν : ℝ} (hα : 0 ≤ α)
    {f : (𝒜.chartFamily j).ChartIndex} (product_le : ∀ o, V.v.WittSizeLE 𝔽̄_[𝒯.p] n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o))) :
    bar N(f) ^ E * G ∈ V.v.ball 𝔽̄_[𝒯.p] ((E * ν - α * (H / Y ^ 2 / 2)) * q) := by
  -- Of the `E` factors `N`, the first `m = E - 1` clear the coordinates `z i`.
  have lt : Y ^ 2 * (1 + n) < E :=
    mod_cast (𝒢.magnitudes.le_monomial : (Y ^ 2 * (1 + n) + 1 : ℝ) ≤ Y ^ 4)
  obtain ⟨m, E_eq⟩ := Nat.exists_eq_add_one.2 lt.pos
  have le : Y ^ 2 * (1 + n) ≤ m := by omega
  let ρ := 𝒜.chartFamily j
  let z (i) := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.coord f i)
  have N_le : V.v.WittSizeLE 𝔽̄_[𝒯.p] n ν N(f) := by
    simpa [logQuotientBound] using product_le (some none)
  have N_mul_z_le (i) : V.v.WittSizeLE 𝔽̄_[𝒯.p] n (α * ρ.coordWeight i + ν) (N(f) * z i) := by
    simpa [logQuotientBound, z, chartProduct, eval₂_rename, mul_assoc] using!
      product_le (some (some i))
  -- The family bounds `a = μ̄ G / ϑ̄`, `μ = λ_f`, like a polynomial of degree `Y ^ 2` in the `z i`.
  let μ := eval₂ (baseChange 𝒯.S 𝒯.σ) (𝒯.x ∘ ofAtlas 𝒜) (ρ.multiplier f)
  let a := bar μ * (bar (commonMultipleInv 𝒯 j) * G)
  have pow_mul_mem : bar N(f) ^ m * a ∈ V.v.ball 𝔽̄_[𝒯.p] ((α * ρ.γ + m * ν) * q) :=
    N_le.mem_ball_of_common_denominator 𝒢.depth_pos (le.trans_lt' (by positivity [𝒢.size_pos])) le
      N_mul_z_le (cleared f α hα)
  -- The last factor is `N = K μ / ϑ`. Multiply by `K̄`: the bounds add, and the terms `α γ` cancel.
  let K := 𝒯.value (chartProduct f none)
  have N_eq : N(f) = K * (μ * commonMultipleInv 𝒯 j) := by
    simp [K, μ, ρ, chartProduct, eval₂_rename, mul_comm μ]
  have product_eq : bar N(f) ^ (m + 1) * G = bar K * (bar N(f) ^ m * a) := by
    simp only [N_eq, a, map_mul]
    ring
  have K_mem : bar K ∈ V.v.ball 𝔽̄_[𝒯.p] ((α * -(ρ.γ + H / Y ^ 2 / 2) + ν) * q) :=
    (product_le none).ghostComponent_mem_ball 𝒢.depth_pos
  rw [E_eq, product_eq]
  exact ball_mono (le_of_eq (by push_cast; ring)) (mul_mem_ball K_mem pow_mul_mem)

/-- **From a family of charts to the glued chart.** Let `v` be a valuation of `S` and `h` a bound
for the size (`WittSizeLE`) of the point of `𝒯` at `v` (`V`). Let the equations of the glued system
have size at most `-Y ^ 20 h` (`rel_le`), let the family `j` clear the poles of `G / ϑ̄` in degree
`Y ^ 2` (`cleared`), and let `G` have degree at most `Y ^ 20` in the point of `𝒯`. Then the one
chart of `gluedSystem` clears the poles of `G` at `v`: the product `ū ^ (E c) G` with its multiplier
is bounded like a polynomial in the new variables `l` of weighted degree at most `E c - 1`, for the
weights `c_l + n` (`denomExponent`), and degree at most `E c = Y ^ 20` (`ClearsPoles`). -/
theorem clearsPoles_gluedSystem_of_clearsPoles (hG : G ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x) :
    (𝒢.gluedSystem.atlas.chartFamily ()).ClearsPoles n (Y ^ 20) 𝒯.σ 𝒯.x V.v G := by
  -- Read `ClearsPoles` for the one chart, whose coordinates are the variables.
  suffices ∀ β ≥ 0, ∀ r ≥ 0,
      (∀ l, V.v.WittSizeLE 𝔽̄_[𝒯.p] n (β * (𝒢.denomExponent l + n) + r) (𝒯.x (.inl (.inl l)))) →
        bar (𝒯.x (.inl (.inl base))) ^ Y ^ 20 * G ∈
          V.v.ball 𝔽̄_[𝒯.p] ((β * (Y ^ 20 - 1) + Y ^ 20 * r) * q) by
    simpa [ChartFamily.ClearsPoles]
  intro β hβ r hr variable_le
  -- The estimate in one chart is applied with the following `α` and `ν`.
  let α := β / log t
  let ν := β * (Y ^ 16 + n + 1) + r
  -- An integer of a chart is its variable `l` minus the value of a relation, which is small. And
  -- `c_l ≤ c + 1 + b / log t` for its bound `b` at infinity.
  have product_le (f : (𝒜.chartFamily j).ChartIndex) (o) : V.v.WittSizeLE 𝔽̄_[𝒯.p] n
      (α * logQuotientBound Y H o + ν) (𝒯.value (chartProduct f o)) := by
    let l := partitionTerm j f o
    have product_eq :
        𝒯.value (chartProduct f o) = 𝒯.x (.inl (.inl l)) - 𝒯.value (relation Y l) := by
      simp [l, relation]
    rw [product_eq]
    refine .mono ((variable_le l).sub ((rel_le l).mono ?decay)) ?exponent
    case decay => exact (neg_nonpos.2 (by positivity)).trans (by positivity)
    case exponent =>
      grw [𝒢.denomExponent_partitionTerm_le]
      exact le_of_eq (by ring)
  -- The left side is `β (E c + (n + 1) E - η / log t) + E r`. The surplus covers `(n + 1) log t`
  -- in each of the `E` factors, and one more `log t`.
  have budget : E * ν - α * (H / Y ^ 2 / 2) ≤ β * (Y ^ 20 - 1) + Y ^ 20 * r := by
    have surplus : (n + 1) * Y ^ 4 + 1 ≤ H / Y ^ 2 / 2 / log t :=
      (le_div_iff₀ 𝒢.log_pos).2 𝒢.mul_log_le_surplus
    have E_le : (Y ^ 4 : ℝ) ≤ Y ^ 20 := 𝒢.magnitudes.le_monomial
    push_cast
    linear_combination β * surplus + r * E_le
  -- It suffices to bound the terms `N_f` of `u ^ c`, chart by chart.
  have nonneg : (0 : ℝ) ≤ Y ^ 20 - 1 := sub_nonneg.2 𝒢.magnitudes.le_monomial
  refine ghostComponent_base_pow_mul_mem_ball (j := j) rel_le hG (by positivity) fun f ↦ ?_
  exact ball_mono (by grw [budget])
    (ghostComponent_summand_pow_mul_mem_ball cleared (div_nonneg hβ 𝒢.log_pos.le) (product_le f))

end Gluing

end WittVanishing
