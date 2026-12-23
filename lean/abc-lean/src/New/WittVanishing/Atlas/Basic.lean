import New.WittVanishing.Atlas.BoundedValuation
import New.WittVanishing.Atlas.OrderWithModulus
import Lib.Elimination.Polynomial.Ball

/-!
# The Witt vanishing theorem: the notions of its statement

This is the entry to step 8 of the overview, the Witt vanishing theorem
(`Atlas.exists_vanishingChain`, in `WittVanishing.Main`), modelled on the product formula. The
folder defines its hypothesis, at a point `x` over a number field `F`, and its conclusion, at a
point in Witt vectors in a large characteristic `p`. Read `BoundedValuation` (functions and sizes
mod `p`), `OrderWithModulus` (integrality over `F`; for `ℚ` take `ℤ`), then this file.

The model: on a curve, let `λ_v G` be integral at each place `v`, and let `∑ log |λ_v|_v > 0`; then
`G = 0`. A zero of `λ_v` allows `G` a pole at `v`, and a pole of `λ_v` forces a zero. In Mason's
proof of abc `G = dx`, and `λ_v = u ^ (1 - e)` at a zero or pole `x = u ^ e w`, for a uniformiser
`u`. Here `G` is a polynomial in Witt coordinates mod `p`, which play the derivatives: a function on
the Greenberg transform, as for Buium's `p`-jets (`Lib.WittJet.Basic`). The *multiplier* `λ` comes
with polynomials `z` known to be integral at the place, and `λ G` is to be as small as a polynomial
in `z`; the pair is a *chart* (not one of a manifold, and an *atlas* covers nothing).

The theorem: let the atlas have polynomials of degree at most `Y` with small coefficients
(`SizeLE`), let `x` have height at most `H`, with `H` large against `Y`, the coefficients and `F`
(`WittVanishing.Range`), and let the mean of `log |λ(x)|_v` exceed `γ` by `H / Y ^ 2`
(`HasLargeMultipliers`). Then the atlas has a `VanishingChain` of degree `Y ^ 2` at arbitrarily
large `p`. It has sets `T 0, T 1, …` of valuations for the places, so that auxiliary polynomials can
be used in turn, each bounded only where the earlier ones are small. The chain does not mention `x`.
One learns about `x` by contradiction, from an atlas that has no chain at large `p` but would have
large multipliers at `x` if its height were large (end of `WittVanishing.Main`).

Letters: `n`, `s`, `k` are the depth, length and degree of a chain; `ι` indexes variables, `δ`
inverted polynomials, and `ρ` is a family. The letter `g` is the surplus, a real number, and `V` a
valuation `(v, h)` mod `p` with its bound.

## Glossary

* depth `n`: the number of Witt coordinates that count; `ā` is `a₀ ^ p ^ (n - 1)`, which in
  characteristic `p` is the ghost component `ghostComponent (n - 1) a`.
* degree at most `k` (`valuesDegreeLE`): a polynomial of that degree in the Witt coordinates of the
  point, where coordinate `j` has degree `p ^ j / p ^ (n - 1)`.
* `BoundedValuation`: a real valuation `v` (it is trivial on `𝔽̄_p`) and `h ≥ 0` with
  `log v (x_j) ≤ h p ^ j`; functions of degree at most `k` have `log v G ≤ k h p ^ (n - 1)`.
* decay of order `k` (`decayGE`): `log v G ≤ -k h p ^ (n - 1)` at a bounded valuation.
* order with modulus (`OrderWithModulus`): a subring `R` of `𝓞 F` with an ideal `I` such that
  membership in `R` is decided modulo `I` prime by prime, and `R` meets all residue classes at the
  primes of `I`; `φ` is its `minkowskiThreshold`.
* near `R` (`IsNear`): in `R + I` at a prime, of absolute value at most `exp τ` at infinity.
* chart: coordinate polynomials `z` and a multiplier `λ`, such that `λ G` is compared with `z`.
* `ChartFamily`: finitely many charts, with weights `τ` for the coordinates and a weight bound `γ`.
* `Atlas`, `IsPoint`: finitely many chart families, and points where given polynomials are
  invertible.
* `HasLargeMultipliers`, surplus `g`: each place has a chart with `z(x)` near `R` and
  `λ(x) ≠ 0`, and the mean of `log |λ(x)|_v` is at least `γ + g`.
* `ClearsPoles`: at a valuation, each `λ̄ G` obeys the bound of a polynomial in `z` of `τ`-weighted
  degree at most `γ` and degree at most `k`.
* `VanishingChain` of length `s`: functions cleared on `T a` decay on `T (a + 1)`, and vanish at a
  point `π` if `a < s`. The step from `T a` to `T (a + 1)` is a round.
* `width`: `#δ + #ι + 2`, plus `#charts (#coordinates + 2) + 1` for each family; it bounds the
  number of variables after gluing. `SizeLE`: a bound for degrees and `ℓ¹`-norms.
-/

open MvPolynomial WittJet NumberField Size
open WittVector (ghostComponent)

noncomputable section

namespace WittVanishing

/-- A chart family on affine `η`-space over `A`: finitely many charts, each a tuple `z` of
polynomials (meant to be integral at the places that use the chart) and a multiplier `λ` (the factor
that makes the functions under study integral), with weights `τ` for the coordinates and a weight
bound `γ` shared by all charts. Example: for one variable `y`, no coordinates, `γ = 0` and two
charts, with `λ = y ^ m` for the places where `|y| ≥ 1` and `λ = 1` for the others; the mean of
`log |λ|_v` is `m` times the height of `y`. For abc the charts are `x = c + U ^ e w`
near `c = 0, 1`, with powers of `U` as multipliers and `τ = γ = 0`.

The weights carry the infinite places, which have no counterpart mod `p`: if `|z i| ≤ exp (τ i)`
there, a monomial of `τ`-weighted degree at most `γ` is at most `exp γ`, and this is taken off the
mean of `log |λ|_v`. Smallest case: one chart `z = y`, `λ = 1`, `τ = γ = -c < 0`. The mean `0`
exceeds `γ` by `c`, the family clears `G = y`, and the theorem imitates that an integer of house
(largest absolute value of a conjugate) below `1` is `0`. -/
structure ChartFamily (A : Type) [CommRing A] (η : Type) where
  /-- The index sets of the charts and of the coordinates of a chart. -/
  (ChartIndex CoordIndex : Type)
  [fintypeChartIndex : Fintype ChartIndex]
  [fintypeCoordIndex : Fintype CoordIndex]
  /-- The coordinates `z` of a chart. -/
  coord : ChartIndex → CoordIndex → MvPolynomial η A
  /-- The weights `τ`: the logarithmic sizes allowed to the coordinates at infinite places, and
  their weights in weighted degrees. -/
  coordWeight : CoordIndex → ℝ
  /-- The multiplier `λ` of a chart. -/
  multiplier : ChartIndex → MvPolynomial η A
  /-- The bound for the `τ`-weighted degree of the polynomials in `z` with which `λ G` is compared.
  -/
  γ : ℝ

/-- Finitely many chart families on the open subset of affine `ι`-space where the polynomials
`den j` are invertible. Coordinates and multipliers are polynomials in the variables `ι` and in
variables `δ` for the inverses of the `den j`. -/
structure Atlas (A : Type) [CommRing A] (ι δ : Type) where
  /-- The index set of the chart families. -/
  J : Type
  [fintypeFamilyIndex : Fintype J]
  /-- The inverted polynomials. -/
  den : δ → MvPolynomial ι A
  /-- The families, in the variables and the inverses. -/
  chartFamily : J → ChartFamily A (ι ⊕ δ)

attribute [instance] ChartFamily.fintypeChartIndex ChartFamily.fintypeCoordIndex
  Atlas.fintypeFamilyIndex

variable {A : Type} [CommRing A] {η ι δ : Type} {F : Type} [Field F] [NumberField F]
  {R : OrderWithModulus F} {n s k Y : ℕ} {H H' g g' : ℝ}

namespace ChartFamily

variable (ρ : ChartFamily A η) {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
  [Algebra 𝔽̄_[p] S] (σ : A →+* WittVector p 𝔽̄_[p]) (x : η → WittVector p S)
  (v : Valuation S NNReal) (G : S)

variable (n k) in
/-- At the point `x` the family clears the poles of `G` for the valuation `v`: in each chart `λ̄ G`
is as small as a polynomial of degree at most `k` in the coordinates `z`, read in depth `n`; `σ`
maps the coefficients to Witt vectors. Put `q = p ^ (n - 1)` and `λ̄ = λ₀ ^ q`. For
`τ = 0` and `γ = 0`, the case of abc, it says: if all `z i` have size at most `r ≥ 0`
(`WittSizeLE`), then `log v (λ̄ G) ≤ k r q`. So `λ̄ G` is integral where `z` is, and grows at most
like the `k`-th power of `z`. In general, for each chart and all reals `α, r ≥ 0`: if each `z i`
has size at most `α τ i + r`, then `log v (λ̄ G) ≤ (α γ + k r) q`. These are the bounds that hold if
`λ̄ G = P(z)` for a polynomial `P` in the Witt coordinates of `z` of degree at most `k` and
`τ`-weighted degree at most `γ`, where coordinate `j` of `z i` has degree `p ^ j / q`, and `τ i`
times that for `τ`; `α` tests the `τ`-weighted degree and `r` the degree. As `α` is free, only the
ratios of the `τ i` and `γ`, which are sizes at infinity over `F`, count mod `p`: they define a
grading. For instance a chart with `|z i| ≤ exp (τ i)` at infinity bounds the monomial `z ^ I` by
`exp (∑ I i τ i)`, and mod `p` only this weighted degree is kept. All charts are tested, as a
valuation chooses none; a chart whose coordinates are large at `v` asks little.

Example in depth `2`: invert `u`, and take `z = (u, w)` with `w = x / u ^ e`, `λ = u ^ (1 - e)` and
`G = x₁`. In characteristic `p` Leibniz's rule holds for the coordinate `1`, so
`λ̄ x₁ = u₀ ^ p w₁ + e u₁ w₀ ^ p`, like `u ^ (1 - e) dx = u dw + e w du`. This has degree `2` in
`z`, so `x₁` is cleared at every valuation if `k ≥ 2`. -/
def ClearsPoles : Prop :=
  ∀ chart : ρ.ChartIndex, ∀ α ≥ (0 : ℝ), ∀ r ≥ (0 : ℝ),
    (∀ i, v.WittSizeLE 𝔽̄_[p] n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord chart i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier chart)) * G ∈
        v.ball 𝔽̄_[p] ((α * ρ.γ + k * r) * p ^ (n - 1))

variable {ρ σ x v G} in
/-- By continuity it is enough to check `ClearsPoles` for sizes `r > 0`. Strict bounds for radii, as
in Schwarz's lemma, need this. -/
theorem ClearsPoles.of_pos (clears : ∀ f, ∀ α ≥ 0, ∀ r > 0,
    (∀ i, v.WittSizeLE 𝔽̄_[p] n (α * ρ.coordWeight i + r)
      (eval₂ (baseChange S σ) x (ρ.coord f i))) →
      ghostComponent (n - 1) (eval₂ (baseChange S σ) x (ρ.multiplier f)) * G ∈
        v.ball 𝔽̄_[p] ((α * ρ.γ + k * r) * p ^ (n - 1))) : ρ.ClearsPoles n k σ x v G := by
  -- Coordinates of size `r` have every size `r' > r`. Let `r'` tend to `r` in the bound.
  intro f α hα r hr le
  let bound (r : ℝ) := Real.exp ((α * ρ.γ + k * r) * p ^ (n - 1))
  have larger (r') (lt : r < r') : v _ ≤ bound r' :=
    clears f α hα r' (hr.trans_lt lt) fun i ↦ (le i).mono (by gcongr)
  exact le_on_closure (s := .Ioi r) larger continuousOn_const (by fun_prop) (by simp)

end ChartFamily

namespace Atlas

variable (𝒜 : Atlas A ι δ)

/-- `x` lists the coordinates of a point and the inverses of the inverted polynomials at it; `σ`
maps the coefficients. -/
def IsPoint {B : Type*} [CommRing B] (σ : A →+* B) (x : ι ⊕ δ → B) : Prop :=
  ∀ j, eval₂ σ (x ∘ Sum.inl) (𝒜.den j) * x (Sum.inr j) = 1

variable (n s k) in
/-- The conclusion of the Witt vanishing theorem: a point `x` of the atlas in Witt vectors over an
`𝔽̄_p`-algebra `S`, read in depth `n`, sets `T 0, T 1, …` of valuations of `S` with a bound on `x`,
and an `𝔽̄_p`-point `π` of `S`. A function of degree at most `k` whose poles some family clears on
`T a` decays on `T (a + 1)`, and vanishes at `π` if `a < s`.

The picture over a function field: `S` is the ring of polynomials in the coordinates and their
derivatives, `π` is the jet of the given point, and `T 0` holds all valuations. The product formula
makes a cleared `G` vanish at the point, and one goes on in `S / (G)`, that is, with the valuations
that have `v G = 0`; there further functions are cleared. Here only decay of order `k` is obtained,
which functions of degree at most `k` cannot tell from `v G = 0`, and `T (a + 1)` is where it holds.
The single value `π G = 0` would not bound the next function, so decay drives the rounds and `π`
ends them: `π 1 ≠ 0`, so no family clears `1` on a `T a` with `a < s`, and these sets are not empty
if there is a family. Nothing else is known of them.

The run for abc, with `s = 2`. The charts at `0` and `1` clear the low Taylor coefficients of an
auxiliary polynomial at every valuation, so these decay on `T 1`. By elimination a nonzero
polynomial in `x₀` decays there, so `x₀` has no pole on `T 1`. Then a second family, with the
multipliers `x ^ m` and `1`, clears `1` on `T 1`, which is absurd: the two families together have no
chain. In the proof of the theorem `S` is made from polynomials in Witt coordinates, `π` evaluates
at the image in `ℤ_p` of the point over `F`, and `T a` is where an ideal is small
(`OneDenominator.ReductionToForms`).

An example in full: two families in one variable `y` over `ℤ`, in any depth `n > 0`, `k ≥ 1`.
The first has the one chart `z = y`, `λ = 1`, `τ = γ = -c < 0` ("`y` is an integer of house below
one"). It clears each `y_j ^ p ^ (n - 1 - j)` at every valuation: `y₀ ^ p` and `y₁` for `n = 2`. It
has a chain: `S = 𝔽̄_p[y₀, …, y_(n-1)]`, `π` the value at `0`, `T 0` all pairs `(v, h)`, and for the
later `T a` the one pair with all `v y_j = 0` and `h = 0`. The second has no coordinates, `γ = 0`
and the multipliers `y ^ m` and `1`, `m > 0`. It clears `1` where `y₀` has no pole.
It has a chain with the same `S` and all pairs in each `T a`, as it then clears only `0`. The two
together have no chain with `s ≥ 2`: `y₀ ^ p ^ (n - 1)` decays on `T 1`, so `1` is cleared there
and `π 1 = 0`. So the theorem says that no `y` has large multipliers for both, as it should be: such
an integer is `0`, of height `0`. Reducing a point mod `p` gives no chain: `S = 𝔽̄_p` has only the
trivial valuation, at which the second family clears `1`. -/
structure VanishingChain where
  /-- The characteristic. -/
  p : ℕ
  [prime : Fact p.Prime]
  /-- The ring of functions. -/
  S : Type
  [commRing : CommRing S]
  [algebra : Algebra 𝔽̄_[p] S]
  /-- The map of the coefficients of the atlas to Witt vectors over `𝔽̄_p`. -/
  σ : A →+* WittVector p 𝔽̄_[p]
  /-- The point, with the inverses of the inverted polynomials. -/
  x : ι ⊕ δ → WittVector p S
  isPoint : 𝒜.IsPoint (baseChange S σ) x
  /-- The sets of valuations with a bound on `x`; only `cleared` constrains them. -/
  T : ℕ → Set (BoundedValuation n x)
  /-- An `𝔽̄_p`-point of `S`: the common zero of the functions cleared on some `T a`, `a < s`. -/
  π : S →ₐ[𝔽̄_[p]] 𝔽̄_[p]
  /-- If `G` has degree at most `k` (`valuesDegreeLE`) and the family `j` clears its poles at every
  member of `T a`, then `G` decays to order `k` on `T (a + 1)`, and `π G = 0` if `a < s`. -/
  cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k x,
    (∀ V ∈ T a, (𝒜.chartFamily j).ClearsPoles n k σ x V.v G) →
      (∀ V ∈ T (a + 1), G ∈ V.decayGE k) ∧ (a < s → π G = 0)

attribute [instance] VanishingChain.prime VanishingChain.commRing VanishingChain.algebra

/-- The ring `S` has the point `π` over `𝔽̄_p`, so it has characteristic `p`. -/
instance (𝒯 : 𝒜.VanishingChain n s k) : CharP 𝒯.S 𝒯.p :=
  charP_of_injective_algebraMap (Function.LeftInverse.injective 𝒯.π.commutes) 𝒯.p

variable {𝒜} in
/-- Evaluation at the Witt vector point of the chain, for polynomials over `A` in the variables of
the atlas and the inverses. -/
abbrev VanishingChain.value (𝒯 : 𝒜.VanishingChain n s k) :
    MvPolynomial (ι ⊕ δ) A → WittVector 𝒯.p 𝒯.S :=
  eval₂ (baseChange 𝒯.S 𝒯.σ) 𝒯.x

variable {𝒜} in
/-- **Forgetting variables.** Let the variables and the inverted polynomials of `𝒜` be among those
of `𝒜'`, and let `𝒯` be a vanishing chain of `𝒜'`. Its prime, ring, valuations and zero form a
vanishing chain of `𝒜` if functions cleared by a family of `𝒜` decay and vanish as required. This
carries a chain from the glued atlas with one chart to the given one, and from an atlas to a part of
it. -/
def VanishingChain.pullback {ι' δ' : Type} {𝒜' : Atlas A ι' δ'} {k' : ℕ}
    (𝒯 : 𝒜'.VanishingChain n s k') {f : ι → ι'} {g : δ → δ'}
    (den_eq : ∀ j, 𝒜'.den (g j) = rename f (𝒜.den j))
    (cleared : ∀ j a, ∀ G ∈ valuesDegreeLE n k 𝒯.x,
      (∀ V ∈ 𝒯.T a, (𝒜.chartFamily j).ClearsPoles n k 𝒯.σ (𝒯.x ∘ Sum.map f g) V.v G) →
        (∀ V ∈ 𝒯.T (a + 1), G ∈ V.decayGE k) ∧ (a < s → 𝒯.π G = 0)) : 𝒜.VanishingChain n s k :=
  { 𝒯 with
    x := 𝒯.x ∘ Sum.map f g
    isPoint j := by simpa [den_eq, eval₂_rename] using! 𝒯.isPoint (g j)
    T a := (𝒯.T a).image fun V ↦ { V with le _ := V.le _ }
    cleared j a G hG := by
      simpa only [Set.forall_mem_image] using cleared j a G (valuesWeightLE_comp_le _ hG) }

open Fintype in
/-- The width: the numbers of inverted polynomials, variables and families, plus `2`, plus for each
chart two more than the number of its coordinates. When the charts are glued into one, for the case
of one denominator (`HasVanishing`), there are at most `width` variables (`Gluing.card_coord_le`).
It enters only the range of parameters (`WittVanishing.Range`): a bound for it is at most `Y`, and
it enters the lower bounds for `H`. -/
def width [Fintype ι] [Fintype δ] : ℕ :=
  card δ + card ι + card 𝒜.J + 2 +
    ∑ j, card (𝒜.chartFamily j).ChartIndex * (card (𝒜.chartFamily j).CoordIndex + 2)

variable (Y) in
/-- The polynomials of the atlas come from integer polynomials of degree at most `Y` and `ℓ¹`-norm
at most `2 ^ Y` by substituting variables and constants from `C` (`smallPolysOver`). -/
structure SizeLE (C : Set A) : Prop where
  den : ∀ j, 𝒜.den j ∈ smallPolysOver Y C ι
  coord : ∀ j f i, (𝒜.chartFamily j).coord f i ∈ smallPolysOver Y C (ι ⊕ δ)
  mult : ∀ j f, (𝒜.chartFamily j).multiplier f ∈ smallPolysOver Y C (ι ⊕ δ)

theorem SizeLE.mono {𝒜 : Atlas A ι δ} {C : Set A} {Y Y' : ℕ} (size : 𝒜.SizeLE Y C) (hY : Y ≤ Y') :
    𝒜.SizeLE Y' C where
  den j := smallPolysOver_mono hY le_rfl (size.den j)
  coord j c i := smallPolysOver_mono hY le_rfl (size.coord j c i)
  mult j c := smallPolysOver_mono hY le_rfl (size.mult j c)

variable (R H g) in
/-- The hypothesis of the Witt vanishing theorem at a point `x` of the atlas over `F`. The number
`H` bounds the heights and the weights. In each family the places choose charts in which `x` has
integral coordinates, in the sense of the subring `R` of `𝓞 F`, and the multipliers of these charts
have a large product: the mean of `log |λ(x)|_v` exceeds the weight bound `γ` by at least the real
number `g`, the *surplus*. -/
structure HasLargeMultipliers (𝒜 : Atlas (𝓞 F) ι δ) (x : ι ⊕ δ → F) : Prop where
  isPoint : 𝒜.IsPoint (algebraMap (𝓞 F) F) x
  /-- The bound for absolute logarithmic heights is for the coordinates, not for the inverses. -/
  height_le : ∀ l, absLogHeight₁ (x (.inl l)) ≤ H
  abs_coordWeight_le : ∀ j i, |(𝒜.chartFamily j).coordWeight i| ≤ H
  abs_γ_le : ∀ j, |(𝒜.chartFamily j).γ| ≤ H
  /-- Each place `v` has a chart of the family `ρ` whose coordinates are near `R`: congruent to
  elements of `R` modulo its modulus at a prime, at most `exp (τ i)` at infinity. Its multiplier
  `λ(x)` is not zero. The mean of `log |λ(x)|_v`, with the weights `[F_v : ℚ_v] / [F : ℚ]` of the
  product formula, is at least `γ + g`. -/
  exists_chart : ∀ j, let ρ := 𝒜.chartFamily j
    ∃ chart : Place F → ρ.ChartIndex,
      (∀ v i, R.IsNear (ρ.coordWeight i) (aeval x (ρ.coord (chart v) i)) v) ∧
      (∀ v, aeval x (ρ.multiplier (chart v)) ≠ 0) ∧
      ρ.γ + g ≤ placeAverage fun v ↦ Real.log (v.abs (aeval x (ρ.multiplier (chart v))))

theorem HasLargeMultipliers.mono {𝒜 : Atlas (𝓞 F) ι δ} {x : ι ⊕ δ → F}
    (large : 𝒜.HasLargeMultipliers R H g x) (hH : H ≤ H')
    (hg : g' ≤ g) : 𝒜.HasLargeMultipliers R H' g' x where
  isPoint := large.isPoint
  height_le l := (large.height_le l).trans hH
  abs_coordWeight_le j i := (large.abs_coordWeight_le j i).trans hH
  abs_γ_le j := (large.abs_γ_le j).trans hH
  exists_chart j := (large.exists_chart j).imp fun _ ⟨near, ne_zero, le_mean⟩ ↦
    ⟨near, ne_zero, le_mean.trans' (by gcongr)⟩

end Atlas

/-! ### Inverted polynomials in `Vojta.Abc` and `Vojta.TangentVectors`: determinants and powers -/

/-- The value of the determinant of a matrix of variables is the determinant of their values. -/
theorem eval₂_det_X {B μ : Type} [CommRing B] [Fintype μ] [DecidableEq μ] (φ : A →+* B) (x : ι → B)
    (e : μ → μ → ι) :
    eval₂ φ x (Matrix.of fun a b ↦ X (e a b)).det = (Matrix.of fun a b ↦ x (e a b)).det :=
  ((eval₂Hom φ x).map_det _).trans (congrArg Matrix.det (Matrix.ext fun _ _ ↦ eval₂_X ..))

variable (i : ι) (j : δ) (b : Bool) (e : ℤ)

variable (A) in
/-- The power `U ^ e`, `e ∈ ℤ`, where `U` is an inverted variable `u` if `b` is true and `1` if not,
as a monomial in the variables `i` for `u` and `j` for `u⁻¹`. Charts of the form `x = c + U ^ e w`,
with a centre `c` and a new coordinate `w`, and their multipliers are written with it. -/
def unitVarPow : MvPolynomial (ι ⊕ δ) A :=
  bif b then X (.inl i) ^ e.toNat * X (.inr j) ^ (-e).toNat else 1

variable {i j}

theorem eval₂_unitVarPow {B : Type} [CommRing B] (φ : A →+* B) {x : ι ⊕ δ → B} (u : Bˣ)
    (hi : x (.inl i) = u) (hj : x (.inr j) = u⁻¹.val) :
    eval₂ φ x (unitVarPow A i j b e) = ((bif b then u else 1) ^ e).val := by
  obtain ⟨m, rfl | rfl⟩ := e.eq_nat_or_neg <;> cases b <;> simp [unitVarPow, hi, hj, ← inv_pow]

variable {e} in
/-- If `|e| ≤ Y`, the power `U ^ e` has degree at most `Y` and `ℓ¹`-norm at most `2 ^ Y`. -/
theorem unitVarPow_mem_smallPolysOver {C : Set A} (le : e.natAbs ≤ Y) :
    unitVarPow A i j b e ∈ smallPolysOver Y C _ := by
  cases b
  · exact one_mem_smallPolyValues
  · exact smallPolysOver_mono (by omega) subset_rfl <|
      mul_mem_smallPolyValues_add (X_pow_mem_smallPolysOver ..) (X_pow_mem_smallPolysOver ..)

end WittVanishing
