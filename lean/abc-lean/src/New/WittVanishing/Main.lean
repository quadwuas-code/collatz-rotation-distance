import New.WittVanishing.Gluing.Pullback

/-!
# The Witt vanishing theorem

This is step 8 of the overview, the Witt vanishing theorem: the bridge from heights over a number
field `F` to vanishing in characteristic `p`. The statement `Atlas.exists_vanishingChain` is the
content of the file, and its notions are in `Atlas.Basic`. The model is the product formula: if
`|λ_v G|_v ≤ 1` at every place `v` and `∏ |λ_v|_v > 1`, then `G = 0`. Over a function field one
applies it to derivatives; here `G` is a polynomial in Witt coordinates mod `p`, which play their
part.

A *chart* is a tuple of polynomials, its coordinates, with a *multiplier* `λ`. Let each family of
charts have at each place one whose coordinates are integral (bounded at `∞`) at a point `x` over
`F`, and let the mean of `log |λ(x)|_v` be at least a weight bound plus `H / Y ^ 2`; here `Y`
bounds the degrees, and `H` bounds the heights of the coordinates of `x` and is large against `Y`,
the constants and `F`. Then for arbitrarily large `p` there are a point
in Witt vectors over an `𝔽̄_p`-algebra `S`, sets `T 0, T 1, …` of valuations of `S` and
`π : S → 𝔽̄_p` such that a `G` of bounded degree with `λ G` bounded on `T i` like a polynomial in
the coordinates (`ClearsPoles`) is very small on `T (i + 1)` and, for bounded `i`, has `π G = 0`.
The chain built in the proof comes from `x` (`π` is the value at an image of `x` in `ℤ_p`), but the
notion of a *vanishing chain* mentions only the atlas, so the theorem does not state the vanishing
at `x` itself. The notion is a real constraint: as `π 1 ≠ 0`, no
family clears `1` on these `T i`. So an atlas without chains at large `p` has large multipliers at
no point in the range of the theorem, and this bounds heights. All applications have this form;
one is `Abc.FormBounds.mul_absLogHeight₁_lt_mul_logRadical_add`. Users of the theorem can go
from here to the statements at the end.

## The argument

It imitates Liouville's: an integer divisible by `t ^ k` and smaller than `t ^ k` is zero.

* **A. One chart** (`Gluing`). Let `M` be a multiple of all denominators in use and `t ∈ ℕ` prime to
  it. Strong approximation writes a power `t ^ c` as a sum of integers `N_f`, one for each chart `f`
  of a family, that clear its coordinates. With these integers as variables there is one chart
  (`Gluing.gluedSystem`). Its multiplier is `u ^ k`, for the variable `u` of value `t`, and its
  weight bound is `k - 1` (`PolynomialSystem.atlas`): the surplus of the multipliers has become one
  saved power of `t` (`Gluing.mul_log_le_surplus`).
* **B. Ideals** (`OneDenominator`, `JetElimination`). For an ordinary polynomial `G` this ends the
  proof: the value of `u ^ k G` is that of a polynomial of weight `k - 1`, an integer that is
  smaller than `t ^ k` and divisible by it (example in `OneDenominator.Defs`). Polynomials in Witt
  coordinates have no value over `F`. What C and D give instead is, roughly, a rule for
  coordinates that are fractions of house at most about one, one of them `Z` with a large
  numerator prime to `t`: a multiple of `Z ^ e` with a smaller denominator than `Z ^ e` vanishes at
  the point. So divide each variable by a power of `t`, which turns the saved power into a smaller
  denominator, and add such a `Z`. For `G = f / δ` an identity `Z² P = υ Q`, with `υ` of value one
  and `Q` of smaller denominator than `Z²`, then puts the numerator `f` under the rule; read it in
  the head of `OneDenominator.SolutionAtPrime`.
  In general `G` is only bounded at valuations, so by the valuative criterion a multiple of `f` is
  integral over the ideal of the relations, the earlier numerators and the denominator. The rule is
  applied to a high power of it modulo the earlier numerators ("One round" in `Rounds`), and gives
  that it vanishes at the point if they do, in a uniform sense (`IsNegligible`). The induction
  starts from two graphs through the point, which have many small integer points
  (`hasVanishing_of_smallInterpolants`, the hard part).
* **C. Duality** (`JetDuality`). Polynomials mod `p` have no height, so one passes to what
  annihilates them. For uniform residues `X`, `V` and `z ∈ ℤ_p`, the filtrations by the digits of
  `X + z V` and of `V` cut out subspaces that act like derivatives of the Dirac mass at `z`, sorted
  by order and by the least degree not annihilated. A filtration that annihilates `G` and nearly
  contains the Dirac mass at `z` forces `G(z) = 0` (`exists_jetDuality`).
* **D. Heights** (`DigitHeight`, `Interpolant`, `FractionHeight`: step 6(b); `FiltrationLiouville`).
  For small random integers `X`, `V` these filtrations come, up to uniform noise, from points over
  `F`, which have a height. It is far below the unit `J` if `z` is a small integer. A fraction
  `z = N / t₀ ^ i` of house at most about one is, up to a fixed factor, the value of a small
  integer polynomial with vanishing derivatives,
  and interpolation on `ℙ¹` from integers shows that its height sits
  at the primes of `t₀` (`residualHeight_linePoint_le`). Submodularity of the height then gives
  Liouville's inequality for filtrations: degree `γ` costs `γ log` of the denominator, order `g` at
  `0` gains `g log w` (`liouville_inequality_filtration`, `NearlyContains.liouville`). It supplies
  the filtration that C asks for.

`Range` checks that all constants fit if the height bound `H` is large (`InVanishingRange`), with an
arithmetic input from `CriticalValue` for `F ≠ ℚ`; A starts from it. Read `Atlas`, this file,
then the files `Defs` or `Main` of A to D (for `DigitHeight`, `DivisorPairing` and
`SmallIntegers`). Bottom-up the order is step 6(b), C, `FiltrationLiouville`, B, A. Mordell, the
subspace theorem and short tangent vectors call the theorem over the ring of integers `𝓞 F`, abc
over a subring of it, which is `ℤ` for `F = ℚ`. Two tools for them end the file.

## What C and D take from steps 3 to 6

C uses the first two items, D the others.
* Mod `p` there is a module of dimension one whose subspaces have a real dimension
  (`GaussianModel`). A uniform residue `Z` mod `p`, one digit, and a weight function `a` of a
  parameter `μ > 0` give a filtration `ζ(Z)`, subspaces `{ζ(Z) ≥ c}` for real `c`. Their dimensions
  fall from `1` to `0` like the tail probabilities of a variable of mean zero and variance
  `∫ a² dμ / μ`. A residue mod `p ^ j` has `j` digits, whose variances add
  (`SpectralMeasure.filtration`; `Lift.DigitPoint.DigitFiltration` explains `μ`).
* For `a = μ` on `(1 / 2, 3 / 2]` (`band`, of variance one) matrices over `W(𝔽̄_p)` move these
  filtrations: `ζ(X + z V)` makes sense for `z ∈ W(𝔽̄_p)`, and the torus of a grading by the digits
  of `V` moves `z` by homotheties of ratio `[t]`, a Teichmüller lift (`exists_isTeichmullerAction`).
  This gives C its translations and derivatives.
* Limits of filtrations over `F` form a cone with a sum `∔`, meets, joins and an isometric
  reduction mod large primes (`FiltrationCone`, `FiltrationCone.reduce`); heights live here.
  `HeightScales` extends the cone; `AdelicModel.nonempty` enters in `exists_heightScales` of
  `DigitHeight.Scales`, which `Range` calls.
* A fixed random integer `V` is not uniform mod `p` and is not expanded in digits: weights pick
  characters `χ` of `ℤ / p ^ k`, and the filtration records the `χ(V)`. If its norm tends to the one
  that uniform residues give (*full norm*, `HasFullNorm`), the limit is the reduction of a *digit
  point* over `F` (`HasFullNorm.reduce_digitPoint`). For `a = 1` on `(l, 3 l]` each digit has
  variance `log 3`, and `j` digits record `V` mod `3 ^ j`, if that residue is uniform, after
  reduction at a prime over `3` (`IsPeriodSum.red_digitPoint_eq_red_info`). This starts the height
  bound for small integers.
* The height (`lipschitzHeight`, from `-∫ deg y_a da`) is nonnegative. It is subadditive, and
  submodular at the cost of a larger Lipschitz constant; at this cost both laws hold with local
  terms at finitely many primes (`IsLocalSum.lipschitzHeight_coneAdd_sub_le`,
  `lipschitzHeight_inf_add_sup_le`).
  These laws with local terms are the *product formula* for heights; the head of
  `Lift.Height.Lipschitz` traces them back to the one for numbers.
* *Pencil laws*, by which D interpolates from integers to fractions: put filtrations at points
  of `ℙ¹`; the fibre elsewhere of their Harder–Narasimhan
  filtration has height at most the sum of theirs plus an error, at an integer
  (`lipschitzHeight_fibre_hnFiltration_le`) or at a fraction, with local terms at the primes modulo
  which it is congruent to these points
  (`AdelicModel.height_fibre_harderNarasimhanFiltration_le`). For digit points of Taylor
  coefficients that fibre is known (`fibre_hnFiltration_eq_coneAdd`).

## Standing letters and words

`p` is the large prime, `n` the length of Witt vectors (the *depth*) and `s` the number of rounds of
a chain (its length). The coordinate `j` has the *weight*
`p ^ j` and the *degree* `p ^ (j + 1 - n)`; a weight `τ`, `c_l` or `ω` of a variable multiplies
these. In C and D a digit has a weight too, a function of `μ`, and the weight of a distribution is
the least degree that it does not annihilate. Denominators are powers of `t₀ ∈ ℕ`, such as the
value `t` of the variable `u`, and `w` is the numerator in Liouville's inequality (in the charts
`x = u ^ e w` of the applications both letters are local coordinates). `μ` is the parameter of
digits, `R` a subring of `𝓞 F`, `Λ` a bound for log houses of constants (but `HeightScales.Λ`, in D,
is the Lipschitz constant of the height), `g` the surplus of an atlas or an order of vanishing, and
`L ≪ W ≪ U ≪ J` are the scales of heights. In the code of B to D capitals also name records, with
no relation to the letters above. In B: `D : PolynomialSystem`, `S : ScaledSolution`, and `Y` for a
solution at a prime. In C: `P : DistributionFiltrations`, `P` or `S` for `Margins`, `D` or `S` for
`SpectralMeasure`, and `X : DistributionModel`. In D: `S : HeightScales` and
`X : JetScales`; the scales are then written `S.U`, `X.J`, and bare `T`, `Y`, `K`, `U` are mostly
filtrations.
-/

open NumberField MvPolynomial WittVector

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {ι δ κ : Type} [Fintype ι] [Fintype δ]
  {𝒜 : Atlas (𝓞 F) ι δ} {R : OrderWithModulus F} {x : ι ⊕ δ → F} {a s n Y : ℕ} {Λ H : ℝ}

open Gluing in
/-- **The Witt vanishing theorem.** Let `F` be a number field of degree `d` and discriminant `D`,
`ℓ = 1 + log d`, `Δ = log |D| / d`. Let `R ⊆ 𝓞 F` be a subring with modulus `I` and Minkowski
threshold `φ`, and `𝒜` an atlas over `𝓞 F` in variables `ι` with inverted polynomials `δ`. The main
case is `R = I = 𝓞 F` (`.top F`), with `φ = 8 ℓ + Δ`, a crude constant of Minkowski type.
* `range`: `n > 0`, `Y ≥ 256 n`, `s < a ≤ Y`, `Λ ≥ 0`, and `H` is large. With
  `κ = (s + 3) ^ 2 a n`, it is at least `2 Y ^ 2 φ`, `Y ^ (2 ^ 35 κ) ℓ ^ (2 ^ 21 n)` and
  `Y ^ (2 ^ 13 κ) (Λ + E)` for a threshold `E ≥ 1` above which `R` has small interpolants. For
  `R = 𝓞 F` take `E = φ`; then the first bound follows (`inVanishingRange_top`). The numerals
  are crude.
* `width_le`: `𝒜` has width at most `a` (a count of variables, charts and coordinates).
* `size`: its polynomials have degree at most `Y` and `ℓ¹`-norm at most `2 ^ Y` in the variables and
  in elements of `R` of log house at most `Λ`.
* `large_multipliers`: `x` is a point over `F`, listed with the inverses of the
  inverted polynomials, with coordinates of height at most `H`. Each family has `|τ|, |γ| ≤ H`, and
  for every place `v` a chart with `λ(x) ≠ 0` and coordinates `z(x)` locally in `R + I` (integral if
  `R = 𝓞 F`; at most `exp τ` at infinity), such that `log |λ(x)|_v` has mean at least `γ + g`, for
  the surplus `g = H / Y ^ 2`.

Then for each `N` the atlas has a vanishing chain of depth `n`, `s` rounds and degree `Y ^ 2` at
some prime `p > N`: a Witt vector point, sets `T i` of bounded valuations `(v, h)` and a point `π`
such that each `G` of degree at most `Y ^ 2` whose poles a family clears on `T i` has
`log v G ≤ -Y ^ 2 h p ^ (n - 1)` on `T (i + 1)`, and `π G = 0` if `i < s`. The conclusion does not
mention `x`; the next two lemmas show how it bounds a height. -/
theorem Atlas.exists_vanishingChain (range : InVanishingRange R a s n Y Λ H)
    (width_le : 𝒜.width ≤ a) (size : 𝒜.SizeLE Y (R.logHouseBall Λ))
    (large_multipliers : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x)
    (N : ℕ) : ∃ 𝒯 : 𝒜.VanishingChain n s (Y ^ 2), N < 𝒯.p := by
  -- Take a vanishing chain `𝒯` of the glued system (step A; letters as in `Gluing.Pullback`),
  -- on whose valuations the relations are small. Its point lists `x`, the `ϑ` and the inverses.
  have 𝒢 : Gluing 𝒜 R a s n Y Λ H x := ⟨range, width_le, size, large_multipliers⟩
  obtain ⟨𝒯, N_lt, rel_tiny⟩ := 𝒢.hasVanishingChain N
  -- Forget the other entries, and let the family `j` clear a function of degree `Y ^ 2` on `T i`.
  have den_eq (i) : 𝒢.gluedSystem.atlas.den (.inl i) = rename (.inr ∘ .inl) (𝒜.den i) :=
    rename_rename ..
  refine ⟨𝒯.pullback den_eq fun j i G hG clears ↦ ?_, N_lt⟩
  -- The entry `ϑ` is inverted, and both `ϑ̄` and `ω = 1 / ϑ̄` have degree one.
  let ϑ := ghostComponent (n - 1) (𝒯.x (.inl (.inr (.inr j))))
  let ω := ghostComponent (n - 1) (commonMultipleInv 𝒯 j)
  have inverse : ϑ * ω = 1 := by
    simpa [extendedDen] using congrArg (ghostComponent (n - 1)) (𝒯.isPoint (.inr j))
  have entry_mem (l) : ghostComponent (n - 1) (𝒯.x l) ∈ valuesDegreeLE n 1 𝒯.x :=
    ghostComponent_mem_valuesDegreeLE range.depth_pos l
  -- Write the function as `ω G`, where `G` has degree at most `Y ^ 20`.
  have budget : 1 + Y ^ 2 ≤ Y ^ 20 := mod_cast (𝒢.magnitudes.le_monomial : (1 + Y ^ 2 : ℝ) ≤ Y ^ 20)
  obtain ⟨G, rfl, mem⟩ : ∃ G', ω * G' = G ∧ G' ∈ valuesDegreeLE n (Y ^ 20) 𝒯.x :=
    ⟨ϑ * G, by linear_combination G * inverse,
      valuesDegreeLE_mono budget (mul_mem_valuesDegreeLE (entry_mem _) hG)⟩
  -- The glued chart clears `G` on `T i`, so `G` decays to order `Y ^ 20` and vanishes at `π`.
  obtain ⟨decays, vanishes⟩ : (∀ V ∈ 𝒯.T (i + 1), G ∈ V.decayGE (Y ^ 20)) ∧ (i < s → 𝒯.π G = 0) :=
    𝒯.cleared () i G mem fun V hV ↦
      clearsPoles_gluedSystem_of_clearsPoles (rel_tiny · i V hV) (clears V hV) mem
  refine ⟨fun V hV ↦ ?_, fun lt ↦ by rw [map_mul, vanishes lt, mul_zero]⟩
  -- The factor `ω` costs one of the order of decay.
  refine Valuation.ball_mono ?_ (Valuation.mul_mem_ball (V.mem_ball (entry_mem _)) (decays V hV))
  grw [← budget]
  exact le_of_eq (by push_cast; ring)

/-! ### Multipliers as projective coordinates

How chains bound the height of a variable `y`. Add a family of two charts without coordinates, with
the multipliers `y ^ m` and `1`. Its surplus is `m` times the height of `y` (first lemma). If the
other families leave the Witt coordinate `y₀` no pole on `T s`, the new one clears `1` there. So
there is no chain of `s + 1` rounds, and `m h(y)` is below the surplus that the theorem asks for
(second lemma). -/

/-- **The height is a mean of chosen coordinates.** Each place `v` can choose a nonzero coordinate
of the projective point `y` so that the mean of `log |·|_v` is the height of `y`.
For a family whose charts are all usable at all places, apply this to the values of the multipliers:
it has the surplus `g` of `HasLargeMultipliers` if their height is at least `γ + g`. -/
theorem _root_.NumberField.exists_absLogHeight_eq_placeAverage [Finite κ] (y : κ → F)
    (ne_zero : ∃ c, y c ≠ 0) : ∃ c : Place F → κ,
      (∀ v, y (c v) ≠ 0) ∧ absLogHeight y = placeAverage fun v ↦ Real.log (v.abs (y (c v))) := by
  -- Each place takes the largest coordinate.
  have := ne_zero.nonempty
  choose c largest using fun v : Place F ↦ exists_eq_ciSup_of_finite (f := fun c ↦ v.abs (y c))
  have pos (v : Place F) : 0 < v.abs (y (c v)) :=
    largest v ▸ v.abs.iSup_apply_pos (Function.ne_iff.2 ne_zero)
  exact ⟨c, fun v ↦ v.abs.pos_iff.1 (pos v),
    by simp only [largest, absLogHeight_eq_placeAverage]⟩

/-- **Functions without poles have small height.** Take the hypotheses of the Witt vanishing theorem
for chains of `s + 1` rounds, and finitely many more polynomials `μ c` (not the parameter of digits)
of size `Y`, for which the width of the atlas leaves room. Suppose that in all chains at primes
`p > N` the values of the `μ c` have no pole on `T s`: `v μ₀ ≤ 1` for their first Witt
coordinates `μ₀`. Then the point `μ(x)` has height below the surplus `H / Y ^ 2`. -/
theorem Atlas.affineAbsLogHeight_lt [Fintype κ] {N : ℕ}
    (range : InVanishingRange R a (s + 1) n Y Λ H)
    (size : 𝒜.SizeLE Y (R.logHouseBall Λ)) (room : 𝒜.width + 2 * Fintype.card κ + 3 ≤ a)
    (large : 𝒜.HasLargeMultipliers R H (H / Y ^ 2) x) {μ : κ → MvPolynomial (ι ⊕ δ) (𝓞 F)}
    (μ_mem : ∀ c, μ c ∈ Size.smallPolysOver Y (R.logHouseBall Λ) _)
    (integral : ∀ 𝒯 : 𝒜.VanishingChain n (s + 1) (Y ^ 2), N < 𝒯.p →
      ∀ V ∈ 𝒯.T s, ∀ c, V.v ((𝒯.value (μ c)).coeff 0) ≤ 1) :
    affineAbsLogHeight (fun c ↦ aeval x (μ c)) < H / Y ^ 2 := by
  -- Otherwise add the family `ρ` without coordinates and with the multipliers `1` and `μ c`.
  by_contra! high
  let ρ : ChartFamily (𝓞 F) (ι ⊕ δ) :=
    { ChartIndex := Option κ, CoordIndex := Empty, coord _ := nofun, coordWeight := 0, γ := 0
      multiplier := (·.elim 1 μ) }
  let ℬ : Atlas (𝓞 F) ι δ :=
    { J := Option 𝒜.J, den := 𝒜.den, chartFamily := Option.rec ρ 𝒜.chartFamily }
  have width_le : ℬ.width ≤ a := room.trans' (by simp +arith [width, ℬ, ρ])
  have size' : ℬ.SizeLE Y (R.logHouseBall Λ) :=
    { size with
      coord := Option.rec nofun size.coord
      mult := Option.rec (Option.rec Size.one_mem_smallPolyValues μ_mem) size.mult }
  -- Its surplus is the height of `μ(x)`.
  have le_height : 0 + H / Y ^ 2 ≤ absLogHeight fun c ↦ aeval x (ρ.multiplier c) := by
    simpa [ρ, ← Option.elim_comp (aeval x)] using! high
  have large' : ℬ.HasLargeMultipliers R H (H / Y ^ 2) x :=
    { large with
      abs_coordWeight_le := Option.rec nofun large.abs_coordWeight_le
      abs_γ_le
        | some j => large.abs_γ_le j
        | none => abs_zero.trans_le range.height_pos.le
      exists_chart
        | some j => large.exists_chart j
        | none => (exists_absLogHeight_eq_placeAverage _ ⟨none, by simp [ρ]⟩).imp
            fun _ ⟨ne, mean⟩ ↦ ⟨nofun, ne, le_height.trans_eq mean⟩ }
  -- A chain of the larger atlas is one of `𝒜`. So `ρ` clears `1` on `T s`, and `1` vanishes at `π`.
  obtain ⟨𝒯, lt⟩ := exists_vanishingChain range width_le size' large' N
  have clears (V) (hV : V ∈ 𝒯.T s) : ρ.ClearsPoles n (Y ^ 2) 𝒯.σ 𝒯.x V.v 1 := by
    rintro c α hα r hr -
    have le_one : V.v ((𝒯.value (ρ.multiplier c)).coeff 0) ≤ 1 :=
      match c with
      | none => by simp [ρ]
      | some c => integral { 𝒯 with cleared j := 𝒯.cleared (some j) } lt V hV c
    grw [mul_one, Valuation.mem_ball, WittVector.ghostComponent_eq_pow, map_pow, pow_le_one' le_one]
    exact Real.one_le_exp (by positivity)
  have zero : 𝒯.π 1 = 0 := (𝒯.cleared none s 1 one_mem_valuesDegreeLE clears).2 s.lt_succ_self
  simp at zero

end WittVanishing
