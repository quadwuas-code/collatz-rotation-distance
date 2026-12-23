import New.WittVanishing.Atlas.Basic
import Lib.NumberField.House.BallSize

/-!
# The Witt vanishing theorem for one denominator: statement

This folder proves the case of one chart of the Witt vanishing theorem (step 8 of the overview), to
which the folder `Gluing` reduces the general case; the one denominator is the integer `M` below, a
multiple of all denominators. It is harmless; what matters is divisibility by powers of `t`, which
the later files turn into denominators of coordinates. The model is Liouville's argument: an integer
divisible by `t ^ k` and smaller than `t ^ k` is zero. Reading order: `Defs` (statement),
`SolutionAtPrime` (coordinates),
`ReductionToForms` (from fractions to forms), `Negligible` (Liouville's inequality for ideals of
polynomials in Witt coordinates), `Rounds` (the induction), `Main` (the theorem
`hasVanishing_of_smallInterpolants`).

A `PolynomialSystem` over a number field `F` has variables `l` with weights `c_l`, among them a
variable `u` of weight one and projective coordinates `(Γ : Γ x)` of a point `x`. Some polynomials
in `x` are inverted, and the relations `ρ_l` are polynomials in the *entries*: the variables, `x`
and the inverses. A solution is a zero of the `ρ_l` whose variables are integers `y` of `F` such
that `t = y_u` is a natural number and each `y_l` has house at most about `t ^ c_l`. The entries
have a common denominator `M = d(y)`, for a form `d` (`homogenizedDen`), so a polynomial `G` in them
has a value whose denominator is a power of `M`; let `t` be prime to `M`. If `u ^ k G` agrees at `y`
with a polynomial `P` of weighted degree `k - 1` and small coefficients, then `t ^ k` divides the
smaller integer `P(y)`, and `G(y) = 0`. Example over `ℚ`: a relation `u ^ (k - 1) x - z` with
`c_z < k - 1`, and `G = x`; then `t ^ k` divides `t y_z`, so `y_z = x = 0` for large `t`. The
form that the proof imitates, an identity `ζ² P = υ Q`, is in the head of `SolutionAtPrime`.

The theorem (`HasVanishing`) says this for polynomials `G` over `𝔽̄_p` in the Witt coordinates, at
arbitrarily large `p`. It asks that `y` and `M` lie in a subring `R` of `𝓞 F` with small
interpolants (`SmallInterpolants`), and that all polynomials be small over `R`
(`IsSolution`). For each `M ≠ 0` of bounded size it holds for some `t` of prescribed size. The `G`
have no value at `y`. "Agrees at `y`" becomes "is bounded like such a `P` on a set `T₀` of
valuations at which the `ρ_l` are small", and `G(y) = 0` becomes `π G = 0` for a ring map `π`, in
the proof the value at the image of `y` in `ℤ_p`. These `G` are small on a set `T₁`, where they
serve as further relations, and so on for `s` rounds. The proof deduces vanishing
at the solution from high order at points with small integer coordinates. As `ρ = 0` need not have
such points, it is cut out by two graphs, which do. Each round adds the numerators of the `G` to an
ideal, and by Liouville's inequality a power of it, times a form that is not zero at the solution,
still vanishes approximately there.

## Glossary

* size at most `r`, for an integer of `F`: house at most `exp r`. `R` is a subring of `𝓞 F`.
* jet polynomial (`JetRing`): a polynomial over `𝔽̄_p` in Witt coordinates. For a Witt vector `x` of
  length `n`, `x̄` is `x₀ ^ p ^ (n - 1)` (`ghostComponent`).
* vanishing chain (`Atlas.VanishingChain`): the sets `T₀, T₁, …` and the map `π` above. A function
  `G` is *cleared* on `Tᵢ` if `ū ^ k G` is bounded there like a polynomial of weighted degree
  `k - 1` (`ClearsPoles`). A round is the passage from `Tᵢ` to `Tᵢ₊₁`.
* stage (`Stage`): an exponent with a much larger unramified prime `p` of degree one; "almost all
  stages" refers to an ultrafilter along which both tend to infinity (`stageUltrafilter`).
* negligible (`IsNegligible`): an approximate form of vanishing at a point over `ℤ_p`.
* `IsSolution`: `y`, `t`, `M` over `F`. `ScaledSolution` adds the constants of the proof (it extends
  `JetScales`, which extends `HeightScales`), `SolutionAtPrime` a stage whose prime divides no
  denominator, and `SolutionWithDuality` the duality between jet polynomials and filtrations at that
  stage (`JetDuality`).
* homogeneous variables: `T` (no index) and `X_l`, with the values `1 / t` and `y_l / t ^ c_l`. A
  form of degree `e` (`forms`) is a jet polynomial that is homogeneous of `c`-weighted degree `e`:
  the Witt coordinate `j` of `X_l` counts `c_l p ^ (j + 1 - n)`.
* coordinates, graphs (`Coordinate`, `graph`): copies `X⁰, …, Xˢ` of `(T, X)` and variables `Z`. On
  both graphs all copies agree and the first `Z` is the same form; the other `Z_l` are zero on one
  and the homogenized `ρ_l` on the other. Each round uses up one more copy
  (`OneDenominator.Rounds`).
* letters of the later files: `t₀` is the natural number with `t = t₀ ^ e` (a field of `JetScales`),
  `w = t ^ k³ + M ^ k²` the numerator of the first `Z`, `𝔟` the number of Witt coordinates, `unit`
  the unit of degrees in the duality, `N unit` their bound (`JetScales.N`) and `10 𝔟 unit` the loss
  at each use. The forms `ζ`, `υ`, `δ`, `η` and the ideals `𝔳 i` are explained in
  `OneDenominator.ReductionToForms`.
-/

open MvPolynomial WittJet NumberField Size

noncomputable section

namespace WittVanishing

/-! ### Clearing the denominators of a point -/

section

variable {A B η δ : Type} [CommRing A] [CommRing B] {m : ℕ} {den : δ → MvPolynomial η A}
  {I : Finset δ}

variable (m den) in
/-- The product of the polynomials `den i`, `i ∈ I`, as a form of degree `m` in projective
coordinates `(Γ : Γ x)` of the point `x`, times the coordinate `o`. For `o = none` and all `i` it is
a common denominator `d` of the `x l` and the `1 / den i`. The numerator of `x l` has `o = some l`,
and that of `1 / den i` lacks the factor `i`. -/
def homogenizedDen (o : Option η) (I : Finset δ) : MvPolynomial (Option η) A :=
  X o * homogenize none some m (∏ i ∈ I, den i)

variable {C : Set A} (mem : ∏ i ∈ I, den i ∈ smallPolysOver m C η)
include mem

theorem homogenizedDen_mem (o) : homogenizedDen m den o I ∈ smallPolysOver (1 + 2 * m) C _ :=
  mul_mem_smallPolyValues_add (X_mem_smallPolysOver o) (homogenize_mem_smallPolysOver mem _ _)

/-- At `(Γ : Γ x)` the form has the value `Γ ^ m` times the coordinate `o` and the product at
`x`. -/
theorem eval₂_homogenizedDen (σ : A →+* B) {Γ : Option η → B} {x : η → B}
    (hΓ : ∀ l, Γ (some l) = x l * Γ none) (o) :
    eval₂ σ Γ (homogenizedDen m den o I) = Γ o * (Γ none ^ m * ∏ i ∈ I, eval₂ σ x (den i)) := by
  rw [homogenizedDen, eval₂_mul, eval₂_X, ← eval₂_prod,
    eval₂_homogenize (totalDegree_le_of_mem_smallPolysOver mem) σ hΓ]

end

/-! ### Systems and their solutions -/

variable {F ι : Type} [Field F]

variable (F ι) in
/-- The input of the Witt vanishing theorem for one denominator: variables `ι` for integers, with
weights, among them a variable `u` of weight one and projective coordinates `(Γ : Γ x)` of a point
`x` at which some polynomials are inverted, and one relation over `𝓞 F` for each variable (zero is
allowed). The parameters are the length `n` of the Witt vectors, the number `s` of rounds and the
degree `k` of the vanishing chain; `k` also bounds the weights, and the degrees of the relations.
The conditions on a solution are in `IsSolution`. A small example has the variables `u`, `a`, `b`,
the point `x = a / b` and no relation. The system in use is `gluedSystem`. -/
structure PolynomialSystem (n s k : ℕ) where
  /-- The weight `c_l` of the variable `l`: its value at the solution is at most about `t ^ c_l`,
  and the proof divides it by `t ^ c_l`. -/
  denomExponent : ι → ℕ
  /-- The variable with the value `t` at the solution. -/
  u : ι
  /-- The index sets of the coordinates of `x` and of the inverted polynomials. -/
  (PointIndex DenIndex : Type)
  [fintypeDenIndex : Fintype DenIndex]
  /-- The variables for `Γ`, at `none`, and for the `Γ x_l`. -/
  proj : Option PointIndex → ι
  /-- The inverted polynomials in `x`. -/
  den : DenIndex → MvPolynomial PointIndex (𝓞 F)
  /-- A bound `m` for the degree of their product. -/
  denDegree : ℕ
  /-- The relations, polynomials in the variables, `x` and the inverses that vanish at the
  solution. -/
  relation : ι → MvPolynomial ((ι ⊕ PointIndex) ⊕ DenIndex) (𝓞 F)
  denomExponent_pos : ∀ l, 0 < denomExponent l
  denomExponent_u : denomExponent u = 1
  denomExponent_proj : ∀ o, denomExponent (proj o) = denomExponent (proj none)
  /-- The product of a variable with a form of degree `1 + m` in `(Γ : Γ x)` has weight at most
  `k`. -/
  add_le : ∀ l, denomExponent l + (1 + denDegree) * denomExponent (proj none) ≤ k

attribute [instance] PolynomialSystem.fintypeDenIndex

namespace PolynomialSystem

variable {n s k : ℕ} (D : PolynomialSystem F ι n s k)

/-- The indices of the entries: the variables, the coordinates of `x` and the inverses. -/
abbrev Entry : Type := (ι ⊕ D.PointIndex) ⊕ D.DenIndex

/-- The weight of the common denominator `d` of `x` and the inverses (`homogenizedDen`). -/
abbrev denWeight : ℕ := (1 + D.denDegree) * D.denomExponent (D.proj none)

theorem denWeight_lt : D.denWeight < k := by lia [D.add_le D.u, D.denomExponent_u]

include D in
theorem k_pos : 0 < k := D.denWeight_lt.pos

variable [NumberField F] [Fintype ι]

/-- The system as an input of the Witt vanishing theorem (`Atlas`), in the variables and `x`. There
is one family with one chart. Its coordinates are the variables, with the weights `c_l + n`,
where `n` covers the loss in dividing Witt vectors by powers of `1 / t`. The multiplier is
`λ = u ^ k`, and the weight bound is `γ = k - 1`, just below the exponent `k` in `λ`. At a
valuation, bounds for the variables bound the polynomials in them of weighted degree at most `γ` and
degree at most `k`. The poles of `G` are cleared if `ū ^ k G` obeys these bounds too
(`ChartFamily.ClearsPoles`). -/
abbrev atlas : Atlas (𝓞 F) (ι ⊕ D.PointIndex) D.DenIndex where
  J := Unit
  den i := rename .inr (D.den i)
  chartFamily _ :=
    { ChartIndex := Unit
      CoordIndex := ι
      coord _ l := X (.inl (.inl l))
      coordWeight l := D.denomExponent l + n
      multiplier _ := X (.inl (.inl D.u)) ^ k
      γ := k - 1 }

/-- The conclusion for one system, at some prime `p > N`; it does not mention the solution. There
are a Witt vector point `𝒯.x` over an `𝔽̄_p`-algebra `S`, a point `π : S → 𝔽̄_p`, and sets
`Tᵢ = 𝒯.T i` of valuations `v` of `S`, each with a bound `h` for the logarithmic size of the point
(`BoundedValuation`). Let `G ∈ S` be a polynomial of degree at most `k` in the Witt coordinates of
the point, the `j`-th having the degree `p ^ (j + 1 - n)` (`valuesDegreeLE`), whose poles `atlas`
clears on `Tᵢ`. Then `log v G ≤ -k h p ^ (n - 1)` on `Tᵢ₊₁`, and
`π G = 0` if `i < s` (`Atlas.VanishingChain`). Also the point nearly solves the relations: on each
`Tᵢ` the `j`-th Witt coordinate of a relation has `log v ≤ -k h p ^ j` for `j < n` (`WittSizeLE`).
Example: for a relation `ρ = u ^ (k - 1) x - z` with `c_z + 2 n + 2 ≤ k` we have
`ū ^ k x̄ = ū z̄ + ū ρ̄`, so `x̄` is cleared on `T₀`; it is small on `T₁`, and `π x̄ = 0` if
`s > 0`. -/
def HasVanishingChain (N : ℕ) : Prop :=
  ∃ 𝒯 : D.atlas.VanishingChain n s k, N < 𝒯.p ∧ ∀ l i, ∀ V ∈ 𝒯.T i,
    V.v.WittSizeLE 𝔽̄_[𝒯.p] n (-(k * V.bound)) (𝒯.value (D.relation l))

/-- The point `z` of the atlas, which lists integers `y` in `R`, the point `x` and the inverses,
solves the relations; `y_l` is at most about `t ^ c_l`, `y_u = t`, and the common denominator `d`
has the value `M`. The constants in the polynomials have size (`log⁺` of the house) at most `Λ`. -/
structure IsSolution (R : Subring (𝓞 F)) (t : ℕ) (Λ : ℝ) (M : 𝓞 F) (y : ι → 𝓞 F)
    (z : D.Entry → F) : Prop where
  /-- The products of inverted polynomials come from integer polynomials of degree at most `m` and
  `l¹`-norm at most `2 ^ m` in `x` and in members of `R` of size at most `Λ` (`smallPolysOver`). -/
  den_mem : ∀ I, ∏ i ∈ I, D.den i ∈ smallPolysOver D.denDegree (R.logHouseBall Λ) _
  /-- So do the relations, with `k` for `m`. -/
  relation_mem : ∀ l, D.relation l ∈ smallPolysOver k (R.logHouseBall Λ) _
  /-- The integer `y l` lies in `R`, and its house is at most `exp 1 * t ^ c_l`. -/
  mem : ∀ l, y l ∈ R.logHouseBall (D.denomExponent l * Real.log t + 1)
  isPoint : D.atlas.IsPoint (algebraMap _ F) z
  /-- The first entries are the integers. -/
  apply_inl : ∀ l, z (.inl (.inl l)) = y l
  /-- The entry `x_l` is the ratio of the integers `Γ x_l` and `Γ`. -/
  apply_proj : ∀ l, y (D.proj (some l)) = z (.inl (.inr l)) * y (D.proj none)
  eval_den : eval (y ∘ D.proj) (homogenizedDen D.denDegree D.den none .univ) = M
  aeval_relation : ∀ l, aeval z (D.relation l) = 0
  apply_u : y D.u = t

/-- The bound for the constants may be raised. -/
theorem IsSolution.mono {D : PolynomialSystem F ι n s k} {R t Λ Λ' M y z}
    (h : D.IsSolution R t Λ M y z) (le : Λ ≤ Λ') : D.IsSolution R t Λ' M y z :=
  { h with
    den_mem I := smallPolysOver_mono le_rfl (R.logHouseBall_mono le) (h.den_mem I)
    relation_mem l := smallPolysOver_mono le_rfl (R.logHouseBall_mono le) (h.relation_mem l) }

end PolynomialSystem

variable [NumberField F] (R : Subring (𝓞 F)) (a s n k : ℕ) (Λ : ℝ)

/-- **Witt vanishing theorem for one denominator: the conclusion**, for the value `M` of `d` and the
value `t` of `u`. Take any system in at most `a` variables, with `s` rounds, Witt vectors of length
`n` and degree `k`. If it has a solution in `R` for `t` and `M` with constants of size at most `Λ`,
then it has vanishing chains at arbitrarily large primes. For each `M ≠ 0` that is not too large,
`hasVanishing_of_smallInterpolants` finds such a `t` of prescribed size. So `t` is chosen after `M`,
in the proof prime to it, and before the system. -/
def HasVanishing (M : 𝓞 F) (t : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (D : PolynomialSystem F ι n s k), Fintype.card ι ≤ a →
    ∀ y z, D.IsSolution R t Λ M y z → ∀ N, D.HasVanishingChain N

end WittVanishing

