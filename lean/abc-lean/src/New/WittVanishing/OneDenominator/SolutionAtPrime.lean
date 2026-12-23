import New.Model.Adelic.Pencil.FarPoint
import New.WittVanishing.FiltrationLiouville.ModPrimes
import New.WittVanishing.OneDenominator.Defs

/-!
# A solution at a prime, and the two graphs through it

This file sets up the coordinates in which `OneDenominator.ReductionToForms`, `Negligible` and
`Rounds` prove the Witt vanishing theorem for one denominator (`HasVanishing`). Let `D` be a
`PolynomialSystem` (weights `c_l`, variable `u` of weight one, denominator `d`, relations `ρ`,
degree `k`, `s` rounds) and `y` a solution in integers, with `y_u = t`, `d(y) = M`. A
`ScaledSolution` adds the constants, with `t = t₀ ^ e`, and a `SolutionAtPrime` a prime.

The argument to be imitated, with ordinary polynomials over `ℤ`. Heights of digit points are known
only for fractions of house at most about one (step 6(b)), so take homogeneous variables `T`, `X_l`
with the values `1 / t`, `y_l / t ^ c_l`. A form of weight `e` has then a value at most about one
with the denominator `t ^ e`. Let `β = k³`, `υ = X_u ^ β` (value one), and let `δ = T δ'` be the
form of weight `β` with the value `M ^ k² / t ^ β`. If `u ^ k G` is a polynomial of weight `k - 1`
and `G = f / δ`, then `υ f = T δ P` for a form `P` of weight `β - 1`. Put `ζ = υ + δ`, of value
`w / t ^ β` with `w = t ^ β + M ^ k²` prime to `t`. Then `ζ² P = υ Q` for the form
`Q = (υ + 2 δ) P + δ' f` of weight `2 β - 1`. So the integer `t ^ (2 β - 1) Q` is divisible by `w²`,
of size `t ^ (2 β)`; hence `Q`, `P` and `f` are zero at the solution. The proof runs this modulo the
relations and the earlier `f`, for polynomials in Witt coordinates. Three devices are needed.
* A coordinate `Z` with the value `ζ`: Liouville's inequality (`IsNegligible.liouville`) sets the
  weight of a form against its order of vanishing on `Z = 0`.
* Two graphs, such as `Z' = 0` and `Z' = ρ(X)`, that cut out `ρ = 0`. Vanishing at the solution is
  deduced from high order at small integer points, which the graphs have and `ρ = 0` need not.
* Copies `X⁰, …, Xˢ` of `(T, X)`. Duality tests forms of one large degree only, so `Q` comes with a
  cofactor of large weight, which would spoil the gain. It is rewritten in a copy not yet used,
  whose denominators do not count in that round, as the Dirac mass is then taken only in the
  coordinates in use ("One round" in `Rounds`).

Main results: the solution point satisfies the hypothesis of Liouville's inequality
(`hasPolesAndNumerator`); the points of the graphs over small natural numbers are residues of small
integers (`hasDenominatorLE_graphPoint`), so that high order along a graph is negligible; modulo
high order along a graph, each form has small weight in the coordinates used so far
(`forms_le_poleLE_sup`).
-/

open MvPolynomial WittJet NumberField DigitHeight Size
open WittVector (ghostComponent ghostComponent_eq_pow ofPadicInt)

noncomputable section

namespace WittVanishing

namespace PolynomialSystem

variable {F ι : Type} [Field F] {n s k : ℕ} (D : PolynomialSystem F ι n s k)

/-! ### Homogeneous equations -/

/-- The weights of the homogeneous variables: one for `T`, at `none`, and `c_l` for `X_l`. -/
abbrev varWeight : Option ι → ℕ := (·.elim 1 D.denomExponent)

/-- A form of weight `k` in `T`, `X`: the variable `o`, times `T ^ (k - c - weight of o)`, times a
form of weight `c = denWeight`. The last (`homogenizedDen`) is in the variables `proj`, which stand
for projective coordinates `(Γ : Γ x_l)` of the point `x` of the system: the coordinate `o'` (`Γ` at
`none`) times the homogenized product of the inverted polynomials `den i`, `i ∈ I`. All numerators
and their denominator have this shape (`projCoord`). -/
def paddedDen (o : Option ι) (o' : Option D.PointIndex) (I : Finset D.DenIndex) :
    MvPolynomial (Option ι) (𝓞 F) :=
  X o * X none ^ (k - D.denWeight - D.varWeight o) *
    rename (some ∘ D.proj) (homogenizedDen D.denDegree D.den o' I)

open Classical in
/-- Forms of weight `k` that write all entries (`Entry`) as fractions with one denominator. The
entries are `y_l = X_l / T ^ c_l`, the coordinates `x_l` of the point `x`, each the ratio of the
variables `proj (some l)` for `Γ x_l` and `proj none` for `Γ`, and the inverses `1 / den i (x)`. At
`none` is the denominator `d' = T ^ (k - c) d(X)`, where `d`, of weight `c`, is `Γ` times the
homogenized product of all `den i`. The numerator of `y_l` has `X_l T ^ (k - c - c_l)` for the power
of `T`, that of `x_l` has `Γ x_l` for the factor `Γ`, and that of an inverse omits `den i`. -/
def projCoord : Option D.Entry → MvPolynomial (Option ι) (𝓞 F)
  | none => D.paddedDen none none .univ
  | some (.inl (.inl l)) => D.paddedDen (some l) none .univ
  | some (.inl (.inr l)) => D.paddedDen none (some l) .univ
  | some (.inr i) => D.paddedDen none none (.erase .univ i)

/-- The weight `β = k³` of `X_u ^ β` and `d' ^ k²`. The second clears the denominators of the
polynomials of degree `k` in the Witt components of the entries (`exists_form_eq_pow_mul`).
The ideals of numerators (`clearedIdeal`) are generated by forms of degree `β`. -/
abbrev formDegree (_ : PolynomialSystem F ι n s k) : ℕ := k ^ 3

/-! ### The coordinates

Three systems of weights occur. `weight` defines the degree of forms (`forms`). `activePoleWeight i`
is `weight / β` on the coordinates in use after `i` rounds, except the first copy of `X_u`, and zero
elsewhere; it measures denominators, and Liouville's inequality reads it. Orders of vanishing count
each coordinate in use once (`orderAlongGraph`). -/

/-- The index set of the coordinates: `s + 1` copies `X⁰, X¹, …` of the homogeneous variables, and
variables `Z` for the values of forms of weight `β` (`graph`). Step `i` of the induction rewrites
polynomials in the copy `i + 1`, which was not used before (`forms_le_poleLE_sup`; the reason is
in the section "One round" of `Rounds`). -/
abbrev Coordinate (_ : PolynomialSystem F ι n s k) : Type := Fin (s + 1) × Option ι ⊕ Option ι

/-- The copy `Xᵃ` of the homogeneous variables among the coordinates. A point `z` of a graph lies
over `z ∘ copy 0`. -/
abbrev copy (a : Fin (s + 1)) (o : Option ι) : D.Coordinate := .inl (a, o)

/-- The two graphs over the space of `(T, X)`. All copies agree. The first `Z` is
`X_u ^ β + d' ^ k²`; at the solution `T = 1 / t`, `X_l = y_l / t ^ c_l` it is a fraction near one
whose numerator `w = t ^ β + M ^ k²` is prime to `t` and `M`. The other `Z_l` are zero for
`b = false`, and for `b = true` the relations times `d' ^ k²`, written in the projective
coordinates `projCoord`. So the graphs meet over the zeros of the relations. The model is the pair
of plane curves `Z = 0` and `Z = X² - 2`, which have many integer points and meet where `X² = 2`.
Each graph is a copy of affine space, so high order along it can be tested at small integer
points. -/
def graph (b : Bool) : D.Coordinate → MvPolynomial (Option ι) (𝓞 F)
  | .inl (_, o) => X o
  | .inr none => X (some D.u) ^ D.formDegree + D.projCoord none ^ k ^ 2
  | .inr (some l) =>
    if b then bind₁ D.projCoord (homogenize none some (k ^ 2) (D.relation l)) else 0

/-- The point of the graph `b` over the `p`-adic point `z`, for a prime `v` of degree one over
`p`. -/
def graphPoint [NumberField F] (v : PadicIntPoint F) (b : Bool) (z : Option ι → ℤ_[v.p])
    (c : D.Coordinate) :=
  eval₂ v.toPadicInt z (D.graph b c)

/-- The number of rounds after which a coordinate comes into use: `a` for the copy `a`, and `0` for
`Z`. So after `i` rounds `Z` and the copies `0, …, i` are in use, or *active*. -/
def activeFrom : D.Coordinate → ℕ := Sum.elim (·.1) 0

/-- The weights of the coordinates: those of `T` and `X_l` in each copy, and `β` for
`Z`. So the graphs are cones (`ScaledSolution.graph_mem`). -/
def weight : D.Coordinate → ℕ := Sum.elim (D.varWeight ·.2) fun _ ↦ D.formDegree

/-- The exponents `ω` of `t ^ β` in the denominators of the coordinates of the solution, as
Liouville's inequality (`IsNegligible.liouville`) counts them after `i`
rounds: `weight c / β` for a coordinate `c` in use, but zero for the first copy of `X_u`, whose
value is one (it serves as the homogenizing variable), and for the copies that are not yet in
use. -/
def activePoleWeight (i : ℕ) : D.Coordinate → NNReal :=
  {c | D.activeFrom c ≤ i ∧ c ≠ D.copy 0 D.u}.indicator (D.weight · / D.formDegree)

theorem le_formDegree : k ≤ D.formDegree := Nat.le_self_pow three_ne_zero _

theorem varWeight_mem : ∀ o, D.varWeight o ∈ Set.Icc 1 (k - D.denWeight)
  | none => ⟨le_rfl, Nat.sub_pos_of_lt D.denWeight_lt⟩
  | some l => ⟨D.denomExponent_pos l, Nat.le_sub_of_add_le (D.add_le l)⟩

theorem weight_mem : ∀ c, D.weight c ∈ Set.Icc 1 D.formDegree
  | .inl (_, o) => Set.Icc_subset_Icc_right (tsub_le_self.trans D.le_formDegree) (D.varWeight_mem o)
  | .inr _ => ⟨Nat.one_le_pow _ _ D.k_pos, le_rfl⟩

/-- The projective coordinates are forms of weight `k`. -/
theorem isWeightedHomogeneous_projCoord (e) :
    (D.projCoord e).IsWeightedHomogeneous D.varWeight k := by
  suffices padded : ∀ o o' I, (D.paddedDen o o' I).IsWeightedHomogeneous D.varWeight k by
    fun_cases D.projCoord e <;> exact padded ..
  intro o o' I
  -- The last factor has the degree `1 + m` in variables of one weight `w`, so the weight `c`.
  let w := D.denomExponent (D.proj none)
  let c := D.denWeight
  let P := homogenizedDen D.denDegree D.den o' I
  have form : P.IsHomogeneous (1 + D.denDegree) :=
    (isHomogeneous_X _ o').mul (isHomogeneous_homogenize ..)
  have den : P.IsWeightedHomogeneous (D.varWeight ∘ some ∘ D.proj) c := by
    simpa [Function.comp_def, D.denomExponent_proj] using form.smul_const w
  -- The weights of the three factors add up to `k`.
  have var (o) := isWeightedHomogeneous_X (𝓞 F) D.varWeight o
  have product : (D.paddedDen o o' I).IsWeightedHomogeneous D.varWeight
      (D.varWeight o + (k - c - D.varWeight o) * 1 + c) :=
    ((var o).mul ((var none).pow _)).mul den.rename
  convert product
  lia [(D.varWeight_mem o).2, D.denWeight_lt]

variable [Fintype ι]

/-- There are `(s + 2) (#ι + 1)` coordinates, each with `n` Witt coordinates. -/
theorem card_wittIndex :
    Fintype.card (WittIndex D.Coordinate n) = (s + 2) * Fintype.card (Option ι) * n := by
  simp [add_mul, two_mul, add_assoc]

theorem n_le_card_wittIndex : n ≤ Fintype.card (WittIndex D.Coordinate n) :=
  D.card_wittIndex ▸ Nat.le_mul_of_pos_left _ (by positivity)

/-- The pairs `(c, j)` with `c` in use after `i` rounds and `j < n`, which index the Witt components
of the active coordinates; jet duality calls them blocks. -/
abbrev activeBlocks (i : ℕ) : Finset (WittIndex D.Coordinate n) := {β | D.activeFrom β.1 ≤ i}

variable [NumberField F]

/-- A solution `y` of `D` in the subring `R` of the integers of `F` (`IsSolution`), and the
constants needed to prove the theorem for it. From `JetScales` come the unit `J` of heights, a much
smaller scale `W` (`HeightScales.W`), a natural number `t₀` with `J ≤ W⁴ log t₀ ≤ 2 J`, the largest
exponent `maxExponent` of `t₀` in a denominator, and the large number `errorRatio`, whose inverse is
the order of the relative error in jet duality. The integers are measured against powers of
`t = t₀ ^ e`. -/
structure ScaledSolution (R : Subring (𝓞 F)) extends JetScales R n D.Coordinate where
  /-- The exponent in `t = t₀ ^ e`. -/
  e : ℕ
  /-- The degree `k` is large against the number `𝔟` of Witt components; `2 ^ 12` is a crude factor
  for the comparisons of `k` and `k²` with `n` and `𝔟`. -/
  mul_card_le : 2 ^ 12 * Fintype.card (WittIndex D.Coordinate n) ≤ k
  /-- So `t₀ ^ maxExponent = t ^ β`, with `β = formDegree`. -/
  exponent_eq : maxExponent = D.formDegree * e
  /-- The duality between polynomials and filtrations (`JetDuality`) serves degrees up to
  `errorRatio / 2 ^ 30` units. This is enough for `s` rounds, each of which multiplies degrees by
  `20 β + 3 ≤ k⁴` (`roundExponent`): of the further `k ^ 11`, the part `k⁵ = k² β` is the order of
  the first degree, and `k⁶ ≥ 2 ^ 36` absorbs the constants (`roundExponent_mul_add_le_N`). -/
  le_errorRatio : k ^ (4 * s + 11) ≤ errorRatio
  /-- The integers that solve the system. -/
  y : ι → 𝓞 F
  /-- The values of the entries: `y`, the point `x` and the inverses of the `den i` at it. -/
  z : D.Entry → F
  /-- The value `M = d(y)` of the common denominator `d`. -/
  denValue : 𝓞 F
  ne_zero : denValue ≠ 0
  coprime : IsCoprime (t₀ : 𝓞 F) denValue
  /-- The house of `M` is at most `exp (-1) * t ^ k`. -/
  denValue_mem : denValue ∈ R.logHouseBall (k * Real.log (t₀ ^ e : ℕ) - 1)
  /-- The constants in the polynomials have `log⁺` house at most `J / errorRatio`. -/
  isSolution : D.IsSolution R (t₀ ^ e) (J / errorRatio) denValue y z

variable {D} {R : Subring (𝓞 F)} (S : ScaledSolution D R)

namespace ScaledSolution

include S in
theorem mul_n_le : 2 ^ 12 * n ≤ k := by grw [D.n_le_card_wittIndex, S.mul_card_le]

/-- The error ratio exceeds `n` times the degree `6 β` of the graphs. -/
theorem mul_degree_lt_errorRatio : n * (6 * D.formDegree) < S.errorRatio :=
  calc _ < 2 ^ 12 * n * k ^ 3 := by lia [Nat.mul_pos S.depth_pos (pow_pos D.k_pos 3)]
    _ ≤ k ^ 4 := by grw [S.mul_n_le, ← pow_succ']
    _ ≤ S.errorRatio := (Nat.pow_le_pow_right D.k_pos (by omega)).trans S.le_errorRatio

/-- The value `t = t₀ ^ e` of the chosen variable `D.u`. -/
abbrev t : ℕ := S.t₀ ^ S.e

/-- The power `M ^ k²` has house at most `exp (-1) * t ^ β`. -/
theorem denValue_pow_mem :
    S.denValue ^ k ^ 2 ∈ R.logHouseBall (D.formDegree * Real.log S.t - 1) := by
  refine R.logHouseBall_mono ?_ (R.pow_mem_logHouseBall S.denValue_mem _)
  push_cast
  linarith [one_le_pow₀ (n := 2) (Nat.one_le_cast (α := ℝ).2 D.k_pos)]

/-- `M ^ k²` is prime to `t ^ β`, and its house is at most `t ^ β / 2`. -/
theorem hasDominantDenominator :
    HasDominantDenominator (S.denValue ^ k ^ 2) (S.t ^ D.formDegree) := by
  have t_pos : 0 < S.t := pow_pos S.t₀_ne_zero.pos _
  refine ⟨by simpa using S.coprime.symm.pow.pow_right, by positivity, ?_⟩
  -- The house is at most `exp (-1) * t ^ β`, and `2 < exp 1`.
  grw [S.denValue_pow_mem.2, Real.exp_one_gt_two, ← Real.exp_add, add_sub_cancel,
    ← Real.log_pow, Real.exp_log (by positivity), Nat.cast_pow S.t]

/-! ### Weights and sizes of the forms -/

/-- The polynomials of *size* `g`: they come from integer polynomials of degree at most `g` and
`l¹`-norm at most `2 ^ g` in `T`, `X` and members of `R` of `log⁺` house at most
`J / errorRatio` (`smallPolysOver`). -/
abbrev smallPolys (g : ℕ) := smallPolysOver g (R.logHouseBall (S.J / S.errorRatio)) (Option ι)

/-- The numerators and their denominator have size at most `2 k`. -/
theorem projCoord_mem (e) : D.projCoord e ∈ S.smallPolys (2 * k) := by
  suffices padded : ∀ o o' I, D.paddedDen o o' I ∈ S.smallPolys (2 * k) by
    fun_cases D.projCoord e <;> exact padded ..
  intro o o' I
  -- The sizes of the three factors add, and `m < c < k` for the weight `c` of the last.
  let c := D.denWeight
  have le_c : 1 + D.denDegree ≤ c := Nat.le_mul_of_pos_right _ (D.denomExponent_pos _)
  have size_le : 1 + (k - c - D.varWeight o) + (1 + 2 * D.denDegree) ≤ 2 * k := by
    lia [D.denWeight_lt]
  exact smallPolysOver_mono size_le le_rfl <| mul_mem_smallPolyValues_add
    (mul_mem_smallPolyValues_add (X_mem_smallPolysOver _) (X_pow_mem_smallPolysOver ..))
    (rename_mem_smallPolysOver (homogenizedDen_mem (S.isSolution.den_mem I) o') _)

theorem relation_mem (l) :
    D.relation l ∈ smallPolysOver (k ^ 2) (R.logHouseBall (S.J / S.errorRatio)) _ :=
  smallPolysOver_mono (Nat.le_self_pow two_ne_zero _) le_rfl (S.isSolution.relation_mem l)

/-- The graphs are cones: their coordinates are forms, of size at most `6 β`. -/
theorem graph_mem (b c) : (D.graph b c).IsWeightedHomogeneous D.varWeight (D.weight c) ∧
    D.graph b c ∈ S.smallPolys (6 * D.formDegree) := by
  have mono {g g'} (le : g ≤ g') : S.smallPolys g ⊆ S.smallPolys g' := smallPolysOver_mono le le_rfl
  have one_le : 1 ≤ D.formDegree := (D.weight_mem (.inr none)).1
  match b, c with
  | _, .inl _ => exact ⟨isWeightedHomogeneous_X .., mono (by lia) (X_mem_smallPolysOver _)⟩
  | _, .inr none =>
    -- The first `Z` is the sum of two forms of weight `β`, of sizes `β` and `k² (2 k)`.
    have form_u : (X (some D.u) ^ k ^ 3).IsWeightedHomogeneous (R := 𝓞 F) D.varWeight (k ^ 3) := by
      simpa [D.denomExponent_u] using (isWeightedHomogeneous_X _ D.varWeight (some D.u)).pow _
    have form_den : (D.projCoord none ^ k ^ 2).IsWeightedHomogeneous D.varWeight (k ^ 2 • k) :=
      (D.isWeightedHomogeneous_projCoord none).pow _
    have size_den : D.projCoord none ^ k ^ 2 ∈ S.smallPolys (k ^ 2 * (2 * k)) :=
      pow_mem_smallPolyValues_mul (S.projCoord_mem none) _
    exact ⟨form_u.add form_den,
      add_mem_smallPolyValues_of_lt (X_pow_mem_smallPolysOver ..) size_den (by lia)⟩
  | false, .inr (some _) => exact ⟨isWeightedHomogeneous_zero .., zero_mem_smallPolyValues⟩
  | true, .inr (some l) =>
    -- Forms of weight `k` and size `2 k` are put into a form `ρ` of degree `k²` and size `2 k²`.
    let ρ := homogenize none some (k ^ 2) (D.relation l)
    have ρ_form : ρ.IsHomogeneous (k ^ 2) := isHomogeneous_homogenize ..
    have form : (bind₁ D.projCoord ρ).IsWeightedHomogeneous D.varWeight (k ^ 2 • k) :=
      (ρ_form.smul_const k).aeval_mem (weightedHomogeneousSubmodule _ D.varWeight)
        (by simpa using D.isWeightedHomogeneous_projCoord)
    have size : bind₁ D.projCoord ρ ∈ S.smallPolys (2 * k ^ 2 * (2 * k + 1)) :=
      bind₁_mem_smallPolysOver (homogenize_mem_smallPolysOver (S.relation_mem l) ..)
        (by positivity [D.k_pos]) S.projCoord_mem
    have le : k ^ 2 ≤ k ^ 3 := Nat.pow_le_pow_right D.k_pos (by omega)
    exact ⟨form, mono (by lia) size⟩

/-! ### The solution in homogeneous coordinates -/

include S in
/-- At a point with the fractions `y`, the coordinate `Z_l` of `graph true` is the relation `l` at
`y` times the `k²`-th power of the denominator. -/
theorem eval₂_graph_true {A : Type} [CommRing A] {σ : 𝓞 F →+* A} {x y}
    (coord_eq : ∀ o, eval₂ σ x (D.projCoord (some o)) = y o * eval₂ σ x (D.projCoord none)) (l) :
    eval₂ σ x (D.graph true (.inr (some l))) = eval₂ σ x (D.projCoord none) ^ k ^ 2 *
      eval₂ σ y (D.relation l) :=
  (eval₂Hom_bind₁ ..).trans <| eval₂_homogenize
    (totalDegree_le_of_mem_smallPolysOver (S.relation_mem l)) σ coord_eq

section

variable {A : Type} [CommRing A] {σ : 𝓞 F →+* A} {x : Option ι → A} {z : D.Entry → A}
  (ratio : ∀ l, x (D.proj (some l)) = z (.inl (.inr l)) * x (D.proj none))
include S ratio

/-- Let `x` be values of `T`, `X` in a ring, and let `z` list the ratios of those for `Γ x_l` and
`Γ`. Then the value of `paddedDen` is a monomial times the inverted polynomials at `z`. -/
theorem eval₂_paddedDen (o o' I) : eval₂ σ x (D.paddedDen o o' I) =
    x o * x none ^ (k - D.denWeight - D.varWeight o) * (x (D.proj o') *
      (x (D.proj none) ^ D.denDegree * ∏ i ∈ I, eval₂ σ (z ∘ .inl) (D.atlas.den i))) := by
  simp only [paddedDen, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename]
  exact congrArg _ (eval₂_homogenizedDen (S.isSolution.den_mem I) σ ratio o')

/-- The entry `z e` times the value of the denominator `projCoord none` is the value of its
numerator `projCoord (some e)`. Here `x` lists values of `T`, `X` in a ring, with coefficients
mapped by `σ`, and `z` lists values of the entries such that `X_l = T ^ c_l y_l` (`power`), the
value for `Γ x_l` is `x_l` times that for `Γ` (`ratio`), and the last entries are inverse to the
`den i` (`isPoint`). The solution `S` serves only to bound the degree of products of the `den i`.
The value of the denominator is not claimed to be nonzero. -/
theorem eval₂_projCoord_some
    (power : ∀ l, x (some l) = x none ^ D.denomExponent l * z (.inl (.inl l)))
    (isPoint : D.atlas.IsPoint σ z) (e) :
    eval₂ σ x (D.projCoord (some e)) = z e * eval₂ σ x (D.projCoord none) := by
  classical
  let a := k - D.denWeight
  rcases e with (l | l) | i <;> simp only [projCoord, S.eval₂_paddedDen ratio]
  · -- The numerator of `y_l` has `X_l T ^ (a - c_l) = y_l T ^ a` in place of `T T ^ (a - 1)`.
    have padded {o y} (eq : x o = x none ^ D.varWeight o * y) :
        x o * x none ^ (a - D.varWeight o) = y * x none ^ a := by
      rw [eq, mul_right_comm, pow_mul_pow_sub _ (D.varWeight_mem o).2, mul_comm]
    rw [padded (power l), padded (y := 1) (by simp), one_mul, mul_assoc]
  · -- That of `x_l` has `Γ x_l` in place of `Γ`.
    rw [ratio]
    ring
  · -- That of an inverse lacks the inverted polynomial.
    let e (j) := eval₂ σ (z ∘ .inl) (D.atlas.den j)
    have erased : ∏ j ∈ .erase .univ i, e j = z (.inr i) * ∏ j, e j := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc, mul_comm (z _), isPoint i,
        one_mul]
    rw [erased]
    ring

end

/-- The integers whose quotients by the powers `t ^ weight c` are the coordinates of the solution:
`1` and `y` in each copy, then `t ^ β + M ^ k²` and zeros. -/
def numerator : D.Coordinate → 𝓞 F
  | .inl (_, o) => o.elim 1 S.y
  | .inr o => o.elim (S.t ^ D.formDegree + S.denValue ^ k ^ 2) 0

theorem numerator_mem : ∀ c, S.numerator c ∈ R.logHouseBall (D.weight c * Real.log S.t + 1)
  | .inl (_, none) => R.one_mem_logHouseBall (by positivity)
  | .inl (_, some l) => S.isSolution.mem l
  | .inr none => by
    -- Both terms of `t ^ β + M ^ k²` have size `β log t`, and the sum costs `1`.
    have t_pow : (S.t : 𝓞 F) ^ D.formDegree ∈ R.logHouseBall (D.formDegree * Real.log S.t) :=
      R.pow_mem_logHouseBall (R.natCast_mem_logHouseBall (Real.le_exp_log _)) _
    exact R.add_mem_logHouseBall t_pow (R.logHouseBall_mono (sub_le_self _ zero_le_one)
      S.denValue_pow_mem)
  | .inr (some _) => R.zero_mem_logHouseBall

/-- At `T = 1`, `X = y` the common denominator `d'` has the value `M`. -/
theorem eval_projCoord_none : eval (S.numerator ∘ D.copy 0) (D.projCoord none) = S.denValue := by
  simpa [projCoord, paddedDen, numerator, eval_rename] using! S.isSolution.eval_den

/-- The numerators lie on both graphs: they are the point over their first copy `T = 1`, `X = y`. -/
theorem eval_graph (b c) : eval (S.numerator ∘ D.copy 0) (D.graph b c) = S.numerator c := by
  match b, c with
  | _, .inl _ => exact eval_X _
  | _, .inr none => simp [graph, numerator, eval_projCoord_none, S.isSolution.apply_u]
  | false, .inr (some _) => simp [graph, numerator]
  | true, .inr (some l) =>
    -- Over `F` the fractions are the entries of the solution `z`, where the relations vanish.
    let σ := algebraMap (𝓞 F) F
    let x : Option ι → F := σ ∘ S.numerator ∘ D.copy 0
    have power (l) : x (some l) = x none ^ D.denomExponent l * S.z (.inl (.inl l)) := by
      simp [x, σ, numerator, S.isSolution.apply_inl]
    have coord_eq := S.eval₂_projCoord_some S.isSolution.apply_proj power S.isSolution.isPoint
    have zero := calc σ (eval (S.numerator ∘ D.copy 0) (D.graph true (.inr l)))
      _ = eval₂ σ x (D.projCoord none) ^ k ^ 2 * eval₂ σ S.z (D.relation l) :=
          (eval₂_comp ..).trans (S.eval₂_graph_true coord_eq l)
      _ = 0 := mul_eq_zero_of_right _ (S.isSolution.aeval_relation l)
    simpa [σ] using! zero

/-- The point over `ℤ_p` with `T = 1 / t` and `X_l = y_l / t ^ c_l` in all copies and
`Z = (1 + M ^ k² / t ^ β, 0, …, 0)`, for the prime `p` of a stage `st` (`Stage`: an exponent with an
unramified prime of degree one). -/
def solutionPoint (st : FiltrationCone.Stage F) (c : D.Coordinate) : ℤ_[st.2.p] :=
  Ring.inverse (S.t : ℤ_[st.2.p]) ^ D.weight c * st.2.toPadicInt (S.numerator c)

open FiltrationCone in
/-- At almost all stages (`stageUltrafilter`) the prime does not divide `t`. -/
theorem eventually_isUnit_t :
    ∀ᶠ st : Stage F in stageUltrafilter F, IsUnit (S.t : ℤ_[st.2.p]) := by
  simpa only [map_natCast] using eventually_isUnit (F := F) (a := S.t) (by simp [S.t₀_ne_zero])

/-- At almost all stages a coordinate of weight `w` is its numerator over `t₀ ^ (e w)`. -/
theorem eventually_pow_mul_solutionPoint (c) : ∀ᶠ st in FiltrationCone.stageUltrafilter F,
    S.t₀ ^ (S.e * D.weight c) * S.solutionPoint st c = st.2.toPadicInt (S.numerator c) :=
  S.eventually_isUnit_t.mono fun _ unit ↦ by
    rw [pow_mul, ← Nat.cast_pow, solutionPoint, Ring.inverse_pow,
      Ring.mul_inverse_cancel_left _ _ (unit.pow _)]

/-- The first copy of `X_u` is `t / t = 1` if `t` is a unit. -/
theorem solutionPoint_copy_u {st : FiltrationCone.Stage F} (unit : IsUnit (S.t : ℤ_[st.2.p])) :
    S.solutionPoint st (D.copy 0 D.u) = 1 := by
  simpa [solutionPoint, weight, D.denomExponent_u, numerator, S.isSolution.apply_u] using
    Ring.inverse_mul_cancel _ unit

/-- A form of weight `e` has at `T = 1 / t`, `X_l = y_l / t ^ c_l` its value at `(1, y)` over
`t ^ e`. -/
theorem eval₂_solutionPoint (st : FiltrationCone.Stage F) {f e}
    (hf : IsWeightedHomogeneous D.varWeight f e) :
    eval₂ st.2.toPadicInt (S.solutionPoint st ∘ D.copy 0) f =
      Ring.inverse (S.t : ℤ_[_]) ^ e * st.2.toPadicInt (eval (S.numerator ∘ D.copy 0) f) := by
  let := st.2.toPadicInt.toAlgebra
  rw [eval₂_comp]
  exact hf.aeval_weightedSMul ..

/-- The solution point lies on both graphs: it is the point over its first copy. -/
theorem graphPoint_solutionPoint (st : FiltrationCone.Stage F) (b) :
    D.graphPoint st.2 b (S.solutionPoint st ∘ D.copy 0) = S.solutionPoint st := by
  ext1 c
  rw [graphPoint, S.eval₂_solutionPoint st (S.graph_mem b c).1, S.eval_graph]
  rfl

/-- **Small points on the graphs.** If the entries of `y` are natural numbers below `W`, then the
coordinates of the point of a graph over `y` are images of elements of `R` of logarithmic house at
most `J` (`HasDenominatorLE` with the order `0`). -/
theorem hasDenominatorLE_graphPoint (b) {y : Option ι → ℕ} (lt : ∀ l, y l < S.W) (c) :
    S.HasDenominatorLE (fun st ↦ D.graphPoint st.2 b (y ·) c) 0 := by
  -- The coordinate is the value at the integers `z` of a polynomial of size `g`. The integers and
  -- the constants have log house at most `ε = J / ρ`, and `g < ρ ≤ W ≤ ε`.
  let z (l) : 𝓞 F := y l
  let g := 6 * D.formDegree
  let ρ := S.errorRatio
  let ε := S.J / ρ
  have g_lt : g < ρ := (Nat.le_mul_of_pos_left _ S.depth_pos).trans_lt S.mul_degree_lt_errorRatio
  have ρ_pos : (0 : ℝ) < ρ := mod_cast g_lt.pos
  have W_le : S.W ≤ ε := (le_div_iff₀ ρ_pos).2 S.scales.le_monomial
  have g_le : g ≤ ε := by grw [g_lt, ← W_le, ← S.errorRatio_le]
  have nonneg : 0 ≤ ε := g.cast_nonneg.trans g_le
  have z_mem (l) : z l ∈ R.logHouseBall ε := Subring.natCast_mem_logHouseBall <| by
    grw [lt l, W_le, ← Real.add_one_le_exp, ← zero_le_one, add_zero]
  have value_mem : eval z (D.graph b c) ∈ R.logHouseBall (g * (ε + 1)) :=
    R.eval_mem_logHouseBall (S.graph_mem b c).2 nonneg le_rfl z_mem
  have size_le := calc g * (ε + 1)
    _ ≤ (g + 1) * ε := by linarith
    _ ≤ ρ * ε := mul_le_mul_of_nonneg_right (mod_cast g_lt) nonneg
    _ = S.J := mul_div_cancel₀ _ ρ_pos.ne'
  exact S.hasDenominatorLE_of_eq (R.logHouseBall_mono size_le value_mem)
    (by simp [z, graphPoint, eval₂_comp, Function.comp_def])

/-- **Denominators and numerator of the solution.** The solution point satisfies the hypothesis of
Liouville's inequality `IsNegligible.liouville`: bounded denominators, and a
large numerator for the first `Z`, which is `1 + M ^ k² / t ^ β`. A coordinate of weight `c` has the
denominator `t ^ c = t₀ ^ (e c)`, and `e c = maxExponent * (c / β)`. -/
theorem hasPolesAndNumerator (i : ℕ) : S.HasPolesAndNumerator S.solutionPoint (D.activeBlocks i)
    (D.activePoleWeight i) (.inr none) where
  hasDenominatorLE := by
    rintro ⟨c, _⟩ mem
    obtain rfl | ne := eq_or_ne c (D.copy 0 D.u)
    · -- The first copy of `X_u` is the integer one.
      refine S.hasDenominatorLE_of_eq (R.one_mem_logHouseBall S.J_pos.le) ?_
      filter_upwards [S.eventually_isUnit_t] with _ unit
      rw [S.solutionPoint_copy_u unit, map_one]
    -- Another coordinate in use, of weight `w`, is its numerator over `t₀ ^ (e w)`.
    let w := D.weight c
    have pole : D.activePoleWeight i c = w / D.formDegree :=
      Set.indicator_of_mem (by simpa [ne] using mem) _
    have exponent_eq : (S.e * w : ℕ) = S.maxExponent * D.activePoleWeight i c := by
      have k_pos := D.k_pos
      simp [pole, S.exponent_eq, field]
    -- The numerator has the size `w log t + 1`, and `1 ≤ J`.
    have size : S.numerator c ∈ R.logHouseBall ((S.e * w : ℕ) * Real.log S.t₀ + S.J) := by
      refine R.logHouseBall_mono ?_ (S.numerator_mem c)
      push_cast [Real.log_pow]
      linarith [(S.scales.le_monomial : 1 ≤ S.J)]
    exact ⟨S.e * w, exponent_eq.le, S.numerator c, size, S.eventually_pow_mul_solutionPoint c⟩
  weight_le_one := Set.indicator_le fun c _ ↦
    div_le_one_of_le₀ (Nat.cast_le.2 (D.weight_mem c).2) zero_le
  weight_eq_one := by
    -- The first `Z` has the weight `β / β = 1`.
    simp [activePoleWeight, activeFrom, weight, D.k_pos.ne']
  first_mem := by simp [activeFrom]
  exists_numerator := by
    -- The first `Z` is `t ^ β + M ^ k²` over the largest denominator `t₀ ^ maxExponent = t ^ β`.
    use S.denValue ^ k ^ 2
    simp only [S.exponent_eq, pow_mul']
    exact ⟨S.hasDominantDenominator,
      by simpa [pow_mul, numerator] using! S.eventually_pow_mul_solutionPoint (.inr none)⟩

end ScaledSolution

/-- A *solution at a prime*: a stage (an exponent with a prime `p` of degree one) at which `p`
divides none of `t`, `M` and `t ^ β + M ^ k²`. So the solution has an image in `ℤ_p`
(`solutionPoint`) at which the forms to be inverted do not vanish. -/
structure SolutionAtPrime where
  /-- The exponent and the prime. -/
  stage : FiltrationCone.Stage F
  isUnit_t : IsUnit (S.t : ℤ_[stage.2.p])
  isUnit_denValue : IsUnit (stage.2.toPadicInt S.denValue)
  /-- The prime does not divide `t ^ β + M ^ k²`. -/
  isUnit_numerator : IsUnit (stage.2.toPadicInt (S.numerator (.inr none)))

open FiltrationCone in
/-- At almost all stages (`stageUltrafilter`) the prime divides none of `t`, `M` and
`t ^ β + M ^ k²`, as these are not zero. -/
theorem ScaledSolution.eventually_exists_solutionAtPrime :
    ∀ᶠ st in stageUltrafilter F, ∃ Y : SolutionAtPrime S, Y.stage = st := by
  have ne : S.numerator (.inr none) ≠ 0 := by
    simpa [numerator, add_comm] using S.hasDominantDenominator.add_mul_ne_zero 0
  filter_upwards [S.eventually_isUnit_t, eventually_isUnit S.ne_zero, eventually_isUnit ne]
    with st t denValue numerator using ⟨⟨st, t, denValue, numerator⟩, rfl⟩

namespace SolutionAtPrime

variable {S} (Y : SolutionAtPrime S)

/-- The prime, as a ring map from `𝓞 F` to `ℤ_p`. -/
abbrev prime : PadicIntPoint F := Y.stage.2

/-- The algebraic closure `𝔽̄_p` of `𝔽_p`. -/
abbrev ConstantField : Type := 𝔽̄_[Y.prime.p]

/-! ### Forms -/

variable (b : Bool) {i : ℕ} {γ : ℝ}

local notation "𝕜" => ConstantField Y

/-- The forms of degree `γ`: the jet polynomials (polynomials over `𝔽̄_p` in the Witt components of
the coordinates) that are homogeneous of degree `γ`, where the last Witt component of `c` counts
`weight c` and each earlier one `1 / p` of the next. -/
abbrev forms := weightedHomogeneousSubmodule 𝕜
  (normalizedWeight Y.prime.p (n := n) (D.weight ·))

local notation "𝒜" => forms Y
local notation "β" => formDegree D
local notation "q" =>
  (IsDedekindDomain.HeightOneSpectrum.p (PadicIntPoint.ideal (prime Y)) : ℝ) ^ (n - 1)

/-- The jet polynomials are graded by the degree of forms (`𝒜` is `forms`). -/
instance : GradedAlgebra 𝒜 := weightedGradedAlgebra ..

/-- The degree of a form bounds its degree for smaller weights `ω` of the coordinates. -/
theorem forms_le_weightLE {ω : _ → ℝ} {a : ℕ} (le : ∀ c, ω c ≤ D.weight c / a) :
    𝒜 γ ≤ weightLE 𝕜 (normalizedWeight Y.prime.p ω) (γ / a) := by
  -- Compare the two weights of a monomial, variable by variable.
  refine fun _ form ↦ mem_weightLE.2 fun m hm ↦ ?_
  rw [← form (mem_support_iff.1 hm)]
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, coordWeight, Pi.div_apply,
    smul_div_assoc, div_right_comm _ _ (a : ℝ)]
  grw [le]
  simp

/-- The Witt vector whose first `n` components are the variables of the jet ring over a given
coordinate, the others being zero. -/
abbrev genericCoord : D.Coordinate → WittVector Y.prime.p (JetRing 𝕜 D.Coordinate n) :=
  genericWittPoint Y.prime.p 𝕜 n

/-- The `j`-th component of the generic coordinate `c` is a form of degree
`p ^ j * weight c / p ^ (n - 1)`, for `j < n`. This is the meaning of `IsIsobaricBelow`. -/
theorem isIsobaricBelow_genericCoord (c) :
    (Y.genericCoord c).IsIsobaricBelow 𝒜 n (D.weight c / q) :=
  isIsobaricBelow_genericWittPoint fun j ↦ isWeightedHomogeneous_X
    (σ := WittIndex D.Coordinate n) _ _ ⟨c, j⟩

/-- The Witt vector `f(Xᵃ)` of jet polynomials, where `Xᵃ` are the generic coordinates of the copy
`a`. -/
abbrev evalCopy (a : Fin (s + 1)) :=
  eval₂Hom (baseChange _ Y.prime.toWittVector) (Y.genericCoord ∘ D.copy a)

/-- The ring map `f ↦ f̄` that turns forms in `T`, `X` into jet polynomials of the same degree
(`toJetRing_mem`): the first Witt component of `f(X⁰)` to the power `p ^ (n - 1)`, a ghost
component. -/
def toJetRing : MvPolynomial (Option ι) (𝓞 F) →+* JetRing 𝕜 D.Coordinate n :=
  (ghostComponent (n - 1)).comp (Y.evalCopy 0)

section

variable {f : MvPolynomial (Option ι) (𝓞 F)} {e : ℕ} (hf : f.IsWeightedHomogeneous D.varWeight e)
include hf

/-- Let `ℬ` be a multiplicative family that holds the Witt components of the copy `Xᵃ` in their
degrees. If `f` is a form of weight `e`, it also holds those of `f(Xᵃ)`. -/
theorem isIsobaricBelow_evalCopy {ℬ : ℝ → Submodule 𝕜 (JetRing 𝕜 D.Coordinate n)}
    [SetLike.GradedMonoid ℬ] {a}
    (var : ∀ o, (Y.genericCoord (D.copy a o)).IsIsobaricBelow ℬ n (D.varWeight o / q)) :
    (Y.evalCopy a f).IsIsobaricBelow ℬ n (e / q) := by
  simp only [div_eq_mul_inv, ← nsmul_eq_mul] at var ⊢
  exact (hf.smul_const _).eval₂_mem (WittVector.isobaricBelow Y.prime.p n ℬ) (φ := baseChange ..)
    (fun _ ↦ WittVector.IsIsobaricBelow.const _) var

/-- If `f` is a form of weight `e`, the Witt components of `f(Xᵃ)` are forms. -/
theorem isIsobaricBelow_forms (a) : (Y.evalCopy a f).IsIsobaricBelow 𝒜 n (e / q) :=
  Y.isIsobaricBelow_evalCopy hf fun o ↦ Y.isIsobaricBelow_genericCoord (D.copy a o)

/-- If `f` is a form of weight `e`, then `f̄` is a form of degree `e`. -/
theorem toJetRing_mem : Y.toJetRing f ∈ 𝒜 e := by
  simpa [mul_div_cancel₀, NeZero.ne] using!
    (Y.isIsobaricBelow_forms hf 0).ghostComponent_mem S.depth_pos (n - 1)

end

/-- The ghost component of a coordinate is a power of its first Witt coordinate. -/
theorem ghostComponent_genericCoord (c) :
    ghostComponent (n - 1) (Y.genericCoord c) = X (S.firstWittCoord c) ^ Y.prime.p ^ (n - 1) := by
  simp [ghostComponent_eq_pow, genericWittPoint, S.depth_pos]

/-- Evaluation at a `p`-adic point commutes with the ghost component of a coordinate. -/
theorem padicEval_genericCoord (z c) :
    padicEval 𝕜 _ z (ghostComponent (n - 1) (Y.genericCoord c)) =
      ghostComponent (n - 1) (ofPadicInt _ 𝕜 (z c)) := by
  simp [ghostComponent_eq_pow, genericWittPoint, padicEval, S.depth_pos]

/-- The value of `f̄` at a `p`-adic point is the ghost component of the value of `f`. -/
theorem padicEval_toJetRing (z f) :
    padicEval 𝕜 _ z (Y.toJetRing f) =
      ghostComponent (n - 1) (ofPadicInt _ 𝕜 (eval₂ Y.prime.toPadicInt (z ∘ D.copy 0) f)) := by
  -- Both sides are ring maps in `f`.
  induction f using MvPolynomial.induction_on with
  | C => simp [toJetRing, ghostComponent_eq_pow, PadicIntPoint.toWittVector]
  | add _ _ hf hg => simp [hf, hg]
  | mul_X _ _ hf =>
    simp only [map_mul, eval₂_mul, hf]
    simp [toJetRing, padicEval_genericCoord]

/-- The form of the common denominator `d'` does not vanish at the solution point. -/
theorem padicEval_toJetRing_ne_zero :
    padicEval 𝕜 _ (S.solutionPoint Y.stage) (Y.toJetRing (D.projCoord none)) ≠ 0 := by
  -- The value of `d'` is `M` over a power of `t`, a unit.
  have unit : IsUnit
      (eval₂ Y.prime.toPadicInt (S.solutionPoint Y.stage ∘ D.copy 0) (D.projCoord none)) := by
    rw [S.eval₂_solutionPoint _ (D.isWeightedHomogeneous_projCoord none), S.eval_projCoord_none]
    exact (Y.isUnit_t.ringInverse.pow _).mul Y.isUnit_denValue
  exact (Y.padicEval_toJetRing ..).trans_ne ((unit.map _).map _).ne_zero

/-! ### Orders along the graphs -/

/-- The jet polynomials that vanish to order at least `r` at every `p`-adic point of the graph `b`,
where only the coordinates in use after `i` rounds count towards the order (`orderGEAt`). This
imitates the `r`-th symbolic power of the ideal of the graph. -/
def orderAlongGraph (i : ℕ) (r : ℝ) : Submodule 𝕜 (JetRing 𝕜 D.Coordinate n) :=
  ⨅ z, orderGEAt _ (D.graphPoint Y.prime b z) (D.activeBlocks i) r

/-- Orders along a graph add: a product of polynomials of orders at least `r` and `r'` has order at
least `r + r'`, and `1` has order at least `0`. -/
instance : SetLike.GradedMonoid (Y.orderAlongGraph b i) where
  one_mem := by simp [orderAlongGraph, SetLike.one_mem_graded]
  mul_mem := by simp +contextual [orderAlongGraph, SetLike.mul_mem_graded]

theorem mem_orderAlongGraph_zero (P) : P ∈ Y.orderAlongGraph b i 0 :=
  (Submodule.mem_iInf _).2 fun _ ↦ mem_orderGEAt_zero P

/-- The error along the graph `b`: the coordinate `c` minus its value on the graph over the copy
`a`. -/
abbrev graphError (a c) := Y.genericCoord c - Y.evalCopy a (D.graph b c)

/-- The components of the error at `c` are forms, of the degrees of those of `c`. -/
theorem isIsobaricBelow_forms_graphError (a c) :
    (Y.graphError b a c).IsIsobaricBelow 𝒜 n (D.weight c / q) :=
  (Y.isIsobaricBelow_genericCoord c).sub (Y.isIsobaricBelow_forms (S.graph_mem b c).1 a)

/-- Let the coordinate `c` be in use after `a` rounds, like the copy `a`. For `j < n` the `j`-th
component of the error at `c` has the order `p ^ j / p ^ (n - 1)` along the graph. -/
theorem isIsobaricBelow_graphError (a : Fin (s + 1)) {c} (active : D.activeFrom c ≤ a) :
    (Y.graphError b a c).IsIsobaricBelow (Y.orderAlongGraph b a) n (1 / q) := by
  refine fun j hj ↦ (Submodule.mem_iInf _).2 fun y ↦ ?_
  -- Let `z` be the point over `y`. Modulo the vectors `𝒥 (1 / q)` whose components have this order
  -- at `z`, a coordinate in use is congruent to its value.
  let z := D.graphPoint Y.prime b y
  let 𝒥 := WittVector.isobaricBelow Y.prime.p n (orderGEAt _ z (D.activeBlocks a))
  let const := baseChange (JetRing 𝕜 D.Coordinate n) (ofPadicInt Y.prime.p 𝕜)
  have var {c} (active : D.activeFrom c ≤ a) : Y.genericCoord c - const (z c) ∈ 𝒥 (1 / q) :=
    fun j hj ↦ vanishingOrderGE_anti (by simp [coordWeight, active])
      (coeff_sub_mem_vanishingOrderGE _ _ ⟨c, j, hj⟩)
  -- The copy `Xᵃ` is in use and has the value `y`. As `𝒥 0` is everything, `𝒥 (1 / q)` is an ideal,
  -- so the polynomial `f` of the graph at `c` has `f(Xᵃ) ≡ f(y) = z c`.
  have base (o) : Y.genericCoord (D.copy a o) - const (y o) ∈ 𝒥 (1 / q) := by
    simpa [z, graphPoint, graph] using var (c := D.copy a o) le_rfl
  have top (x) : x ∈ 𝒥 0 := fun _ _ ↦ by simpa using mem_orderGEAt_zero _
  let f := D.graph b c
  have value : const (z c) = eval₂ (const.comp Y.prime.toPadicInt) (const ∘ y) f :=
    eval₂_comp_left ..
  have congruent : Y.evalCopy a f - const (z c) ∈ 𝒥 (1 / q) :=
    value ▸ eval₂_sub_eval₂_mem top _ base f
  -- The error `X_c - f(Xᵃ)` is the difference of the two congruences.
  simpa only [sub_sub_sub_cancel_right] using sub_mem (var active) congruent j hj

/-! ### Poles -/

/-- The jet polynomials with a pole of order at most `γ` after `i` rounds: their weight in the
coordinates that cost a denominator is at most `β γ` (`activePoleWeight`), as for a polynomial whose
value at the solution has the denominator `t ^ (β γ)`. -/
abbrev poleLE (i : ℕ) : ℝ → Submodule 𝕜 (JetRing 𝕜 D.Coordinate n) :=
  weightLE 𝕜 (normalizedWeight Y.prime.p (D.activePoleWeight i ·))

theorem X_mem_poleLE {v : WittIndex D.Coordinate n} (free : D.activePoleWeight i v.1 = 0) :
    X v ∈ Y.poleLE i 0 :=
  weightLE_mono (by simp [coordWeight, free]) (X_mem_weightLE v)

/-- The pole of a form is bounded by its degree. -/
theorem forms_le_poleLE : 𝒜 γ ≤ Y.poleLE i (γ / β) :=
  Y.forms_le_weightLE fun c ↦ mod_cast Set.indicator_le_self _ (fun c ↦ (D.weight c / β : NNReal)) c

/-- **Moving to a new copy.** Let `i < s`. A form is the sum of a form with a pole of order at most
`r` after `i` rounds and a form that vanishes to the order `r` along the graph after `i + 1` rounds.
For it can be rewritten in the copy `X'` of index `i + 1`, which costs no denominator yet: put
`X = X' + (X - X')` for each copy `X` in use and `Z = e(X') + (Z - e(X'))` for the value `e` of `Z`
on the graph, and expand. A term with `r'` such differences as factors has order at least `r'`
along the graph and a pole of order at most `r'`. -/
theorem forms_le_poleLE_sup (hi : i < s) (r : ℝ) :
    𝒜 γ ≤ 𝒜 γ ⊓ Y.poleLE i r ⊔ 𝒜 γ ⊓ Y.orderAlongGraph b (i + 1) r := by
  -- Let `ℳ γ` be spanned by the forms whose order is at least their pole. Sort them by whether
  -- this number `r'` is at most `r`.
  let ℳ (γ) := ⨆ r', 𝒜 γ ⊓ (Y.poleLE i r' ⊓ Y.orderAlongGraph b (i + 1) r')
  have sorted : ℳ γ ≤ 𝒜 γ ⊓ Y.poleLE i r ⊔ 𝒜 γ ⊓ Y.orderAlongGraph b (i + 1) r := by
    refine iSup_le fun r' _ ⟨form, pole, order⟩ ↦ ?_
    obtain low | high := le_total r' r
    · exact Submodule.mem_sup_left ⟨form, weightLE_mono low pole⟩
    · exact Submodule.mem_sup_right ⟨form, iInf_mono (fun _ ↦ vanishingOrderGE_anti high) order⟩
  -- The family `ℳ` is multiplicative, so it suffices to treat the coordinates.
  have mul_le (γ γ') : ℳ γ * ℳ γ' ≤ ℳ (γ + γ') := by
    simp only [ℳ, Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff, Submodule.mul_le]
    exact fun r r' _ ⟨form, pole, order⟩ _ ⟨form', pole', order'⟩ ↦ open SetLike in
      Submodule.mem_iSup_of_mem (r' + r)
        ⟨mul_mem_graded form form', mul_mem_graded pole pole', mul_mem_graded order order'⟩
  have : SetLike.GradedMonoid ℳ :=
    { one_mem := Submodule.mem_iSup_of_mem 0 (by simp [SetLike.one_mem_graded])
      mul_mem _ _ _ _ h h' := mul_le _ _ (Submodule.mul_mem_mul h h') }
  suffices coord : ∀ c, (Y.genericCoord c).IsIsobaricBelow ℳ n (D.weight c / q) by
    refine fun f form ↦ sorted ?_
    simpa using form.aeval_mem ℳ (x := X) fun v ↦ by
      simpa only [coeff_genericWittPoint] using! coord v.1 v.2 v.2.2
  -- A coordinate that is not in use has no pole.
  have free {c} (later : i < D.activeFrom c) :
      (Y.genericCoord c).IsIsobaricBelow ℳ n (D.weight c / q) :=
    isIsobaricBelow_genericWittPoint fun j ↦ Submodule.mem_iSup_of_mem 0
      ⟨isWeightedHomogeneous_X .., Y.X_mem_poleLE (by simp [activePoleWeight, later.not_ge]),
        Y.mem_orderAlongGraph_zero b _⟩
  refine fun c ↦ (le_or_gt _ i).elim (fun active ↦ ?_) free
  -- A coordinate in use is its value on the graph over the new copy `a` plus an error of order
  -- `1 / q` and weight at most `β / q`.
  let a : Fin (s + 1) := ⟨i + 1, by omega⟩
  have value : (Y.evalCopy a (D.graph b c)).IsIsobaricBelow ℳ n (D.weight c / q) :=
    Y.isIsobaricBelow_evalCopy (S.graph_mem b c).1 fun o ↦
      free (c := D.copy a o) i.lt_succ_self
  have error : (Y.graphError b a c).IsIsobaricBelow ℳ n (D.weight c / q) := fun j hj ↦ by
    have form := Y.isIsobaricBelow_forms_graphError b a c j hj
    have order := Y.isIsobaricBelow_graphError b a active.step j hj
    refine Submodule.mem_iSup_of_mem _ ⟨form, weightLE_mono ?_ (Y.forms_le_poleLE form), order⟩
    grw [(D.weight_mem c).2, smul_div_assoc, div_right_comm, div_self_le_one]
  simpa [graphError] using error.add value

end SolutionAtPrime

end PolynomialSystem

end WittVanishing

