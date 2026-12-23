import Lib.WittJet.Disc

/-!
# Polynomials that are small on a set of discs

This folder proves *jet elimination*, a multiplicity estimate for polynomials in Witt coordinates
used in step 8 of the overview (Witt vanishing theorem); it needs nothing else from `WittVanishing`.
The theorem is over an infinite perfect field of characteristic `p`. Give the coordinate `X_{l,j}`
the weight `p ^ j`; the weight of `Q` is its weighted degree, and its order at `x` the least weight
of a monomial in `Y` of `Q(x + Y)`, a Witt sum. If `Q ≠ 0` has weight at most `N θ`, `θ > 0`, and
`p` is large, some nonzero polynomial in the first coordinates `X_{l,0}` alone, of degree bounded in
terms of `N` and the number of coordinates, vanishes wherever `Q` has order `θ`. For one coordinate
it holds as `Q` has at most `N` roots of order `θ`. It is used on lines in the theorem for one
denominator, and after the Witt vanishing theorem to turn a jet polynomial into an ordinary relation
that bounds a height (abc, the short tangent theorem). There the polynomial is only known to be tiny
at valuations, so all is stated for norms on discs. Read `Defs`, `Eliminant` (a Wronskian), `Main`
(the theorem `jet_elimination`), `Line`.

In this file `K` is any field, and `JetRing K ι n` the polynomial ring in the `X_{l,j}`, `j < n`.
Fix a real valuation `v` of a `K`-algebra, trivial on `K`. A Witt vector `x` has *size* at most `σ`
if `log v(x_j) ≤ σ p ^ j` (`WittSizeLE`). On the disc of the `x + Y` with `Y` of size at most `-ρ`,
the norm of `F` is the Gauss norm of `F(x + Y)` for the radii `exp (-ρ p ^ j)` of the `Y_{l,j}`
(`wittDiscNorm`); `ball K s` means log norm at most `s`. The Hasse derivative `D_I F` is the
coefficient of `Y ^ I` in `F(X + Y)`. The spaces `smallOn` form a graded monoid, and `D_I`
lowers the order by at most the weight of `Y ^ I` (`hasseDeriv_mem_smallOn`).

## Glossary

* type (`Disc.ofType`): `F` has type `(y, η)` on such a disc, with `σ, ρ ≥ 0` and `x` of size at
  most `σ`, if its log norm is at most `y σ - η ρ`. This holds if `F` has weight at most `y` and
  order at least `η` at `x`, so we call `y` weight, `η` order. Example: `X₁` has type `(p, 1)` if
  `x₁ = 0`.
* small on a set of discs (`smallOn`): of weight at most `y`, and of type `(y, η)` on every disc of
  the set; in the main theorem these are the discs where `Q` has type `(N θ, θ)` (`discsOfType`).
* eliminant (`HasEliminant`): a nonzero polynomial in a given set of coordinates, small on the
  discs, with a bound for the ratio of weight to order.
* elimination degree (`eliminationDegree`): the bound `κ` for the degree of the polynomial that is
  left, for primes `p > κ`.
* first coordinates (`firstCoords`, in `Main`): the `X_{l,0}`; all others are the higher
  coordinates.
* lower set: a set of coordinates that holds with `X_{l,j}` all `X_{l,i}`, `i ≤ j`.
-/

open MvPolynomial Valuation
open scoped NNReal

noncomputable section

namespace WittJet

variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {n : ℕ} {F : JetRing K ι n}
  {y y' η η' : ℝ}

variable (p ι K n) in
/-- A disc of Witt vectors: the `x + Y` for a centre `x` of size at most `σ ≥ 0` and displacements
`Y` of size at most `-ρ ≤ 0`, at a real valuation of a `K`-algebra that is trivial on `K`. -/
structure Disc where
  /-- The ring of the coordinates of the centre. -/
  {S : Type}
  [commRing : CommRing S]
  [algebra : Algebra K S]
  /-- The valuation that measures sizes. -/
  v : Valuation S ℝ≥0
  [isTrivialOn : v.IsTrivialOn K]
  /-- The centre. -/
  x : ι → WittVector p S
  /-- A bound for the size of the centre. -/
  σ : ℝ≥0
  /-- The radius is `exp (-ρ)`. -/
  ρ : ℝ≥0
  size_le l : v.WittSizeLE K n σ (x l)

attribute [instance] Disc.commRing Disc.algebra Disc.isTrivialOn

/-- The polynomials of *type* `c = (y, η)` on a disc: those of log norm at most `y σ - η ρ`. Among
them are the polynomials of weight at most `y` that vanish to order `η` at the centre. -/
abbrev Disc.ofType (D : Disc p ι K n) (c : ℝ × ℝ) : Submodule K (JetRing K ι n) :=
  (D.v.wittDiscNorm D.x (-D.ρ)).ball K (c.1 * D.σ - c.2 * D.ρ)

variable (p F) in
/-- The discs on which `F` has type `c = (y, η)`. They include those centred at a point where `F`,
of weight at most `y`, vanishes to order `η`. -/
abbrev discsOfType (c : ℝ × ℝ) : Set (Disc p ι K n) := {D | F ∈ D.ofType c}

variable {𝒟 : Set (Disc p ι K n)} {c : ℝ × ℝ}

variable (𝒟 c) in
/-- The polynomials of weight at most `y` (the ball for `weightValuation`, whose logarithm is the
weight) that have type `c = (y, η)` on every disc of the set `𝒟` (`Disc.ofType`). In use `𝒟` holds
the discs on which a given `Q` has type `(γ, θ)` (`discsOfType`). For the trivial valuation and
`σ = 0` the polynomial then vanishes to order `η` at every point where `Q` vanishes to order `θ`.
Example: `X₀` has type `(1, 1)` wherever `X₀ ^ 2` has type `(2, 2)`, as the norm is
multiplicative. -/
def smallOn : Submodule K (JetRing K ι n) where
  carrier := {F | F ∈ (weightValuation p K ι n).ball K c.1 ∧ ∀ D ∈ 𝒟, F ∈ D.ofType c}
  zero_mem' := by simp
  add_mem' := by simp +contextual [add_mem]
  smul_mem' := by simp +contextual [Submodule.smul_mem]

/-- A polynomial of total weight at most `d` has type `(d, 0)` on every disc. -/
theorem mem_smallOn_of_weight_le {d : ℕ} (hF : F ∈ totalWeightLE p K n d) :
    F ∈ smallOn 𝒟 (d, 0) := by
  refine ⟨mem_ball_weightValuation_natCast.2 hF, fun D _ ↦ ?_⟩
  simpa [Disc.ofType] using
    mem_ball_wittDiscNorm_of_mem_totalWeightLE D.σ.2 D.size_le ((neg_nonpos.2 D.ρ.2).trans D.σ.2) hF

/-- Weights and orders add up in products. -/
instance : SetLike.GradedMonoid (smallOn 𝒟) where
  one_mem := ⟨by simp [mem_ball], by simp [mem_ball]⟩
  mul_mem _ _ _ _ hF hG := by
    refine ⟨mul_mem_ball hF.1 hG.1, fun D hD ↦ ?_⟩
    simpa [Disc.ofType, add_mul, sub_add_sub_comm] using mul_mem_ball (hF.2 D hD) (hG.2 D hD)

/-- If `F ^ m` has type `m • c`, `m ≠ 0`, on the discs of `𝒟`, then `F` has type `c` there. -/
theorem mem_smallOn_of_pow_mem {m : ℕ} (hm : m ≠ 0)
    (hF : F ^ m ∈ smallOn 𝒟 (m • c)) :
    F ∈ smallOn 𝒟 c := by
  -- A ball of log radius `m r` holds `F ^ m` exactly if that of log radius `r` holds `F`.
  refine ⟨(pow_mem_ball_iff hm).1 (by simpa using hF.1), fun D hD ↦ ?_⟩
  have on_disc : F ^ m ∈ D.ofType (m • c) := hF.2 D hD
  exact (pow_mem_ball_iff hm).1 (by simpa [Disc.ofType, mul_sub, mul_assoc] using on_disc)

theorem smallOn_mono (hy : y ≤ y') (hη : η' ≤ η) :
    smallOn 𝒟 (y, η) ≤ smallOn 𝒟 (y', η') := by
  refine fun _ hF ↦ ⟨ball_mono hy hF.1, fun D hD ↦ ball_mono ?_ (hF.2 D hD)⟩
  dsimp only
  gcongr

/-- The Hasse derivative `D_I` does not raise the weight and lowers the order by at most the weight
of `I` (Cauchy's estimate); one may also raise the weight and lower the order. -/
theorem hasseDeriv_mem_smallOn (hF : F ∈ smallOn 𝒟 (y, η)) {I} (hy : y ≤ y')
    (hI : η' ≤ η - monomialWeight p I) : hasseDeriv p K I F ∈ smallOn 𝒟 (y', η') := by
  refine smallOn_mono hy hI ⟨ball_mono (sub_le_self _ (by positivity))
    (hasseDeriv_mem_ball_weightValuation hF.1 I), fun D hD ↦ ?_⟩
  simpa [Disc.ofType, sub_mul, sub_add] using hasseDeriv_mem_ball_wittDiscNorm (hF.2 D hD) I

variable (𝒟) in
/-- The coordinates `S` have an *eliminant* of ratio `C`: a polynomial `R ≠ 0` in `K[S]` that, for
some `η > 0`, has weight at most `C η` and vanishes to order `η` on the discs of `𝒟` (`smallOn`).
Like a resultant it is free of the other coordinates. If `S` holds all coordinates, `Q ≠ 0` of
weight at most `γ` is one of ratio `γ / θ` for the discs where it has type `(γ, θ)`, `θ > 0`. -/
def HasEliminant (S : Set (WittIndex ι n)) (C : ℝ) : Prop :=
  ∃ η > 0, ∃ R ∈ supported K S, R ≠ 0 ∧ R ∈ smallOn 𝒟 (C * η, η)

/-- The number `κ = (b N + 2) ^ (b + 2)`. Let `Q ≠ 0` in `b` Witt coordinates have weight at most
`N θ`, `N, θ > 0`. Over an infinite perfect field of characteristic `p > κ` a nonzero polynomial of
degree at most `κ` in the first coordinates vanishes wherever `Q` has order `θ` (`jet_elimination`).
It rounds up `(b + 2) ((t + 1) N + 2) ^ (t + 2)` for `t < b` higher coordinates: removing one uses
up a share `1 / (t + 1)` of the order of `Q`, the power comes from `exists_eliminant`, and the
factor `b + 2` from `HasEliminant.exists_mem_smallOn_order_one`. -/
def eliminationDegree (b N : ℕ) : ℕ := (b * N + 2) ^ (b + 2)

theorem le_eliminationDegree {b : ℕ} (hb : 0 < b) (N : ℕ) : N ≤ eliminationDegree b N :=
  calc N ≤ b * N + 2 := by nlinarith
    _ ≤ eliminationDegree b N := Nat.le_self_pow (by omega) _

end WittJet
