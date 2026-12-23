import Lib.Field.PrimeFieldClosure
import New.WittVanishing.JetDuality.Block
import New.Foundations.Filtration.Events

/-!
# Distribution filtrations and jet duality

This folder proves *jet duality*, the local part of step 8 of the overview (Witt vanishing theorem):
modulo a large prime `p`, filtrations given by base-`p` digits of random residues annihilate
polynomials in Witt coordinates as derivatives of Dirac masses annihilate polynomials on a line. It
turns the Liouville inequality for filtrations (`FiltrationLiouville`) into the vanishing of
polynomials (`OneDenominator`). This file states it (`JetDuality`); the main theorem is
`exists_jetDuality` in `Main`. Reading order: `Defs`, `Main`, `Margins` (the constants);
`JetDuality.DistributionModel` (the axioms `DistributionModel`), `WittAction.Translation`,
`Interpolation`, `Block`, `Moments`, `Pairing`, `Annihilator` (duality from the axioms);
`WittAction.DigitExtension`, `Distributive`, `Cell` (digits satisfy them).

The model. Fix Witt vectors `l : ι` of length `n` and a lattice `L` of subspaces with a real
dimension. Let `δ_z^(k)` be the `k`-th Taylor coefficient at `z`, a linear form on the polynomials
of degree at most `R` in one variable. (1) The span of the `δ_z^(k)`, `k ≤ θ`, annihilates the
polynomials of order above `θ` at `z`. (2) The span of those with `k ≥ γ` annihilates the
polynomials of degree below `γ`. (3) A space that annihilates an `F` with `F z ≠ 0` does not contain
`δ_z^(0)`. (4) A zero lemma for polynomials is an inclusion between such spans.
`DistributionFiltrations` gives stand-ins for the spans (`distributionsAt`, `weightGE`), and
`JetDuality` asks (1) to (4) of them, up to errors, for an annihilator that is part of the data.

The stand-ins are filtrations, decreasing families of subspaces `U_s`, `s` real, because the
Liouville inequality compares integrals over `s`: `relVal E U` is the integral of the dimension of
`E_s` modulo `U_s`. Joins `⊔` and meets `⊓` are taken step by step, and `shift c` adds `c` to the
values. The steps that matter are those just below `s = 0`: in the model `distributionsAt z T θ`
has as its step at `s` the span of the `δ_z^(k)` with `s ≤ k ≤ θ - s`.

## Why digits behave so

Later folders use (1) to (4), the structure `JetDuality`, and a first reading may take it as an
axiom. The rest of this section is for the proof.

A finite picture. In the binary forms of degree `R < p` in `X`, `V` let the point `z` be
`(X + z V) ^ R`. Its `k`-th Taylor coefficient in `z` is a multiple of `(X + z V) ^ (R - k) V ^ k`,
which so plays `δ_z^(k)`: low order at `z` is divisibility by a high power of `X + z V`, and large
weight is divisibility by a high power of `V`. These monomials form a grading that splits both
filtrations, and its torus, `t ^ k` on the piece `k`, moves the other points by homotheties at `z`.

The digit version, for `n = 1` and one variable. The space is the module `M` over `𝔽̄_p` of step 3,
whose subspaces have a real dimension; its vectors are not forms, and only the steps in which they
lie matter. A uniform residue `Z` mod `p` gives a filtration `ζ(Z)` of `M`, and `x = ζ(X + z V)`,
`y = ζ(V)` replace the two divisibilities. The reason: the forms `X + z V`, `z ∈ 𝔽_p`, and `V` are
the points of `ℙ¹(𝔽_p)`, and any two are independent residues. So one grading splits their
filtrations, and its torus moves the other points by homotheties. The proof uses no other property
of binary forms (`DistributionModel`); step 5 gives the gradings with their tori, up to small errors
(`exists_isTeichmullerAction` in `ModP.SpectralMeasure.Orbit.Scalars`). The values of `y`, scaled
and rounded to integers `k`, are the exponents in `t ^ k`, so differences of values are degrees.
Homotheties give translations by `η`, polynomial in `η`, by which `Annihilator` pairs vectors with
polynomials. With `n` digits the ratios are Teichmüller lifts `[t]` (`Main` ends with `n = 2`).

Why a corner. On binary forms of one degree `x + y` is that degree, but for digits `x` and `y` are
like independent Gaussian variables. So `M` is like a sum of copies of the forms of all degrees:
`x + y` is the same for all `z`, and the tori keep its steps. Fix a point `(A, B)` of the plane of
values `(x, y)`, and count order down from `A` and weight up from `B`.
* The *window* `y ≥ B` holds the multiples of `V ^ B`. In degree `A + B`, divide by `V ^ B`: this is
  the finite picture with `R = A`.
* In a lower degree `δ_z^(k)` gets the weight `k` and an order above `k`, so (1) and (2) still hold.
  Higher degrees are neglected: the half-plane `x + y ≥ A + B + Δ` is part of `highSpan`, the
  subspace modulo which the pairing is read.
* Of the *source*, the quadrant `x ≥ A`, `y ≥ B`, this leaves a small triangle at the corner, which
  plays `(X + z V) ^ A V ^ B`. For (3) it must have order above `N` at another point `π`, as
  `δ_0^(0) = ∑ (-π) ^ k δ_π^(k)` has: the value of `x` at `π` must be below `A - N`. This part of
  the triangle, with margins, is the *cell*. It has positive dimension for some corner if `N` is a
  small fraction of the deviation `σ` of a digit (`Cell`); so degrees are bounded by `σ / 2 ^ 30`.

## Glossary of the folder

* degree (`normalizedWeight`): the coordinate `(l, j)` has the degree `p ^ (j + 1 - n)`, as in
  `Atlas`, and `ω l` times that in `ω`-weighted degrees. Orders of polynomials count likewise.
* order, weight of a vector: `δ_z^(k)` has order `k` at `z`, and its weight, the least degree of a
  polynomial that it does not annihilate, is again `k`. This is not the weight in `weightLE`, the
  polynomials of bounded degree, which is no counterpart of the filtration `weightGE`.
* block `β = (l, i)`, depth (`blockDepth`): the coordinates `(l, j)`, `j ≤ i`, and their number.
* `DistributionFiltrations`, corner: for each block, filtrations `x β` (depending on `z`) and
  `y β`, a scale `ρ` and base values `A β`, `B β` (the corner at `.inl β`, `.inr β`); the order is
  `A β - ρ x β`, the weight `ρ y β - B β`.
* `window`: the subspace where all weights are nonnegative; in the model the whole space.
* `distributionsAt`, source: the part of the window of order at most `θ` at `z` in the blocks of a
  set `T`. For `θ = 0` it is the source, the analogue of the line of the Dirac mass `δ_z^(0)`.
* `DistributionFiltrations.weightGE`: a weighted sum of the weights of the blocks is at least `γ`.
* margins (`Margins`): the constants `p ^ a ≪ Δ ≪ N ≪ R = p ^ (a + 1)` for an integer `a`.
  Polynomials have degree up to `N`; errors are multiples of `Δ`, ten for each block. This file
  counts in the unit `Δ` (`δ` in `JetDuality`): `σ = ρ Δ` becomes `ρ`, and `N` is `ρ / 2 ^ 30`.
* `DistributionModel`: axioms for the `x β` at all points of `W(𝔽̄_p)` and for gradings of the `y β`
  whose tori act on the points by homotheties.
* level (`level`): the integer part of the weight `y β`, cut down to `0, …, R`; the index `k` of
  `δ_z^(k)`.
* `translation`, `raising`: quotients of translations carry distributions at `η` to `ξ`; their
  Taylor coefficients raise order and weight by about the degree of their monomial.
* `IsPairingMeasure` (`Pairing`), `measurePairing` (`Annihilator`): the substitute for the apolar
  form, and the pairing of vectors with polynomials that it gives, read modulo `highSpan`.
* `highSpan`: in the model the span of the `δ_π^(k)` with `k ≤ N` or `k = R`, for a point
  `π ≠ 0` (`lastPoint`); `δ_0^(0) = ∑ (-π) ^ k δ_π^(k)` is not in it. Cell (`Cell`): a region of
  values of the `x β`, `y β` that shows that the source at `0` is large modulo it.
-/

open MvPolynomial WittJet WittVector RealFiltration MetricLattice Finset CatZeroCone
open scoped NNReal

noncomputable section

/-- The steps of a finite meet of filtrations are the meets of the steps. -/
theorem RealFiltration.step_fold_inf {L τ : Type*} [CompleteMetricLattice L] (T : Finset τ)
    (x : RealFiltration L) (f : τ → RealFiltration L) (a : ℝ) :
    step (T.fold (· ⊓ ·) x f) a = x.step a ⊓ T.inf fun t => (f t).step a := by
  induction T using cons_induction <;> simp [step_inf, inf_left_comm, *]

namespace WittVanishing

/-- The data that define the distribution filtrations, all in the lattice `L`. A *block*
`β = (l, i)`, with `l : ι` and `i < n`, stands for the Witt coordinates `(l, j)`, `j ≤ i`. Each
block has a filtration `x β w` for each `p`-adic integer `w`, a filtration `y β` and real base
values `A β`, `B β` (the *corner*); there is one scale `ρ ∈ ℕ`, and there are no axioms. Then
`A β - ρ x β` plays the order of a distribution at a point, and `ρ y β - B β` its weight, the least
degree of a polynomial that it does not annihilate. The *window* is the subspace
`{ρ y β ≥ B β for all β}`.

Model, for one variable of length one: let `x` have the value `-k` and `y` the value `k` on
`δ_z^(k)`, and `A = B = 0`, `ρ = 1`. In use, `x β` is given by the `i + 1` lowest digits of
`E + z l V` and `y β` by the digits of `V`, for uniform residues `E`, `V` of the block (the `X`, `V`
of the head). There `x + y` is not constant, and the model describes the part of the plane of values
`(ρ x, ρ y)` near the point `(A, B)`: see "Why a corner" in the head. -/
structure DistributionFiltrations (p : ℕ) [Fact p.Prime] (ι : Type) (n : ℕ) (L : Type*)
    [CompleteMetricLattice L] where
  /-- The filtration `x β w`. For a block `β` over the variable `l` it is read at the coordinate
  `w = z l` of a point `z`; large values mean low order there. -/
  x : WittIndex ι n → ℤ_[p] → RealFiltration L
  /-- The filtration `y β`; large values mean large weight. -/
  y : WittIndex ι n → RealFiltration L
  /-- The corner: orders are counted downwards from the value `A β = corner (.inl β)` of `ρ x β`,
  and weights upwards from the value `B β = corner (.inr β)` of `ρ y β`. -/
  corner : WittIndex ι n ⊕ WittIndex ι n → ℝ
  /-- The scale, a large integer in use (`Margins`): a change of order or weight by `d` is a change
  of the values of `x β`, `y β` by `d / ρ`. -/
  ρ : ℕ

namespace DistributionFiltrations

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {n : ℕ} {L : Type*}
  [CompleteMetricLattice L] (P : DistributionFiltrations p ι n L) (z : ι → ℤ_[p])
  (T : Finset (WittIndex ι n)) (ω : WittIndex ι n → ℝ≥0) (θ γ : ℝ)

/-- The distributions of `ω`-weight at least `γ`: the filtration
`(∑ β, ω β * (ρ y β - B β) - γ) / (s ρ)` with `s = ∑ β, ω β`, where values are added as for random
variables (`∔`, not `⊔`). Its step at `0` imitates the distributions that annihilate all polynomials
of `ω`-weighted degree below `γ`. As it is a weighted mean of the `y β`, its step at `t` is the step
at `0` for the corner `B + t ρ`. -/
def weightGE : RealFiltration L :=
  (coneSum univ fun β => (ω β / ∑ β, ω β) • P.y β).shift
    (-(∑ β, ω β * P.corner (.inr β) + γ) / (∑ β, ω β) / P.ρ)

variable {P z T θ ω γ} {t : ℝ} {c : WittIndex ι n → ℝ}

/-- The weighted mean of the values `t + B β / ρ + c β` of the `y β`. -/
theorem sum_div_mul (one_le : 1 ≤ ∑ β, ω β) :
    ∑ β, (ω β / ∑ β, ω β : ℝ≥0) * (t + P.corner (.inr β) / P.ρ + c β) =
      t + ((∑ β, ω β * P.corner (.inr β)) / P.ρ + ∑ β, ω β * c β) / ∑ β, ω β := by
  have ne : (∑ β, ω β : ℝ) ≠ 0 := mod_cast (one_pos.trans_le one_le).ne'
  simp [mul_add, add_div, sum_add_distrib, div_mul_eq_mul_div, ← mul_div_assoc, ← sum_div,
    ← sum_mul, ne, add_assoc, div_right_comm]

/-- The minimum is at most the mean: where all weights are at least `ρ (t + c β)`, with
`∑ ω ρ c ≥ γ`, the filtration `weightGE ω γ` is at least `t`. -/
theorem iInf_step_le_step_weightGE (one_le : 1 ≤ ∑ β, ω β) (le : γ / P.ρ ≤ ∑ β, ω β * c β) :
    ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ + c β) ≤ (P.weightGE ω γ).step t := by
  refine (le_step_coneSum fun β => (iInf_le _ β).trans (step_le_step_smul ..)).trans
    (antitone_step _ ?_)
  grw [sum_div_mul one_le, ← le, ← add_div, div_right_comm, neg_div, neg_div, sub_neg_eq_add]

/-- The mean is at most the maximum: where `weightGE ω γ` is at least `t`, some weight is at least
`ρ (t + c β)`, if `∑ ω ρ c < γ`. -/
theorem step_weightGE_le (one_le : 1 ≤ ∑ β, ω β) (lt : ∑ β, ω β * c β < γ / P.ρ) :
    (P.weightGE ω γ).step t ≤ ⨆ β, (P.y β).step (t + P.corner (.inr β) / P.ρ + c β) := by
  refine step_coneSum_le (fun β _ lt => le_iSup_of_le β (step_smul_le_step lt)) _ ?_
  rw [sum_div_mul one_le, neg_div, neg_div, sub_neg_eq_add, div_right_comm, add_div _ γ]
  gcongr

/-- The plain mean is a weighted mean. -/
theorem one_le_sum_one [Nonempty (WittIndex ι n)] : 1 ≤ ∑ β, (1 : WittIndex ι n → ℝ≥0) β := by
  simp [Nat.one_le_iff_ne_zero, -Fintype.card_sigma]

variable [DecidableEq ι]

variable (P) in
/-- The filtration within which all distributions are taken: the minimum of the `y β - B β / ρ`. Its
step at `0` is the *window* `{ρ y β ≥ B β for all β}`. Filtrations have no top element, so the meet
starts from the mean of the terms, which changes nothing (`step_window`). -/
def window : RealFiltration L :=
  univ.fold (· ⊓ ·) (P.weightGE 1 0) fun β => P.weightGE (Pi.single β 1) 0

variable (P z T θ) in
/-- The filtration whose step at `0` is the part of the window where `A β - ρ x β ≤ θ` at `z` for
all blocks `β ∈ T`. It imitates the distributions at `z` of order at most `θ`, in the model the span
of the `δ_z^(k)`, `k ≤ θ`. For `θ = 0` it is the *source* at `z`, the analogue of the line of the
Dirac mass. -/
def distributionsAt : RealFiltration L :=
  T.fold (· ⊓ ·) P.window fun β => (P.x β (z β.1)).shift ((θ - P.corner (.inl β)) / P.ρ)

/-- The subspace of the vectors with jump at least `t` for the filtration `window` is the
intersection, over the blocks `β`, of those with jump at least `t + B β / ρ` for `y β`. Here `B β`
is the base value `P.corner (.inr β)` and `ρ` the scale. -/
theorem step_window [Nonempty (WittIndex ι n)] :
    P.window.step t = ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ) := by
  -- The terms of the meet are translates of the `y β`, and their mean lies above their minimum.
  have mean : ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ + 0) ≤ (P.weightGE 1 0).step t :=
    iInf_step_le_step_weightGE one_le_sum_one (by simp)
  have single (β) :
      (P.weightGE (Pi.single β 1) 0).step t = (P.y β).step (t + P.corner (.inr β) / P.ρ) := by
    rw [weightGE, coneSum_eq_single (mem_univ β) fun _ ne => by simp [ne]]
    simp [Pi.single_apply, apply_ite, step_shift, neg_div]
  calc P.window.step t
    _ = (P.weightGE 1 0).step t ⊓ ⨅ β, (P.weightGE (Pi.single β 1) 0).step t := by
        rw [window, step_fold_inf, inf_univ_eq_iInf]
    _ = (P.weightGE 1 0).step t ⊓ ⨅ β, (P.y β).step (t + P.corner (.inr β) / P.ρ) := by
        simp only [single]
    _ = _ := inf_eq_right.2 (by simpa using mean)

/-- The whole window has `ω`-weight at least `0`. -/
theorem window_le (one_le : 1 ≤ ∑ β, ω β) : P.window ≤ P.weightGE ω 0 := fun t => by
  have := (nonempty_of_sum_ne_zero (one_pos.trans_le one_le).ne').to_type
  simpa [step_window] using iInf_step_le_step_weightGE (c := 0) one_le (by simp)

theorem le_distributionsAt_iff {U} : U ≤ P.distributionsAt z T θ ↔
    U ≤ P.window ∧ ∀ β ∈ T, U ≤ (P.x β (z β.1)).shift ((θ - P.corner (.inl β)) / P.ρ) :=
  fold_op_rel_iff_and le_inf_iff

/-- More blocks give more conditions, hence a smaller filtration. -/
theorem distributionsAt_anti : Antitone (P.distributionsAt z · θ) := fun _ _ subset =>
  le_distributionsAt_iff.2
    ((le_distributionsAt_iff.1 le_rfl).imp_right fun le β mem => le β (subset mem))

end DistributionFiltrations

/-- The jet polynomials that vanish at `z` to order at least `θ`, where only the Witt coordinates
in `T` count, each with its degree `p ^ (j + 1 - n)` (`normalizedWeight`). -/
abbrev orderGEAt {C n} (p : ℕ) [Fact p.Prime] (z : C → ℤ_[p]) (T : Finset (WittIndex C n))
    (θ : ℝ) : Submodule 𝔽̄_[p] (JetRing 𝔽̄_[p] C n) :=
  vanishingOrderGE (.ofPadicInt _ _ ∘ z)
    ((T : Set (WittIndex C n)).indicator (normalizedWeight p 1)) θ

theorem mem_orderGEAt_zero {C} {n p : ℕ} [Fact p.Prime] {z} {T : Finset (WittIndex C n)} (P) :
    P ∈ orderGEAt p z T 0 :=
  mem_vanishingOrderGE_zero (Set.indicator_nonneg fun v _ ↦ (normalizedWeight_pos v).le)

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (δ : ℝ)
  {L : Type*} [CompleteMetricLattice L] (P : DistributionFiltrations p ι n L)

local notation "b" => Fintype.card (WittIndex ι n)
local notation "N" => (DistributionFiltrations.ρ P : ℝ) / 2 ^ 30

/-- **Jet duality** at the point `z`: the filtrations of `P` act like distributions on polynomials
over `𝔽̄_p` in the Witt coordinates. The facts (1) to (4) of the head are
`le_annihilator_distributionsAt`, `le_annihilator_weightGE`, `le_relVal` (the only clause that names
`z`) and `distributionsAt_le`. In degrees and orders of polynomials the coordinate `(l, j)` counts
`p ^ (j + 1 - n)`. `P` measures them in the unit `δ`, a real number (not a Dirac mass; `unit` in
`OneDenominator`), so `θ` on the side of filtrations is `θ * δ` on the side of polynomials; the
docstrings below use the unit `δ`. The scale `ρ` of `P` fixes the bound `N = ρ / 2 ^ 30` for the
degrees of the polynomials and the lower bound in (3). The error in (1) and (2) is ten units for
each of the `b` blocks, and (4) passes from the order `θ` to `θ + 2`. In `normalizedWeight p 1` the
`1` gives each variable the factor one.

It is a structure, as the annihilator is data. In `exists_jetDuality` it comes from a pairing
(`JetDuality.Annihilator`): translate a vector from a variable point `η` to a fixed point and take
its component of weight about `k`. This is a polynomial in the Witt coordinates of `η`, which a
substitute for the apolar form (`IsPairingMeasure`) pairs with `F`. In the model `δ_z^(j)` gives
`(k.choose j) (z - η) ^ (k - j)`, and the apolar form `⟨X ^ i, X ^ (k - i)⟩ = 1 / k.choose i`, with
`X = -η`, pairs this with an `F` of degree at most `k` to `δ_z^(j)(F)`. -/
structure JetDuality (z : ι → ℤ_[p]) where
  /-- The dual of a zero lemma. Suppose that vanishing to order one at all points `w g` of a family,
  indexed by `g : G`, forces a polynomial of degree at most `N` to vanish at the point `y` (not the
  field `P.y`). Write `D w c` for the distributions at `w` of order at most `c` in the blocks of
  `T`. Then `D y θ ≤ weightGE 1 N ⊔ ⨆ g, D (w g) (θ + 2)`, said as: `D y θ` lies in each filtration
  `J` above all terms on the right. The `2` is the order one plus the error. -/
  distributionsAt_le {G : Type} {w : G → ι → ℤ_[p]} {y : ι → ℤ_[p]}
      {T : Finset (WittIndex ι n)} {θ : ℝ} {J : RealFiltration L}
      (zero_lemma : ∀ F ∈ weightLE 𝔽̄_[p] (normalizedWeight p 1) (N * δ),
        (∀ g, F ∈ vanishingOrderGE (ofPadicInt p _ ∘ w g) (normalizedWeight p 1) δ) →
          padicEval 𝔽̄_[p] n y F = 0)
      (weight_le : P.weightGE 1 N ≤ J)
      (family_le : ∀ g, P.distributionsAt (w g) T (θ + 2) ≤ J) :
    P.distributionsAt y T θ ≤ J
  /-- The space of polynomials that a filtration annihilates. In `exists_jetDuality` it is that of
  one step, slightly below `s = 0`. -/
  annihilator : RealFiltration L → Submodule 𝔽̄_[p] (JetRing 𝔽̄_[p] ι n)
  /-- A join annihilates what both filtrations annihilate; so a larger one annihilates less. -/
  annihilator_sup (U U' : RealFiltration L) :
    annihilator (U ⊔ U') = annihilator U ⊓ annihilator U'
  /-- Let `T` be a lower set. The distributions at `w` of order at most `θ` in the blocks of `T`
  annihilate the polynomials of degree at most `N - 10 b` that vanish at `w` to order
  `#T θ + 10 b`, where only the coordinates in `T` count towards the order. Each block of `T`
  can absorb the order `θ`, whence the factor `#T`. -/
  le_annihilator_distributionsAt (w : ι → ℤ_[p]) {T : Finset (WittIndex ι n)} (θ : ℝ)
      (lower : IsLowerSet (T : Set (WittIndex ι n))) :
    orderGEAt p w T ((T.card * θ + 10 * b) * δ) ⊓
      weightLE _ (normalizedWeight p 1) ((N - 10 * b) * δ) ≤
    annihilator (P.distributionsAt w T θ)
  /-- Give each block the weight `ω ≤ 1` of its variable, with a sum of at least one. The
  distributions of `ω`-weight at least `γ` annihilate the polynomials of degree at most `N - 10 b`
  and `ω`-weighted degree at most `γ - 10 b`. -/
  le_annihilator_weightGE {ω : ι → ℝ≥0} (le_one : ω ≤ 1)
      (one_le_sum : 1 ≤ ∑ β : WittIndex ι n, ω β.1) (γ : ℝ) :
    weightLE _ (normalizedWeight p (ω ·)) ((γ - 10 * b) * δ) ⊓
      weightLE _ (normalizedWeight p 1) ((N - 10 * b) * δ) ≤
    annihilator (P.weightGE (ω ·.1) γ)
  /-- If `U` annihilates a polynomial `F` with `F z ≠ 0`, then the source at `z`, for all blocks,
  is not nearly below `U`: the dimensions of its steps modulo those of `U` have an integral
  of at least `ρ ^ (-10 b) / (8 ρ)`. In the model, if the step `U_s` with `s < 0` misses
  `δ_z^(0)`, so do all steps from `s` to `0`. So a smaller `relVal` proves `F z = 0`. -/
  le_relVal {U : RealFiltration L} {F : JetRing 𝔽̄_[p] ι n} (eval_ne : padicEval _ n z F ≠ 0)
      (mem : F ∈ annihilator U) :
    1 / (8 * P.ρ ^ (10 * b + 1)) ≤ relVal (P.distributionsAt z univ 0) U

variable {δ P} in
/-- **Change of origin.** Read the filtrations at `z + w` as filtrations at `w`. A jet duality for
these at the origin is one for `P` at `z`: let `U` annihilate `F` if it annihilates `F(z + ·)`. -/
def JetDuality.ofOrigin {z : ι → ℤ_[p]}
    (D : JetDuality δ { P with x β w := P.x β (z β.1 + w) } 0) : JetDuality δ P z :=
  -- The translation `τ y F = F(y + ·)` keeps degrees, and it moves values and orders by `y`.
  let τ (y : ι → ℤ_[p]) := WittJet.translate (K := 𝔽̄_[p]) n (ofPadicInt p 𝔽̄_[p] ∘ y)
  have value (y w F) : padicEval 𝔽̄_[p] n w (τ y F) = padicEval _ n (w + y) F := by
    simp [τ, padicEval, eval_translate_eq_eval_add, Pi.add_def, Function.comp_def, add_comm]
  have order (y w F a c) : τ y F ∈ vanishingOrderGE (ofPadicInt p _ ∘ w) a c ↔
      F ∈ vanishingOrderGE (ofPadicInt p _ ∘ (w + y)) a c := by
    simp [τ, mem_vanishingOrderGE, WittJet.translate_translate, Pi.add_def, Function.comp_def]
  have point (w T θ) : P.distributionsAt w T θ = DistributionFiltrations.distributionsAt
      { P with x β w := P.x β (z β.1 + w) } (w + -z) T θ := by
    simp [DistributionFiltrations.distributionsAt]
    rfl
  { distributionsAt_le vanish heavy near := by
      simp only [point] at near ⊢
      refine D.distributionsAt_le (fun F low high => ?_) heavy near
      rw [← value]
      exact vanish _ (translate_mem_weightLE_normalizedWeight zero_le_one _ low)
        fun g => (order ..).2 (high g)
    annihilator U := (D.annihilator U).comap (τ z).toLinearMap
    annihilator_sup U U' := by rw [D.annihilator_sup, Submodule.comap_inf]
    le_annihilator_distributionsAt w T θ lower F hF := by
      rw [point]
      exact D.le_annihilator_distributionsAt _ θ lower ⟨(order ..).2 (by simpa using hF.1),
        translate_mem_weightLE_normalizedWeight zero_le_one _ hF.2⟩
    le_annihilator_weightGE hω one_le γ F hF := D.le_annihilator_weightGE hω one_le γ
      ⟨translate_mem_weightLE_normalizedWeight (fun _ => NNReal.coe_nonneg _) _ hF.1,
        translate_mem_weightLE_normalizedWeight zero_le_one _ hF.2⟩
    le_relVal ne kills := by
      simpa [point] using D.le_relVal (by simpa [value] using ne) kills }

end WittVanishing
