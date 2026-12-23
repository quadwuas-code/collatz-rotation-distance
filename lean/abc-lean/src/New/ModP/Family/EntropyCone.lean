import New.Model.Gaussian.Model.ConditionalProjection

import Lib.CatZero.FiniteSum

/-!
# Entropy cones

The folder `Family` opens the step *Digits* (step 5 of the overview), which cuts the filtration
`𝓘(E)` of a uniform residue `E` mod `pⁿ` into parts by base-`p` digit. What the step delivers: for
weights `a₀ ≥ a₁ ≥ ⋯` on the digits, functions of a real `μ` in an interval of ratio `p`, a
filtration `ζ(a)` with `⟪ζ(a), ζ(b)⟫ = ∑ ∫ aᵢ bᵢ dμ / μ`. The head of `SpectralMeasure.Main` has the
argument of the whole step in nine points; read it first.

Despite the namespace, no prime appears in the folder: it works from axioms that hold for the
filtrations of a Gaussian model mod `p` (`New.ModP.CenteredPoint.Main`) and for limits of
filtrations over a number field (`New.Lift.FiltrationCone.CenteredPoints`). A random variable `Z`
that reads finitely many sites becomes a point `𝓘(Z)` whose squared norm is the entropy of `Z`. A
*family* on a finite abelian group `Γ` gives a point for each uniform `Γ`-valued `E`; for a subgroup
`H`, the family `E ↦ 𝓘(E mod H)` stands for the group of the characters of `Γ` that are trivial on
`H`. The folder's main result, in `Steps`, identifies the self-absorbing families with filtrations
by *indicators*, which imitate such groups; this is how the parts of `𝓘(E)` are built.
Read `EntropyCone`, `Info`,
`OppositeInfo`, `Basic`, `Order`, `SubtractInfo`, `Lattice`, `Entropy`, `Indicator`, `Steps`. The
folders that follow are `ParabolicBundle`, `Plane`, `CenteredPoint`, `Saturation`, `Arc`,
`DigitProfile`, `SpectralMeasure` (with the theorem of the step, `ModP.exists_spectralMeasure`, in
`Main`) and `NearlyUniform`.

## This file

It states the axioms (`EntropyCone`). `X` is a CAT(0) cone, like a Hilbert space without negatives,
whose sum `x ∔ y` (twice the midpoint) need not be associative. The sample space is a product of
rings `ℤ/q`, one at each *site* `(q, l)`, where `l ∈ ℕ` numbers the copies. Its permutations that
involve finitely many sites (*local permutations*) act on `X`. A point is *on* `Z` (`DependsOnVar`)
if the local permutations that fix `Z` fix it; the nearest-point projection `P_Z` (`condProj`) to
such points imitates conditional expectation. The axioms give points `F(ξ)`, additive in a real
vector `ξ` on the sites, and a subcone of *centered* points, orthogonal if on independent variables.
Two consequences are enough to read on: `‖𝓘(Z)‖²` is the entropy of a `Z` on finitely many sites,
and centered points on independent variables behave as in an orthogonal direct sum.

A picture of part of the structure: for a subspace `S` let `1_S` be the filtration with the jump `1`
on `S` and `0` on the quotient, so that `⟪1_S, 1_T⟫ = dim (S ∩ T)`. For uniform bits `E`, `D` let
`𝓘(E)`, `𝓘(D)`, `𝓘(E + D)` be `1_S` for three lines in one plane, with `log 2` as the dimension of a
line. Any two are orthogonal, and the sum of any two is `1_S` for the plane, which plays `𝓘(E, D)`.
The picture does not show centering or the negative coefficients.

Main result (`condProj_pair_coneAdd`): `P_(Y, Y') (x ∔ y) = P_Y x ∔ P_Y' y` for centered `x`, `y` on
independent `Z`, `Z'` and functions `Y` of `Z`, `Y'` of `Z'`, as in an orthogonal direct sum.

## Notation

* `F(ξ)`, for a finitely supported real vector `ξ` on the sites, is `point X (.ofCoeffs ξ)`; in a
  Gaussian model it is the given filtration of `ξ`. For a finite set `I` of sites, `F(I)` is
  `point X (.block 1 I)`, the case where `ξ` is `1` on `I` and `0` elsewhere. With `-1` in place of
  `1` it is `F⁻(I)`.
* `𝓘(Z)`, for a random variable `Z`, is the information point `info X Z`; it is `F(I)` if `Z` is the
  pattern on `I`. The letter `𝓘` alone is the family `E ↦ 𝓘(E)`, written `1` in statements and `one`
  in names.

## Glossary

For look-up; the words from *family* on belong to later files of the folder.

* symbol, pattern: the value of an outcome at one site, and its restriction to a finite set of
  sites.
* partition profile (`PartitionProfile`): a chain of partitions of the sample space, one for each
  real level, made from a vector `ξ` as `EntropyCone` explains and moved by a local permutation. The
  digit profiles of later folders are another notion.
* centered point (`IsCentered`): a member of a given closed invariant subcone, orthogonal as above.
* obtuse, sees (in later comments): `x` is obtuse to `w` if `⟪x, w⟫ ≤ 0`; `w` sees `⟪x, w⟫` of `x`.
* information point `𝓘(Z)` (`info`): the point of a variable; `‖𝓘(Z)‖²` is the entropy of `Z`.
* opposite information point `𝓘⁻(Z)` (`oppositeInfo`): a substitute for `-𝓘(Z)`.
* family (`CenteredFamily`): an equivariant map `E ↦ x E` from uniform variables to centered points.
* pull-back `x ∘ f` (`comap`): `E ↦ x (f E)`, for `f` with fibres of equal size.
* push-forward `f_* x` (`map`): the family whose pull-back is nearest to `x`; its value is
  `P_(f E) (x E)`.
* independent sum `x ⊗ y` (`prod`): `(E, D) ↦ x E ∔ y D`, a family on the product.
* mass: `⟪x, 𝓘⟫`, additive in `x` (`inner_coneAdd_one`); the analogue of the integral.
* order `x ≤_f y` (`LeAlong`), `y` absorbs `f` in `x`: `x (E + f D) ∔ y D = x E ∔ y D`; `≤` is the
  case `f = id`, and `x ≤ x` can fail.
* self-absorbing (`IsSelfAbsorbing`): `x ≤ x`, and `x ≤ ϱ 𝓘` for some `ϱ`.
* meet and join along `g` (`meetAlong`, `joinAlong`): for `g = id` and self-absorbing families, the
  infimum `x ∧ y` and the supremum `x ∨ y`.
* indicator (`Indicator`): `e ≤ e ≤ 𝓘` and `⟪e, 𝓘⟫ = ‖e‖²`, such as `𝓘(E mod H)`. Indicators form a
  lattice, with images (`restrict`) and preimages (`preimage`) along homomorphisms.
* step (`step`): the greatest indicator `e` with `θ e ≤ x`, like the set `{x ≥ θ}` of a function. It
  is a family, not a step (subspace) of a value `x E`.
-/

open Function Filter Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

/-- An entropy cone: a CAT(0) cone with an isometric action of the local permutations (permutations
of the sample space on finitely many sites), a point for each partition profile, and a subcone of
centered points. The axioms are the properties of the filtrations of a Gaussian model mod `p` that
the calculus of families uses.

The profile `ofCoeffs ξ` of a finitely supported real vector `ξ` on the sites is the chain of
partitions of the sample space that, at the real level `t`, records the symbols at the sites `n`
with `t ≤ ξ n`. For the entries `2`, `1` at two sites it records all symbols for `t ≤ 0`, these two
for `0 < t ≤ 1`, the first for `1 < t ≤ 2`, and none above. Every profile is the image of one of
these under a local permutation. The profile `block c I` has the entries `c` on `I` and `0`
elsewhere. As `t` rises, `block 1 I` forgets the sites of `I` last, and `block (-1) I` forgets them
first; their points are `F(I)` and `F⁻(I)`.

The point `F(ξ)` imitates a Gaussian sum `∑ ξₙ Xₙ`, but no Hilbert space is an example. For
independent uniform bits `E`, `D` the pairs `(E + D, D)` and `(E, D)` determine each other, so that
`𝓘(E + D) ∔ 𝓘(D) = 𝓘(E) ∔ 𝓘(D)`, while `𝓘(E + D)` and `𝓘(E)` are orthogonal and not zero. Thus `∔`
does not cancel, and the order of families (`New.ModP.Family.Order`) is built on this failure. -/
class EntropyCone (X : Type*) [CatZeroCone X] extends MulAction LocalPerm X,
    IsIsometricSMul LocalPerm X, SMulCommClass LocalPerm ℝ≥0 X where
  /-- The point of a partition profile. -/
  point (X) : PartitionProfile → X
  /-- The points of profiles are moved by local permutations as the profiles are. -/
  smul_point (g : LocalPerm) x : g • point x = point (g • x)
  /-- Additivity in the coefficients: `F(ξ + η) = F(ξ) ∔ F(η)`. -/
  point_add ξ η : point (.ofCoeffs (ξ + η)) = point (.ofCoeffs ξ) ∔ point (.ofCoeffs η)
  /-- The unit of length: for the one site `(2, 0)`, whose symbol is a residue mod `2`, the squared
  norm of `F(I)` is the entropy `log 2` of this symbol. -/
  norm_point_sq : ‖point (.block 1 {(2, 0)})‖ ^ 2 = Real.log 2
  /-- The centered points: a closed subcone, invariant under local permutations, that contains the
  points of all profiles. -/
  centered (X) : Set X
  isSubcone_centered : IsSubcone centered
  smul_mem_centered (g : LocalPerm) : ∀ x ∈ centered, g • x ∈ centered
  point_mem_centered x : point x ∈ centered
  /-- The substitute for `⟪t, v⟫ + ⟪t, -v⟫ = 0`, which has no meaning without negatives. Say that
  `I` splits `t` if `⟪t, F(I)⟫ + ⟪t, F⁻(I)⟫ = ⟪t, F(I) ∔ F⁻(I)⟫` (`Splits`), which is `0`; in a
  Hilbert space this would always hold. A centered point is a limit of points that all large
  finite sets `I` split. The limit is there because "large" depends on the point: the centered
  points of a Gaussian model are by definition limits of explicitly built points, and large sets
  split each of these. It follows that `I` splits each centered point that depends only on the sites
  in `I` (see `Uniform.splits_oppositeInfo`). It is cited only in `OppositeInfo`, for the bound
  `DependsOnVar.neg_inner_info_le_inner_block`. Among other things this bound makes the inner
  product with `𝓘(Z)` additive on centered points that depend only on a uniform `Z`, like an
  integral. -/
  centered_subset_closure :
    centered ⊆ closure {t | ∀ᶠ I in atTop, Splits (point (.block 1 I)) (point (.block (-1) I)) t}
  /-- Centered points that depend on independent variables are orthogonal. -/
  inner_eq_zero {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β} : Independent Z Z' →
    ∀ x ∈ centered, ∀ y ∈ centered, DependsOnVar x Z → DependsOnVar y Z' → ⟪x, y⟫ = 0

open EntropyCone

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α : Type} {Z : SampleSpace → α} {x y : X}

/-! ### Centered points -/

variable (x) in
/-- The point `x` lies in the subcone of centered points, where independence gives orthogonality, as
it does for random variables of mean zero. The points `F(ξ)` are centered. A nonzero point that all
local permutations fix, like a constant in `L²`, is not: it is on a constant variable, which is
independent of itself. -/
class IsCentered : Prop where
  mem : x ∈ centered X

variable [hx : IsCentered x] [hy : IsCentered y]

instance : IsCentered (0 : X) := ⟨isSubcone_centered.zero_mem⟩

instance (z) : IsCentered (point X z) := ⟨point_mem_centered z⟩

instance (c : ℝ≥0) : IsCentered (c • x) := ⟨isSubcone_centered.smul_mem c x hx.mem⟩

instance (g : LocalPerm) : IsCentered (g • x) := ⟨smul_mem_centered g x hx.mem⟩

instance : IsCentered (x ∔ y) := ⟨isSubcone_centered.coneAdd_mem x hx.mem y hy.mem⟩

/-- The projection `P_Z x` of a centered point is centered, as the centered points form a closed
convex invariant set. -/
instance : IsCentered (condProj Z x) :=
  ⟨condProj_mem isSubcone_centered.isConvex isSubcone_centered.isClosed
    (fun g _ => smul_mem_centered g) hx.mem⟩

end ModP

/-! ### Centered points on independent variables

Standing hypotheses: `Z` and `Z'` are independent (`h`), the points `x`, `x'` are centered and on
`Z` (`hx`, `hx'`), and `y`, `y'` are centered and on `Z'` (`hy`, `hy'`). The point `w`
need not be centered, and `pair Z Z'` is the joint variable `(Z, Z')`. -/

namespace Discrete.Independent

open ModP

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ : Type}
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x x' y y' w : X}
  [IsCentered x] [IsCentered x'] [IsCentered y] [IsCentered y']
  (h : Independent Z Z') (hx : DependsOnVar x Z)
include h hx

/-- Centered points on independent variables are orthogonal. -/
theorem inner_eq_zero (hy : DependsOnVar y Z') : ⟪x, y⟫ = 0 :=
  EntropyCone.inner_eq_zero h x IsCentered.mem y IsCentered.mem hx hy

/-- A centered point `x` on `Z` has the projection zero given an independent `Z'`, since `P_Z' x` is
orthogonal to `x`. -/
theorem condProj_eq_zero : condProj Z' x = 0 := by
  simpa [inner_condProj_self] using h.inner_eq_zero hx (dependsOnVar_condProj Z' x)

/-- A centered point on `Z` has a nonpositive inner product with all points on an independent `Z'`,
centered or not. -/
theorem inner_nonpos (hw : DependsOnVar w Z') : ⟪x, w⟫ ≤ 0 := by
  simpa [h.condProj_eq_zero hx] using hw.inner_le_inner_condProj x

variable (hy : DependsOnVar y Z')
include hy

/-- The projection drops an independent summand: `P_Z' (x ∔ y) = y` if `x`, `y` are centered on
independent `Z`, `Z'`. -/
theorem condProj_coneAdd_eq_right : condProj Z' (x ∔ y) = y := by
  have zero := h.condProj_eq_zero hx
  rw [hy.condProj_coneAdd (by simp [zero, h.symm.inner_eq_zero hy hx]), zero, zero_coneAdd]

/-- Let `x`, `y` be centered on independent variables `Z`, `Z'`. For a point `w` on `Z'`, centered
or not, `⟪x ∔ y, w⟫ ≤ ⟪y, w⟫`, as `y` is the projection of `x ∔ y` given `Z'`. -/
theorem inner_coneAdd_le (hw : DependsOnVar w Z') : ⟪x ∔ y, w⟫ ≤ ⟪y, w⟫ := by
  grw [hw.inner_le_inner_condProj, h.condProj_coneAdd_eq_right hx hy]

/-- If `x` is on `Z` and `y`, `y'` are on an independent `Z'`, all centered, then `x, y` split `y'`,
which is orthogonal to `x`. -/
theorem splits (hy' : DependsOnVar y' Z') : Splits x y y' := .of_le <| by
  simpa [inner_comm y', h.inner_eq_zero hx hy'] using h.inner_coneAdd_le hx hy hy'

/-- If `x` is on `Z` and `y`, `y'` are on an independent `Z'`, all centered, then
`⟪x ∔ y, y'⟫ = ⟪y, y'⟫`. -/
theorem inner_coneAdd_left (hy' : DependsOnVar y' Z') : ⟪x ∔ y, y'⟫ = ⟪y, y'⟫ := by
  simpa [Splits, inner_comm y', h.inner_eq_zero hx hy'] using h.splits hx hy hy'

/-- Associativity for a centered point `x` on `Z` and two, `y` and `y'`, on an independent `Z'`. -/
theorem coneAdd_assoc (hy' : DependsOnVar y' Z') : x ∔ y ∔ y' = x ∔ (y ∔ y') :=
  (h.splits hx hy hy').coneAdd_assoc

/-- A centered point `y` on `Z'` can be moved past a centered point `x'` on the independent `Z`, if
the first summand `x` is centered and on `Z` too. -/
theorem coneAdd_right_comm (hx' : DependsOnVar x' Z) : x ∔ y ∔ x' = x ∔ x' ∔ y :=
  (h.symm.splits hy hx hx').symm.coneAdd_right_comm

/-- `P_Y (x ∔ y) = P_Y y` if `x`, `y` are centered on independent `Z`, `Z'` and `Y` is a function of
`Z'`. -/
theorem condProj_coneAdd {Y : SampleSpace → γ} (hY : Y.FactorsThrough Z') :
    condProj Y (x ∔ y) = condProj Y y :=
  condProj_eq_of_condProj_condProj_eq hY (by rw [h.condProj_coneAdd_eq_right hx hy]) <| by
    rw [h.inner_coneAdd_left hx hy ((dependsOnVar_condProj Y y).mono hY), inner_condProj_self]

variable (hx' : DependsOnVar x' Z) (hy' : DependsOnVar y' Z')
include hx' hy'

/-- The pair `x ∔ y`, `x'` splits `y'`, as only `y` contributes to the inner products. -/
theorem splits_coneAdd : Splits (x ∔ y) x' y' := by
  rw [Splits, h.coneAdd_right_comm hx hy hx']
  simp [inner_comm y', h.inner_coneAdd_left, h.inner_eq_zero, hx.coneAdd, *]

/-- Two centered points on `Z` regroup with two on an independent variable `Z'`. -/
theorem coneAdd_coneAdd_coneAdd_comm : (x ∔ y) ∔ (x' ∔ y') = (x ∔ x') ∔ (y ∔ y') := by
  rw [← (h.splits_coneAdd hx hy hx' hy').coneAdd_assoc,
    h.coneAdd_right_comm hx hy hx', h.coneAdd_assoc (hx.coneAdd hx') hy hy']

/-- For centered `x`, `x'` on `Z` and `y`, `y'` on an independent `Z'` the cross terms of
`⟪x ∔ y, x' ∔ y'⟫` vanish. -/
theorem inner_coneAdd_coneAdd : ⟪x ∔ y, x' ∔ y'⟫ = ⟪x, x'⟫ + ⟪y, y'⟫ := by
  rw [(h.splits_coneAdd hx hy hx' hy').rotate,
    h.inner_coneAdd_left hx hy hy', coneAdd_comm, h.symm.inner_coneAdd_left hy hx hx']

omit hx' hy'

/-! ### Projections of sums -/

variable {δ : Type} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}

/-- A known summand passes through the projection, as in `E[y + x | Y', Z] = E[y | Y'] + x`. If `x`,
`y` are centered on independent `Z`, `Z'` and `Y'` is a function of `Z'`, then
`P_(Y', Z) (y ∔ x) = P_Y' y ∔ x`. -/
theorem condProj_pair_coneAdd_of_dependsOnVar (hY' : Y'.FactorsThrough Z') :
    condProj (pair Y' Z) (y ∔ x) = condProj Y' y ∔ x := by
  have forget : condProj (pair Y' Z) y = condProj Y' y := condProj_pair_eq_of_independent h hY' hy
  have unseen : ⟪x, condProj (pair Y' Z) y⟫ = ⟪x, y⟫ := by
    rw [forget, h.inner_eq_zero hx hy, h.inner_eq_zero hx ((dependsOnVar_condProj Y' y).mono hY')]
  rw [(hx.pair_right Y').condProj_coneAdd unseen.le, forget]

/-- **Independent sums are projected term by term.** For centered points `x`, `y` on independent
`Z`, `Z'`, and functions `Y` of `Z` and `Y'` of `Z'`, `P_(Y, Y') (x ∔ y) = P_Y x ∔ P_Y' y`. -/
theorem condProj_pair_coneAdd (hY : Y.FactorsThrough Z) (hY' : Y'.FactorsThrough Z') :
    condProj (pair Y Y') (x ∔ y) = condProj Y x ∔ condProj Y' y := by
  -- Project one term, given `(Y', Z)`, and then the other. The result `u ∔ v` of the two
  -- projections is that of `x ∔ y` itself if `‖u ∔ v‖² ≤ ⟪x ∔ y, u ∔ v⟫`.
  let u := condProj Y x
  let v := condProj Y' y
  have hu := dependsOnVar_condProj Y x
  have hv := dependsOnVar_condProj Y' y
  have first : condProj (pair Y' Z) (x ∔ y) = x ∔ v := by
    rw [coneAdd_comm x, h.condProj_pair_coneAdd_of_dependsOnVar hx hy hY', coneAdd_comm]
  have second : condProj (pair Y Y') (x ∔ v) = u ∔ v :=
    (h.symm.mono hY' .rfl).condProj_pair_coneAdd_of_dependsOnVar hv hx hY
  refine condProj_eq_of_condProj_condProj_eq
    (fun _ _ eq => Prod.ext (hY (Prod.mk.inj eq).2) (Prod.mk.inj eq).1)
    (by rw [first, second]) (le_of_eq ?_)
  calc ‖u ∔ v‖ ^ 2
    _ = ⟪x, u⟫ + ⟪y, v⟫ := by
      simp [u, v, norm_coneAdd_sq, (h.mono hY hY').inner_eq_zero hu hv, inner_condProj_self]
    _ = ⟪x ∔ y, u ∔ v⟫ := (h.inner_coneAdd_coneAdd hx hy (hu.mono hY) (hv.mono hY')).symm

end Discrete.Independent
