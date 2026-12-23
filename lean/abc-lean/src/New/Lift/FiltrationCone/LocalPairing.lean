import New.Model.Adelic.LocalPairing
import Lib.ValuedLattice.RealFiltration.LimitMap
import New.Lift.FiltrationCone.CenteredPoints

/-!
# Reduction and the local pairing at a fixed prime

This file, in step 6 (Lift) of the overview, reduces the filtration cone `X` over a number field `L`
modulo one fixed prime and defines the term of this prime in the product formula for heights
(`Lift.Height.Limit`). Let `P = 𝔭` be a prime of `L` over `p`; in this file `P` is this fixed prime,
the `v` of other files, and not the large prime. Reduction `x ↦ x̄` (`red`) preserves norms and does
not decrease inner products; unlike `reduce`, at a generic prime, it may increase them. Moving the
lattice at `𝔭` along `x` changes the degree of `y` at a rate `β(y, x) log N𝔭 / [L : ℚ]`, where `β`
is a local intersection number,
and `⟪y, x⟫ ≤ β(y, x) ≤ ⟪ȳ, x̄⟫` (known in finite rank: Cornut 2018, 5.2.12). This `β` is
`P.pairing`, a `BusemannPairing` of weight one (`Foundations.Filtration`): it is homogeneous in `y`
and obeys the four-point inequality `β(y, x) - β(y', x) - β(y, x') + β(y', x')`
`≤ d(y, y')² / 2 + (‖x‖² + ‖x'‖²) / 2 - β(x, x')`, a form of Cauchy–Schwarz.

A pair `(x, z)` is *preserved* if `⟪x̄, z̄⟫ = ⟪x, z⟫`; then reduction commutes with `∔`
(`PreservesInner.red_coneAdd`). Main result: `β(y, x) + ⟪y, z⟫ ≤ β(y, x ∔ z)` if `(x, z)` is
preserved (`isLocalPairing_pairing`); it bounds local terms of sums from below. The product
`⟪ȳ, x̄⟫` obeys the same law, and its consequences are proved once for both (`IsLocalPairing`).
Points with the same pairings (`SamePairing`) are the output of the shear in `FullNorm.Shear`.
`𝓘(Z) = info X Z` is the point of squared norm the entropy of `Z`; in the code `β` is also a type.
-/

open Function NumberField IsDedekindDomain Discrete CatZeroCone
  CatZeroCone.Ultralimit ModP Filter Topology ParabolicBundle FiltrationCone
  MetricLatticeHom
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {L α β : Type} [Field L] [NumberField L] {X : FiltrationCone L}
  (P : HeightOneSpectrum (𝓞 L)) {x x' y z z' : X} {Z : SampleSpace → α} {Z' : SampleSpace → β}

/-! ### Reduction -/

variable (X) in
/-- The CAT(0) cone in which points of `X` have their reductions at `P`: the ultrapower of the
filtrations of `X.fibre P`, the model over the algebraic closure of `𝔽_p` obtained from `X` by
reduction at `P`. -/
abbrev FiltrationCone.LimitFibre : Type 1 := Ultrapower (X.fibre P).M.Filtration

namespace IsDedekindDomain.HeightOneSpectrum

/-- The reduction `x̄` at `P` of a point `x` of the filtration cone: reduce each filtration of a
sequence that represents `x`, subspace by subspace, and pass to the ultralimit. -/
def red (x : X) : X.LimitFibre P := (X.reductionAt P).subspaceHom.mapUltralimit x

/-- If a sequence of filtrations represents `x`, the sequence of their reductions represents `x̄`.
-/
theorem represents_red {u} (hu : Represents u x) :
    Represents (fun k => (u k).map (X.reductionAt P).subspaceHom) (P.red x) :=
  represents_mapUltralimit _ hu

/-- Reduction preserves norms and does not increase distances. -/
theorem isNormPreservingContraction : IsNormPreservingContraction (P.red (X := X)) :=
  isNormPreservingContraction_mapUltralimit _

@[fun_prop] theorem continuous_red : Continuous (P.red (X := X)) :=
  (LipschitzWith.mk_one P.isNormPreservingContraction.dist_le).continuous

/-- Reduction preserves norms. -/
theorem norm_red (x : X) : ‖P.red x‖ = ‖x‖ := P.isNormPreservingContraction.map_norm x

/-- Reduction does not decrease inner products. -/
theorem inner_le_inner_red (x z : X) :
    ⟪x, z⟫ ≤ ⟪P.red x, P.red z⟫ := P.isNormPreservingContraction.inner_le_inner_map x z

@[simp] theorem red_zero : P.red (0 : X) = 0 := by simpa using P.norm_red (0 : X)

/-- Reduction commutes with nonnegative multiples. -/
theorem red_smul (t : ℝ≥0) (x : X) :
    P.red (t • x) = t • P.red x := P.isNormPreservingContraction.map_smul t x

/-- Reduction commutes with the permutations of the sample space that involve finitely many sites.
-/
theorem red_localPerm (g : LocalPerm) (x : X) : P.red (g • x) = g • P.red x :=
  (P.represents_red (x.represents_out.group_smul g)).unique
    ((P.represents_red x.represents_out).group_smul g) fun _ =>
      X.map_symmetry_smul P (.ofLocalPerm g) _

/-! ### Information points -/

/-- The point of a partition profile reduces to the constant sequence at its point in the model
over the residue field. -/
theorem red_point (u : PartitionProfile) :
    P.red (EntropyCone.point X u) = ofConst _ (EntropyCone.point _ u) :=
  (P.represents_red (.const _)).unique (.const _) fun _ =>
    X.map_filtration P u

/-- **Information points reduce to information points.** For a uniform variable `Z` the reduction
of `𝓘(Z) = info X Z` is the constant sequence at the point `𝓘(Z)` of the model over the residue
field. So the laws of `𝓘` for uniform variables hold after reduction. -/
theorem red_info (hZ : Uniform Z) : P.red (info X Z) = ofConst _ (info _ Z) := by
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  rw [info_eq_point reads, info_eq_point reads, red_point]

/-- For jointly uniform `Z` and `Z'` the reduction of `𝓘(Z, Z')` is the sum of the reductions of
`𝓘(Z)` and `𝓘(Z')`. -/
theorem red_info_pair (joint : Uniform (pair Z Z')) :
    P.red (info X (pair Z Z')) = P.red (info X Z) ∔ P.red (info X Z') := by
  rw [P.red_info joint, P.red_info joint.fst, P.red_info joint.snd, info_pair joint.independent,
    isConeEmbedding_ofConst.map_coneAdd]

/-- The same for a uniform tuple: the reduction of its point is the sum of the reductions of the
points of its members. -/
theorem red_info_tuple {σ : Type} [Fintype σ] {α : σ → Type} {Z : SampleSpace → ∀ i, α i}
    (joint : Uniform Z) : P.red (info X Z) = coneSum .univ fun i => P.red (info X (Z · i)) := by
  simp only [P.red_info (joint.apply _)]
  rw [P.red_info joint, info_tuple joint,
    map_coneSum isConeEmbedding_ofConst.map_zero isConeEmbedding_ofConst.map_coneAdd]

/-- For uniform `Z` the point `𝓘⁻(Z) = oppositeInfo X Z` has `𝓘(Z) ∔ 𝓘⁻(Z) = 0`. The reductions of
these two points are opposite as well, being the same two points over the residue field. -/
theorem isOpposite_red (hZ : Uniform Z) :
    IsOpposite (P.red (info X Z)) (P.red (oppositeInfo X Z)) := by
  rw [P.red_info hZ, oppositeInfo, red_point]
  exact isConeEmbedding_ofConst.isOpposite hZ.isOpposite_oppositeInfo

/-! ### Preserved pairs

They come from opposites. Points `z`, `z'` are *opposite* if `z ∔ z' = 0`, and they *split* `x` if
`⟪x, z⟫ + ⟪x, z'⟫ = 0`. Example: if `W = S ⊕ T`, let `z` have the jump `1` on `S`, `0` on `W / S`,
and `z'` the jump `0` on `T` and `-1` on `W / T`. They are opposite, and they split the flags whose
steps are sums of a subspace of `S` and one of `T`. The last three lemmas let one remove an
independent summand `𝓘(Z)` after reduction, for `Lift.Residue`. -/

/-- The pair `(x, z)` is *preserved*: reduction at `P` does not increase the inner product of `x`
and `z`. As it never decreases it, the two inner products are equal (`PreservesInner.inner_red_eq`).
The picture for two subspaces: the reduction of the intersection is the intersection of the
reductions. Two distinct lines in a plane over `L` that agree modulo `𝔭` are not preserved. -/
def PreservesInner (x z : X) : Prop := ⟪P.red x, P.red z⟫ ≤ ⟪x, z⟫

variable {P}

theorem PreservesInner.symm (h : P.PreservesInner x z) : P.PreservesInner z x := by
  rwa [PreservesInner, inner_comm, inner_comm z]

theorem PreservesInner.inner_red_eq (h : P.PreservesInner x z) : ⟪P.red x, P.red z⟫ = ⟪x, z⟫ :=
  le_antisymm h (P.inner_le_inner_red x z)

/-- The reduction of the sum of a preserved pair is the sum of the reductions. -/
theorem PreservesInner.red_coneAdd (h : P.PreservesInner x z) : P.red (x ∔ z) = P.red x ∔ P.red z :=
  P.isNormPreservingContraction.map_coneAdd_of_inner_le h

/-- Points whose reductions are opposite are opposite. -/
theorem isOpposite_of_red (h : IsOpposite (P.red z) (P.red z')) : IsOpposite z z' := by
  have short : ‖z ∔ z'‖ ^ 2 ≤ ‖P.red z ∔ P.red z'‖ ^ 2 := by
    grw [norm_coneAdd_sq, norm_coneAdd_sq, P.norm_red, P.norm_red, P.inner_le_inner_red]
  simpa [IsOpposite, show P.red z ∔ P.red z' = 0 from h] using short

/-- Let `z` and `z'` have opposite reductions. If they split `x`, that is, `⟪x, z⟫ + ⟪x, z'⟫ = 0`,
the pair `(x, z)` is preserved. -/
theorem preservesInner_of_splits (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) :
    P.PreservesInner x z :=
  calc ⟪P.red x, P.red z⟫ ≤ -⟪P.red x, P.red z'⟫ :=
        le_neg_iff_add_nonpos_right.2 (opposite.inner_add_inner_nonpos _)
    _ ≤ ⟪x, z⟫ := by
        grw [← P.inner_le_inner_red, hx.inner_eq_neg (isOpposite_of_red opposite), neg_neg]

/-- Points with opposite reductions that split `x` do so after reduction. -/
theorem splits_red (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) :
    Splits (P.red z) (P.red z') (P.red x) := by
  refine opposite.splits_of_nonneg ?_
  grw [← P.inner_le_inner_red, ← P.inner_le_inner_red,
    hx.inner_eq_neg (isOpposite_of_red opposite), add_neg_cancel]

/-- **Summands have opposites.** Let `z` and `z'` have opposite reductions and split `x` and `y`. If
the reductions of `x` and `y` add up to that of `z`, then `x` and `y ∔ z'` have opposite reductions.
-/
theorem isOpposite_red_coneAdd (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x)
    (hy : Splits z z' y) (sum : P.red x ∔ P.red y = P.red z) :
    IsOpposite (P.red x) (P.red (y ∔ z')) := by
  rw [(preservesInner_of_splits opposite.symm hy.symm).red_coneAdd]
  exact (splits_red opposite hx).isOpposite_coneAdd opposite (splits_red opposite hy) sum

variable (P) (joint : Uniform (pair Z Z'))
include joint

local notation "o" => oppositeInfo X (pair Z Z')

/-- Let `(Z, Z')` be uniform and `o = 𝓘⁻(Z, Z')`. Reduction keeps the sum of `𝓘(Z')` and `o`. -/
theorem red_info_coneAdd : P.red (info X Z' ∔ o) = P.red (info X Z') ∔ P.red o :=
  (preservesInner_of_splits (P.isOpposite_red joint).symm
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_right Z)).symm).red_coneAdd

/-- Let `(Z, Z')` be uniform and `o = 𝓘⁻(Z, Z')`. Then `𝓘(Z)` and `𝓘(Z') ∔ o` have opposite
reductions. -/
theorem isOpposite_red_info : IsOpposite (P.red (info X Z)) (P.red (info X Z' ∔ o)) :=
  isOpposite_red_coneAdd (P.isOpposite_red joint)
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_left Z'))
    (joint.splits_oppositeInfo (dependsOnVar_info.pair_right Z)) (P.red_info_pair joint).symm

/-- **Adding `𝓘(Z)` can be undone after reduction.** Let the pair `(Z, Z')` of random variables be
uniform (`joint`), and let `o = oppositeInfo X (Z, Z')`, a point with `𝓘(Z, Z') ∔ o = 0`. Let `x` be
fixed by the local permutations that fix `Z'` (`DependsOnVar`) and centered (`IsCentered`), so that
`x` is orthogonal to `𝓘(Z)`. Then the reductions of `x ∔ 𝓘(Z)` and `𝓘(Z') ∔ o` add up to the
reduction of `x`. -/
theorem red_coneAdd_info_coneAdd [IsCentered x] (hx : DependsOnVar x Z') :
    P.red (x ∔ info X Z) ∔ P.red (info X Z' ∔ o) = P.red x := by
  -- The opposite points `𝓘(Z)` and `𝓘(Z') ∔ o` have inner products `≥ 0` with `x`, of sum
  -- `≤ 0`. So they split `x`, also after reduction.
  have opposite := P.isOpposite_red_info (X := X) joint
  have unseen : ⟪x, info X Z⟫ = 0 := joint.independent.symm.inner_eq_zero hx dependsOnVar_info
  have splits : Splits (info X Z) (info X Z' ∔ o) x :=
    (isOpposite_of_red opposite).splits_of_nonneg
      (add_nonneg unseen.ge (hx.inner_info_coneAdd_nonneg joint.snd.dependsOnFinite))
  rw [(preservesInner_of_splits opposite splits).red_coneAdd,
    (splits_red opposite splits).coneAdd_coneAdd_eq_self opposite]

end IsDedekindDomain.HeightOneSpectrum

/-! ### Busemann pairings of weight one -/

namespace CatZeroCone.BusemannPairing

variable {Y : Type*} [CatZeroCone Y] (B : BusemannPairing Y 1) {x x' z : Y}

/-- The pairing is at least the inner product. -/
theorem inner_le_pairing (y x : Y) : ⟪y, x⟫ ≤ B.pair y x := by simpa using B.inner_le y x

/-- **Sums in the second argument.** If `β(z, x) = ⟪z, x⟫`, then
`β(y, x) + ⟪y, z⟫ ≤ β(y, x ∔ z)`. -/
theorem le_pairing_coneAdd_right (y : Y) (exact : B.pair z x ≤ ⟪z, x⟫) :
    B.pair y x + ⟪y, z⟫ ≤ B.pair y (x ∔ z) := by
  simpa [inner_comm z] using
    B.pair_add_inner_le_pair_coneAdd_of_pair_le y (exact.trans_eq (one_mul _).symm)

/-- `x ∼ x'`: the points have the same pairing `β(y, x) = β(y, x')` with every point `y`. For the
pairing of lattices this says that `x` and `x'` move the standard lattice to the same point of the
Bruhat–Tits building, in the limit. -/
def SamePairing (x x' : Y) : Prop := ∀ y, B.pair y x = B.pair y x'

/-- If `‖x‖² + ‖x'‖² ≤ 2 β(x, x')`, then `x ∼ x'`: the difference (twice
`BusemannPairing.defect`) bounds the squared distance of the lattices of `x` and `x'`. -/
theorem samePairing_of_norm_sq_add_le (h : ‖x‖ ^ 2 + ‖x'‖ ^ 2 ≤ 2 * B.pair x x') :
    B.SamePairing x x' :=
  fun y => B.pair_eq_of_defect_nonpos y (sub_nonpos.2 (by linarith))

/-- If each of two points pairs with the other to at least its squared norm, then `x ∼ x'`. -/
theorem samePairing_of_norm_sq_le (h : ‖x‖ ^ 2 ≤ B.pair x x') (h' : ‖x'‖ ^ 2 ≤ B.pair x' x) :
    B.SamePairing x x' := by
  -- By Young's inequality for `β(x', x)` the second point is no longer than the first.
  have short : ‖x'‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [B.pair_le_mul_sq_add_sq x' x]
  exact B.samePairing_of_norm_sq_add_le (by linarith)

namespace SamePairing

variable {B} (h : B.SamePairing x x')
include h

theorem symm : B.SamePairing x' x := fun y => (h y).symm

omit h in
/-- The relation `x ∼ x'` is transitive, in the form that `calc` reads. -/
instance : Trans B.SamePairing B.SamePairing B.SamePairing where
  trans h h' y := (h y).trans (h' y)

/-- If `x ∼ x'` and `z` pairs with both points to the inner product, then `x ∔ z ∼ x' ∔ z`. -/
theorem coneAdd (exact : B.pair z x ≤ ⟪z, x⟫) (exact' : B.pair z x' ≤ ⟪z, x'⟫) :
    B.SamePairing (x ∔ z) (x' ∔ z) := by
  have full {x x'} (h : B.SamePairing x x') (exact : B.pair z x' ≤ ⟪z, x'⟫) :=
    calc ‖x ∔ z‖ ^ 2 = ⟪x ∔ z, x⟫ + ⟪x ∔ z, z⟫ := norm_coneAdd_sq_eq_inner_add_inner x z
      _ ≤ B.pair (x ∔ z) x' + ⟪x ∔ z, z⟫ := by grw [← h (x ∔ z), B.inner_le_pairing]
      _ ≤ B.pair (x ∔ z) (x' ∔ z) := B.le_pairing_coneAdd_right _ exact
  exact B.samePairing_of_norm_sq_le (full h exact') (full h.symm exact)

end SamePairing

end CatZeroCone.BusemannPairing

/-! ### The pairing of lattices -/

namespace IsDedekindDomain.HeightOneSpectrum

/-- **The pairing of lattices** `β(y, x)` at the prime `𝔭 = P`: the rate in `h` at which the degree
of `y` grows, in units of `log N𝔭 / [L : ℚ]`, when the standard lattice `Λ` at `𝔭` is moved along
`h • x`. In these units it is the local term at
`𝔭` of the product formula for heights of points of the cone `X`, and plays a local intersection
number. A filtration `x` with steps `x_a` turns `Λ` into `Λ_x = ∑_a 𝔭 ^ (-a) (x_a ∩ Λ)`. For a
subspace `S` take the length of `S ∩ Λ_x` relative to `S ∩ Λ`, and integrate over the steps `S` of
a second filtration `y`. Do this for `h • x`, divide by `h`, and take the ultralimit along
`h = k!`. Example, in a plane with dimensions not normalized: let `y`, `x` be the indicators of the
lines through `(1, 0)` and `(1, π ^ m)`, with `m / h → c > 0`. The length is `min h m`, so
`β = min 1 c`, between `⟪y, x⟫ = 0` and `⟪ȳ, x̄⟫ = 1`. Always `⟪y, x⟫ ≤ β(y, x) ≤ ⟪ȳ, x̄⟫`, the bar
being reduction modulo `𝔭`. The function obeys the inequalities of `⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫` for a base
point `Ξ`, like a Busemann function on the Bruhat–Tits building (`BusemannPairing`). Its weight is
one because lengths carry no factor `log N𝔭`. -/
def pairing : BusemannPairing X 1 := (X.lattices P).pairing.atScales NNReal.factorial_pos

/-- The pairing is at most the inner product of the reductions. -/
theorem pairing_le_inner_red (y x : X) : P.pairing.pair y x ≤ ⟪P.red y, P.red x⟫ := by
  -- Both sides are limits along the terms `u = y.out k`, `v = x.out k` at the scale `q = k!`.
  -- For the terms the bound holds at `q • v`, and reduction commutes with `q • ·`.
  let Λ := X.lattices P
  let bar (u : X.M.Filtration) := u.map (X.reductionAt P).subspaceHom
  have finite (u v) {q : ℝ≥0} (pos : 0 < q) : Λ.pairing.pair u (q • v) / q ≤ ⟪bar u, bar v⟫ := by
    rw [div_le_iff₀' (mod_cast pos), ← CatZeroCone.inner_smul_right, ← RealFiltration.map_smul]
    exact Λ.pairing_le_inner_reduction _ u (q • v)
  have out (x : X) := x.represents_out
  exact le_of_tendsto_of_tendsto' (Λ.pairing.tendsto_atScales NNReal.factorial_pos (out y) (out x))
    ((P.represents_red (out y)).tendsto_inner (P.represents_red (out x)))
    fun k => finite (y.out k) (x.out k) (NNReal.factorial_pos k)

/-- Local permutations keep the pairing at `P`. -/
theorem _root_.FiltrationCone.pairing_localPerm_smul (g : LocalPerm) (y x : X) :
    P.pairing.pair (g • y) (g • x) = P.pairing.pair y x := by
  -- The lattices are equivariant, so `g` keeps their pairing on terms. It acts on the limit term by
  -- term.
  let Λ := X.lattices P
  have terms (u v : X.M.Filtration) : Λ.pairing.pair (g • u) (g • v) = Λ.pairing.pair u v :=
    Λ.pairing_action (Λ.isEquivariant (.ofLocalPerm g)) u v
  exact FiltrationPairing.atScales_mapUltralimit NNReal.factorial_pos terms y x

/-- A function `β` of two points of `X` is a *local pairing* at `P` if adding `z` to `x` raises
`β(y, x)` by at least `⟪y, z⟫` whenever `(x, z)` is preserved. The two examples are the pairing of
lattices and the inner product `⟪ȳ, x̄⟫` of the reductions. -/
def IsLocalPairing (B : X → X → ℝ) : Prop :=
  ∀ y ⦃x z⦄, P.PreservesInner x z → B y x + ⟪y, z⟫ ≤ B y (x ∔ z)

variable {P} in
/-- On a preserved pair the pairing is at most the inner product, and so equal to it
(`BusemannPairing.inner_le_pairing`). -/
theorem PreservesInner.pairing_le_inner (kept : P.PreservesInner x z) :
    P.pairing.pair z x ≤ ⟪z, x⟫ :=
  (P.pairing_le_inner_red z x).trans kept.symm

/-- The pairing of lattices is a local pairing. -/
theorem isLocalPairing_pairing : P.IsLocalPairing (P.pairing (X := X)).pair :=
  fun y _ _ kept => P.pairing.le_pairing_coneAdd_right y kept.pairing_le_inner

/-- The inner product of the reductions is a local pairing. -/
theorem isLocalPairing_inner_red : P.IsLocalPairing fun y x : X => ⟪P.red y, P.red x⟫ :=
  fun y x z kept => calc ⟪P.red y, P.red x⟫ + ⟪y, z⟫
    _ ≤ ⟪P.red y, P.red x ∔ P.red z⟫ := by grw [P.inner_le_inner_red y z, inner_add_inner_le]
    _ = ⟪P.red y, P.red (x ∔ z)⟫ := by rw [kept.red_coneAdd]

variable {P}

/-- Adding `z` to `x` does not lower `β(y, x)` if `(x, z)` is preserved and `⟪z, y⟫ ≥ 0`. -/
theorem PreservesInner.pairing_le_pairing_coneAdd (kept : P.PreservesInner x z)
    (acute : 0 ≤ ⟪z, y⟫) : P.pairing.pair y x ≤ P.pairing.pair y (x ∔ z) := by
  grw [← P.isLocalPairing_pairing y kept, inner_comm, ← acute, add_zero]

/-- **Adding a point that has an opposite.** Let `β` be a local pairing, let `z` and `z'` have
opposite reductions, and let them split `x` and `y`, that is, `⟪x, z⟫ + ⟪x, z'⟫ = 0` and likewise
for `y`. Then `β(y, x ∔ z) = β(y, x) + ⟪y, z⟫`. -/
theorem IsLocalPairing.apply_coneAdd {B : X → X → ℝ} (hB : P.IsLocalPairing B)
    (opposite : IsOpposite (P.red z) (P.red z')) (hx : Splits z z' x) (hy : Splits z z' y) :
    B y (x ∔ z) = B y x + ⟪y, z⟫ := by
  -- The pairs `(x, z)` and `(x ∔ z, z')` are preserved, and adding `z'` undoes the addition of `z`.
  have line : IsOpposite z z' := isOpposite_of_red opposite
  refine (hB y (preservesInner_of_splits opposite hx)).antisymm' (sub_le_iff_le_add.1 ?_)
  calc B y (x ∔ z) - ⟪y, z⟫ = B y (x ∔ z) + ⟪y, z'⟫ := by rw [hy.inner_eq_neg line, sub_eq_add_neg]
    _ ≤ B y (x ∔ z ∔ z') :=
        hB y (preservesInner_of_splits opposite.symm (hx.coneAdd line (splits_left ..)).symm)
    _ = B y x := by rw [hx.coneAdd_coneAdd_eq_self line]

end IsDedekindDomain.HeightOneSpectrum
