import New.Model.Gaussian.Model.Rotation
import New.ModP.ParabolicBundle.HNFiltration.FullContact
import New.ModP.Family.EntropyCone
import New.ModP.Plane.Superadditivity
import Lib.Analysis.TensorPowerTrick

/-!
# Centered points and self-similar paths

The folder `CenteredPoint` belongs to the mod `p` part of the proof (step 5, *Digits*). It shows
that the filtrations of a Gaussian model over the algebraic closure `K` of `𝔽_p` obey the axioms on
which `ModP.Family` rests (`EntropyCone`). The hard axiom asks for a cone of *centered* filtrations,
which are orthogonal when they depend on independent variables, like random variables of mean zero.
Later files also need it stable under fibres of Harder–Narasimhan (HN) filtrations on `ℙ¹(K)`. Read
`SelfSimilar` (the cone and a scaling law), `CenteredPoint.Main` (the main file: the axioms, and
dilation), `Saturation.HNFamily` (HN fibres of families).

The sample space has an independent uniform symbol at each *site* `n`. A *partition profile* `ξ` is,
up to a local permutation, a choice of real coefficients `ξ_n`, almost all zero. The model gives a
filtration `F(ξ)` of a `K`-space `W` whose subspaces have a real dimension. Filtrations have a norm
and a sum `∔`, and `F(ξ)` plays the Gaussian `∑ ξ_n Y_n` in `L²`. The sites of even and of odd index
are two copies of all sites, and the isometries `ι 0`, `ι 1` move a filtration to these copies. For
`a, b ≥ 0` with `a² + b² = 1` the model also has an isometry `ψ`, the *rotation*, with
`ψ • F(ξ) = ι 0 • F(a ξ) ∔ ι 1 • F(b ξ)` (`Model.Gaussian.Model.Rotation`). A *generated path*
`c ↦ x c` is made from the rays `c ↦ c F(ξ)` by multiples and HN fibres; for example, `x c` is the
fibre at a fourth point for the weights `c F(ξ₀)`, `c F(ξ₁)`, `c F(ξ₂)` at `0`, `1`, `∞`. A
*centered path* is a limit of these, and a centered point is its value at `1`.

Main result (`IsGeneratedPath.isSelfSimilar`, in the second section):
`ψ • x c = ι 0 • x (a c) ∔ ι 1 • x (b c)`, as `c Y` has the law of `a c Y + b c Y'` for an
independent copy `Y'` of a centered Gaussian `Y`. Induct on the construction. Let `x` be the fibre
for paths that obey the law, and `N(c) = ‖x c‖²`. Then `N(a c) + N(b c) ≤ N(c)`, and in the case of
equality fibres add, which is the law for `x`
(`norm_fibre_hnFiltration_sq_superadditive_of_notMem`). Frobenius gives `N(q c) = q² N(c)` for some
power `q > 1` of `p`. A superadditive function `≥ 0` of `c²` with one such exact scaling is
linear, so equality holds. Hence distances are linear in `c`, and each centered point is the value
at `1` of just one centered path.

## Glossary

* HN fibre (`(hnFiltration ν z).fibre s`): put filtrations `z v` as parabolic weights of `O ⊗ W` at
  the marked points `ν v` of `ℙ¹`, and take the fibre at `s` of the HN filtration.
* `IsGeneratedPath`: a path made from the rays `c ↦ c F(ξ)` by multiples and HN fibres. Its values
  are the *generated points*.
* `centeredPoints`: the limits of the values `x 1` of generated paths.
* `IsCenteredPath`: a pointwise limit of generated paths.
* model mod `p`: a Gaussian model over `𝔽̄_p`, scaled so that a fair bit has the squared norm
  `log 2`, its entropy (`GaussianModel.norm_sq_eq`).
* `dilate`: the map `x 1 ↦ x c` along centered paths; it multiplies distances by `c`.
-/

open Filter Topology Function Discrete Discrete.PartitionProfile CatZeroCone
  ParabolicBundle ValuedModule GaussianModel OnePoint
open scoped NNReal RealInnerProductSpace

namespace ModP

/-! ### Generated paths -/

section Generated

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {F : PartitionProfile → X} {x y : ℝ≥0 → X}

variable (F) in
/-- Let `X` be a cone of filtrations of a `K`-space `W`, or of their limits (`WeightCone`), with a
member `F i` for each partition profile `i`; in a Gaussian model these are the `F(ξ)`. Filtrations
`z v` at points `ν v` make `O ⊗ W` a parabolic bundle on `ℙ¹`; the fibre at `s` of its
Harder–Narasimhan filtration is again a member of `X`. A path `x c`, `c ≥ 0`, is generated if one
construction by multiples and such fibres gives `x c` from the `c • F i`, for all `c`.

Fibres need not be homogeneous, so `x c` need not be `c • x 1`: the weights compete with the degrees
of subbundles, which do not scale. For instance, let `K = 𝔽̄_p`. Three distinct lines of `K²` at
three points give the slopes `2, 1` if they have the weight `1`, but `3, 3` if they have the weight
`2` and `p ≠ 2`. -/
inductive IsGeneratedPath : (ℝ≥0 → X) → Prop
  /-- The ray through `F i`. -/
  | ray i : IsGeneratedPath (· • F i)
  /-- A fixed multiple of a generated path. -/
  | smul (b : ℝ≥0) {x} : IsGeneratedPath x → IsGeneratedPath (b • x)
  /-- The fibre at a point for generated weights at other points. -/
  | fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {s} {z : ι → ℝ≥0 → X} :
    s ∉ Set.range ν → (∀ v, IsGeneratedPath (z v)) →
      IsGeneratedPath fun c => (hnFiltration ν (z · c)).fibre s

/-- The sum of two generated paths is generated: it is the fibre at `1` for the two marked points
`0` and `∞`. -/
theorem IsGeneratedPath.coneAdd (hx : IsGeneratedPath F x) (hy : IsGeneratedPath F y) :
    IsGeneratedPath F fun c => x c ∔ y c := by
  let ν : Fin 2 ↪ OnePoint K := ⟨![(0 : K), ∞], by simp⟩
  have off : ↑(1 : K) ∉ Set.range ν := by simp [ν]
  simpa [hnFiltration_fin_two] using fibre off (z := ![x, y]) (by simp [hx, hy])

variable (F) in
/-- The centered points: the limits of the points made from the `F i` by multiples and by fibres of
Harder–Narasimhan filtrations. A sum is such a fibre, so this imitates the closed span of the `F i`.
In a Gaussian model mod `p` those on independent variables are orthogonal (`CenteredPoint.Main`),
like random variables of mean zero. A nonzero constant filtration is not centered: every local
permutation fixes it, and it is not orthogonal to itself. -/
def centeredPoints : Set X := closure ((· 1) '' {x | IsGeneratedPath F x})

/-- For centered weights the fibre at a point other than the marked points is centered. -/
theorem fibre_hnFiltration_mem_centeredPoints_of_notMem {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {s} (off : s ∉ Set.range ν) {z : ι → X} (pure : ∀ v, z v ∈ centeredPoints F) :
    (hnFiltration ν z).fibre s ∈ centeredPoints F := by
  refine map_mem_closure (x := z) ((continuous_hnFiltration ν).fibre s)
    ((mem_closure_pi (I := .univ)).2 fun v _ => pure v) fun w mem => ?_
  choose x hx eq using Set.mem_univ_pi.1 mem
  exact ⟨_, IsGeneratedPath.fibre off hx, by simp only [eq]⟩

/-- The centered points form a closed set that contains the apex `0` and is stable under multiples
and sums. -/
theorem isSubcone_centeredPoints : IsSubcone (centeredPoints F) where
  isClosed := isClosed_closure
  zero_mem := subset_closure ⟨_, .smul 0 (.ray 0), zero_smul ℝ≥0 _⟩
  smul_mem c u hu := map_mem_closure (continuous_const_smul c) hu <|
    Set.forall_mem_image.2 fun _ hx => ⟨_, hx.smul c, rfl⟩
  coneAdd_mem u hu u' hu' := map_mem_closure₂ (by fun_prop) hu hu' <|
    Set.forall_mem_image.2 fun _ hx => Set.forall_mem_image.2 fun _ hy => ⟨_, hx.coneAdd hy, rfl⟩

/-! The rest of this section compares the copy maps with local permutations (`LocalPerm`), the
permutations `g` of the sample space that involve finitely many sites. Such a `g` moves a variable
`Z` to `g • Z = Z ∘ g⁻¹`. Here `a` is `0` or `1`: the `a`-th copy of the site of index `l` has the
index `2 l + a`, and `Z ∘ restrictCopy a` is `Z` read on these sites. The copy maps
`Symmetry.copy a` have no inverse, but on finitely many sites they agree with local permutations:
`relabelOn (indexCopy a) D` is one that carries the finite set `D` of sites to its `a`-th copy. -/

variable [MulAction Symmetry X] {a : Fin 2}

variable (F) in
/-- The monoid `Symmetry` is generated by the local permutations and the rotations, which imitate
`Z ↦ a Z + b Z'` for independent Gaussian variables. The structure says that its action on the cone
`X` respects the construction of paths. Local permutations act on `X` as symmetries. -/
structure IsSymmetryAction : Prop where
  /-- The points `F i` move like their partition profiles. -/
  ray (g : Symmetry) i : g • F i = F (g • i)
  /-- The action commutes with fibres of Harder–Narasimhan filtrations. -/
  fibre (g : Symmetry) {ι} [Fintype ι] (ν : ι ↪ _) (z : ι → X) s :
    g • (hnFiltration ν z).fibre s = (hnFiltration ν (g • z ·)).fibre s

variable [SMulCommClass Symmetry ℝ≥0 X] (acts : IsSymmetryAction F)
include acts

/-- Symmetries keep generated paths, and so does the change of parameter `c ↦ c b`. -/
theorem IsGeneratedPath.map (hx : IsGeneratedPath F x) (g : Symmetry) (b : ℝ≥0) :
    IsGeneratedPath F fun c => g • x (c * b) := by
  induction hx with
  | ray i => simpa only [smul_comm g, acts.ray, mul_comm _ b, mul_smul] using! (ray _).smul b
  | smul a _ ih => simpa only [Pi.smul_apply, smul_comm g] using! ih.smul a
  | fibre off _ ih => simpa only [acts.fibre] using fibre off ih

variable (a) in
/-- The local permutation that carries a large finite set `D` of sites to its `a`-th copy moves a
generated point to its `a`-th copy, as it does so for the finitely many partition profiles in its
construction. -/
theorem IsGeneratedPath.eventually_smul_eq (hx : IsGeneratedPath F x) :
    ∀ᶠ D in atTop, relabelOn (indexCopy a) D • x 1 = Symmetry.copy a • x 1 := by
  -- Both maps are symmetries, so they commute with each step of the construction.
  simp only [← Symmetry.ofLocalPerm_smul]
  induction hx with
  | ray i =>
    -- For large `D` they agree on the partition profile `i`.
    filter_upwards [i.eventually_smul_eq_copy a] with D eq
    rw [one_smul, acts.ray, acts.ray]
    exact congrArg F eq
  | smul b _ ih =>
    filter_upwards [ih] with D eq
    simp only [Pi.smul_apply, smul_comm _ b, eq]
  | fibre _ _ ih =>
    -- For large `D` they agree on all of the finitely many weights.
    filter_upwards [eventually_all.2 ih] with D eq
    simp only [acts.fibre, eq]

variable [IsIsometricSMul Symmetry X] {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}

/-- Let a centered point depend only on a variable `Z` of finitely many sites, that is, be fixed by
the local permutations that fix `Z`. A local permutation that moves `Z` to its `a`-th copy moves the
point to its `a`-th copy. -/
theorem IsSymmetryAction.smul_eq_copy (hZ : DependsOnFinite Z) {g : LocalPerm}
    (hg : g • Z = Z ∘ restrictCopy a) (u) (pure : u ∈ centeredPoints F) (hu : DependsOnVar u Z) :
    g • u = Symmetry.copy a • u := by
  -- The point `g • u` is as far from the copy of a generated point `w` as `u` is from `w`: for
  -- large `D` one isometry takes `u` to `g • u` and `w` to its copy.
  have same : Set.EqOn (fun w => dist (g • u) (Symmetry.copy a • w)) (dist u)
      ((· 1) '' {x | IsGeneratedPath F x}) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨D, eq, hD⟩ :=
      ((hx.eventually_smul_eq a acts).and (hZ.eventually_smul_eq (indexCopy a))).exists
    simp only [← eq, hu.smul_eq_smul (hg.trans hD.symm), ← Symmetry.ofLocalPerm_smul, dist_smul]
  -- By continuity this holds for `w = u`.
  simpa using same.closure (by fun_prop) (by fun_prop) pure

/-- **Independent variables may be moved to the two copies.** For independent `Z`, `Z'` one local
permutation moves the centered points that depend only on `Z` to their first copy, and those that
depend only on `Z'` to their second copy, as it does so for the variables. -/
theorem IsSymmetryAction.exists_smul_eq_copy (indep : Independent Z Z') : ∃ g : LocalPerm,
    (∀ u ∈ centeredPoints F, DependsOnVar u Z → g • u = Symmetry.copy 0 • u) ∧
      ∀ u ∈ centeredPoints F, DependsOnVar u Z' → g • u = Symmetry.copy 1 • u :=
  indep.exists_smul_eq_comp_restrictCopy.imp fun _ =>
    .imp (acts.smul_eq_copy indep.left) (acts.smul_eq_copy indep.right)

/-- **From copies to independent variables.** Let `h y` be the fibre at `s` of the Harder–Narasimhan
filtration for the parabolic weights `y v` at the points `ν v` of `ℙ¹`, and say that `h` adds on
`y`, `y'` if `h (y ∔ y') = h y ∔ h y'`. Let the centered points `z v` depend only on `Z`, and `z' v`
only on an independent `Z'`. If `h` adds after `z` is moved to the sites of even index and `z'` to
those of odd index (`Symmetry.copy`), then it adds on `z`, `z'`. -/
theorem IsSymmetryAction.fibre_hnFiltration_coneAdd {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K} {s}
    (indep : Independent Z Z') {z z' : ι → X}
    (hz : ∀ v, z v ∈ centeredPoints F ∧ DependsOnVar (z v) Z)
    (hz' : ∀ v, z' v ∈ centeredPoints F ∧ DependsOnVar (z' v) Z') :
    letI h (y : ι → X) := (hnFiltration ν y).fibre s
    letI adds (y y' : ι → X) := (h fun v => y v ∔ y' v) = h y ∔ h y'
    adds (Symmetry.copy 0 • z ·) (Symmetry.copy 1 • z' ·) → adds z z' := fun copies => by
  -- A local permutation `g` takes the weights to these copies, and it commutes with fibres and
  -- sums.
  obtain ⟨g, left, right⟩ := acts.exists_smul_eq_copy indep
  -- So the hypothesis says that `h` adds on `g • z`, `g • z'`. Move `g` outside and cancel it.
  simp only [← left _ (hz _).1 (hz _).2, ← right _ (hz' _).1 (hz' _).2] at copies
  refine smul_left_cancel g ?_
  simpa only [← Symmetry.ofLocalPerm_smul, acts.fibre, group_smul_coneAdd] using copies

variable (add : ∀ ξ η, F (ofCoeffs (ξ + η)) = F (ofCoeffs ξ) ∔ F (ofCoeffs η))
include add

/-- **Large blocks split.** Let `F` be additive in the coefficients. The points of the coefficients
`1` and `-1` on a finite set `I` of sites (`block`) are opposite, so they *split* a point `t`
(`Splits`) if their inner products with `t` cancel, as for a vector and its negative in a Hilbert
space. Each centered point is a limit of points that are split for all large `I`, because the values
`x 1` of generated paths are. -/
theorem IsSymmetryAction.centeredPoints_subset_closure_eventually_splits :
    centeredPoints F ⊆
      closure {t | ∀ᶠ I in atTop, Splits (F (block 1 I)) (F (block (-1) I)) t} := by
  refine closure_mono (Set.forall_mem_image.2 fun x hx => ?_)
  induction hx with
  | ray i =>
    -- Let `i = g • ofCoeffs η`. The blocks split `F (ofCoeffs η)`, as `F` is additive. Move all
    -- three points by the isometry `g`; it fixes the blocks if it lives on `I`.
    obtain ⟨g, η, rfl⟩ := i.exists_eq
    filter_upwards [g.eventually_mem_localPermsOn] with I hg
    have moved : Splits (g • F (block 1 I)) (g • F (block (-1) I)) (g • F (ofCoeffs η)) := by
      simpa only [Splits, ← group_smul_coneAdd, inner_group_smul, block_neg] using!
        splits_map_neg (F <| ofCoeffs ·) add η _
    have ray (i) : g • F i = F (g • i) := acts.ray (.ofLocalPerm g) i
    simpa only [ray, smul_block hg, one_smul] using moved
  | smul c _ ih => exact ih.mono fun _ => (·.smul c)
  | @fibre _ _ _ _ z _ _ ih =>
    -- The inner products of the blocks with each weight cancel, and those with the fibre are at
    -- least their sums.
    filter_upwards [eventually_all.2 ih] with I splits
    have opposite : IsOpposite (F (block 1 I)) (F (block (-1) I)) :=
      block_neg I ▸ isOpposite_map_neg (F <| ofCoeffs ·) add _
    refine opposite.splits_of_nonneg ?_
    calc 0 = ∑ v, ⟪z v 1, F (block 1 I)⟫ + ∑ v, ⟪z v 1, F (block (-1) I)⟫ := by
          simp [(splits _).inner_eq_neg opposite]
      _ ≤ _ := by gcongr <;> apply sum_inner_le_inner_fibre_hnFiltration

/-- **Orthogonal copies make an entropy cone.** Let the symmetries act by isometries, compatibly
with the construction of paths (`acts`), and let `F` be additive in the coefficients (`add`).
Suppose that one fair bit has the squared norm `log 2` (`bit`), and that the centered points, the
limits of the values `x 1` of generated paths, are orthogonal on different copies of the sites
(`copies`). Then the axioms of `EntropyCone` hold. Besides the hypotheses they are the following.

* The centered points form a closed subcone, invariant under local permutations, with all `F(ξ)`.
* Each centered point is a limit of points whose inner products with `F` of the coefficients `1` and
  `-1` on a large finite set of sites cancel (`centered_subset_closure`).
* The main one (`inner_eq_zero`): if centered points `u`, `v` depend on independent variables `Z`,
  `Z'`, then `⟪u, v⟫ = 0`. -/
noncomputable abbrev IsSymmetryAction.entropyCone (bit : ‖F (block 1 {(2, 0)})‖ ^ 2 = Real.log 2)
    (copies : ∀ u ∈ centeredPoints F, ∀ v ∈ centeredPoints F,
      ⟪Symmetry.copy 0 • u, Symmetry.copy 1 • v⟫ = 0) : EntropyCone X where
  point := F
  smul_point g := acts.ray (.ofLocalPerm g)
  point_add := add
  norm_point_sq := bit
  centered := centeredPoints F
  isSubcone_centered := isSubcone_centeredPoints
  smul_mem_centered g _ pure := map_mem_closure (continuous_const_smul g) pure <|
    Set.forall_mem_image.2 fun _ hx =>
      ⟨_, hx.map acts (.ofLocalPerm g) 1, by simp [Symmetry.ofLocalPerm_smul]⟩
  point_mem_centered x := subset_closure ⟨_, .ray x, one_smul ..⟩
  centered_subset_closure := acts.centeredPoints_subset_closure_eventually_splits add
  inner_eq_zero h u hu v hv on_Z on_Z' := by
    -- A local permutation takes the two points to different copies.
    obtain ⟨g, left, right⟩ := acts.exists_smul_eq_copy h
    rw [← inner_group_smul g, left u hu on_Z, right v hv on_Z', copies u hu v hv]

end Generated

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {x y : ℝ≥0 → G.M.Filtration}

/-- The symmetries of a Gaussian model respect the construction of paths. They commute with HN
fibres, since they act by maps of the module and the rescaled fibres converge. -/
theorem isSymmetryAction : IsSymmetryAction G.filtration where
  ray := symmetry_smul_filtration
  fibre g _ _ _ z s := .symm <| fibre_hnFiltration_map z s (G.action g)
    (induced := (Ultralimit.ofConst_group_smul · g)) (converges := limitFibre_hnFiltration ..)

/-! ### Self-similarity -/

namespace IsGeneratedPath

variable (hx : IsGeneratedPath G.filtration x)
include hx

-- The copy maps `ι 0`, `ι 1` and the rotation `ψ a` by a point `a` of the unit circle.
local notation "ι" => Symmetry.copy
local notation "ψ" => Symmetry.rotation

local notation "q" n:max => (p : ℝ≥0) ^ Nat.factorial n

/-- Let `x` be a generated path of a Gaussian model mod `p`, and write `q n` for `p ^ n!`. For all
large `n` and all `c ≥ 0`, `x (q n * c) = q n • x c`. -/
theorem eventually_apply_pow_factorial_mul : ∀ᶠ n in atTop, ∀ c, x (q n * c) = q n • x c := by
  -- For large `n` the map `s ↦ s ^ q n` fixes the finitely many points of `ℙ¹(K)` in the
  -- construction of `x`, and pull-back by it multiplies slopes by `q n`.
  induction hx with
  | ray => simp [mul_smul]
  | smul b _ ih => exact ih.mono fun n eq c => by simp [eq, smul_comm b]
  | @fibre _ _ ν s z _ _ ih =>
    filter_upwards [eventually_all.2 ih, eventually_fibre_hnFiltration_inv_smul ν s]
      with n data scaled c
    calc _ = q n • (hnFiltration ν ((q n)⁻¹ • z · (q n * c))).fibre s := by
          rw [scaled, smul_inv_smul₀ (NeZero.ne _)]
      _ = _ := by simp [data, NeZero.ne p]

/-- Let `x` be a generated path of a Gaussian model mod `p`, so that Frobenius scales it exactly
(`eventually_apply_pow_factorial_mul`). If `‖x (a c)‖² + ‖x (b c)‖² ≤ ‖x c‖²` for all `c` and all
`a, b ≥ 0` with `a² + b² = 1`, then `‖x c‖² = c² ‖x 1‖²`. -/
theorem norm_sq_eq_of_le
    (le : ∀ (a : UnitPair) c, ‖x (a 0 * c)‖ ^ 2 + ‖x (a 1 * c)‖ ^ 2 ≤ ‖x c‖ ^ 2) (c : ℝ≥0) :
    ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2 := by
  -- The squared norm `g` is superadditive in `c²`, and homogeneous for the large numbers `q²`.
  let g (v) := ‖x (.sqrt v)‖ ^ 2
  have superadditive (s t) : g s + g t ≤ g (s + t) := by
    obtain ⟨a, left, right⟩ := UnitPair.exists_mul_sqrt_eq s t
    simpa only [left, right] using le a (.sqrt (s + t))
  have homogeneous : ∃ᶠ r in atTop, ∀ v, g (r * v) ≤ r * g v :=
    ((tendsto_pow_atTop two_ne_zero).comp (tendsto_pow_factorial (p := p))).frequently <|
      hx.eventually_apply_pow_factorial_mul.frequently.mono fun n periodic v => by
        simp [g, NNReal.sqrt_mul, periodic, CatZeroCone.norm_smul, mul_pow]
  have linear : g (c ^ 2) = (c ^ 2 :) * g 1 :=
    Real.eq_mul_of_superadditive (fun _ => sq_nonneg _) superadditive homogeneous _
  simpa [g] using linear

/-- A point `u` that has nonnegative inner products with the images of all `F(ξ)` under a symmetry
`g` has a nonnegative inner product with the image of `x c`. -/
theorem inner_nonneg (g : Symmetry) {u} (rays : ∀ i, 0 ≤ ⟪g • G.filtration i, u⟫) (c) :
    0 ≤ ⟪g • x c, u⟫ := by
  induction hx with
  | ray => simp only [← G.filtration_nnreal_smul, rays]
  | smul _ _ ih => grw [Pi.smul_apply, smul_comm, CatZeroCone.inner_smul_left, ← ih, mul_zero]
  | fibre _ _ ih =>
    grw [isSymmetryAction.fibre, ← sum_inner_le_inner_fibre_hnFiltration]
    exact Finset.sum_nonneg fun v _ => ih v

/-- Generated points on different copies have a nonnegative inner product. -/
theorem inner_copy_nonneg (hy : IsGeneratedPath G.filtration y) (c c') :
    0 ≤ ⟪ι 0 • x c, ι 1 • y c'⟫ := by
  refine hx.inner_nonneg _ (fun i => ?_) c
  rw [inner_comm]
  exact hy.inner_nonneg _ (fun j => by rw [inner_comm, inner_copy_filtration]) c'

/-- **Generated paths are self-similar** (`IsSelfSimilar`). For `a, b ≥ 0` with `a² + b² = 1` the
rotation takes `x c` to the sum of the first copy of `x (a c)` and the second copy of `x (b c)`, and
the squared norm of `x c` scales by `c²`. -/
theorem isSelfSimilar : IsSelfSimilar x := by
  induction hx with
  | ray => exact G.isSelfSimilar_ray _
  | smul b _ ih =>
    exact ⟨fun a _ => by simp only [Pi.smul_apply, smul_comm _ b, ih.rotation_smul a, smul_coneAdd],
      fun c => by simp [CatZeroCone.norm_smul, mul_pow, ih.norm_sq_eq c, mul_left_comm]⟩
  | @fibre κ _ ν s z off hz ih =>
  -- Amalgamate the copies `w 0`, `w 1` of the weights. Their fibres are copies of values of the
  -- path `y`, the fibre for their sums is the rotation of `y c`, and the cross terms are `≥ 0`.
  let y (c) := (hnFiltration ν (z · c)).fibre s
  have amalgam (a : UnitPair) (c) :
      letI B := ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2
      B ≤ ‖y c‖ ^ 2 ∧ (‖y c‖ ^ 2 ≤ B → ψ a • y c = ι 0 • y (a 0 * c) ∔ ι 1 • y (a 1 * c)) := by
    let w (j v) := ι j • z v (a j * c)
    have copied (j) : (hnFiltration ν (w j)).fibre s = ι j • y (a j * c) :=
      (isSymmetryAction.fibre ..).symm
    have rotated : (hnFiltration ν fun v => w 0 v ∔ w 1 v).fibre s = ψ a • y c := by
      simp only [w, y, ← (ih _).rotation_smul a, isSymmetryAction.fibre]
    have acute : 0 ≤ ∑ v, ∑ v', ⟪w 0 v, w 1 v'⟫ := by
      grw [← (hz _).inner_copy_nonneg (hz _)]
      simp
    -- The bound in the amalgamation is `B` plus twice the cross terms.
    obtain ⟨le, additive⟩ := norm_fibre_hnFiltration_sq_superadditive_of_notMem (w 0) (w 1) off
    simp only [copied, rotated, norm_group_smul] at le additive
    exact ⟨by linarith, fun tight => additive (.inl (by linarith))⟩
  -- So the squared norm is linear in `c²`, the inequality is an equality, and the fibres add.
  have linear : ∀ c : ℝ≥0, ‖y c‖ ^ 2 = c ^ 2 * ‖y 1‖ ^ 2 :=
    (fibre off hz).norm_sq_eq_of_le (amalgam · · |>.1)
  refine ⟨fun a c => ?_, linear⟩
  have coe_unit : (a 0 : ℝ) ^ 2 + a 1 ^ 2 = 1 := mod_cast a.sq_add_sq
  have tight : ‖y c‖ ^ 2 = ‖y (a 0 * c)‖ ^ 2 + ‖y (a 1 * c)‖ ^ 2 := by
    simp [linear (_ * c), linear c, mul_pow, ← add_mul, coe_unit]
  exact (amalgam a c).2 tight.le

end IsGeneratedPath

/-! ### Centered paths -/

variable (x) in
/-- A centered path is a pointwise limit of the paths that the Gaussian filtrations `F(ξ)` generate
(`IsGeneratedPath`). Each centered point is the value `x 1` of exactly one, so `x 1 ↦ x c` is a map
of the centered points, the dilation (`CenteredFamily.dilate`). -/
def IsCenteredPath : Prop := x ∈ closure {x | IsGeneratedPath G.filtration x}

namespace IsCenteredPath

variable (hx : IsCenteredPath x) (hy : IsCenteredPath y)
include hx

theorem nnreal_smul (b : ℝ≥0) : IsCenteredPath (b • x) :=
  map_mem_closure (continuous_const_smul b) hx fun _ => .smul b

/-- A path stays centered after a local permutation `g` and the change of parameter `c ↦ c b`. -/
theorem smul_comp (g : LocalPerm) (b : ℝ≥0) : IsCenteredPath fun c => g • x (c * b) :=
  map_mem_closure (f := fun x c => g • x (c * b)) (by fun_prop) hx
    fun _ => (·.map isSymmetryAction (.ofLocalPerm g) b)

omit hx in
/-- If the weights `z v c` at the marked points `ν v` are centered paths in `c`, so is the fibre of
their Harder–Narasimhan filtration at another point `s` of `ℙ¹(K)`. -/
theorem fibre {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint 𝔽̄_[p]} {s} {z : ι → ℝ≥0 → G.M.Filtration}
    (off : s ∉ Set.range ν) (hz : ∀ v, IsCenteredPath (z v)) :
    IsCenteredPath fun c => (hnFiltration ν (z · c)).fibre s :=
  map_mem_closure (f := fun z c => (hnFiltration ν (z · c)).fibre s) (by fun_prop)
    (mem_closure_pi.2 fun v _ => hz v) fun _ mem =>
      IsGeneratedPath.fibre off (Set.mem_univ_pi.1 mem)

include hy

theorem coneAdd : IsCenteredPath fun c => x c ∔ y c :=
  map_mem_closure₂ (f := fun x y c => x c ∔ y c) (by fun_prop) hx hy fun _ hx _ => hx.coneAdd

omit hy in
/-- Along a centered path the squared norm scales by `c²`, as it does along a generated path. -/
theorem norm_sq_eq (c : ℝ≥0) : ‖x c‖ ^ 2 = c ^ 2 * ‖x 1‖ ^ 2 :=
  have generated (x) (hx : IsGeneratedPath G.filtration x) := hx.isSelfSimilar.norm_sq_eq c
  Set.EqOn.closure (s := {x | IsGeneratedPath _ x}) generated (by fun_prop) (by fun_prop) hx

/-- **Scaling.** Between two centered paths, inner products scale by `c²`, as do the squared norms
of `x c`, `y c` and `x c ∔ y c`. -/
theorem inner_eq (c : ℝ≥0) : ⟪x c, y c⟫ = c ^ 2 * ⟪x 1, y 1⟫ := by
  have sum : ‖x c ∔ y c‖ ^ 2 = c ^ 2 * ‖x 1 ∔ y 1‖ ^ 2 := (hx.coneAdd hy).norm_sq_eq c
  rw [norm_coneAdd_sq, norm_coneAdd_sq, hx.norm_sq_eq, hy.norm_sq_eq] at sum
  linarith

/-- Between two centered paths, distances scale by `c`. -/
theorem dist_eq (c : ℝ≥0) : dist (x c) (y c) = c * dist (x 1) (y 1) := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow, dist_sq_eq, dist_sq_eq, hx.norm_sq_eq,
    hy.norm_sq_eq, hx.inner_eq hy]
  ring

/-- A centered path is determined by its value at `1`. -/
theorem eq_of_apply_one_eq (h : x 1 = y 1) (c : ℝ≥0) : x c = y c := by
  simpa [h] using hx.dist_eq hy c

end IsCenteredPath

/-- The centered points are the values at `1` of the centered paths. -/
theorem mem_centeredPoints_iff {u} :
    u ∈ centeredPoints G.filtration ↔ ∃ x, IsCenteredPath x ∧ x 1 = u := by
  refine ⟨fun pure => ?_, fun ⟨x, hx, eq⟩ => eq ▸ mem_closure_image (continuousAt_apply ..) hx⟩
  -- Paths that converge at `1` converge everywhere.
  obtain ⟨_, values, lim⟩ := mem_closure_iff_seq_limit.1 pure
  choose x hx eq using values
  have cauchy (c) : CauchySeq (x · c) := by
    simpa [cauchySeq_iff_tendsto_dist_atTop_0, eq,
      IsCenteredPath.dist_eq (subset_closure (hx _)) (subset_closure (hx _)) c] using
      (cauchySeq_iff_tendsto_dist_atTop_0.1 lim.cauchySeq).const_mul (c : ℝ)
  choose y hy using fun c => cauchySeq_tendsto_of_complete (cauchy c)
  exact ⟨y, mem_closure_of_tendsto (tendsto_pi_nhds.2 hy) (.of_forall hx),
    tendsto_nhds_unique (hy 1) (funext eq ▸ lim)⟩

end ModP

