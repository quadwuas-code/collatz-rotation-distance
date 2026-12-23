import New.Model.Gaussian.Profile.Copies
import Lib.CatZero.Opposite
import Lib.CatZero.Ultralimit

/-!
# Conditional projections in a CAT(0) cone

This file sets up an analogue of conditional expectation, the tool by which step 5 (digits modulo
`p`, hence the namespace `ModP`) and the later steps condition filtrations on random variables. No
prime and no Gaussian model occur in it, and no result of step 3 uses it, so it can wait until step
5. In use `X` is a cone of filtrations of a model.

The sample space is a product of rings `ZMod q`, one at each site, with the uniform measure. Local
permutations (`LocalPerm`) involve only finitely many sites. They act, by isometries that commute
with scaling, on a CAT(0) cone `X` (`CatZeroCone`): `‖x‖` is the distance to the apex, `⟪x, y⟫` is
given by the law of cosines, and `x ∔ y` is twice the midpoint. Examples are a Hilbert space and
three rays glued at `0`. Only `⟪x, y⟫ + ⟪x, z⟫ ≤ ⟪x, y ∔ z⟫` holds, so some identities of `L²`
become inequalities. A point depends only on a variable `Z` (`DependsOnVar`) if the local
permutations that fix `Z` fix it, and `P_Z = condProj Z` is the nearest-point projection onto such
points, a closed convex set (Bridson–Haefliger II.2.4). Example: in `L²` of the sample space, for
bits `a`, `b` at two sites and `Z = a`, it takes `f(a, b)` to `𝔼[f | a] = (f(a, 0) + f(a, 1)) / 2`.

Main results. Independent variables are averaged out (`condProj_eq_of_independent`). The Efron–Stein
inequality `d(y, P_E y)² ≤ ∑ d(y, pᵢ)²` (`dist_condProj_sq_le_sum`) imitates
`Var f ≤ ∑ 𝔼 (f - fᵢ)²`; `ModP.norm_info_sq` uses it to bound squared norms by entropies.

Notation for random variables (`Lib.Probability`): `g • Z = Z ∘ g⁻¹`; `pair Z Z'` is the joint
variable; `pattern I` restricts an outcome to the finite set `I` of sites. `DependsOnFinite Z`: `Z`
depends on finitely many sites. `Uniform E`: moreover it takes all values with equal probability.
`Independent Z Z'`: they are functions of the two members of a uniform pair, so both are local. The
letter `E` is a variable, and `𝔼` is expectation.
-/

open Function Filter Topology Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [MulAction LocalPerm X] {α β γ : Type} {I J : Finset Site}

/-- The point `y` depends only on the random variable `Z`: it is fixed by every local permutation
that leaves `Z` unchanged. This imitates measurability with respect to `Z`, as for the action on
`L²` of the sample space. -/
def DependsOnVar (y : X) (Z : SampleSpace → α) : Prop := ∀ g : LocalPerm, g • Z = Z → g • y = y

/-- The point `y` is finitely supported: for some finite set `I` of sites it is fixed by every
local permutation that leaves unchanged the restriction `pattern I` of an outcome to `I`. This
imitates a cylinder function. -/
def IsFinitelySupported (y : X) : Prop := ∃ I, DependsOnVar y (pattern I)

/-! ### Fixed points -/

section Fixed

omit [CatZeroCone X]

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {y : X} {g : LocalPerm}

/-- If `Z` is a function of `Z'`, a point that depends only on `Z` depends only on `Z'`. -/
theorem DependsOnVar.mono (h : DependsOnVar y Z) (hZ : Z.FactorsThrough Z') : DependsOnVar y Z' :=
  fun g hg => h g (smul_eq_self_of_factorsThrough hZ hg)

/-- A point that depends only on `Z` depends only on the pair `(Z, Z')`. -/
theorem DependsOnVar.pair_left (h : DependsOnVar y Z) (Z' : SampleSpace → β) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_left Z Z')

/-- A point that depends only on `Z'` depends only on the pair `(Z, Z')`. -/
theorem DependsOnVar.pair_right (h : DependsOnVar y Z') (Z : SampleSpace → α) :
    DependsOnVar y (pair Z Z') :=
  h.mono (factorsThrough_pair_right Z Z')

/-- If `y` depends only on `Z` and two local permutations move `Z` to the same variable, they move
`y` to the same point. -/
theorem DependsOnVar.smul_eq_smul (h : DependsOnVar y Z) {g' : LocalPerm}
    (hg : g • Z = g' • Z) : g • y = g' • y := by
  have fixes : (g'⁻¹ * g) • Z = Z := by rw [mul_smul, hg, inv_smul_smul]
  rw [← inv_smul_eq_iff, ← mul_smul, h _ fixes]

/-- If `y` depends only on `Z`, then `g • y` depends only on the moved variable `Z ∘ g⁻¹`. -/
theorem DependsOnVar.smul (h : DependsOnVar y Z) (g : LocalPerm) :
    DependsOnVar (g • y) (g • Z) := fun k hk =>
  (mul_smul k g y).symm.trans (h.smul_eq_smul hk)

/-- An equivariant map takes points that depend only on `Z` to points that depend only on `Z`. -/
theorem DependsOnVar.map {X' : Type*} [MulAction LocalPerm X'] {f : X → X'} (h : DependsOnVar y Z)
    (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x) : DependsOnVar (f y) Z :=
  fun g hg => by rw [← hsmul, h g hg]

/-- A point that depends only on a variable of finitely many sites is finitely supported. -/
theorem DependsOnVar.isFinitelySupported (h : DependsOnVar y Z) (hZ : DependsOnFinite Z) :
    IsFinitelySupported y := by
  obtain ⟨I, hI⟩ := hZ
  exact ⟨I, h.mono hI⟩

end Fixed

variable [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X]
  {Z : SampleSpace → α} {Z' : SampleSpace → β} {x y u : X} {g : LocalPerm}

/-! ### The points that depend on one variable form a closed subcone -/

/-- The points that depend only on `Z` form a subcone: the set is closed, contains the apex and is
stable under nonnegative multiples and `∔`. -/
theorem isSubcone_dependsOnVar (Z : SampleSpace → α) : IsSubcone {y : X | DependsOnVar y Z} where
  isClosed := by
    simp only [DependsOnVar, Set.ofPred_forall]
    exact isClosed_iInter fun g => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id
  zero_mem g _ := group_smul_zero g
  smul_mem a x hx g hg := by rw [smul_comm, hx g hg]
  coneAdd_mem x hx y hy g hg := by rw [group_smul_coneAdd, hx g hg, hy g hg]

theorem DependsOnVar.zero (Z : SampleSpace → α) : DependsOnVar (0 : X) Z :=
  (isSubcone_dependsOnVar _).zero_mem

theorem DependsOnVar.nnreal_smul (h : DependsOnVar x Z) (c : ℝ≥0) : DependsOnVar (c • x) Z :=
  (isSubcone_dependsOnVar _).smul_mem c x h

theorem DependsOnVar.coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    DependsOnVar (x ∔ y) Z :=
  (isSubcone_dependsOnVar _).coneAdd_mem x hx y hy

/-! ### Projections -/

variable (Z u)

/-- The points that depend only on `Z` form a CAT(0) cone. -/
instance : CatZeroCone {y : X // DependsOnVar y Z} := (isSubcone_dependsOnVar Z).catZeroCone

/-- The inclusion of the points that depend only on `Z` preserves inner products, hence distances,
multiples and sums (`IsConeEmbedding`). -/
theorem isConeEmbedding_val : IsConeEmbedding (Subtype.val : {y // DependsOnVar y Z} → X) :=
  ⟨fun _ _ => rfl⟩

/-- The conditional projection `P_Z u` given `Z`: the point nearest to `u` among those that depend
only on `Z`. It imitates the conditional expectation `𝔼[u | Z]`, the orthogonal projection in
`L²`. -/
noncomputable def condProj : X := (isConeEmbedding_val Z).nearest u

/-- The conditional projection given `Z` depends only on `Z`. -/
theorem dependsOnVar_condProj : DependsOnVar (condProj Z u) Z :=
  ((isConeEmbedding_val Z).nearest u).2

/-- `⟪u, P_Z u⟫ = ‖P_Z u‖²`, as for an orthogonal projection. -/
theorem inner_condProj_self : ⟪u, condProj Z u⟫ = ‖condProj Z u‖ ^ 2 :=
  (isConeEmbedding_val Z).inner_apply_nearest u

/-- The conditional projection does not increase distances. -/
theorem dist_condProj_condProj_le (u' : X) : dist (condProj Z u) (condProj Z u') ≤ dist u u' :=
  (isConeEmbedding_val Z).dist_nearest_le u u'

theorem lipschitzWith_condProj : LipschitzWith 1 (condProj Z : X → X) :=
  .mk_one (dist_condProj_condProj_le Z)

variable {Z u}

namespace DependsOnVar

variable (h : DependsOnVar y Z)
include h

/-- The conditional projection given `Z` fixes the points that depend only on `Z`. -/
theorem condProj_eq_self : condProj Z y = y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_apply ⟨y, h⟩)

/-- If `y` depends only on `Z`, projecting `u` given `Z` does not decrease its inner product with
`y`. In a Hilbert space the two are equal. -/
theorem inner_le_inner_condProj (u : X) : ⟪u, y⟫ ≤ ⟪condProj Z u, y⟫ :=
  (isConeEmbedding_val Z).inner_le_inner_nearest u ⟨y, h⟩

/-- Pythagoras' inequality: if `y` depends only on `Z`, the angle at `P_Z u` between `u` and `y` is
at least a right angle. -/
theorem dist_condProj_sq_add_le (u : X) :
    dist u (condProj Z u) ^ 2 + dist (condProj Z u) y ^ 2 ≤ dist u y ^ 2 :=
  (isConeEmbedding_val Z).dist_sq_add_le u ⟨y, h⟩

/-- The projection of `u` given `Z` is as near to `u` as any point that depends only on `Z`. -/
theorem dist_condProj_le (u : X) : dist u (condProj Z u) ≤ dist u y :=
  (isConeEmbedding_val Z).dist_apply_nearest_le u ⟨y, h⟩

/-- A point that depends only on `Z` and is as near to `u` as the projection is the projection. -/
theorem eq_condProj_of_dist_le (near : dist u y ≤ dist u (condProj Z u)) : y = condProj Z u :=
  congrArg Subtype.val ((isConeEmbedding_val Z).eq_nearest_of_dist_le (y := ⟨y, h⟩) near)

/-- Let `y` depend only on `Z`. If projecting `u` given `Z` does not increase its inner product with
`y`, then `P_Z (u ∔ y) = P_Z u ∔ y`, as `𝔼[u + y | Z] = 𝔼[u | Z] + y`. -/
theorem condProj_coneAdd (le : ⟪y, condProj Z u⟫ ≤ ⟪y, u⟫) :
    condProj Z (u ∔ y) = condProj Z u ∔ y :=
  congrArg Subtype.val ((isConeEmbedding_val Z).nearest_coneAdd (y := ⟨y, h⟩) le)

/-- A point `y` passes through the projection if `⟪y, ·⟫` has a negative `⟪y', ·⟫` and both points
depend only on `Z`. An example is a constant `c` with `-c`. -/
theorem condProj_coneAdd_of_inner_eq_neg {y'} (h' : DependsOnVar y' Z)
    (neg : ∀ w, ⟪w, y'⟫ = -⟪w, y⟫) : condProj Z (u ∔ y) = condProj Z u ∔ y :=
  h.condProj_coneAdd <| by simpa [neg, inner_comm y] using h'.inner_le_inner_condProj u

end DependsOnVar

/-- Equivariance: `g` takes the projection of `u` given `Z` to the projection of `g • u` given
`Z ∘ g⁻¹`, as it maps the points on `Z` onto those on `Z ∘ g⁻¹`. -/
theorem smul_condProj (g : LocalPerm) (Z : SampleSpace → α) (u : X) :
    g • condProj Z u = condProj (g • Z) (g • u) := by
  -- `g • P_Z u` depends only on `g • Z`. It is as near to `g • u` as the projection `w`, since
  -- `P_Z u` is as near to `u` as `g⁻¹ • w`.
  refine ((dependsOnVar_condProj Z u).smul g).eq_condProj_of_dist_le ?_
  set w := condProj (g • Z) (g • u)
  have back : DependsOnVar (g⁻¹ • w) Z := by
    simpa using (dependsOnVar_condProj (g • Z) _).smul g⁻¹
  rw [← smul_inv_smul g w, dist_smul, dist_smul]
  exact back.dist_condProj_le u

attribute [irreducible] condProj

/-- The projection of `u` given `Z` is the only point `y` depending only on `Z` with `‖y‖² ≤ ⟪u, y⟫`
and `⟪u, w⟫ ≤ ⟪y, w⟫` for all `w` that depend only on `Z`. These three conditions are the fields of
`IsGradientOn`. -/
theorem condProj_eq_of_isGradientOn
    (h : IsGradientOn {w | DependsOnVar w Z} (⟪u, ·⟫) y) : condProj Z u = y :=
  h.unique ⟨dependsOnVar_condProj Z u, fun _ hw => DependsOnVar.inner_le_inner_condProj hw u,
    (inner_condProj_self Z u).ge⟩

/-- Projections to nested convex sets need not compose. They do if the result `y` has
`‖y‖² ≤ ⟪u, y⟫`: for a function `Z` of `Z'`, neither projection lowers the inner product with a
point on `Z`. This imitates the tower law `𝔼[𝔼[u | Z'] | Z] = 𝔼[u | Z]`. -/
theorem condProj_eq_of_condProj_condProj_eq (hZ : Z.FactorsThrough Z')
    (twice : condProj Z (condProj Z' u) = y) (full : ‖y‖ ^ 2 ≤ ⟪u, y⟫) : condProj Z u = y := by
  subst twice
  refine condProj_eq_of_isGradientOn
    ⟨dependsOnVar_condProj Z _, fun w (hw : DependsOnVar w Z) => ?_, full⟩
  exact ((hw.mono hZ).inner_le_inner_condProj u).trans (hw.inner_le_inner_condProj _)

/-- If `g` leaves `Z` unchanged, `u` and `g • u` have the same projection given `Z`. -/
theorem condProj_smul (hg : g • Z = Z) (u : X) : condProj Z (g • u) = condProj Z u := by
  rw [← dependsOnVar_condProj Z u g hg, smul_condProj, hg]

/-! ### Invariant convex sets -/

/-- A closed convex set that the stabilizer of `Z` keeps contains, with a point, its projection
given `Z`, as in the mean ergodic theorem of Alaoglu and Birkhoff for Hilbert spaces. -/
theorem condProj_mem {K : Set X} (convex : IsConvex K) (closed : IsClosed K)
    (stable : ∀ g : LocalPerm, g • Z = Z → ∀ w ∈ K, g • w ∈ K) (hy : y ∈ K) :
    condProj Z y ∈ K := by
  -- The point `q` of `K` nearest to the projection `p` is fixed too, as its translates are as near.
  set p := condProj Z y
  obtain ⟨q, mem, nearest⟩ := convex.exists_nearest closed ⟨y, hy⟩ p
  have on_Z : DependsOnVar q Z := fun g hg => by
    have same : dist p (g • q) = dist p q := by
      rw [← dist_smul g p q, dependsOnVar_condProj Z y g hg]
    simpa [same, eq_comm] using nearest _ (stable g hg q mem)
  -- It is no farther from `y` than `p` is, so it is `p`.
  have nearer : dist q y ≤ dist p y :=
    le_of_sq_le_sq (by linarith [nearest y hy, sq_nonneg (dist p q)]) dist_nonneg
  have same : q = p := on_Z.eq_condProj_of_dist_le (by simpa only [dist_comm y] using nearer)
  rwa [← same]

/-! ### Equivariant embeddings -/

section Embedding

variable {X' : Type*} [CatZeroCone X'] [MulAction LocalPerm X'] [IsIsometricSMul LocalPerm X']
  {f : X → X'} (hf : IsConeEmbedding f) (hsmul : ∀ (g : LocalPerm) x, f (g • x) = g • f x)
include hsmul

omit [IsIsometricSMul LocalPerm X] [SMulCommClass LocalPerm ℝ≥0 X] in
/-- Let `f` be an equivariant embedding of CAT(0) cones. If `p` depends only on `Z`, so does the
point whose image is nearest to `p`, as the nearest-point map is equivariant too. -/
theorem DependsOnVar.nearest {p : X'} (hp : DependsOnVar p Z) : DependsOnVar (hf.nearest p) Z :=
  hp.map fun g p => hf.nearest_map p hf (isometry_smul _ g) (MulAction.surjective g) (hsmul g)

end Embedding

/-! ### Conditioning and independent variables -/

section Independent

variable {E : SampleSpace → γ}

variable (h : Independent Z' Z) (hEZ : E.FactorsThrough Z)
include h hEZ

open Ultralimit in
/-- **Lower bounds for far translates pass to the projection.** Let `Z'` be independent of `Z`, `E`
a function of `Z`, and let `u` depend only on `(E, Z')`. Suppose that `c ≤ ⟪σ • u, y⟫` for all local
permutations `σ` that fix `Z` and move `Z'` to a finite set of sites off `I`. Then `c ≤ ⟪P_E u, y⟫`.
The picture in `L²`: if `u = φ(E, Z')` and `Z'` is replaced by copies on ever more distant sites,
the translates tend weakly to `𝔼[u | E]`. -/
theorem DependsOnVar.le_inner_condProj (hu : DependsOnVar u (pair E Z')) {c : ℝ} (I)
    (far : ∀ σ : LocalPerm, σ • Z = Z → ∀ J, Disjoint I J →
      (σ • Z').FactorsThrough (pattern J) → c ≤ ⟪σ • u, y⟫) : c ≤ ⟪condProj E u, y⟫ := by
  -- Let `σ A` fix `Z` and move `Z'` to sites `J A` off the finite set `A`. In an ultrapower the
  -- translates `σ A • u` have a limit `v`, which depends on `E` only.
  choose σ fixes J apart off using h.symm.exists_fixing_factorsThrough
  have keeps (A) : σ A • E = E := smul_eq_self_of_factorsThrough hEZ (fixes A)
  have late {g : LocalPerm} (hg : g • E = E) : ∀ᶠ A in atTop, g • σ A • u = σ A • u := by
    filter_upwards [g.eventually_mem_localPermsOn] with A mem
    rw [← keeps A] at hg
    exact hu.smul (σ A) g (congrArg₂ pair hg (smul_eq_self_of_disjoint (off A) (apart A) mem))
  let 𝒰 : Ultrafilter (Finset Site) := .of atTop
  let v := ofFamily 𝒰 (σ · • u)
  have limit : Represents (σ · • u) v :=
    ⟨isBoundedUnder_of ⟨‖u‖, by simp [norm_group_smul]⟩, rfl⟩
  have limit_on_E : DependsOnVar v E := fun g hg =>
    ((limit.group_smul g).congr (Ultrafilter.of_le _ (late hg))).ofFamily_eq.symm
  have same {w} (hw : DependsOnVar w E) : dist u w = dist v (ofConst 𝒰 w) := by
    have stages (A) : dist (σ A • u) w = dist u w := by
      rw [← dist_smul (σ A) u, hw _ (keeps A)]
    simpa [stages] using limit.tendsto_dist (.const w)
  -- So does the point `q` nearest to `v`. It is nearest to `u` among the points on `E`.
  have j := isConeEmbedding_ofConst (𝒰 := 𝒰) (Z := X)
  have on_E : DependsOnVar (j.nearest v) E := limit_on_E.nearest j fun _ _ => ofConst_group_smul ..
  have projection : j.nearest v = condProj E u := on_E.eq_condProj_of_dist_le <| by
    grw [same on_E, same (dependsOnVar_condProj E u), j.dist_apply_nearest_le]
  have bound : ∀ᶠ A in atTop, c ≤ ⟪σ A • u, y⟫ := (eventually_ge_atTop I).mono fun A le =>
    far _ (fixes A) _ ((apart A).mono_left le) (off A)
  calc c ≤ ⟪v, ofConst 𝒰 y⟫ :=
        ge_of_tendsto (limit.tendsto_inner (.const y)) (Ultrafilter.of_le _ bound)
    _ ≤ _ := projection ▸ j.inner_le_inner_nearest v y

/-- Let `Z'` be independent of `Z` and `E` a function of `Z`. If `u` depends only on `(E, Z')` and
`y` only on `Z`, then `⟪u, y⟫` is at most the inner product of `y` with the projection of `u` given
`E`. -/
theorem DependsOnVar.inner_le_of_independent (hu : DependsOnVar u (pair E Z'))
    (hy : DependsOnVar y Z) :
    ⟪u, y⟫ ≤ ⟪condProj E u, y⟫ :=
  hu.le_inner_condProj h hEZ ∅ fun σ fixes _ _ _ => by
    rw [← inner_group_smul σ, hy σ fixes]

/-- **Independent variables are averaged out.** Let `Z'` be independent of `Z` and `E` a function of
`Z`. If `u` depends only on `(E, Z')`, its projections given `Z` and given `E` are equal. -/
theorem condProj_eq_of_independent (hu : DependsOnVar u (pair E Z')) :
    condProj Z u = condProj E u :=
  condProj_eq_of_isGradientOn
    ⟨(dependsOnVar_condProj E u).mono hEZ, fun _ => hu.inner_le_of_independent h hEZ,
      (inner_condProj_self ..).ge⟩

/-- The Efron–Stein inequality for two variables. Let `Z'` be independent of `Z` and `E` a function
of `Z`. If `p` depends only on `Z` and `q` only on `(E, Z')`, then
`d(y, P_E y)² ≤ d(y, p)² + d(y, q)²`. -/
theorem dist_condProj_sq_le_add {p q : X} (hp : DependsOnVar p Z)
    (hq : DependsOnVar q (pair E Z')) :
    dist y (condProj E y) ^ 2 ≤ dist y p ^ 2 + dist y q ^ 2 := by
  -- The point `r = P_E q` on `E` is near enough to `y`. In the quadrilateral `y p r q` the
  -- diagonals are bounded by the sides, and the two sides at `r` are bounded by the diagonal `q p`.
  let r := condProj E q
  have diagonals : dist y r ^ 2 + dist q p ^ 2 ≤
      dist y p ^ 2 + dist y q ^ 2 + (dist q r ^ 2 + dist r p ^ 2) := by
    have sums := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add y r p q)
    simp only [inner_def, dist_comm p, dist_comm r q] at sums
    linarith
  have pythagoras : dist q r ^ 2 + dist r p ^ 2 ≤ dist q p ^ 2 := by
    -- The point `r` is also the projection of `q` given `Z`, on which `p` depends.
    simpa only [condProj_eq_of_independent h hEZ hq] using hp.dist_condProj_sq_add_le q
  calc _ ≤ dist y r ^ 2 := by grw [(dependsOnVar_condProj E q).dist_condProj_le y]
    _ ≤ _ := by linarith [diagonals, pythagoras]

/-- Let `Z'` be independent of `Z` and `E` a function of `Z`. If `y` depends only on `Z`, its
projections given `(E, Z')` and given `E` are equal: by the case `p = y` of the last inequality, no
point on `(E, Z')` is nearer to `y` than `P_E y`. -/
theorem condProj_pair_eq_of_independent (hy : DependsOnVar y Z) :
    condProj (pair E Z') y = condProj E y := by
  have near : dist y (condProj E y) ≤ dist y (condProj (pair E Z') y) := by
    simpa [sq_le_sq₀] using dist_condProj_sq_le_add (y := y) h hEZ hy (dependsOnVar_condProj _ y)
  exact (((dependsOnVar_condProj E y).pair_left Z').eq_condProj_of_dist_le near).symm

end Independent

/-! ### The Efron–Stein inequality -/

/-- **The Efron–Stein inequality.** Let `E` and the coordinates `Rᵢ` of `R` be independent uniform
variables (the pair is uniform), and let the point `y` depend only on them. If `p i` depends only on
`E` and the `Rⱼ` with `j ≠ i`, then `d(y, P_E y)² ≤ ∑ d(y, p i)²`. In `L²` and for trivial `E` this
is the classical bound `Var f ≤ ∑ 𝔼 (f - fᵢ)²`, for a function `f` of the `Rᵢ` and functions `fᵢ`
that do not depend on `Rᵢ`. -/
theorem dist_condProj_sq_le_sum {ι : Type} [Fintype ι] {β : ι → Type} {E : SampleSpace → γ}
    {R : SampleSpace → ∀ i, β i} (h : Uniform (pair E R)) {y : X} {p : ι → X}
    (hy : DependsOnVar y (pair E R))
    (hp : ∀ i, DependsOnVar (p i) (pair E fun ω (j : {j // j ≠ i}) => R ω j)) :
    dist y (condProj E y) ^ 2 ≤ ∑ i, dist y (p i) ^ 2 := by
  -- Forget the `Rᵢ` one after the other. Let `W s` consist of `E` and the `Rⱼ` with `j ∉ s`.
  classical
  let W (s : Finset ι) := pair E fun ω (j : {j // j ∉ s}) => R ω j
  have forget (s : Finset ι) : dist y (condProj (W s) y) ^ 2 ≤ ∑ i ∈ s, dist y (p i) ^ 2 := by
    induction s using Finset.induction with
    | empty =>
      rw [(hy.mono (by simp +contextual [FactorsThrough, funext_iff, W])).condProj_eq_self]
      simp
    | insert i s hi ih =>
      -- The variables other than `Rᵢ` are independent of `Rᵢ`.
      have apart : Independent (R · i) (pair E fun ω (j : {j // j ≠ i}) => R ω j) :=
        (h.snd.splitAt i).independent_pair (h.independent.symm.comp_left (Equiv.piSplitAt i β))
      have split : (W s).FactorsThrough (pair (W (insert i s)) (R · i)) := fun _ _ => by
        -- An index outside `s` is `i` or lies outside `insert i s`.
        simp only [W, Prod.mk.injEq, funext_iff, Subtype.forall]
        grind
      grw [Finset.sum_insert hi, ← ih]
      exact dist_condProj_sq_le_add apart (by simp +contextual [FactorsThrough, funext_iff, W])
        (hp i) ((dependsOnVar_condProj _ y).mono split)
  have on_E : DependsOnVar (condProj (W .univ) y) E :=
    (dependsOnVar_condProj _ y).mono (by simp +contextual [FactorsThrough, funext_iff, W])
  grw [on_E.dist_condProj_le y, forget]

end ModP
