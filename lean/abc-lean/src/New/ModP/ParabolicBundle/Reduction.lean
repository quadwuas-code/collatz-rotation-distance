import New.Foundations.Sections.HarderNarasimhan

/-!
# Reduction of subbundles and semicontinuity of the parabolic degree

This file shows that the parabolic degree does not drop under reduction modulo a prime. It serves
`New.Lift.Pencil`, in step 6 of the overview (Lift). Let `K` and `k` be infinite fields with maps
from a ring `O` (think of a valuation ring with the residue map `σ`), and `M`, `N` rank modules over
them. A reduction `r` is a dimension-preserving map `r.app` from the subspaces of powers of `M` to
those of `N` that imitates `S ↦ σ (S ∩ Oⁿ)`.

A subbundle `x` of the trivial bundle `𝒪 ⊗ M` on `ℙ¹` has spaces of sections `x.sections e`, binary
forms of degree `e - 1`. It has *finite degree* if their dimension is `e · rank x` minus a bounded
deficit (`d / 2` for `𝒪(-d) ⊂ 𝒪²`); other subbundles are limits of these for the distance given by
the rank. For finite degree the reduced sections span a subbundle of the same rank over `k`, and
this map extends by continuity to all subbundles (`subbundleHom`).

Main result (`parabolicDegree_le_parabolicDegree_map`): take integer weights at marked points over
`O` with distinct reductions, and a filtration `ξ` by finitely many subbundles of finite degree, not
a limit. Then the parabolic degree `∑ local degrees - ξ.quotientDegree` is
at most that of the reduction. By Riemann–Roch it counts sections, and sections reduce to sections.

Reference: cf. Shatz, The decomposition and specialization of algebraic families of vector bundles,
1977, Thm 3; Fernandez Herrero, Harder–Narasimhan stratification … parabolic vector bundles, 2021,
Prop. 5.6, Thm 5.11.
-/

open ParabolicBundle RankModule ValuedModule MetricLattice RealFiltration Subbundle
  BundleFiltration Filter Topology CatZeroCone
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {O K k : Type} [CommRing O] [Field K] [Algebra O K] [Field k] {M : RankModule K}
  {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N)

namespace ValuedModule.Reduction

variable [Infinite K]

/-- Read sections as binary forms in `X, Y`; the local parameter at a point `s` over `k` is the
linear form that vanishes there, `X - s Y`, or `Y` for `s = ∞`. Multiplication by it takes the
reduction of `x.sections e` into the reduction of `x.sections (e + 1)`. -/
theorem app_le_comap_localParameter (x : Subbundle M) (s : OnePoint k) (e : ℕ) :
    r.app (x.sections e) ≤
      (r.app (x.sections (e + 1))).comap (mulLocalParameter s e) := by
  -- It suffices to multiply by `X` and by `Y`, the parameters at `0` and `∞`, which lift to `O`.
  let T := (r.app (x.sections e)).hom (r.app (x.sections (e + 1)))
  have monomial (i t) (eq : localParameter t = (.X i : K[X,Y])) :
      mulMatrix (.X i) e (e + 1) ∈ T := by
    simpa [mulMatrix_map] using r.isLax.mem_hom (mulMatrix (.X i) e (e + 1))
      (by simp [mulMatrix_map, Sub.mem_hom, ← eq, ← x.isSaturatedAt_sections t e])
  have zero := monomial 0 (0 : K) (by simp [localParameter])
  have infty := monomial 1 .infty rfl
  -- The matrices that map the one space into the other form a module `T`.
  suffices mulLocalParameter s e ∈ T from
    Sub.le_infComap_iff.2 ⟨le_top, this⟩
  cases s with
  | infty => exact infty
  | coe c =>
    convert T.sub_mem zero (T.smul_mem c infty)
    ext
    simp [mulMatrix, formMatrix, formRows, localParameter, sub_mul, MvPolynomial.C_mul']

variable [Infinite k]

/-- Let `r` reduce the subspaces of a module `M` over `K` to those of a module `N` over `k`.
The operation that reduces a space of sections and takes the span satisfies `PreservesRank`: it is
monotone, and for a subbundle `x` the spans of the reductions of `x.sections e` increase with `e`
and have ranks between `dim (x.sections e) / e` and the rank of `x`. -/
theorem preservesRank_span_app : PreservesRank fun e (A : M.Sub (Fin e)) => span (r.app A) := by
  -- Let `c x e` be the reductions of the spaces of sections of `x`. Their spans increase with `e`,
  -- as multiplication by the parameter at `∞` keeps the span.
  let c (x : Subbundle M) (e) := r.app (x.sections e)
  have grows (x) : Monotone fun e => span (c x e) := monotone_nat_of_le_succ fun e =>
    (span_map_localParameter .infty _).ge.trans
      (span_mono (Sub.map_le_iff_le_comap.2 (r.app_le_comap_localParameter x _ e)))
  refine {
    top_le := val_top_eq_one.le
    mono _ _ _ le := span_mono (r.isLax.monotone le)
    grows
    dim_le _ _ := (r.dim_app _).ge.trans dim_le_mul_val_span
    val_le x e := ?_ }
  -- By rank–nullity the values have at most the dimension that the last degree adds.
  have dim_values_le (s) : dim ((c x (e + 1)).valuesAt s) ≤ dim (c x (e + 1)) - dim (c x e) := by
    grw [dim_eq_dim_comap_add_dim_valuesAt s (c x (e + 1)), ← r.app_le_comap_localParameter,
      add_sub_cancel_left]
  calc val (span (c x e))
    _ ≤ val (span (c x (e + 1))) := val_mono (grows x e.le_succ)
    _ ≤ dim (c x (e + 1)) - dim (c x e) := le_of_tendsto' (tendsto_val_span _) dim_values_le
    _ = val (span (x.sections (e + 1))) := by
        simp [c, r.dim_app, val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections)]
    _ ≤ val x := val_mono (x.span_sections_le _)

/-- The reduction of subbundles from `K` to `k` induced by `r`: a monotone, rank-preserving map
under which sections reduce to sections (`app_le_sections`). It imitates the special fibre of the
closure of a subbundle in the projective line over the ring `O`. -/
def subbundleHom : MetricLatticeHom (Subbundle M) (Subbundle N) := r.preservesRank_span_app.induced

/-- The reductions of the sections of a subbundle are sections of its reduction. -/
theorem app_le_sections (x : Subbundle M) (e : ℕ) :
    r.app (x.sections e) ≤ (r.subbundleHom x).sections e :=
  (gc_span_sections e).le_u (r.preservesRank_span_app.le_induced (x.span_sections_le e))

/-- The reduction of the constant subbundle `𝒪 ⊗ S` is the constant subbundle of the reduction of
`S`. -/
theorem subbundleHom_const (S : M.Sub Unit) : r.subbundleHom (const M S) = const N (r.app S) :=
  (r.preservesRank_span_app.induced_const S).trans (congrArg span (r.app_pow ..))

/-- The reduction of a subbundle of finite degree has finite degree. -/
theorem subbundleHom_mem {x : Subbundle M} (hx : x ∈ Subbundle.finiteDegree M) :
    r.subbundleHom x ∈ Subbundle.finiteDegree N :=
  BddAbove.range_mono _ (fun e => sub_le_sub (congrArg _ (r.subbundleHom.val_map x)).le
    ((r.dim_app _).ge.trans (dim_mono (r.app_le_sections x e)))) hx

variable {ξ : BundleFiltration M}

/-- If a filtration has finitely many steps, each of finite degree, so has its reduction. -/
theorem hasFiniteDegreeSteps_map_subbundleHom (hξ : ξ.HasFiniteDegreeSteps) :
    HasFiniteDegreeSteps (ξ.map r.subbundleHom) :=
  ⟨hξ.isFinite.map _, fun a => r.subbundleHom_mem (hξ.stepsIn a)⟩

/-- **Semicontinuity.** Let the marked points `ν v` be the images of points `b v` over `O` whose
reductions `ν' v` are distinct, and let the weights `z v` have bounded integer jumps. For `ξ` with
finitely many steps of finite degree, the parabolic degree of `ξ` is at most that of its reduction
for the reduced weights at the `ν' v`. It can grow: put weight `1` on lines `L ≠ L'` of `K²` with
the same reduction; the constant subbundle `L` has parabolic degree `1/2`, its reduction `1`. -/
theorem parabolicDegree_le_parabolicDegree_map {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {ν' : ι ↪ OnePoint k} {b : ι → OnePoint O} (hν : ∀ v, ν v = (b v).map (algebraMap O K))
    (hν' : ∀ v, ν' v = (b v).map σ) {z : ι → M.Filtration} {R : ι → ℕ}
    (hz : ∀ v, (z v).HasIntegerJumps (R v)) (hξ : ξ.HasFiniteDegreeSteps) :
    parabolicDegree ν z ξ ≤
      parabolicDegree ν' (z · |>.map r.subspaceHom) (ξ.map r.subbundleHom) := by
  -- The sections that are counted reduce to such sections, step by step.
  set z' := (z · |>.map r.subspaceHom)
  have step (x) (hx : x ∈ finiteDegree M) :
      parabolicDegree ν z (indicator x) ≤ parabolicDegree ν' z' (indicator (r.subbundleHom x)) := by
    have reduces (e) : dim (x.sections e ⊓ parabolicSections ν z (R ·) e) ≤
        dim ((r.subbundleHom x).sections e ⊓ parabolicSections ν' z' (R ·) e) := by
      grw [← r.dim_app, r.isLax.monotone.map_inf_le, r.app_le_sections,
        r.app_parabolicSections_le hν hν']
    have reduced := tendsto_sub_dim_inf_sections (ν := ν') (z := z') (fun v => (hz v).map _)
      (r.subbundleHom_mem hx)
    rw [r.subbundleHom.val_map] at reduced
    exact (sub_le_sub_iff_left _).1 <| le_of_tendsto_of_tendsto' reduced
      (tendsto_sub_dim_inf_sections hz hx) fun e => sub_le_sub_left (reduces e) _
  rw [parabolicDegree_eq_lovasz _ _ hξ.isFinite, parabolicDegree_eq_lovasz _ _ (hξ.isFinite.map _),
    lovasz_map]
  exact hξ.isFinite.lovasz_mono (by simp [parabolicDegree_indicator, BoundedOrderHom.map_bot'])
    (by simp [z', parabolicDegree_indicator, BoundedOrderHom.map_top', mean_map])
    fun a => step _ (hξ.stepsIn a)

end ValuedModule.Reduction

