import New.ModP.Family.Order
import New.ModP.CenteredPoint.SelfSimilar

/-!
# A Gaussian model mod `p` is an entropy cone

This is the main file of the folder `CenteredPoint`, in the mod `p` part of the proof (step 5,
*Digits*); the plan and the glossary are in `SelfSimilar`. It verifies the axioms on which
`ModP.Family` rests (`EntropyCone`) for the filtrations of a Gaussian model `G` *mod `p`*: its field
is `𝔽̄_p`, where a power of Frobenius fixes any finite set of points of `ℙ¹`, and one fair bit has
the squared norm `log 2` (`norm_sq_eq`). The *centered* points are the limits of filtrations made
from the Gaussian ones `F(ξ)` by multiples and Harder–Narasimhan (HN) fibres (`centeredPoints`, in
`SelfSimilar`); the class `IsCentered u` says that `u` is one. A filtration *depends on* a random
variable `Z` if the local permutations of the sample space that fix `Z` fix it.

Main result (the instance `EntropyCone G.M.Filtration`, field `inner_eq_zero`): centered points that
depend on independent variables are orthogonal, like random variables of mean zero. A local
permutation moves them to the two copies of the sites (`IsSymmetryAction.entropyCone`, also read by
step 6), where this is `inner_copy_zero_copy_one_eq_zero`. So HN fibres
add over the copies (`fibre_hnFiltration_copy_coneAdd`, for `Saturation.HNFamily` and step 6).
The last section is on *families*, equivariant maps from uniform variables to centered points. Their
*dilation* by `c` (`CenteredFamily.dilate`) repeats the construction with `c F(ξ)` for each `F(ξ)`.
This symmetry is why the measure of step 5 is the scale invariant `dμ / μ` (`Arc.ArcPart`).
-/

open Filter Topology Discrete CatZeroCone ParabolicBundle RankModule GaussianModel
  ValuedModule RealFiltration MetricLattice
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]}

local notation "ι" => PartitionProfile.Symmetry.copy

/-- **Orthogonality of copies.** The sites of the sample space split into two copies of themselves,
which gives two isometries `ι 0`, `ι 1` of the cone of filtrations into itself. The images of
centered points under different copies are orthogonal. Reason: generated paths `x`, `y` are
self-similar, so the two cross terms for `u = x 1` and `v = y 1` have a nonpositive sum
(`IsSelfSimilar.inner_copy_add_inner_copy_nonpos`), and both are nonnegative. -/
theorem inner_copy_zero_copy_one_eq_zero {u v} (hu : u ∈ centeredPoints G.filtration)
    (hv : v ∈ centeredPoints G.filtration) : ⟪ι 0 • u, ι 1 • v⟫ = 0 := by
  -- By continuity let `u = x 1` and `v = y 1` for generated paths.
  refine isClosed_singleton.closure_subset
    (map_mem_closure₂ (f := (⟪ι 0 • ·, ι 1 • ·⟫)) (by fun_prop) hu hv ?_)
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have cross : ⟪ι 0 • x 1, ι 1 • y 1⟫ + ⟪ι 0 • y 1, ι 1 • x 1⟫ ≤ 0 :=
    hx.isSelfSimilar.inner_copy_add_inner_copy_nonpos hy.isSelfSimilar
      (IsCenteredPath.inner_eq (subset_closure hx) (subset_closure hy))
  exact le_antisymm (by linarith [hy.inner_copy_nonneg hx 1 1]) (hx.inner_copy_nonneg hy 1 1)

/-- **The filtrations of a Gaussian model mod `p` obey the axioms of `EntropyCone`.** The points
`F(ξ)` of the axioms are the filtrations `G.filtration ξ`, and the centered points are the limits of
those made from them by multiples and HN fibres (`centeredPoints`). The main axiom: if centered
points `u`, `v` depend on independent variables, then `⟪u, v⟫ = 0`. -/
noncomputable instance : EntropyCone G.M.Filtration :=
  isSymmetryAction.entropyCone G.filtration_ofCoeffs_add G.norm_sq_eq
    fun _ hu _ => inner_copy_zero_copy_one_eq_zero hu

/-- A centered point that depends on a variable `Z` of finitely many sites has mean zero; the mean
of a filtration is the sum of its jumps weighted by the dimensions of the graded pieces. Indeed a
centered point has an inner product `≤ 0` with every point, centered or not, on an independent
variable (`Independent.inner_nonpos`). The constant filtration `c` is such a point, and the inner
product is `c` times the mean; take `c = ±1`. `WittVanishing.FiltrationLiouville.OneDigit` uses this
to show that the filtration of one digit is often negative. -/
theorem DependsOnVar.mean_eq_zero {α : Type} {Z : SampleSpace → α} {u : G.M.Filtration}
    [IsCentered u] (hu : DependsOnVar u Z) (hZ : DependsOnFinite Z) : u.mean = 0 := by
  have nonpos (c) : c * u.mean ≤ 0 := u.inner_const_right c ▸
    hZ.independent_unit.inner_nonpos hu fun _ _ => RealFiltration.map_const _ c
  linarith [nonpos 1, nonpos (-1)]

section Additivity

variable {κ : Type} [Fintype κ] (ν : κ ↪ OnePoint 𝔽̄_[p]) (s : OnePoint 𝔽̄_[p])
  (z z' : κ → G.M.Filtration) [∀ v, IsCentered (z v)] [∀ v, IsCentered (z' v)]

/-- Place centered points `z v` as parabolic weights at the points `ν v` of `ℙ¹`. The fibre at any
`s` of their Harder–Narasimhan filtration, marked or not, is centered. -/
instance : IsCentered ((hnFiltration ν z).fibre s) := by
  -- The filtration is a limit of means `η n` (`meanHNFiltration`) of fibres at unmarked points.
  obtain ⟨t, ht⟩ : ∃ t : ℕ ↪ OnePoint 𝔽̄_[p], ∀ i, t i ≠ s ∧ t i ∉ Set.range ν :=
    ((eventually_cofinite_ne s).and
      (Set.finite_range ν).eventually_cofinite_notMem).exists_embedding
  have unmarked (i) : IsCentered ((hnFiltration ν z).fibre (t i)) :=
    ⟨fibre_hnFiltration_mem_centeredPoints_of_notMem (ht i).2 fun _ => IsCentered.mem⟩
  let η (n : ℕ) := meanHNFiltration (fun i : Fin (n ^ 2) => (hnFiltration ν z).fibre (t i))
    (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹
  have interpolated (n) : (η n).fibre s ∈ centeredPoints G.filtration := by
    simp only [η, meanHNFiltration, LimitBundleFiltration.fibre_smul]
    exact isSubcone_centeredPoints.smul_mem _ _
      (fibre_hnFiltration_mem_centeredPoints_of_notMem (by simp [ht]) fun _ => IsCentered.mem)
  have limit : Tendsto (fun n => (η n).fibre s) atTop (𝓝 ((hnFiltration ν z).fibre s)) :=
    ((LimitBundleFiltration.continuous_fibre s).tendsto _).comp
      (tendsto_meanHNFiltration z (ht · |>.2))
  exact ⟨isClosed_closure.mem_of_tendsto limit (.of_forall interpolated)⟩

/-- **Harder–Narasimhan fibres add on the two copies.** Let `h(y)` be the fibre at `s` of the
Harder–Narasimhan filtration for the parabolic weights `y v` at the points `ν v` of `ℙ¹`. For
centered `z v`, `z' v` we have `h(ι 0 • z ∔ ι 1 • z') = h(ι 0 • z) ∔ h(ι 1 • z')`. Indeed the fibres
for orthogonal weights add if they are orthogonal at all points of `ℙ¹`
(`fibre_hnFiltration_coneAdd_of_inner_eq_zero`), and both hold for copies
(`inner_copy_zero_copy_one_eq_zero`). -/
theorem fibre_hnFiltration_copy_coneAdd :
    letI h (y : κ → G.M.Filtration) := (hnFiltration ν y).fibre s
    (h fun v => ι 0 • z v ∔ ι 1 • z' v) = h (ι 0 • z ·) ∔ h (ι 1 • z' ·) :=
  have orthogonal (u v : G.M.Filtration) [hu : IsCentered u] [hv : IsCentered v] :
      ⟪ι 0 • u, ι 1 • v⟫ = 0 :=
    inner_copy_zero_copy_one_eq_zero hu.mem hv.mem
  fibre_hnFiltration_coneAdd_of_inner_eq_zero _ _ (by simp [orthogonal])
    (by simp [← isSymmetryAction.fibre, orthogonal])

end Additivity

/-! ### Dilation of families -/

namespace CenteredFamily

variable {Γ : Type} [Finite Γ] [Nonempty Γ] (c : ℝ≥0)
  (x y : CenteredFamily G.M.Filtration Γ) {E : SampleSpace → Γ}

/-- A family `x` (`CenteredFamily`) sends uniform `Γ`-valued random variables `E` to centered
points, compatibly with local permutations. There exist families `z c`, `c ≥ 0`, with `z 1 = x`,
such that each `c ↦ z c E` is a centered path (`IsCenteredPath`): a pointwise limit of paths whose
value at `c` is made from the `c F(ξ)` by one fixed construction with multiples and
Harder–Narasimhan fibres (`IsGeneratedPath`). -/
theorem exists_isCenteredPath :
    ∃ z : ℝ≥0 → CenteredFamily G.M.Filtration Γ, z 1 = x ∧ ∀ E, IsCenteredPath (z · E) := by
  -- A family is given by its value `u` at `uniformVariable Γ`. Take the path `z` through `u`;
  -- local permutations that fix `u` fix `z`.
  obtain ⟨u, fixed, pure⟩ := x
  obtain ⟨z, path, rfl⟩ := mem_centeredPoints_iff.1 pure
  have moved (g : LocalPerm) : IsCenteredPath (g • z ·) := by simpa using path.smul_comp g 1
  have depends (c) : DependsOnVar (z c) (uniformVariable Γ) :=
    fun g hg => (moved g).eq_of_apply_one_eq path (fixed g hg) c
  have isPure (c) : z c ∈ centeredPoints _ :=
    mem_centeredPoints_iff.2 ⟨_, path.smul_comp 1 c, by simp⟩
  refine ⟨fun c => ⟨z c, depends c, isPure c⟩, rfl, fun E => ?_⟩
  -- By definition the values at `E` are the images of the `z c` under one local permutation.
  unfold toFun
  exact moved _

/-- The dilation by `c ≥ 0`, a similarity of ratio `c` on families. A family `x` sends each uniform
`Γ`-valued random variable `E` to a centered point `x(E)`, the value at `1` of a unique centered
path `z` (`IsCenteredPath`); the dilated family sends `E` to `z c`. So the construction of `x` from
the filtrations `F(ξ)` is applied to the `c F(ξ)`. The family `E ↦ 𝓘(E)` goes to its multiple by `c`
(`dilate_one`), but in general dilation is not `x ↦ c • x`, as Harder–Narasimhan fibres are not
homogeneous in the weights. Example: on `Γ = ℤ / p` it takes the least saturating family `⌈𝓘⌉`
(`leastSaturating`) to `⌈c 𝓘⌉`. Think of `⌈·⌉` as rounding weights up to sets `μ p ^ ℤ`; then
`⌈c 𝓘⌉ = c ⌈𝓘⌉` for `c = p`, but not for all `c`. -/
noncomputable def dilate : CenteredFamily G.M.Filtration Γ := x.exists_isCenteredPath.choose c

/-- Dilating any family by the ratio `1` does not change it. -/
@[simp] theorem one_dilate : x.dilate 1 = x := x.exists_isCenteredPath.choose_spec.1

variable (E) in
/-- For every variable `E` the path `c ↦ (x.dilate c)(E)` is centered. -/
theorem isCenteredPath_dilate :
    IsCenteredPath (x.dilate · E) := x.exists_isCenteredPath.choose_spec.2 E

variable {x} in
/-- The dilated family may be read off any centered path `z` with `z 1 = x(E)`, as there is only
one. -/
theorem dilate_apply {z} (path : IsCenteredPath z) (eq : x E = z 1) : x.dilate c E = z c :=
  (x.isCenteredPath_dilate E).eq_of_apply_one_eq path (by simpa) c

/-- The dilation by `c` of the information family `𝓘 : E ↦ 𝓘(E)` is `c 𝓘`. The `1` of the name and
of the statement is this family, not a ratio. -/
theorem dilate_one : (1 : CenteredFamily G.M.Filtration Γ).dilate c = c • 1 := ext fun E hE => by
  -- `𝓘(E)` is the filtration of a profile, so the ray through it is a centered path.
  obtain ⟨g, I, reads⟩ := hE.exists_ker_eq_ker_smul
  have ray : IsCenteredPath (· • info G.M.Filtration E) := by
    rw [info_eq_point reads]
    exact subset_closure (.ray _)
  simpa [hE] using dilate_apply (x := 1) c ray (by simp [hE])

/-- Dilation commutes with nonnegative multiples. -/
theorem dilate_smul (a : ℝ≥0) : (a • x).dilate c = a • x.dilate c := ext fun E _ => by
  simpa using dilate_apply c ((x.isCenteredPath_dilate E).nnreal_smul a) (by simp)

/-- Dilations compose by multiplying their ratios. -/
theorem dilate_dilate (a : ℝ≥0) : (x.dilate a).dilate c = x.dilate (c * a) := ext fun E _ => by
  simpa using dilate_apply c ((x.isCenteredPath_dilate E).smul_comp 1 a) (by simp)

/-- **Dilation is a similarity** of ratio `c`: it multiplies inner products by `c ^ 2`. -/
theorem inner_dilate : ⟪x.dilate c, y.dilate c⟫ = c ^ 2 * ⟪x, y⟫ := by
  simpa using (x.isCenteredPath_dilate (uniformVariable Γ)).inner_eq
    (y.isCenteredPath_dilate (uniformVariable Γ)) c

/-- Dilation is monotone for the order of families (`LeAlong`). -/
theorem LeAlong.dilate {Γ : Type} [Finite Γ] [AddCommGroup Γ]
    {x y : CenteredFamily G.M.Filtration Γ} (h : x ≤ y) : x.dilate c ≤ y.dilate c := by
  -- The order says `x(E + D) ∔ y(D) = x(E) ∔ y(D)`. Dilating either side gives a centered path in
  -- `c`, and centered paths that agree at `c = 1` agree everywhere.
  intro E D hED
  have path (L) : IsCenteredPath fun c => x.dilate c L ∔ y.dilate c D :=
    (x.isCenteredPath_dilate L).coneAdd (y.isCenteredPath_dilate D)
  exact dist_le_zero.2 ((path (E + D)).eq_of_apply_one_eq (path E) (by simpa using h hED) c)

end CenteredFamily

end ModP
