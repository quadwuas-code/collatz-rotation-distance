import Lib.CatZero.Embedding
import New.ModP.Family.OppositeInfo

/-!
# The cone of families

This file defines families, the objects that the step *Digits* works with: the filtrations that
weigh the digits of a uniform residue `E` mod `pⁿ` are families. `X` is an entropy cone
(`EntropyCone`), such as the filtrations of a Gaussian model mod `p`. Its centered points behave
like random variables of mean zero in `L²`, except that their sum `∔` is not associative and does
not cancel. A family on a finite set `Γ` is a map `E ↦ x E` from uniform `Γ`-valued variables to
centered points that commutes with the local permutations of the sample space. Examples: the
information point `E ↦ 𝓘(E)`, written `𝓘` here and `1` in statements, and `E ↦ 𝓘(ψ E)` (`infoComp`).

Families form a CAT(0) cone. Along a map `f` with fibres of equal size there are the pull-back
`E ↦ x (f E)` (`comap`) and the push-forward (`map`), a conditional expectation given `f E`; and
`prod` is the independent sum `(E, D) ↦ x E ∔ y D`. The *mass* `⟪x, 𝓘⟫` imitates the integral; that
of `𝓘(E mod p)` is `log p`. Main results: the mass is additive (`inner_coneAdd_one`), and the
push-forward of `z (D, E) ∔ x E` to `D`, which forgets `E`, has at most the mass of `z`
(`inner_map_add_comap_one_le`). Both use the substitute for `-𝓘(Z)` of `OppositeInfo`. The first
lets `SubtractInfo` cancel multiples of `𝓘` in the order, and with the second `Entropy` proves that
`‖𝓘(Z)‖²` is the entropy.
-/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

variable {X : Type*} {Γ Δ Θ : Type} [Finite Γ] [Finite Δ] [Finite Θ] {α : Type}

/-! ### Families and their pull-backs -/

section

variable (Γ) [Nonempty Γ]

/-- A chosen random variable that is uniform on the finite set `Γ` and depends on finitely many
sites. A family is recorded by its value at this variable. -/
def uniformVariable : SampleSpace → Γ :=
  ((DependsOnFinite.const ()).exists_uniform_independent Γ).choose

theorem uniform_uniformVariable : Uniform (uniformVariable Γ) :=
  ((DependsOnFinite.const ()).exists_uniform_independent Γ).choose_spec.1

attribute [irreducible] uniformVariable

variable (Δ) in
/-- There are independent uniform variables with values in `Γ` and in `Δ`. -/
theorem exists_uniform_pair [Nonempty Δ] :
    ∃ (E : SampleSpace → Γ) (D : SampleSpace → Δ), Uniform (pair E D) :=
  ⟨_, _, uniform_uniformVariable (Γ × Δ)⟩

end

variable [CatZeroCone X] [EntropyCone X] [Nonempty Γ] [Nonempty Δ] [Nonempty Θ]

variable (X Γ) in
/-- A family on `Γ`: a map `E ↦ x E` from uniform `Γ`-valued variables to centered points
(`IsCentered`) that commutes with the local permutations, such as `E ↦ 𝓘(E)` or `E ↦ 𝓘(E mod H)` for
a subgroup `H` of a group `Γ`. It is recorded by its value at `uniformVariable Γ`, a centered point
fixed by the local permutations that fix this variable; the other values are its images under local
permutations. -/
def CenteredFamily := {z : X // DependsOnVar z (uniformVariable Γ) ∧ z ∈ EntropyCone.centered X}

namespace CenteredFamily

variable {x y : CenteredFamily X Γ} {E : SampleSpace → Γ}

/-- The value of a family at a uniform variable `E`: move the recorded point by a local permutation
that takes `uniformVariable Γ` to `E`. At other variables the value has no meaning. -/
@[coe] def toFun (x : CenteredFamily X Γ) (E : SampleSpace → Γ) : X :=
  invFun (fun g : LocalPerm => g • uniformVariable Γ) E • x.1

instance : CoeFun (CenteredFamily X Γ) fun _ => (SampleSpace → Γ) → X := ⟨toFun⟩

theorem apply_smul_uniformVariable (x : CenteredFamily X Γ) (g : LocalPerm) :
    x (g • uniformVariable Γ) = g • x.1 :=
  x.2.1.smul_eq_smul
    (invFun_eq (f := fun g : LocalPerm => g • uniformVariable Γ) ⟨g, rfl⟩)

/-- A family is equivariant: `g • x E` is the value of `x` at the moved variable `E ∘ g⁻¹`. -/
theorem smul_apply_eq_apply_smul (x : CenteredFamily X Γ) (g : LocalPerm) (hE : Uniform E) :
    g • x E = x (g • E) := by
  obtain ⟨k, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  rw [← mul_smul, apply_smul_uniformVariable, apply_smul_uniformVariable, mul_smul]

/-- The value at a uniform `E` is fixed by the local permutations that fix `E`. -/
theorem dependsOnVar (x : CenteredFamily X Γ) (hE : Uniform E) : DependsOnVar (x E) E :=
  fun g hg => (x.smul_apply_eq_apply_smul g hE).trans (congrArg x hg)

/-- Every value `x E` of a family is centered (`IsCentered`), also at a variable `E` that is not
uniform, since local permutations keep the recorded point centered. -/
instance : IsCentered (x E) := ⟨EntropyCone.smul_mem_centered _ _ x.2.2⟩

/-- The value of a family at a uniform variable depends on finitely many sites. -/
theorem isFinitelySupported (x : CenteredFamily X Γ) (hE : Uniform E) : IsFinitelySupported (x E) :=
  (x.dependsOnVar hE).isFinitelySupported hE.dependsOnFinite

/-- Two families that agree at one variable are equal. -/
theorem eq_of_apply_eq (E : SampleSpace → Γ) (h : x E = y E) : x = y :=
  Subtype.ext (MulAction.injective _ h)

@[ext] theorem ext (h : ∀ E, Uniform E → x E = y E) :
    x = y := eq_of_apply_eq _ (h _ (uniform_uniformVariable Γ))

/-- The family given by a map from variables to centered points that is equivariant on uniform
variables. -/
def mk (f : (SampleSpace → Γ) → X) (hf : ∀ (g : LocalPerm) {E}, Uniform E → g • f E = f (g • E))
    [∀ E, IsCentered (f E)] : CenteredFamily X Γ :=
  ⟨f (uniformVariable Γ), fun g hg => (hf g (uniform_uniformVariable Γ)).trans
    (congrArg f hg), IsCentered.mem⟩

theorem mk_apply {f : (SampleSpace → Γ) → X} {hf} [∀ E, IsCentered (f E)] (hE : Uniform E) :
    mk f hf E = f E := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact (apply_smul_uniformVariable _ g).trans (hf g (uniform_uniformVariable Γ))

/-- A centered point that depends only on a uniform variable `E` is the value at `E` of a family. -/
theorem exists_apply_eq_of_dependsOnVar (hE : Uniform E) {z : X} [IsCentered z]
    (hz : DependsOnVar z E) : ∃ x : CenteredFamily X Γ, x E = z := by
  obtain ⟨g, rfl⟩ := (uniform_uniformVariable Γ).exists_smul_eq hE
  exact ⟨⟨g⁻¹ • z, by simpa only [inv_smul_smul] using hz.smul g⁻¹, IsCentered.mem⟩,
    (apply_smul_uniformVariable _ g).trans (smul_inv_smul g z)⟩

/-- The pull-back `x ∘ f : E ↦ x (f E)` along a map `f` with fibres of equal size (`IsBalanced`), so
that `f E` is uniform. It keeps inner products (`isConeEmbedding_comap`). -/
def comap (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f) : CenteredFamily X Γ :=
  mk (fun E => x (f ∘ E)) fun g _ hE => x.smul_apply_eq_apply_smul g (hE.comp hf)

@[simp] theorem comap_apply (x : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)
    (hE : Uniform E) :
    x.comap f hf E = x (f ∘ E) :=
  mk_apply hE

theorem comap_comap (x : CenteredFamily X Θ) {f : Γ → Δ} {g : Δ → Θ} (hf : IsBalanced f)
    (hg : IsBalanced g) : (x.comap g hg).comap f hf = x.comap (g ∘ f) (hg.comp hf) :=
  ext fun E hE => by simp only [comap_apply, hE, hE.comp hf, comp_assoc]

@[simp] theorem comap_id (x : CenteredFamily X Γ) (h : IsBalanced (id : Γ → Γ)) :
    x.comap id h = x :=
  ext fun _ => comap_apply _ _ _

/-! ### The families form a CAT(0) cone -/

/-- The centered points that depend only on `uniformVariable Γ` form a closed subcone of `X`. -/
instance : CatZeroCone (CenteredFamily X Γ) :=
  ((isSubcone_dependsOnVar (uniformVariable Γ)).inter EntropyCone.isSubcone_centered).catZeroCone

variable (X) in
/-- The information family `E ↦ 𝓘(ψ E)` of a map `ψ` on `Γ`, where `𝓘(Z) = info X Z`. -/
def _root_.ModP.infoComp (ψ : Γ → α) : CenteredFamily X Γ :=
  mk (fun E => info X (ψ ∘ E)) fun g _ hE => smul_info g (hE.dependsOnFinite.comp ψ)

theorem _root_.ModP.infoComp_apply (ψ : Γ → α) (hE : Uniform E) : infoComp X ψ E = info X (ψ ∘ E) :=
  mk_apply hE

/-- An injective relabelling of the values of a map does not change its information family. -/
theorem _root_.ModP.infoComp_comp_of_injective {β : Type} {ψ : Γ → α} {f : α → β}
    (hf : Injective f) : infoComp X (f ∘ ψ) = infoComp X ψ := ext fun _ hE => by
  rw [infoComp_apply _ hE, infoComp_apply _ hE]
  exact info_comp_of_injective hf

/-- The information family `E ↦ 𝓘(E)`. It plays the constant function `1`; families have no product.
-/
instance : One (CenteredFamily X Γ) := ⟨infoComp X id⟩

@[simp] theorem one_apply (hE : Uniform E) :
    (1 : CenteredFamily X Γ) E = info X E := infoComp_apply id hE

variable (x y E)

/-- Evaluation at a variable preserves inner products, hence distances, multiples and sums. -/
theorem isConeEmbedding_apply :
    IsConeEmbedding fun x : CenteredFamily X Γ => x E := ⟨fun _ _ => inner_group_smul ..⟩

@[simp] theorem zero_apply : (0 : CenteredFamily X Γ) E = 0 := group_smul_zero _

@[simp] theorem nnreal_smul_apply (c : ℝ≥0) (x : CenteredFamily X Γ) (E : SampleSpace → Γ) :
    (c • x) E = c • x E :=
  smul_comm ..

@[simp] theorem dist_apply : dist (x E) (y E) = dist x y :=
  (isConeEmbedding_apply E).isometry.dist_eq x y

@[simp] theorem add_apply : (x ∔ y) E = x E ∔ y E := group_smul_coneAdd ..

/-- The value of a finite sum of families is the sum of the values. -/
theorem coneSum_apply {σ : Type} (s : Finset σ) (x : σ → CenteredFamily X Γ)
    (E : SampleSpace → Γ) : coneSum s x E = coneSum s (x · E) :=
  map_coneSum (f := fun z : CenteredFamily X Γ => z E) (zero_apply E) (add_apply · · E) s x

@[simp] theorem inner_apply : ⟪x E, y E⟫ = ⟪x, y⟫ := inner_group_smul ..

variable {E} in
/-- The value at a uniform `E` pairs with `𝓘(E)` as the mass of `x`, its inner product with `𝓘`. -/
theorem inner_apply_info (hE : Uniform E) : ⟪x E, info X E⟫ = ⟪x, 1⟫ := by
  rw [← one_apply hE, inner_apply]

@[simp] theorem norm_apply : ‖x E‖ = ‖x‖ := norm_group_smul ..

section Comap

variable (x y : CenteredFamily X Δ) (f : Γ → Δ) (hf : IsBalanced f)

@[simp] theorem comap_zero : (0 : CenteredFamily X Δ).comap f hf = 0 := ext (by simp +contextual)

@[simp] theorem comap_smul (c : ℝ≥0) : (c • x).comap f hf = c • x.comap f hf :=
  ext (by simp +contextual)

@[simp] theorem comap_add : (x ∔ y).comap f hf = x.comap f hf ∔ y.comap f hf :=
  ext (by simp +contextual)

/-- The pull-back preserves inner products. -/
@[simp] theorem inner_comap : ⟪x.comap f hf, y.comap f hf⟫ = ⟪x, y⟫ := by
  rw [← inner_apply _ _ (uniformVariable Γ), comap_apply _ _ _ (uniform_uniformVariable Γ),
    comap_apply _ _ _ (uniform_uniformVariable Γ),
    inner_apply]

theorem isConeEmbedding_comap : IsConeEmbedding fun z :
    CenteredFamily X Δ => z.comap f hf := ⟨fun _ _ => inner_comap ..⟩

@[simp] theorem norm_comap : ‖x.comap f hf‖ = ‖x‖ := (isConeEmbedding_comap f hf).norm_map x

@[simp] theorem dist_comap : dist (x.comap f hf) (y.comap f hf) = dist x y :=
  (isConeEmbedding_comap f hf).isometry.dist_eq x y

@[fun_prop] theorem continuous_comap : Continuous fun z : CenteredFamily X Δ => z.comap f hf :=
  (isConeEmbedding_comap f hf).isometry.continuous

theorem comap_surjective {f : Γ → Δ} (hf : Bijective f) :
    Surjective fun z : CenteredFamily X Δ => z.comap f (.of_bijective hf) := fun x => by
  obtain ⟨e, rfl⟩ : ∃ e : Γ ≃ Δ, e = f := ⟨.ofBijective f hf, rfl⟩
  exact ⟨x.comap e.symm (.of_bijective e.symm.bijective), by simp [comap_comap]⟩

/-- The pull-back of `E ↦ 𝓘(ψ E)` along `f` is `E ↦ 𝓘(ψ (f E))`. -/
theorem _root_.ModP.infoComp_comap {f : Γ → Δ} {ψ : Δ → α} (hf : IsBalanced f) :
    (infoComp X ψ).comap f hf = infoComp X (ψ ∘ f) :=
  ext fun E hE => by simp [hE, hE.comp hf, infoComp_apply, comp_assoc]

/-- The pull-back of `𝓘` along `f` is `E ↦ 𝓘(f E)`. -/
theorem _root_.ModP.one_comap {f : Γ → Δ} (hf : IsBalanced f) :
    (1 : CenteredFamily X Δ).comap f hf = infoComp X f :=
  infoComp_comap hf

/-- The pull-back of `𝓘` along a bijection is `𝓘`. -/
theorem comap_one (bijective : Bijective f) :
    (1 : CenteredFamily X Δ).comap f (.of_bijective bijective) = 1 :=
  (one_comap _).trans (infoComp_comp_of_injective (ψ := id) bijective.injective)

/-- The pull-back preserves the mass, the inner product with `𝓘`. For `x (f E)` is on both uniform
variables `E` and `D = f E`, so it sees as much of `𝓘(E)` as of `𝓘(D)`. -/
@[simp] theorem _root_.ModP.inner_comap_one : ⟪x.comap f hf, 1⟫ = ⟪x, 1⟫ := by
  obtain ⟨E, hE⟩ : ∃ E, Uniform E := ⟨_, uniform_uniformVariable Γ⟩
  have hD := hE.comp hf
  have on_D : DependsOnVar (x (f ∘ E)) (f ∘ E) := x.dependsOnVar hD
  have on_E : DependsOnVar (x (f ∘ E)) E := on_D.mono (.comp_left .rfl f)
  rw [← inner_apply_info _ hE, comap_apply _ _ _ hE, ← x.inner_apply_info hD]
  exact (hE.inner_info_le on_D hD.dependsOnFinite).antisymm
    (hD.inner_info_le on_E hE.dependsOnFinite)

end Comap

/-! ### The mass -/

variable {x y E}

/-- The opposite information point `𝓘⁻(E)` of a uniform `E`, a substitute for `-𝓘(E)`, pairs with
`x E` as minus the mass of `x`. -/
theorem inner_apply_oppositeInfo (x : CenteredFamily X Γ) (hE : Uniform E) :
    ⟪x E, oppositeInfo X E⟫ = -⟪x, 1⟫ := by
  rw [(hE.splits_oppositeInfo (x.dependsOnVar hE)).inner_eq_neg hE.isOpposite_oppositeInfo,
    x.inner_apply_info hE]

/-- Suppose that `∑ i ∈ s, ⟪x i D, u⟫ ≤ ⟪y D, u⟫` for every uniform `D` and every point `u` of `X`.
Then the mass of `y` equals the sum of the masses of the `x i`: `u = 𝓘(D)` gives one inequality, and
the opposite information point of `D` gives the other. -/
theorem _root_.ModP.inner_one_eq_sum {ι : Type} {s : Finset ι} {x : ι → CenteredFamily X Γ}
    (above : ∀ D, Uniform D → ∀ u, ∑ i ∈ s, ⟪x i D, u⟫ ≤ ⟪y D, u⟫) :
    ⟪y, 1⟫ = ∑ i ∈ s, ⟪x i, 1⟫ := by
  -- Take `u = 𝓘(D)`, and then its opposite point, which changes the sign of all inner products.
  have hD := uniform_uniformVariable Γ
  have negated : ∑ i ∈ s, -⟪x i, 1⟫ ≤ -⟪y, 1⟫ := by
    simpa only [inner_apply_oppositeInfo _ hD] using above _ hD (oppositeInfo X (uniformVariable Γ))
  refine le_antisymm (by simpa using negated) ?_
  simpa only [inner_apply_info _ hD] using above _ hD (info X (uniformVariable Γ))

/-- **The mass is additive.** The mass `⟪x, 𝓘⟫`, an analogue of the integral, has
`⟪x ∔ y, 𝓘⟫ = ⟪x, 𝓘⟫ + ⟪y, 𝓘⟫`, as all inner products are superadditive. -/
theorem _root_.ModP.inner_coneAdd_one (x y : CenteredFamily X Γ) :
    ⟪x ∔ y, 1⟫ = ⟪x, 1⟫ + ⟪y, 1⟫ := by
  simpa using inner_one_eq_sum (s := .univ) (x := ![x, y]) fun D _ u => by
    simpa [inner_comm _ u] using inner_add_inner_le u (x D) (y D)

/-- Every pair splits `θ 𝓘`: the inner product with `θ 𝓘` is additive. -/
theorem splits_smul_one (θ : ℝ≥0) (x y : CenteredFamily X Γ) : Splits x y (θ • 1) := by
  refine .smul ?_ θ
  simp only [Splits, inner_comm (1 : CenteredFamily X Γ), inner_coneAdd_one]

/-- Adding `θ 𝓘` to `y` adds `θ` times the mass of `x` to `⟪x, y⟫`. -/
theorem inner_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    ⟪x, y ∔ θ • 1⟫ = ⟪x, y⟫ + θ * ⟪x, 1⟫ := by
  rw [(splits_smul_one θ x y).rotate, CatZeroCone.inner_smul_right]

/-- Adding `θ 𝓘` is an isometry. -/
theorem dist_add_smul_one (x y : CenteredFamily X Γ) (θ : ℝ≥0) :
    dist (x ∔ θ • 1) (y ∔ θ • 1) = dist x y :=
  (splits_smul_one θ x y).dist_coneAdd_coneAdd

/-! ### The push-forward -/

section Map

variable (x y) (f : Γ → Δ) (hf : IsBalanced f)

/-- The push-forward `f_* x` along a map `f` with fibres of equal size: the family whose pull-back
is nearest to `x`. It imitates conditional expectation given `f E` (`map_apply`). -/
def map : CenteredFamily X Δ := (isConeEmbedding_comap f hf).nearest x

/-- The value of the push-forward at `f E` is the projection of `x E` to the points that depend only
on `f E`. -/
theorem map_apply (hE : Uniform E) : x.map f hf (f ∘ E) = condProj (f ∘ E) (x E) := by
  obtain ⟨z, eq⟩ :=
    exists_apply_eq_of_dependsOnVar (hE.comp hf) (dependsOnVar_condProj (f ∘ E) (x E))
  -- The family `z` with this value is as near to `x` as any other.
  have near (z' : CenteredFamily X Δ) : dist x (z.comap f hf) ≤ dist x (z'.comap f hf) := by
    simp only [← dist_apply x _ E, comap_apply _ _ _ hE, eq]
    exact (z'.dependsOnVar (hE.comp hf)).dist_condProj_le _
  rw [← eq, map, ← (isConeEmbedding_comap f hf).eq_nearest_of_dist_le (near _)]

/-- The push-forward of `𝓘` is `𝓘`, since pull-backs keep the mass. -/
theorem one_map {f : Γ → Δ} (hf : IsBalanced f) : (1 : CenteredFamily X Γ).map f hf = 1 :=
  (isConeEmbedding_comap f hf).nearest_eq_of_inner_eq fun z =>
    by rw [inner_comm, inner_comap_one, inner_comm]

@[simp] theorem map_id (h : IsBalanced (id : Γ → Γ)) : x.map id h = x :=
  (isConeEmbedding_comap id h).nearest_eq_of_inner_eq fun z => by rw [comap_id]

theorem map_smul (c : ℝ≥0) : (c • x).map f hf = c • x.map f hf :=
  (isConeEmbedding_comap f hf).nearest_smul c x

/-- The push-forward does not increase distances. -/
theorem dist_map_le : dist (x.map f hf) (y.map f hf) ≤ dist x y :=
  (isConeEmbedding_comap f hf).dist_nearest_le x y

/-- One half of the adjunction of a projection: `⟪x, z ∘ f⟫ ≤ ⟪f_* x, z⟫`. -/
theorem inner_comap_le_inner_map (z : CenteredFamily X Δ) : ⟪x, z.comap f hf⟫ ≤ ⟪x.map f hf, z⟫ :=
  (isConeEmbedding_comap f hf).inner_le_inner_nearest x z

variable {x f}

/-- Base change: if `f ∘ u = u' ∘ f'` with `u'` bijective, then pulling back along `u` and pushing
forward along `f'` is pushing forward along `f` and pulling back along `u'`. -/
theorem map_comap_comm_of_bijective {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {u : Θ → Γ} {u' : Θ' → Δ}
    {f' : Θ → Θ'} {hf' : IsBalanced f'} (hu : IsBalanced u) (hu' : Bijective u')
    (cover : f ∘ u = u' ∘ f') : (x.comap u hu).map f' hf' =
      (x.map f hf).comap u' (.of_bijective hu') :=
  (isConeEmbedding_comap f hf).nearest_map x (isConeEmbedding_comap f' hf')
    (isConeEmbedding_comap u hu).isometry (comap_surjective hu')
    fun _ => by simp only [comap_comap, cover]

/-- The push-forward of `x ∘ u` along `f ∘ u` is the push-forward of `x` along `f`. -/
theorem map_comp_comap {u : Θ → Γ} (hu : IsBalanced u) :
    (x.comap u hu).map (f ∘ u) (hf.comp hu) = x.map f hf :=
  (map_comap_comm_of_bijective hf hu bijective_id rfl).trans (comap_id ..)

end Map

/-! ### Sums over independent variables -/

/-- The independent sum `x ⊗ y`, the family `(E, D) ↦ x E ∔ y D`. The name and the sign refer to the
product `Γ × Δ` on which it lives; it is no tensor product. It imitates an orthogonal direct sum:
inner products, squared norms and squared distances add. -/
def prod (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) : CenteredFamily X (Γ × Δ) :=
  x.comap Prod.fst isBalanced_fst ∔ y.comap Prod.snd isBalanced_snd

variable {x' y' : CenteredFamily X Δ} {D : SampleSpace → Δ}

/-- The value of `x ⊗ x'` at a pair of independent uniform variables. -/
theorem prod_pair (h : Uniform (pair E D)) : x.prod x' (pair E D) = x E ∔ x' D := by
  simp only [prod, add_apply, comap_apply, h]
  rfl

theorem smul_prod (c : ℝ≥0) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) :
    c • x.prod y = (c • x).prod (c • y) := by
  simp [prod, smul_coneAdd]

/-- `𝓘 ⊗ 𝓘 = 𝓘`, that is, `𝓘(E) ∔ 𝓘(D) = 𝓘(E, D)` for independent uniform `E`, `D`. -/
theorem one_prod_one : (1 : CenteredFamily X Γ).prod (1 : CenteredFamily X Δ) = 1 := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  exact eq_of_apply_eq (pair E D) (by simp [prod_pair, h, h.fst, h.snd, info_pair h.independent])

/-- `c 𝓘 ⊗ c 𝓘 = c 𝓘`. -/
theorem prod_smul_one (c : ℝ≥0) :
    (c • 1 : CenteredFamily X Γ).prod (c • 1 : CenteredFamily X Δ) = c • 1 := by
  rw [← smul_prod, one_prod_one]

/-- **Orthogonality of coordinates.** Take families at the coordinates of a uniform vector `E` and
add the values (`coneSum`). The inner product of two such sums is taken term by term. -/
theorem inner_coneSum_apply {σ : Type} [Fintype σ] {E : SampleSpace → σ → Γ} (hE : Uniform E)
    (x y : σ → CenteredFamily X Γ) :
    ⟪coneSum .univ fun i => x i (E · i), coneSum .univ fun i => y i (E · i)⟫ =
      ∑ i, ⟪x i, y i⟫ := by
  -- Add the terms one by one. Say that `u` is `On t` if it is centered and depends only on the
  -- coordinates in `t`; this holds for partial sums over `t`.
  let On (t : Finset σ) (u : X) := IsCentered u ∧ DependsOnVar u fun ω (j : t) => E ω j
  have term (z : CenteredFamily X Γ) (i) : DependsOnVar (z (E · i)) (E · i) :=
    z.dependsOnVar (hE.apply i)
  have add (z : CenteredFamily X Γ) {i t u} (hi : i ∉ t) :
      On t u → On (t.cons i hi) (z (E · i) ∔ u) := by
    rintro ⟨_, hu⟩
    refine ⟨inferInstance, .coneAdd ((term z i).mono ?_) (hu.mono ?_)⟩ <;>
      simp +contextual [FactorsThrough, funext_iff]
  -- The coordinates in `t` are independent of the next one, so the cross terms vanish.
  have orthogonal {i t u v} (hi : i ∉ t) : On t u → On t v →
      ⟪x i (E · i) ∔ u, y i (E · i) ∔ v⟫ = ⟪x i, y i⟫ + ⟪u, v⟫ := by
    rintro ⟨_, hu⟩ ⟨_, hv⟩
    rw [(hE.independent_of_notMem hi).inner_coneAdd_coneAdd (term _ i) hu (term _ i) hv,
      inner_apply]
  -- Induct on both partial sums `u`, `v` over `t` at once.
  refine And.left <| coneSum_induction_on₂
    (P := fun t u v => ⟪u, v⟫ = ∑ i ∈ t, ⟪x i, y i⟫ ∧ On t u ∧ On t v) .univ ?_ ?_
  · exact ⟨by simp, ⟨inferInstance, .zero _⟩, inferInstance, .zero _⟩
  · rintro i - t hi u v ⟨sum, hu, hv⟩
    refine ⟨?_, add (x i) hi hu, add (y i) hi hv⟩
    rw [orthogonal hi hu hv, sum, Finset.sum_cons]

/-- Independent sums add componentwise: `x ⊗ x' ∔ y ⊗ y' = (x ∔ y) ⊗ (x' ∔ y')`. -/
theorem prod_add_prod : x.prod x' ∔ y.prod y' = (x ∔ y).prod (x' ∔ y') := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  refine eq_of_apply_eq (pair E D) ?_
  simpa only [add_apply, prod_pair h] using h.independent.coneAdd_coneAdd_coneAdd_comm
    (x.dependsOnVar h.fst) (x'.dependsOnVar h.snd) (y.dependsOnVar h.fst) (y'.dependsOnVar h.snd)

/-- Inner products add over the factors: `⟪x ⊗ x', y ⊗ y'⟫ = ⟪x, y⟫ + ⟪x', y'⟫`. -/
@[simp] theorem inner_prod : ⟪x.prod x', y.prod y'⟫ = ⟪x, y⟫ + ⟪x', y'⟫ := by
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  simpa only [← prod_pair h, inner_apply] using h.independent.inner_coneAdd_coneAdd
    (x.dependsOnVar h.fst) (x'.dependsOnVar h.snd) (y.dependsOnVar h.fst) (y'.dependsOnVar h.snd)

/-- **Cancellation.** Although `∔` does not cancel, multiples of `𝓘` can be cancelled in upper
bounds for inner products: if `u ∔ c 𝓘 ⊗ c' 𝓘 = (y ∔ c 𝓘) ⊗ (y' ∔ c' 𝓘)`, then
`⟪x ⊗ x', u⟫ ≤ ⟪x, y⟫ + ⟪x', y'⟫`. For `u = y ⊗ y'` this is an equality. -/
theorem inner_prod_le_of_add_smul_one_eq {u : CenteredFamily X (Γ × Δ)} {c c' : ℝ≥0}
    (agree : u ∔ (c • 1 : CenteredFamily X Γ).prod (c' • 1) = (y ∔ c • 1).prod (y' ∔ c' • 1)) :
    ⟪x.prod x', u⟫ ≤ ⟪x, y⟫ + ⟪x', y'⟫ := by
  -- Pair both sides with `x ⊗ x'`. The products with the multiples of `𝓘` cancel.
  have paired :
      ⟪x.prod x', u⟫ + (c * ⟪x, 1⟫ + c' * ⟪x', 1⟫) ≤ ⟪x, y ∔ c • 1⟫ + ⟪x', y' ∔ c' • 1⟫ := by
    simpa only [agree, inner_prod, CatZeroCone.inner_smul_right] using
      inner_add_inner_le (x.prod x') u (.prod (c • 1) (c' • 1))
  linarith [inner_add_smul_one x y c, inner_add_smul_one x' y' c']

/-- The mass adds over the factors of an independent sum, as `𝓘 = 𝓘 ⊗ 𝓘`. -/
@[simp] theorem inner_prod_one : ⟪x.prod x', 1⟫ = ⟪x, 1⟫ + ⟪x', 1⟫ := by
  rw [← one_prod_one, inner_prod]

/-- **Pythagoras' theorem** for an independent sum: `‖x ⊗ x'‖² = ‖x‖² + ‖x'‖²`. -/
theorem norm_prod_sq : ‖x.prod x'‖ ^ 2 = ‖x‖ ^ 2 + ‖x'‖ ^ 2 := by
    simp only [← inner_self, inner_prod]

theorem dist_prod_sq : dist (x.prod x') (y.prod y') ^ 2 = dist x y ^ 2 + dist x' y' ^ 2 := by
  simp only [dist_sq_eq, norm_prod_sq, inner_prod]
  ring

/-! ### Push-forwards of sums -/

/-- The push-forward of `x ⊗ w` along `f × g` is `f_* x ⊗ g_* w`: independent sums are projected
term by term. -/
theorem map_prod {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {f : Γ → Δ} {w : CenteredFamily X Θ}
    {g : Θ → Θ'} (hf : IsBalanced f) (hg : IsBalanced g) :
    (x.prod w).map _ (hf.prodMap hg) = (x.map f hf).prod (w.map g hg) := by
  obtain ⟨E, C, h⟩ := exists_uniform_pair Γ Θ
  have h' : Uniform (pair (f ∘ E) (g ∘ C)) := h.comp (hf.prodMap hg)
  refine eq_of_apply_eq (pair (f ∘ E) (g ∘ C)) ((map_apply _ _ _ h).trans ?_)
  rw [prod_pair h, prod_pair h', map_apply _ _ _ h.fst, map_apply _ _ _ h.snd]
  exact h.independent.condProj_pair_coneAdd (x.dependsOnVar h.fst) (w.dependsOnVar h.snd)
    (.comp_left .rfl f) (.comp_left .rfl g)

/-- The first marginal of `x ⊗ x'` is `x`, since `⟪x ⊗ x', z ⊗ 0⟫ = ⟪x, z⟫`. -/
@[simp] theorem map_fst_prod : (x.prod x').map Prod.fst isBalanced_fst = x :=
  (isConeEmbedding_comap _ _).nearest_eq_of_inner_eq fun z => by
    simpa [prod] using inner_prod (y := z) (y' := (0 : CenteredFamily X Δ))

/-- The second marginal of `x ⊗ x'` is `x'`, since `⟪x ⊗ x', 0 ⊗ z⟫ = ⟪x', z⟫`. -/
theorem map_snd_prod : (x.prod x').map Prod.snd isBalanced_snd = x' :=
  (isConeEmbedding_comap _ _).nearest_eq_of_inner_eq fun z => by
    simpa [prod] using inner_prod (y := (0 : CenteredFamily X Γ)) (y' := z)

/-- **Forgetting.** Let `(D, E) = (π T, π' T)` be coordinates of a uniform variable `T`, so that `D`
and `E` are independent. The push-forward of `z T ∔ x E` to `D`, which forgets `E`, has at most the
mass of `z`. For `x = 0` this says that a push-forward does not increase the mass. -/
theorem inner_map_add_comap_one_le {π : Θ → Δ} {π' : Θ → Γ} (both : Bijective fun d => (π d, π' d))
    (hπ : IsBalanced π) (hπ' : IsBalanced π') (z : CenteredFamily X Θ) (x : CenteredFamily X Γ) :
    ⟪(z ∔ x.comap π' hπ').map π hπ, 1⟫ ≤ ⟪z, 1⟫ := by
  -- Let the pattern on `I` determine `D = π T`, and let `o = F⁻(I)` be the point of the
  -- coefficients `-1` on `I`.
  obtain ⟨T, hT⟩ : ∃ T : SampleSpace → Θ, Uniform T := ⟨_, uniform_uniformVariable Θ⟩
  have hD := hT.comp hπ
  obtain ⟨I, hI⟩ := hD.dependsOnFinite
  let o := EntropyCone.point X (.block (-1) I)
  set u := z ∔ x.comap π' hπ'
  -- Let `σ` move `E = π' T` to a set `J` of sites off `I`. Bound the product of `o` with
  -- `σ • u T = u T'`, where `T' = σ • T`, term by term.
  have far (σ : LocalPerm) (J) (off : Disjoint I J)
      (known : (σ • (π' ∘ T)).FactorsThrough (pattern J)) : -⟪z, 1⟫ ≤ ⟪σ • u T, o⟫ := by
    rw [u.smul_apply_eq_apply_smul σ hT]
    let T' := σ • T
    have hT' : Uniform T' := hT.smul σ
    have first : -⟪z, 1⟫ ≤ ⟪z T', o⟫ := by
      rw [← inner_apply_info _ hT']
      exact (z.dependsOnVar hT').neg_inner_info_le_inner_block hT'.dependsOnFinite I
    have second : 0 ≤ ⟪x (π' ∘ T'), o⟫ :=
      ((x.dependsOnVar (hT'.comp hπ')).mono known).inner_block_nonneg off.symm
    calc -⟪z, 1⟫ ≤ ⟪z T', o⟫ + ⟪x (π' ∘ T'), o⟫ := by linarith
      _ ≤ ⟪u T', o⟫ := by simpa [u, hT', inner_comm _ o] using inner_add_inner_le ..
  -- The point `u T` depends only on the independent pair `(D, E)`. So its projection given `D` is a
  -- weak limit of such translates, and the bound passes to it.
  have apart : Independent (π' ∘ T) (π ∘ T) := (hT.comp (.of_bijective both)).independent.symm
  have depends : DependsOnVar (u T) (pair (π ∘ T) (π' ∘ T)) :=
    (u.dependsOnVar hT).mono fun _ _ eq => both.1 eq
  have limit : -⟪z, 1⟫ ≤ ⟪condProj (π ∘ T) (u T), o⟫ :=
    depends.le_inner_condProj apart FactorsThrough.rfl I fun σ _ => far σ
  -- The projection sees no more of `𝓘(D)` than of `𝓘` of the pattern, to which `o` is opposite.
  calc ⟪u.map π hπ, 1⟫ = ⟪condProj (π ∘ T) (u T), info X (π ∘ T)⟫ := by
        rw [← map_apply _ _ hπ hT, inner_apply_info _ hD]
    _ ≤ ⟪condProj (π ∘ T) (u T), info X (pattern I)⟫ :=
        hD.inner_info_le ((dependsOnVar_condProj _ _).mono hI) (dependsOnFinite_pattern I)
    _ ≤ -⟪condProj (π ∘ T) (u T), o⟫ :=
        le_neg_iff_add_nonpos_right.2 ((isOpposite_block I).inner_add_inner_nonpos _)
    _ ≤ ⟪z, 1⟫ := neg_le.1 limit

attribute [irreducible] toFun mk comap

end CenteredFamily

end ModP

