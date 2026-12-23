import New.ModP.Family.Lattice
import New.ModP.CenteredPoint.Main

/-!
# Harder–Narasimhan fibres of families

This file, in the mod `p` part of the proof (step 5, *Digits*), makes Harder–Narasimhan (HN) fibres
a monotone operation on families, for the definition of saturation (`Saturation.Basic`). Let `G` be
a Gaussian model over the algebraic closure `K` of `𝔽_p`. Filtrations `w v` of its module, placed as
parabolic weights at distinct points `ν v` of `ℙ¹(K)`, have an HN filtration. Its fibre at `s` is a
filtration `h(w) = (hnFiltration ν w).fibre s`. For two points `h(w₀, w₁) = w₀ ∔ w₁`. A *family* `x`
(`CenteredFamily`) sends uniform variables `E` to centered filtrations `x E`, compatibly with local
permutations.

The same `h` applies to families `x v`. Main result (`fibre_hnFiltration_apply`): `h(x)` is simply
the family `E ↦ h(v ↦ x v E)`. Write `x ≤_ψ z` (`LeAlong`) if the family `z` *absorbs* the map `ψ`
in `x`, that is, `x (E + ψ D) ∔ z D = x E ∔ z D` for independent uniform `E`, `D`; and `x ≤ z` if
`ψ` is the identity. For subgroups, `𝓘(E mod H) ≤ 𝓘(E mod H')` iff `H' ⊆ H`. This "order" is
transitive, but `x ≤ x` can fail. HN fibres add over independent variables
(`fibre_hnFiltration_apply_coneAdd`), so `x v ≤_ψ z v` for all `v` gives `h(x) ≤_ψ h(z)`
(`LeAlong.fibre_hnFiltration`).
-/

open Discrete CatZeroCone ParabolicBundle RankModule
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {ι Γ Δ : Type} [Fintype ι] [Finite Γ] [Finite Δ] [Nonempty Γ] [Nonempty Δ]
  {E : SampleSpace → Γ}

section Cone

variable {K : Type} [Field K] (ν : ι ↪ OnePoint K) {M : RankModule K} {X : Type*} [CatZeroCone X]
  [EntropyCone X] [WeightCone K M X]

/-- Families form a cone of weights, through the embedding `x ↦ x E₀` at a fixed uniform variable;
so `hnFiltration` and its fibres apply to families. The definition of a fibre ends with a nearest
point projection, whose only purpose is to land in the given cone. In a model mod `p` this
projection changes nothing, and fibres are computed value by value (`fibre_hnFiltration_apply`). -/
noncomputable instance :
    WeightCone K M (CenteredFamily X Γ) := .comap (isConeEmbedding_apply (uniformVariable Γ))

/-- If taking the HN fibre at `s` commutes with local permutations, and the HN fibres for the values
`x v E` are centered points (`IsCentered`), then they are the values of the HN fibre in the cone of
families. -/
theorem fibre_hnFiltration_apply_of_isCentered [Infinite K] {x : ι → CenteredFamily X Γ}
    {s : OnePoint K} (smul : ∀ (g : LocalPerm) (z : ι → X),
    g • (hnFiltration ν z).fibre s = (hnFiltration ν (g • z ·)).fibre s)
    [∀ E, IsCentered ((hnFiltration ν (x · E)).fibre s)] (hE : Uniform E) :
    (hnFiltration ν x).fibre s E = (hnFiltration ν (x · E)).fibre s := by
  -- The fibres `f E` of the values move with local permutations, so they form a family `w`.
  let f E := (hnFiltration ν (x · E)).fibre s
  have equivariant (g : LocalPerm) {E} (hE : Uniform E) : g • f E = f (g • E) := by
    simp only [f, smul, smul_apply_eq_apply_smul _ g hE]
  let w := mk f equivariant
  -- Families embed by their value at one variable `E₀`, and there `w` is the fibre taken in `X`.
  have value : w (uniformVariable Γ) = f (uniformVariable Γ) := mk_apply (uniform_uniformVariable Γ)
  have eq : (hnFiltration ν x).fibre s = w :=
    fibre_hnFiltration_comap ν s (isConeEmbedding_apply _) x value
  rw [eq, mk_apply hE]

end Cone

variable {p : ℕ} [Fact p.Prime] (ν : ι ↪ OnePoint 𝔽̄_[p]) {G : GaussianModel 𝔽̄_[p]}
  (x : ι → CenteredFamily G.M.Filtration Γ) (s : OnePoint 𝔽̄_[p])

/-- **HN fibres of families are computed value by value.** In a model mod `p`, the value at a
uniform `E` of the HN fibre at `s` for the families `x v` is the HN fibre for the points `x v E`. -/
theorem fibre_hnFiltration_apply (hE : Uniform E) :
    (hnFiltration ν x).fibre s E = (hnFiltration ν (x · E)).fibre s :=
  fibre_hnFiltration_apply_of_isCentered ν
    (fun g _ => isSymmetryAction.fibre (.ofLocalPerm g) ..) hE

-- The HN fibre at `s` for the weights `z v` at the points `ν v`.
local notation "h" z:max => LimitBundleFiltration.fibre (hnFiltration ν z) s

/-- The mass `⟪·, 𝓘⟫` of an HN fibre is the sum of the masses of the weights; `𝓘` is written `1`.
Indeed the inner product of a fibre with any point is at least the sum of those of the weights;
apply this to `𝓘` and to its opposite. Example: for subgroups `H`, `H'` of a group `Γ`, the weights
`𝓘(E mod H)` and `𝓘(E mod H')` at two points have their sum as fibre, of mass
`log [Γ : H] + log [Γ : H']`. -/
theorem inner_fibre_hnFiltration_one : ⟪h x, 1⟫ = ∑ v, ⟪x v, 1⟫ :=
  inner_one_eq_sum fun _ hE _ =>
    fibre_hnFiltration_apply ν x s hE ▸ sum_inner_le_inner_fibre_hnFiltration ..

variable (z : ι → CenteredFamily G.M.Filtration Δ)

/-- **HN fibres add over independent variables.** For independent uniform `E`, `D`, the sum of the
values at `E` and `D` of the families `h x` and `h z` is the HN fibre for the filtrations
`x v E ∔ z v D`. So `h` is applied to families on the left and to filtrations on the right. This is
`fibre_hnFiltration_copy_coneAdd` with two independent variables in place of the two copies of all
sites. -/
theorem fibre_hnFiltration_apply_coneAdd {D} (hED : Uniform (pair E D)) :
    (h x) E ∔ (h z) D = h fun v => x v E ∔ z v D := by
  rw [fibre_hnFiltration_apply (hE := hED.fst), fibre_hnFiltration_apply (hE := hED.snd)]
  -- The values `x v E` are centered and depend only on `E`, the `z v D` only on `D`.
  exact .symm <| isSymmetryAction.fibre_hnFiltration_coneAdd hED.independent
    (fun _ => ⟨IsCentered.mem, dependsOnVar _ hED.fst⟩)
    (fun _ => ⟨IsCentered.mem, dependsOnVar _ hED.snd⟩) (fibre_hnFiltration_copy_coneAdd ..)

variable {Γ : Type} [Finite Γ] [AddCommGroup Γ] {x : ι → CenteredFamily G.M.Filtration Γ} {z}

/-- **The order passes to HN fibres.** If `x v ≤_ψ z v` for all `v` (`LeAlong`), then `h x ≤_ψ h z`.
For `(h x) E ∔ (h z) D` is the HN fibre for the weights `x v E ∔ z v D`, which do not change when
`E` is translated by `ψ D`. -/
theorem LeAlong.fibre_hnFiltration {ψ : Δ → Γ} (le : ∀ v, LeAlong ψ (x v) (z v)) :
    LeAlong ψ (h x) (h z) := fun E D hED => by
  simp [fibre_hnFiltration_apply_coneAdd, hED, hED.shear ψ, (le _).eq hED]

/-- The order passes to HN fibres also if the smaller weights sit at some of the marked points only.
Let `x k ≤_ψ z (e k)` for all `k` (`LeAlong`), with `e` an embedding of index sets. Then the HN
fibre at `s` for the `x k` at the points `ν (e k)` is `≤_ψ h z`, the fibre at `s` for all `z v`. -/
theorem LeAlong.fibre_hnFiltration_of_embedding {κ : Type} [Fintype κ] (e : κ ↪ ι) {ψ : Δ → Γ}
    {x : κ → CenteredFamily G.M.Filtration Γ} (le : ∀ k, LeAlong ψ (x k) (z (e k))) :
    LeAlong ψ ((hnFiltration (e.trans ν) x).fibre s) (h z) := by
  -- Put the weight zero at the other points: it lies below `z v` and leaves the fibre unchanged.
  let x' := Function.extend e x 0
  have zero (v) (off : v ∉ Set.range e) : x' v = 0 := Function.extend_apply' _ _ _ off
  have below (v) : LeAlong ψ (x' v) (z v) := by
    by_cases mem : v ∈ Set.range e
    · obtain ⟨k, rfl⟩ := mem
      simpa only [x', e.injective.extend_apply] using le k
    · exact zero v mem ▸ .zero_left
  simpa only [← hnFiltration_comp_of_eq_zero ν x' e zero, x',
    e.injective.extend_apply] using fibre_hnFiltration ν s below

/-- **The fibre dominates whatever a weight dominates.** If `u ≤_ψ z i` for one `i`, then
`u ≤_ψ h z`. Indeed `u` is the fibre for the weight `u` at `ν i` and zero elsewhere. In particular a
self-absorbing weight lies below the fibre; for two such weights this says `x ≤ x ∔ y`. -/
theorem LeAlong.fibre_hnFiltration_right {ψ : Δ → Γ} {u : CenteredFamily G.M.Filtration Γ} (i : ι)
    (le : LeAlong ψ u (z i)) : LeAlong ψ u (h z) := by
  simpa [hnFiltration_punit] using fibre_hnFiltration_of_embedding ν s (.punit i) fun _ => le

/-- If the weights are self-absorbing (`x v ≤ x v`, which is not automatic, and `x v ≤ ϱ 𝓘` for some
`ϱ`), so is the HN fibre. -/
instance [hx : ∀ v, (x v).IsSelfAbsorbing] : (h x).IsSelfAbsorbing where
  le_self := .fibre_hnFiltration ν s fun v => (hx v).le_self
  exists_le := by
    choose ϱ le using fun v => (hx v).exists_le
    exact ⟨∑ v, ϱ v, by simpa [hnFiltration_smul_eq_const_sum_smul] using!
      LeAlong.fibre_hnFiltration ν s le⟩

end ModP.CenteredFamily
