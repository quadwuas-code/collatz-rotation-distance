import New.ModP.Family.EntropyCone
import Lib.Entropy.Basic

/-!
# The information point of a random variable

This file attaches to a local random variable `Z` the point `𝓘(Z)`, whose inner products imitate
entropies; the step *Digits* cuts `𝓘(E)`, for `E` uniform mod `pⁿ`, by digit. `X` is an entropy cone
(`EntropyCone`), with sum `∔` and an action of the local permutations of the sample space. A
variable is *local* if it is a function of the pattern on a finite set `I` of sites, the restriction
of an outcome to `I`. The axioms give a point `F(I)`, that of the coefficients `1` on `I` and `0`
elsewhere (`block 1 I`). Then `𝓘(Z) = info X Z` is the point nearest to `F(I)` among those that
depend only on `Z`, for any `I` that determines `Z` (`info_eq_condProj`). For the pattern on `I` it
is `F(I)` (`info_pattern`), so `F I` and `info X (pattern I)` are the same point. Example: for `E`
uniform mod `p²`, `‖𝓘(E)‖² = 2 log p` and `⟪𝓘(E), 𝓘(E mod p)⟫ = ‖𝓘(E mod p)‖² = log p` (see
`Entropy`).

Main result: `𝓘(Z, Z') = 𝓘(Z) ∔ 𝓘(Z')` for independent `Z`, `Z'` (`info_pair`, `info_tuple`); move
the variables to disjoint sets of sites and project term by term. Passing from `Z` to a function
`Z'` of it moves the point by at most `√(‖𝓘(Z)‖² - ‖𝓘(Z')‖²)` (`dist_info_sq_le`), and for uniform
`Z` one has `⟪𝓘(Z), y⟫ ≥ 0` for centered `y` on finitely many sites (`inner_info_nonneg`).
-/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP

open EntropyCone

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β : Type} {Z : SampleSpace → α}
  {Z' : SampleSpace → β} {y : X} {I J : Finset Site} {g : LocalPerm}

/-! ### Finite sets of sites -/

-- The point `F(I)` of the coefficients `1` on `I` and `0` elsewhere.
local notation "F" I:max => point X (PartitionProfile.block 1 I)

/-- The point `F(I)` depends only on the pattern on `I`, the restriction of an outcome to `I`. -/
theorem dependsOnVar_block : DependsOnVar (F I) (pattern I) := fun g hg => by
  rw [smul_point, PartitionProfile.smul_block_one hg]

/-- For disjoint sets of sites, `F(I ∪ J) = F(I) ∔ F(J)`. -/
theorem block_union (disjoint : Disjoint I J) : F (I ∪ J) = F I ∔ F J := by
  rw [← point_add]
  exact congrArg (point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])

variable (X Z) in
/-- The information point `𝓘(Z)` of a local variable `Z`: the point nearest to `F(I)` among those
that depend only on `Z`, for a finite set `I` of sites that determines `Z`; the choice of `I` does
not matter (`info_eq_condProj`). It imitates the conditional expectation of `F(I)` given `Z`. For
`Z` the pattern on `I` it is `F(I)`, and its squared norm is the entropy of `Z`
(`ModP.norm_info_sq`). -/
noncomputable def info : X :=
  condProj Z (F (Classical.epsilon fun I => Z.FactorsThrough (pattern I)))

/-- `𝓘(Z)` is the projection of `F(I)` to the points that depend only on `Z`, for every finite set
`I` of sites that determines `Z`. -/
theorem info_eq_condProj (hZ : Z.FactorsThrough (pattern I)) : info X Z = condProj Z (F I) := by
  -- Further sites add an independent term, so both `I` and the chosen set may grow to their union.
  have more {I} (J) (hZ : Z.FactorsThrough (pattern I)) :
      condProj Z (F (J ∪ I)) = condProj Z (F I) := by
    rw [← Finset.sdiff_union_self_eq_union, block_union Finset.sdiff_disjoint]
    exact (independent_pattern Finset.sdiff_disjoint).condProj_coneAdd dependsOnVar_block
      dependsOnVar_block hZ
  rw [info, ← more I (Classical.epsilon_spec (⟨I, hZ⟩ : DependsOnFinite Z)),
    Finset.union_comm, more _ hZ]

/-- The information point of the pattern on `I` is `F(I)`. -/
theorem info_pattern : info X (pattern I) = F I :=
  (info_eq_condProj .rfl).trans dependsOnVar_block.condProj_eq_self

/-! ### Laws of the information point -/

/-- The information point `𝓘(Z)` is centered (`IsCentered`): it lies in the subcone where points on
independent variables are orthogonal, like random variables of mean zero. -/
instance : IsCentered (info X Z) := inferInstanceAs (IsCentered (condProj ..))

/-- Two variables with the same fibres (`Setoid.ker`), so that each is a function of the other, have
the same information point. -/
theorem info_congr (same : Setoid.ker Z = Setoid.ker Z') : info X Z = info X Z' := by
  have blocks (I) : Z.FactorsThrough (pattern I) ↔ Z'.FactorsThrough (pattern I) :=
    ⟨fun hZ _ _ eq => same.le (hZ eq), fun hZ' _ _ eq => same.ge (hZ' eq)⟩
  have points (u : X) : condProj Z u = condProj Z' u :=
    ((dependsOnVar_condProj Z u).mono same.ge).eq_condProj_of_dist_le
      (((dependsOnVar_condProj Z' u).mono same.le).dist_condProj_le u)
  simp only [info, blocks, points]

/-- An injective relabelling of the values does not change the information point. -/
theorem info_comp_of_injective {f : α → β} (hf : Injective f) : info X (f ∘ Z) = info X Z :=
  info_congr (Setoid.ext fun _ _ => hf.eq_iff)

/-- Equivariance: `g • 𝓘(Z) = 𝓘(g • Z)` for a local variable `Z`, where `g • Z = Z ∘ g⁻¹`. -/
theorem smul_info (g : LocalPerm) (hZ : DependsOnFinite Z) : g • info X Z = info X (g • Z) := by
  obtain ⟨I, hI, hg⟩ := (hZ.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  rw [info_eq_condProj hI, info_eq_condProj (factorsThrough_smul hg hI), smul_condProj, smul_point,
    PartitionProfile.smul_block hg]

/-- If `Z` and the image under `g` of the pattern on `I` determine each other (they have the same
fibres, `Setoid.ker`), then `𝓘(Z) = g • F(I)` is the point of the profile `g • block 1 I`. Each
uniform `Z` is of this kind (`Uniform.exists_ker_eq_ker_smul`), and the profile does not depend on
the cone. So a map between two cones that respects the points of profiles takes `𝓘(Z)` to `𝓘(Z)`, as
reduction modulo a prime does in `New.Lift.FiltrationCone.LocalPairing`. -/
theorem info_eq_point (reads : Setoid.ker Z = Setoid.ker (g • pattern I)) :
    info X Z = point X (g • .block 1 I) := by
  rw [info_congr reads, ← smul_info g (dependsOnFinite_pattern I), info_pattern, smul_point]

/-- The point `𝓘(Z)` depends only on `Z`. -/
theorem dependsOnVar_info : DependsOnVar (info X Z) Z := dependsOnVar_condProj Z _

/-- **Additivity.** `𝓘(Z, Z') = 𝓘(Z) ∔ 𝓘(Z')` for independent variables `Z` and `Z'`. -/
theorem info_pair (h : Independent Z Z') : info X (pair Z Z') = info X Z ∔ info X Z' := by
  -- Move the variables to disjoint sets of sites.
  obtain ⟨I, hI⟩ := h.left
  obtain ⟨g, fixes, J, disjoint, hJ⟩ := h.exists_fixing_factorsThrough I
  rw [← fixes] at hI
  have both : (g • pair Z Z').FactorsThrough (pattern (I ∪ J)) :=
    fun _ _ eq => Prod.ext (hI.pattern_mono (by simp) eq) (hJ.pattern_mono (by simp) eq)
  apply MulAction.injective g
  simp only [group_smul_coneAdd, smul_info g, h.left, h.right, h.left.prodMk h.right]
  rw [info_eq_condProj hI, info_eq_condProj hJ, info_eq_condProj both, block_union disjoint]
  exact (independent_pattern disjoint).condProj_pair_coneAdd dependsOnVar_block dependsOnVar_block
    hI hJ

/-- **Pythagoras.** The points of independent variables are orthogonal, so the squared norms add. -/
theorem _root_.Discrete.Independent.norm_info_pair_sq (h : Independent Z Z') :
    ‖info X (pair Z Z')‖ ^ 2 = ‖info X Z‖ ^ 2 + ‖info X Z'‖ ^ 2 := by
  simp [info_pair h, norm_coneAdd_sq, h.inner_eq_zero dependsOnVar_info dependsOnVar_info]

/-- The information point of a constant variable is `0`, as it is the projection of a centered point
`F(I)` to an independent variable. -/
theorem info_const (const : ∀ ω ω', Z ω = Z ω') : info X Z = 0 :=
  ((dependsOnFinite_pattern _).independent_unit.mono .rfl fun _ _ _ => const ..).condProj_eq_zero
    dependsOnVar_block

/-- If `Z'` is a function of the local variable `Z`, then `‖𝓘(Z')‖ ^ 2 ≤ ⟪𝓘(Z), 𝓘(Z')⟫`. In a
Hilbert space this would be an equality, but projections to nested convex sets need not compose:
`𝓘(Z')` is the projection of `F(I)`, not of `𝓘(Z)`. Equality is known for uniform `Z`
(`inner_infoComp_one`). -/
theorem norm_sq_le_inner_info (hZ : DependsOnFinite Z) (h : Z'.FactorsThrough Z) :
    ‖info X Z'‖ ^ 2 ≤ ⟪info X Z, info X Z'⟫ := by
  obtain ⟨I, hI⟩ := hZ
  rw [info_eq_condProj hI, info_eq_condProj fun _ _ eq => h (hI eq), ← inner_condProj_self]
  exact ((dependsOnVar_condProj Z' _).mono h).inner_le_inner_condProj _

/-- One half of Pythagoras' theorem: if `Z'` is a function of the local variable `Z`, then
`d(𝓘(Z), 𝓘(Z'))² ≤ ‖𝓘(Z)‖² - ‖𝓘(Z')‖²`. -/
theorem dist_info_sq_le (hZ : DependsOnFinite Z) (h : Z'.FactorsThrough Z) :
    dist (info X Z) (info X Z') ^ 2 ≤ ‖info X Z‖ ^ 2 - ‖info X Z'‖ ^ 2 := by
  linarith [dist_sq_eq (info X Z) (info X Z'), norm_sq_le_inner_info (X := X) hZ h]

/-- For a uniform `E` in a finite abelian group, independent of `Z`, and any map `κ`, one has
`𝓘(E + κ Z) ∔ 𝓘(Z) = 𝓘(E) ∔ 𝓘(Z)`: the pairs `(E + κ Z, Z)` and `(E, Z)` determine each other. -/
theorem info_add_comp_coneAdd_info [AddCommGroup β] {E : SampleSpace → β} (hE : Uniform E)
    (hEZ : Independent E Z)
    (κ : α → β) : info X (E + κ ∘ Z) ∔ info X Z = info X E ∔ info X Z := by
  rw [← info_pair (hE.add_comp_and_independent hEZ κ).2, ← info_pair hEZ]
  exact info_congr (Setoid.ext (by simp +contextual [pair]))

/-- The information point of a uniform variable `Z` has a nonnegative inner product with every
centered point `y` on a local variable `Z'`, which need have no relation to `Z`. -/
theorem inner_info_nonneg [IsCentered y] (hZ : Uniform Z) (hy : DependsOnVar y Z')
    (hZ' : DependsOnFinite Z') : 0 ≤ ⟪y, info X Z⟫ := by
  -- Put a group law on the values of `Z`, and let `D` be uniform and independent of `(Z, Z')`. Then
  -- `D + Z` is so too, and `y` is orthogonal to `𝓘(D + Z)` and to `𝓘(D)`. Inner products are
  -- superadditive, so `0 ≤ ⟪y, 𝓘(D + Z) ∔ 𝓘(D)⟫ = ⟪y, 𝓘(D) ∔ 𝓘(Z)⟫ = ⟪y, 𝓘(Z)⟫`.
  obtain ⟨_, _⟩ := And.intro hZ.finite hZ.nonempty
  obtain ⟨_⟩ := nonempty_commRing α
  let T := pair Z Z'
  have on_T : DependsOnVar y T := hy.pair_right Z
  obtain ⟨D, hD, fresh⟩ : ∃ D : SampleSpace → α, Uniform D ∧ Independent D T :=
    (hZ.dependsOnFinite.prodMk hZ').exists_uniform_independent α
  have fresh' : Independent (D + Z) T := (hD.add_comp_and_independent fresh Prod.fst).2
  have unseen {E : SampleSpace → α} (hE : Independent E T) : ⟪y, info X E⟫ = 0 :=
    hE.symm.inner_eq_zero on_T dependsOnVar_info
  have same : info X (Z + D) ∔ info X D = info X Z ∔ info X D :=
    info_add_comp_coneAdd_info hZ fresh.of_pair_left.symm id
  calc 0 = ⟪y, info X (D + Z)⟫ + ⟪y, info X D⟫ := by rw [unseen fresh, unseen fresh', add_zero]
    _ ≤ ⟪y, info X (D + Z) ∔ info X D⟫ := inner_add_inner_le ..
    _ = ⟪info X D ∔ info X Z, y⟫ := by rw [add_comm D, same, coneAdd_comm, inner_comm]
    _ = ⟪y, info X Z⟫ := by
        rw [fresh.inner_coneAdd_left dependsOnVar_info (dependsOnVar_info.pair_left _) on_T,
          inner_comm]

/-! ### Finite sums

`Z` is a random tuple, with the coordinates `(Z · i)`. As `∔` is not associative, the finite sum
`coneSum` adds its terms in one fixed order. -/

section Families

variable {σ : Type} {α : σ → Type} {Z : SampleSpace → ∀ i, α i} (h : Uniform Z)
include h

/-- Let the tuple `Z` be uniform on the finite product `∀ i, α i` (the hypothesis `h`), so that its
coordinates are uniform and independent. Then `𝓘(Z)` is the sum of the points `𝓘(Z · i)`. -/
theorem info_tuple [Fintype σ] : info X Z = coneSum .univ fun i => info X (Z · i) := by
  -- Add the terms one by one.
  trans info X fun ω (j : (Finset.univ : Finset σ)) => Z ω j
  · exact info_congr (Setoid.ext (by simp [funext_iff]))
  refine coneSum_induction_on (P := fun (t : Finset σ) u => info X (fun ω (j : t) => Z ω j) = u)
    _ ?_ ?_
  · -- The empty tuple is constant.
    exact info_const fun _ _ => Subsingleton.elim ..
  · -- The tuple over `t` and a new index `i` is an independent pair.
    rintro i - t hi _ rfl
    rw [← info_pair (h.independent_of_notMem hi)]
    exact info_congr (Setoid.ext (by simp [funext_iff, pair, or_imp, forall_and]))

end Families

end ModP

