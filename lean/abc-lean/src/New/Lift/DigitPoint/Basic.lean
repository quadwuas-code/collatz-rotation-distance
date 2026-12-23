import New.Lift.DigitPoint.DigitFiltration

/-!
# Digit points

This is the main file of the folder, in step 6 (Lift) of the overview. It defines the points of the
filtration cone `A` over a number field `F` whose heights are bounded in steps 7 and 8. Let `V` be a
random vector of integers of `F` and `a` a family of digit profiles: weights `a i j μ` for the
coordinate `i`, the digit `j` and the spectral parameter `μ > 0`, with `‖a‖ ^ 2 = profileInner a a`
and `profileMass a` the integrals of `a ^ 2` and `a` for `dμ / μ`. The limit digit filtration
`τ a V` (`DigitFiltration`, which explains digits and `μ`) lives modulo large primes, where there is
no height. Reduction embeds the *centered* points of `A`, those that imitate variables of mean zero,
as a closed convex cone, and the *digit point* `ζ a V = A.digitPoint a V` is the centered point
whose reduction is nearest to `τ a V`.

For `a` of compact support `‖ζ a V‖ ≤ ‖τ a V‖ ≤ ‖a‖`, and `V` has *full norm* if `‖τ a V‖ = ‖a‖`.
Main result (`hasFullNorm_and_reduce_eq`): if `DependsOnFinite V` and even `‖ζ a V‖ = ‖a‖`, then `V`
has full norm and `ζ a V` reduces exactly to `τ a V`, so the inner products and sums of the `τ` pass
to `F`. The hypothesis is first checked at a fixed prime (`Residue.Main`, `FullNorm.Criterion`); the
theorem of step 6(a), `HasFullNorm.reduce_digitPoint` in `FullNorm.Main`, shows that full norm
suffices. `𝓘(Z) = info _ Z` is the point of a random variable `Z`, of squared norm its entropy;
`DependsOnFinite V` says that `V` depends on finitely many coordinates (*sites*) of the sample
space.
-/

open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile Filter Topology
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

namespace FiltrationCone

/-- The random vector whose coordinates are those of `V` followed by those of `U`. -/
abbrev concat {κ κ' R : Type} (V : SampleSpace → κ → R) (U : SampleSpace → κ' → R) (o) :=
  Sum.elim (V o) (U o)

variable (A) {κ κ' β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {c : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F}
  {U : SampleSpace → κ' → 𝓞 F} {Z : SampleSpace → β} {ϱ : ℝ≥0}

variable {A} in
/-- **The digit point** `ζ a V`: the centered point of the filtration cone whose reduction is
nearest to the limit digit filtration `τ a V`. For constant `V` it is zero.

Example: let `p` be any prime, `t > 0`, `V` uniform on `[0, p ^ n)`, and `a` one on `n` digits for
`μ ∈ (t, p t]`. Then `ζ a V = 𝓘(V)`, whatever `t` is (`IsPeriodSum.digitPoint_eq_info`). The hard
part is that `V` has full norm. Then `τ a V` and the reduction of `𝓘(V)` both have squared norm
`n log p`, and their inner product is at least this by the absorption bound, as `𝓘(V)` absorbs `V`.
The position `t` matters when `V` has more entropy than `a` can hold: the height bound of step 7 for
`|V| ≤ e ^ z` is about `z ∑ ∫ a dμ`.

Which digit of `V` does it hold? Let `V = D + p T` be uniform on `[0, p²)` and `a` one on the digit
`0` over `(t, p t]`. By absorption (`FullNorm.Rules`) `ζ a V ∔ 𝓘(D)` and `ζ a V ∔ 𝓘(T)` are both
`𝓘(V)`. Comparing norms, `ζ a V` is orthogonal to `𝓘(D)` and to `𝓘(T)`, like a third line in the
plane of two lines. But at a prime over `p` it has the reduction of `𝓘(D)`
(`IsPeriodSum.red_digitPoint`): the inner product with `𝓘(D)` rises from `0` to `log p`. So a period
records `V mod p` only after this reduction. Such rises are the local gains of step 7.

Analogies. In step 7 the digit points of the conjugates of `V` play the correspondences on `C × C`
in Weil's proof for a curve `C` over a finite field. The integrals of `a` for `dμ` and `dμ / μ` play
the two degrees, the shift `μ ↦ μ / p` with a permutation of the conjugates plays Frobenius at `p`
(`Periods`), and the pairing of two points at a prime (`FiltrationCone.LocalPairing`) plays the
local intersection number. In step 8 the digit point of `c X + N V`, for small random integers `X`,
`V`, plays the point `N / c` of `ℙ¹`, and its reduction is dual to polynomials in Witt coordinates.
-/
def digitPoint (a : κ → DigitProfile) (V : SampleSpace → κ → 𝓞 F) : A :=
  A.nearestLift (A.limitDigitFiltration a V)

/-- Digit points are centered, as nearest points are sought among the centered ones. -/
instance : IsCentered (A.digitPoint a V) := ⟨Subtype.property _⟩

/-! ### Symmetries -/

/-- A local permutation `g` (a permutation of the sample space) takes the digit point of `V` to that
of `V ∘ g⁻¹`. -/
theorem smul_digitPoint (g : LocalPerm) : g • A.digitPoint a V = A.digitPoint a (g • V) := by
  -- The permutation moves the centered points among themselves and commutes with reduction.
  let move (g : LocalPerm) (ξ : EntropyCone.centered A) : EntropyCone.centered A :=
    ⟨g • ξ.1, EntropyCone.smul_mem_centered g _ ξ.2⟩
  have onto : Surjective (move g) := fun ξ => ⟨move g⁻¹ ξ, by simp [move]⟩
  have embeds := A.isConeEmbedding_reduce_centered
  -- So it commutes with passing to the nearest centered point.
  have nearest_smul (τ) : embeds.nearest (g • τ) = move g (embeds.nearest τ) :=
    embeds.nearest_map τ embeds (isometry_smul _ g) onto (reduce_smul g ·.1)
  rw [digitPoint, digitPoint, ← A.smul_limitDigitFiltration, nearestLift, nearestLift, nearest_smul]

/-- The digit point is homogeneous in the weights. -/
theorem digitPoint_smul (t : ℝ≥0) : A.digitPoint (t • a) V = t • A.digitPoint a V := by
  -- The limit `τ a V` is homogeneous in `a`, and the nearest point is homogeneous in the limit.
  rw [digitPoint, A.limitDigitFiltration_smul]
  exact congrArg Subtype.val (A.isConeEmbedding_reduce_centered.nearest_smul ..)

attribute [irreducible] digitPoint

/-- The digit point of the zero weights is the apex. -/
theorem digitPoint_zero : A.digitPoint 0 V = 0 := by
  rw [← zero_smul ℝ≥0 (0 : κ → DigitProfile), A.digitPoint_smul, zero_smul]

variable {A} in
/-- The digit point of `V` is fixed by the local permutations that fix `V`. -/
theorem dependsOnVar_digitPoint : DependsOnVar (A.digitPoint a V) V := fun g hg => by
  rw [A.smul_digitPoint, hg]

variable {A} in
/-- The digit point of a function of `Z` depends only on `Z`. -/
theorem dependsOnVar_digitPoint_comp {f : β → κ → 𝓞 F} : DependsOnVar (A.digitPoint a (f ∘ Z)) Z :=
  dependsOnVar_digitPoint.mono (.comp_left .rfl f)

/-- For local `V`, dropping coordinates of weight zero does not change the digit point. -/
theorem digitPoint_comp (e : κ' ↪ κ) (hV : DependsOnFinite V) (zero : ∀ i ∉ Set.range e, a i = 0) :
    A.digitPoint (a ∘ e) (V · ∘ e) = A.digitPoint a V := by
  simp only [digitPoint, A.limitDigitFiltration_comp e hV zero]

section Symmetries

/-- Let `T` have nonzero determinant, and let its coordinate `i` involve only coordinates `j` with
`a i ≤ a j`. At large primes `T` acts on the residues by a bijection, which fixes the digit
filtration of `a`. -/
theorem eventually_comap_linearMap_eq {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F}
    (det_ne_zero : T.det ≠ 0) (graded : DependsOnHeavier T a a) :
    ∀ᶠ k in stageUltrafilter F, ∃ h, (A.digitFiltrationModP k a).comap (k.linearMap T) h =
      A.digitFiltrationModP k a := by
  filter_upwards [eventually_surjective_linearMap det_ne_zero] with k onto
  exact ⟨.of_surjective_addMonoidHom _ onto,
    CenteredFamily.IsSelfAbsorbing.comap_eq_self_of_leAlong
      (A.digitFiltrationModP_leAlong k graded) _⟩

variable (hV : DependsOnFinite V)
include hV

/-- **Symmetries.** Let `V` depend on finitely many sites, let `T` have nonzero determinant, and let
its coordinate `i` involve only coordinates `j` with `a i ≤ a j`. Then `ζ a (T V) = ζ a V`. -/
theorem digitPoint_linearMap {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F}
    (det_ne_zero : T.det ≠ 0) (graded : DependsOnHeavier T a a) :
    A.digitPoint a (T ∘ V) = A.digitPoint a V := by
  rw [digitPoint, digitPoint,
    A.limitDigitFiltration_linearMap hV (A.eventually_comap_linearMap_eq det_ne_zero graded)]

variable {A} in
/-- A nonzero multiple of a local variable `V` has the digit point of `V`, as the factor is a unit
modulo large primes. So `ζ a (3 V) = ζ a V`, although `3 V` is zero modulo `3`; the rule that a
period records a residue asks that this residue be uniform. -/
theorem digitPoint_smul_right {r : 𝓞 F} (ne : r ≠ 0) :
    A.digitPoint a (r • V) = A.digitPoint a V :=
  A.digitPoint_linearMap hV (T := r • .id) (by simp [ne]) (by simp +contextual)

/-- For weights at most `ϱ` the digit points of the local variables `V` and `V'` are within `2 ϱ`
times the root of the entropy of `V - V'`. -/
theorem dist_digitPoint_le_mul_sqrt_entropy (hV' : DependsOnFinite V') (le : a ≤ ϱ • 1) :
    dist (A.digitPoint a V) (A.digitPoint a V') ≤ 2 * ϱ * √(entropy (V - V')) := by
  -- Passing to nearest points does not increase distances. Write `V = u W` and `V' = u' W`; the
  -- bound holds at each stage.
  obtain ⟨I, u, u', rfl, rfl⟩ := hV.exists_eq_comp_pattern_and hV'
  have hW := uniform_pattern I
  have limit (u) := A.represents_limitDigitFiltration a u hW
  rw [digitPoint, digitPoint]
  exact (dist_nearestLift_le ..).trans
    (le_of_tendsto' ((limit u).tendsto_dist (limit u')) (A.dist_restrict_apply_le hW le · u u'))

end Symmetries

/-! ### Norms and absorption, without full norm -/

/-- The inner product of `ζ a V` with a centered `η` is at least that of `τ a V` with the reduction
of `η`. -/
theorem inner_limitDigitFiltration_le_inner_digitPoint (η) [IsCentered η] :
    ⟪A.limitDigitFiltration a V, A.reduce η⟫ ≤ ⟪A.digitPoint a V, η⟫ := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_le_inner_nearest _ ⟨η, IsCentered.mem⟩

/-- For `η = ζ a V` equality holds. -/
theorem inner_reduce_digitPoint :
    ⟪A.limitDigitFiltration a V, A.reduce (A.digitPoint a V)⟫ = ‖A.digitPoint a V‖ ^ 2 := by
  rw [digitPoint]
  exact A.isConeEmbedding_reduce_centered.inner_apply_nearest _

/-- The digit point is no longer than the limit `τ a V`. -/
theorem norm_digitPoint_sq_le : ‖A.digitPoint a V‖ ^ 2 ≤ ‖A.limitDigitFiltration a V‖ ^ 2 := by
  rw [digitPoint]
  exact pow_le_pow_left₀ dist_nonneg (A.isConeEmbedding_reduce_centered.norm_nearest_le _) 2

section Bounds

variable (ha : IsCompactlySupported a)
include ha

/-- For weights of compact support, `‖ζ a V‖ ≤ ‖a‖`. -/
theorem norm_digitPoint_le : ‖A.digitPoint a V‖ ≤ profileNorm a :=
  Real.le_sqrt_of_sq_le (A.norm_digitPoint_sq_le.trans (A.norm_limitDigitFiltration_sq_le ha))

variable (Z) in
/-- The cone has no negatives, so upper bounds for `⟪·, 𝓘(Z)⟫` come from lower bounds for
`⟪·, 𝓘⁻(Z)⟫`, where `𝓘⁻(Z) = oppositeInfo A Z` stands for `-𝓘(Z)` if `Z` is uniform.
Let `a` have compact support and `V` depend on finitely many sites. With no relation between
`Z` and `V`, the product of `τ a V` with
the reduction of `𝓘⁻(Z)` is at least `-profileMass a`, where `profileMass a = ∑ ∫ a dμ / μ`. -/
theorem neg_profileMass_le_inner_oppositeInfo (hV : DependsOnFinite V) :
    -profileMass a ≤ ⟪A.limitDigitFiltration a V, A.reduce (oppositeInfo A Z)⟫ := by
  -- Both are limits of points modulo primes, where `profileMass a` is the product of the digit
  -- filtration with weight one.
  obtain ⟨J, u, rfl⟩ := hV.exists_eq_comp_pattern
  have o_lim : Represents (fun _ => oppositeInfo _ Z) (A.reduce (oppositeInfo A Z)) :=
    reduce_point _
  have τ_lim := A.represents_limitDigitFiltration a u (uniform_pattern J)
  -- So it is enough to bound the product at almost all stages.
  refine ge_of_tendsto (τ_lim.tendsto_inner o_lim) ?_
  filter_upwards [A.eventually_inner_sum_eq ha 1] with k inner_eq
  have mass_eq : ⟪A.digitFiltrationModP k a, 1⟫ = profileMass a := by
    simpa only [SpectralMeasure.piFiltration_one_eq, profileInner_one_right] using inner_eq
  -- At the stage `k` a restriction of the filtration `x` has `-⟪x, 1⟫ ≤ ⟪x.restrict, 𝓘⁻(Z)⟫`.
  rw [← mass_eq]
  exact CenteredFamily.neg_le_inner_restrict (uniform_pattern J)

variable (Z) in
/-- The same bound for the digit point: for `a` of compact support and `V` depending on finitely
many sites, `-profileMass a ≤ ⟪ζ a V, 𝓘⁻(Z)⟫`. -/
theorem neg_profileMass_le_inner_digitPoint (hV : DependsOnFinite V) :
    -profileMass a ≤ ⟪A.digitPoint a V, oppositeInfo A Z⟫ :=
  (A.neg_profileMass_le_inner_oppositeInfo Z ha hV).trans
    (A.inner_limitDigitFiltration_le_inner_digitPoint _)

end Bounds

/-- Independent information passes through the nearest lift. Let `f` be `ϱ` times the information
point of a variable `Z` independent of `V`. The nearest lift of the limit digit filtration `τ a V`
plus the reduction of `f` is the digit point `ζ a V` plus `f`. -/
theorem nearestLift_coneAdd_info (indep : Independent Z V) : letI f : A := ϱ • info _ Z
    A.nearestLift (A.limitDigitFiltration a V ∔ A.reduce f) = A.digitPoint a V ∔ f := by
  -- Both `τ` and `ζ` are orthogonal to `f`, so the projection formula `nearest_coneAdd` applies.
  set f : A := ϱ • info _ Z
  have hidden : ⟪f, A.digitPoint a V⟫ = ⟪A.reduce f, A.limitDigitFiltration a V⟫ := by
    rw [A.inner_limitDigitFiltration_info indep,
      indep.inner_eq_zero (dependsOnVar_info.nnreal_smul ϱ) dependsOnVar_digitPoint]
  rw [digitPoint] at hidden ⊢
  exact congrArg Subtype.val
    (A.isConeEmbedding_reduce_centered.nearest_coneAdd (y := ⟨f, IsCentered.mem⟩) hidden.le)

/-! ### Variables of full norm -/

variable {A}

/-- **If `‖ζ a V‖ = ‖a‖`, then `ζ a V` reduces to `τ a V`.** Let `a` have compact support, let `V`
depend on finitely many sites, and let `‖a‖ ^ 2 ≤ ‖ζ a V‖ ^ 2`. Then `V` has full norm and `ζ a V`
reduces to `τ a V`, as a projection that loses no norm does not move the point. -/
theorem hasFullNorm_and_reduce_eq (ha : IsCompactlySupported a) (hV : DependsOnFinite V)
    (long : profileInner a a ≤ ‖A.digitPoint a V‖ ^ 2) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  refine ⟨⟨ha, hV, by simpa using long.trans A.norm_digitPoint_sq_le⟩, ?_⟩
  have short : ‖A.limitDigitFiltration a V‖ ≤ ‖A.digitPoint a V‖ :=
    le_of_sq_le_sq ((A.norm_limitDigitFiltration_sq_le ha).trans long) dist_nonneg
  rw [digitPoint] at short ⊢
  exact A.isConeEmbedding_reduce_centered.apply_nearest_of_norm_le short

/-- Let `U` depend on finitely many sites, and let the coordinates of `V` be among those of `U`,
with the same weights. If `V` has full norm, then `⟪τ c U, τ a V⟫ ≥ ‖a‖ ^ 2`. -/
theorem HasFullNorm.profileInner_le_inner_of_eq_comp (full : A.HasFullNorm a V)
    (hU : DependsOnFinite U) (e : κ → κ') (weights : a = c ∘ e) (eq : V = (U · ∘ e)) :
    profileInner a a ≤ ⟪A.limitDigitFiltration c U, A.limitDigitFiltration a V⟫ := by
  -- The point `τ c U` absorbs `V`; apply the absorption bound.
  subst weights eq
  have absorbs : A.AbsorbsTranslation (c ∘ e) (U · ∘ e) (A.limitDigitFiltration c U) :=
    (A.absorbsTranslation_limitDigitFiltration hU).of_forall_eq fun i _ => ⟨e i, rfl, rfl⟩
  grw [full.profileInner_le_inner absorbs, inner_comm]

/-- **The absorption bound for points.** If `V` has full norm for `a` and the reduction of the
centered point `y` absorbs `V` in the weights `b`, then `⟨a, b⟩ ≤ ⟪ζ a V, y⟫`. -/
theorem HasFullNorm.profileInner_le_inner_digitPoint (h : A.HasFullNorm a V) {b} {y : A}
    [IsCentered y] (absorbs : A.AbsorbsTranslation b V (A.reduce y)) :
    profileInner a b ≤ ⟪A.digitPoint a V, y⟫ :=
  (h.profileInner_le_inner absorbs).trans (A.inner_limitDigitFiltration_le_inner_digitPoint y)

/-- **What is known is seen in full.** Let `V` have full norm, `‖τ a V‖ = ‖a‖`, and let it be a
function of a uniform variable `Y`. Then the inner product of the digit point `ζ a V` with the
information point `info _ Y` (of squared norm the entropy of `Y`) is the total weight
`profileMass a = ∑ ∫ a dμ / μ`. -/
theorem HasFullNorm.inner_digitPoint_info (h : A.HasFullNorm a V) {γ : Type} {Y : SampleSpace → γ}
    (hY : Uniform Y) (factors : V.FactorsThrough Y) :
    ⟪A.digitPoint a V, info _ Y⟫ = profileMass a := by
  -- For `≤`: the products with the opposite points `𝓘(Y)` and `𝓘⁻(Y)` have a sum at most zero.
  have upper : ⟪A.digitPoint a V, info _ Y⟫ ≤ profileMass a := by
    linarith [hY.isOpposite_oppositeInfo.inner_add_inner_nonpos (A.digitPoint a V),
      A.neg_profileMass_le_inner_digitPoint Y h.isCompactlySupported h.dependsOnFinite]
  -- For `≥`: the mass is the product with the weight one, in which `info _ Y` absorbs `V`.
  have absorbs : A.AbsorbsTranslation 1 V (A.reduce (info _ Y)) := by
    simpa using A.absorbsTranslation_info (ϱ := 1) hY.dependsOnFinite factors (by simp)
  exact upper.antisymm (h.profileInner_le_inner_digitPoint absorbs)

section Limits

variable {ι : Type} {l : Filter ι} [l.IsCountablyGenerated] {b : ι → κ → DigitProfile}
  {b' : κ → DigitProfile} (h : A.HasFullNorm a V) (le : ∀ n, b n ≤ a) (le' : b' ≤ a)
  (lim : ∀ᵐ μ, ∀ k i, Tendsto (b · k i μ) l (𝓝 (b' k i μ)))
include h le le' lim

/-- Let `V` have full norm for `a`. If weights `b n ≤ a` tend to `b' ≤ a` at almost all `μ`, then
`τ (b n) V` tends to `τ b' V`. -/
theorem HasFullNorm.tendsto_limitDigitFiltration :
    Tendsto (fun n => A.limitDigitFiltration (b n) V) l (𝓝 (A.limitDigitFiltration b' V)) := by
  -- The distance is the `L²` distance of the weights, which tends to zero.
  have mixed : Tendsto (fun n => profileInner (b n) b') l (𝓝 (profileInner b' b')) :=
    tendsto_profileInner h.isCompactlySupported le' le (fun _ => le') lim
      (by simp [tendsto_const_nhds])
  have squares : Tendsto (fun n => profileInner (b n) (b n)) l (𝓝 (profileInner b' b')) :=
    tendsto_profileInner h.isCompactlySupported le' le le lim lim
  have dist_eq (n) : dist (A.limitDigitFiltration (b n) V) (A.limitDigitFiltration b' V) =
      √(profileInner (b n) (b n) + profileInner b' b' - 2 * profileInner (b n) b') := by
    simp [← h.inner_limitDigitFiltration, le, le', inner_self, ← dist_sq_eq]
  simpa [tendsto_iff_dist_tendsto_zero (a := A.limitDigitFiltration b' V), dist_eq,
    two_mul (profileInner b' b')] using
    ((squares.add_const (profileInner b' b')).sub (mixed.const_mul 2)).sqrt

/-- The same for the digit points, as the nearest point depends continuously on the limit. -/
theorem HasFullNorm.tendsto_digitPoint :
    Tendsto (fun n => A.digitPoint (b n) V) l (𝓝 (A.digitPoint b' V)) := by
  have continuous : Continuous A.nearestLift :=
    (LipschitzWith.mk_one dist_nearestLift_le).continuous
  simpa only [digitPoint] using! (continuous.tendsto _).comp
    (h.tendsto_limitDigitFiltration le le' lim)

end Limits

end FiltrationCone


