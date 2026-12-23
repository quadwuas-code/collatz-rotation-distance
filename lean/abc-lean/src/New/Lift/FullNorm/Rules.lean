import New.Lift.FullNorm.Main

/-!
# Rules for digit points of full norm

This file of step 6 (*Lift*) gives the rules of calculation for digit points used by
`New.WittVanishing` and `New.Zeta`. Let `X` (the `A` of `Main`) be the filtration cone over a number
field `F`, `V` a random vector of integers, `a` a family of digit profiles and
`ζ a V = X.digitPoint a V`. If `V` has *full norm* for `a` (`HasFullNorm`), then `ζ a V` reduces to
the limit digit filtration modulo large primes (`FullNorm.Main`), so the rules modulo primes hold
over `F`. `𝓘(Z) = info X Z` is the point of squared norm the entropy of `Z`. In order:

* The map `b ↦ ζ b V` is isometric and additive on `b ≤ a` (`inner_digitPoint_of_le`,
  `HasFullNorm.digitPoint_add`).
* Absorption: given `Z`, translation by a function `V'` of `Z` is invisible. If `V` is independent
  of `Z` and `a ≤ ϱ`, then `ζ a (V + V') ∔ ϱ 𝓘(Z) = ζ a V ∔ ϱ 𝓘(Z)` (`digitPoint_add_coneAdd_info`,
  the form to cite; in general `digitPoint_add_coneAdd_of_absorbsTranslation`).
* `⟪x, ζ a V⟫ ≥ 0` for centered `x` on finitely many coordinates (*sites*) of the sample space
  (`inner_digitPoint_nonneg`). So absorption by `ϱ 𝓘(Z)` also holds beside any centered point
  that depends only on `Z` (`digitPoint_add_coneAdd_coneAdd_info`).
* The supply of full norm: the conjugates of an integer that is uniform modulo `p ^ r`
  (`IsPeriodSum.hasFullNorm_hom`, last section).
-/

open Function Discrete CatZeroCone NumberField ModP ModP.DigitProfile Module
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

/-- **Adding a point of a large box makes a lattice variable nearly independent.** Let `Z` depend on
finitely many sites, and let `V` be a function of `Z` with values in a lattice `Λ`. There are
variables `D`, `S`, each independent of `Z`, such that `D + V - S` has arbitrarily small entropy. -/
theorem _root_.Discrete.DependsOnFinite.exists_sqrt_entropy_add_sub_le {Λ α : Type} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {V : SampleSpace → Λ} {Z : SampleSpace → α}
    (hZ : DependsOnFinite Z) (hV : V.FactorsThrough Z) {δ : ℝ} (pos : 0 < δ) :
    ∃ D S : SampleSpace → Λ, Independent D Z ∧ Independent S Z ∧ √(entropy (D + V - S)) ≤ δ := by
  -- Let `D` be uniform in a box whose side `q` is `K ^ 4` times larger than `V`, and let `S` be the
  -- remainder of `D + V` modulo `q`. They differ by a rare carry.
  let ω := finBasis ℤ Λ
  obtain ⟨B, short⟩ := exists_coordLE ω (hZ.of_factorsThrough hV).finite_range
  obtain ⟨K, one_le, large⟩ : ∃ K : ℕ, 1 ≤ K ∧ 2 * √(finrank ℤ Λ) / K ≤ δ :=
    ((Filter.eventually_ge_atTop 1).and
      ((tendsto_const_div_atTop_nhds_zero_nat _).eventually_le_const pos)).exists
  let q := K ^ 4 * B + 1
  obtain ⟨E, hE, apart⟩ := hZ.exists_uniform_independent (Fin (finrank ℤ Λ) → ZMod q)
  let D := boxRep ω ∘ E
  let S := boxRep ω ∘ coordMod ω q ∘ (D + V)
  -- As `D + V` is uniform modulo `q` given `Z`, its remainder is independent of `Z`.
  have flat : UniformMod q (D + V) Z := (uniformMod_boxRep ω hE apart).add hV
  have fills : FillsBox ω q B (D + V) :=
    (fillsBox_boxRep ω hE).add (apart.mono (.comp_left .rfl _) hV) short
  refine ⟨D, S, apart.comp_left _, flat.independent.comp_left (boxRep ω), ?_⟩
  calc √(entropy (D + V - S)) ≤ 2 * √(Fintype.card (Fin (finrank ℤ Λ))) / K :=
        fills.sqrt_entropy_sub_boxRep_le (mod_cast one_le) (by simp [q])
    _ ≤ δ := by rwa [Fintype.card_fin]

/-! ### First properties of the points -/

variable {F : Type} [Field F] [NumberField F] {κ κ' ι α β : Type} [Fintype κ] [Fintype κ']
  {a b : κ → DigitProfile} {a' : κ' → DigitProfile} {V V' : SampleSpace → κ → 𝓞 F}
  {U : SampleSpace → κ' → 𝓞 F} {Z : SampleSpace → α} {Z' : SampleSpace → β} {ϱ : ℝ≥0}
  {X : FiltrationCone F}

namespace HasFullNorm

/-- If `V` has full norm for `a` and `b, c ≤ a`, the inner product of `ζ b V` and `ζ c V` is that of
the profiles `b` and `c`. -/
theorem inner_digitPoint_of_le (h : HasFullNorm X a V) {c} (le : b ≤ a) (le' : c ≤ a) :
    ⟪X.digitPoint b V, X.digitPoint c V⟫ = profileInner b c := by
  rw [← X.isConeEmbedding_reduce.map_inner, (h.of_le le).reduce_digitPoint,
    (h.of_le le').reduce_digitPoint, h.inner_limitDigitFiltration le le']

theorem norm_sq_eq (h : HasFullNorm X a V) : ‖X.digitPoint a V‖ ^ 2 = profileInner a a :=
  (inner_self _).symm.trans (h.inner_digitPoint_of_le le_rfl le_rfl)

/-- If `V` has full norm for `a`, then `‖ζ a V‖ = ‖a‖`. -/
theorem norm_eq (h : HasFullNorm X a V) : ‖X.digitPoint a V‖ = profileNorm a := by
  rw [profileNorm, ← h.norm_sq_eq, Real.sqrt_sq (CatZeroCone.norm_nonneg _)]

/-- A vector on finitely many sites whose digit point is as long as `ζ a V` has full norm too. -/
theorem of_norm_eq (h : HasFullNorm X a V) (hV' : DependsOnFinite V')
    (eq : ‖X.digitPoint a V'‖ = ‖X.digitPoint a V‖) : HasFullNorm X a V' :=
  (hasFullNorm_and_reduce_eq h.isCompactlySupported hV' (by rw [eq, h.norm_sq_eq])).1

/-- The reduction of a digit point of full norm absorbs `V` for the weights `a`. -/
theorem absorbsTranslation (h : HasFullNorm X a V) :
    X.AbsorbsTranslation a V (X.reduce (X.digitPoint a V)) :=
  h.reduce_digitPoint ▸ X.absorbsTranslation_limitDigitFiltration h.dependsOnFinite

/-- Let `V` have full norm for sums `a k` of `e k` periods `(t, p t]` (`IsPeriodSum`). If a uniform
vector `E` of residues modulo the `p ^ e k` determines `V`, then `ζ a V = 𝓘(E)`. -/
theorem digitPoint_eq_info_of_isPeriodSum (h : HasFullNorm X a V) {p : ℕ} {e : κ → ℕ}
    (fills : ∀ k, IsPeriodSum p (e k) (a k)) {E : SampleSpace → ∀ k, ZMod (p ^ e k)}
    (flat : Uniform E) (hV : V.FactorsThrough E) : digitPoint a V = info X E := by
  -- Both squared norms and the inner product equal `‖a‖ ^ 2`.
  have long : ‖info X E‖ ^ 2 = profileInner a a :=
    norm_info_sq_eq_profileInner X fills flat (by simp [Nat.card_pi])
  have seen : ⟪digitPoint a V, info X E⟫ = profileInner a a := by
    rw [h.inner_digitPoint_info flat hV, profileInner_eq_profileMass fun k => (fills k).eq_one]
  exact eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by linarith [h.norm_sq_eq])

/-- **Absorption of a translation.** Let `V` have full norm for `a` (`HasFullNorm`), let `V'` depend
on finitely many sites, and let `y` be a point with `⟪ζ a V, y⟫ ≤ 0` whose reduction modulo large
primes (`reduce`) absorbs `V'` in `a`. Then `ζ a (V + V') ∔ y = ζ a V ∔ y`: beside `y` the
translation by `V'` is not seen. To absorb (`AbsorbsTranslation`) imitates determining the digits
of `V'` that `a` weighs; for `a ≤ 1` the reduction of `𝓘(V')` does so. -/
theorem digitPoint_add_coneAdd_of_absorbsTranslation (h : HasFullNorm X a V) {y : X}
    (absorbs : X.AbsorbsTranslation a V' (X.reduce y)) (hV' : DependsOnFinite V')
    (obtuse : ⟪X.digitPoint a V, y⟫ ≤ 0) :
    X.digitPoint a (V + V') ∔ y = X.digitPoint a V ∔ y := by
  -- The identity holds for the limits modulo large primes, and both have full norm, so they lift.
  have embeds := X.isConeEmbedding_reduce
  replace obtuse : ⟪X.reduce y, X.limitDigitFiltration a V⟫ ≤ 0 := by
    rwa [← h.reduce_digitPoint, embeds.map_inner, inner_comm]
  obtain ⟨sum : HasFullNorm X a (V + V'), limits⟩ :=
    h.add_and_coneAdd_eq_of_absorbsTranslation absorbs hV' obtuse
  refine embeds.isometry.injective ?_
  rw [embeds.map_coneAdd, embeds.map_coneAdd, sum.reduce_digitPoint, h.reduce_digitPoint, limits]

/-- **Absorption by an information point**, the common case. Let `V` have full norm for profiles
`a ≤ ϱ` and be independent of `Z`, and let `V'` be a function of `Z`. Then
`ζ a (V + V') ∔ ϱ 𝓘(Z) = ζ a V ∔ ϱ 𝓘(Z)`, as `(V + V', Z)` and `(V, Z)` determine each other. -/
theorem digitPoint_add_coneAdd_info (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) (le : a ≤ ϱ • 1) :
    X.digitPoint a (V + V') ∔ ϱ • info X Z = X.digitPoint a V ∔ ϱ • info X Z :=
  h.digitPoint_add_coneAdd_of_absorbsTranslation (X.absorbsTranslation_info indep.right hV' le)
    (indep.right.of_factorsThrough hV')
    (indep.inner_nonpos dependsOnVar_digitPoint (dependsOnVar_info.nnreal_smul ϱ))

/-- The sum of a vector of full norm and an independent vector has full norm. -/
theorem add_of_independent (h : HasFullNorm X a V) (indep : Independent V V') :
    HasFullNorm X a (V + V') := by
  -- A large multiple of `𝓘(V')` absorbs `V'` and is orthogonal to the limit for `V`.
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  let ξ := X.reduce (ϱ • info X V')
  have absorbs : X.AbsorbsTranslation a V' ξ := X.absorbsTranslation_info indep.right .rfl le
  have orthogonal : ⟪ξ, X.limitDigitFiltration a V⟫ = 0 :=
    X.inner_limitDigitFiltration_info indep.symm
  exact (h.add_and_coneAdd_eq_of_absorbsTranslation absorbs indep.right orthogonal.le).1

/-- Let `V` have full norm for `a` and be independent of `Z`, and let `V'` be a function of `Z`.
Then `⟪x, ζ a (V + V')⟫ ≤ 0` for all points `x` that depend only on `Z` (`DependsOnVar`, which
imitates measurability with respect to `Z`). If `x` is also centered (`IsCentered`, like a variable
of mean zero), the product is zero by `inner_digitPoint_nonneg`: `Z` depends on finitely many sites,
and `V + V'` has full norm (`add_of_independent`). -/
theorem inner_digitPoint_add_nonpos (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) {x : X} (hx : DependsOnVar x Z) :
    ⟪x, digitPoint a (V + V')⟫ ≤ 0 := by
  -- Beside a large multiple `f` of `𝓘(Z)` the summand `V'` may be dropped, and `x` sees only `f`.
  obtain ⟨ϱ, le⟩ := exists_le_smul_one a
  have on_Z : DependsOnVar (ϱ • info X Z) Z := dependsOnVar_info.nnreal_smul ϱ
  set f := ϱ • info X Z
  rw [← add_le_iff_nonpos_left (b := ⟪x, f⟫)]
  calc ⟪x, digitPoint a (V + V')⟫ + ⟪x, f⟫ ≤ ⟪x, digitPoint a V ∔ f⟫ := by
        grw [inner_add_inner_le, h.digitPoint_add_coneAdd_info indep hV' le]
    _ ≤ ⟪x, f⟫ := by
        simpa only [inner_comm x] using indep.inner_coneAdd_le dependsOnVar_digitPoint on_Z hx

/-! ### Operations that preserve full norm -/

/-- If all coordinates have one profile, a linear map of nonzero determinant preserves full norm. -/
theorem linearMap {γ : DigitProfile} (h : HasFullNorm X (fun _ => γ) V)
    {T : (κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F} (hT : T.det ≠ 0) : HasFullNorm X (fun _ => γ) (T ∘ V) :=
  h.of_norm_eq (h.dependsOnFinite.comp T)
    (by rw [X.digitPoint_linearMap h.dependsOnFinite hT (by simp)])

/-- If `V` has full norm for the constant family `γ`, then so have its Taylor coefficients at any
`s`. -/
theorem chart_comp {γ : DigitProfile} (h : HasFullNorm X (fun _ => γ) V)
    {P : SpectralMeasure.PolynomialCoords κ} (s) : HasFullNorm X (fun _ => γ) (P.chart s ∘ V) :=
  h.linearMap (T := (P.chart s).toLinearMap) (P.chart s).isUnit_det'.ne_zero

/-- Let the Taylor coefficients of `V` at `s` have full norm for `b`. If the weights `b` drop by at
most `μ` from one order to the next (`HasSmallGaps`), then their digit point for `b` is a condition
of value `⟨a, b⟩` at `s` for the weights `a` (`IsLocalDegreeCondition`). -/
theorem isLocalDegreeCondition_digitPoint {P : SpectralMeasure.PolynomialCoords κ} {s}
    (h : HasFullNorm X b (P.chart s ∘ V)) (small : P.HasSmallGaps b) :
    IsLocalDegreeCondition P a V s (profileInner a b) (X.digitPoint b (P.chart s ∘ V)) :=
  ⟨b, _, h.isCompactlySupported, h.absorbsTranslation,
    by simpa using small.forcesLocalParabolicDegree⟩

open ParabolicBundle in
/-- The parabolic degree bound (`le_inner_reduce_fibre_hnFiltration`) at full norm: it holds over
`F`, for the digit point and the value at `u` of the Harder–Narasimhan filtration itself. -/
theorem le_inner_fibre_hnFiltration [Fintype ι] {P : SpectralMeasure.PolynomialCoords κ} {u : 𝓞 F}
    (h : HasFullNorm X a (P.chart u ∘ V)) {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F}
    (nodes : ∀ i, ν i = (node i).map (algebraMap _ F)) (off : ↑(u : F) ∉ Set.range ν)
    (interlaced : P.IsChain Interlaced a) {y : ι → X} {d : ι → ℝ}
    (test : ∀ i, IsLocalDegreeCondition P a V (node i) (d i) (y i)) :
    ∑ i, d i - P.orbitDegreeBound a ≤
      ⟪X.digitPoint a (P.chart u ∘ V), (hnFiltration ν y).fibre (u : F)⟫ := by
  rw [← X.isConeEmbedding_reduce.map_inner, h.reduce_digitPoint]
  exact le_inner_reduce_fibre_hnFiltration nodes off interlaced h test

/-! ### Pairs of families and sums of profiles -/

/-- If `V` has full norm for `a + b`, the inner product of `ζ a V` and `ζ b V` is that of `a` and
`b`. -/
theorem inner_digitPoint (h : HasFullNorm X (a + b) V) :
    ⟪X.digitPoint a V, digitPoint b V⟫ = profileInner a b :=
  h.inner_digitPoint_of_le (by simp) (by simp)

/-- If `V` has full norm for `a + b`, then `ζ (a + b) V = ζ a V ∔ ζ b V`. -/
theorem digitPoint_add (h : HasFullNorm X (a + b) V) :
    X.digitPoint (a + b) V = digitPoint a V ∔ digitPoint b V := by
  refine X.isConeEmbedding_reduce.isometry.injective ?_
  rw [X.isConeEmbedding_reduce.map_coneAdd, h.reduce_digitPoint, h.limitDigitFiltration_add,
    (h.of_le (by simp)).reduce_digitPoint, (h.of_le (by simp)).reduce_digitPoint]

/-- If the joint vector `(V, U)` has full norm for `(a, a')`, its point is `ζ a V ∔ ζ a' U`. -/
theorem digitPoint_sumElim (h : HasFullNorm X (Sum.elim a a') (concat V U)) :
    X.digitPoint (Sum.elim a a') (concat V U) = digitPoint a V ∔ digitPoint a' U := by
  have split : Sum.elim a a' = Sum.elim a (0 : κ' → _) + Sum.elim (0 : κ → _) a' := by
    simp [← Sum.elim_add_add]
  rw [split] at h ⊢
  rw [h.digitPoint_add, ← X.digitPoint_comp .inl h.dependsOnFinite (by simp),
    ← X.digitPoint_comp .inr h.dependsOnFinite (by simp)]
  rfl

/-- If `V` has full norm for `∑ i ∈ I, a i`, its digit point is the sum under `∔` of the
`ζ (a i) V`. -/
theorem digitPoint_sum {I : Finset ι} {a : ι → κ → DigitProfile}
    (h : HasFullNorm X (∑ i ∈ I, a i) V) :
    X.digitPoint (∑ i ∈ I, a i) V = coneSum I fun i => digitPoint (a i) V := by
  symm
  refine coneSum_induction_on
    (P := fun J x => HasFullNorm X (∑ i ∈ J, a i) V → x = digitPoint (∑ i ∈ J, a i) V) I
    (fun _ => X.digitPoint_zero.symm) (fun i _ J hi x ih full => ?_) h
  rw [Finset.sum_cons] at full ⊢
  rw [ih (full.of_le (by simp)), full.digitPoint_add]

/-- Let `Z` and `Z'` be independent, `V` a function of `Z`, and `V'` a function of `Z'` of full norm
for `a ≤ ϱ`. The nearest point to `ζ a (V + V') ∔ ϱ 𝓘(Z)` among those that depend only on `Z'`
(`condProj`, like a conditional expectation) is `ζ a V'`. -/
theorem condProj_digitPoint_add_coneAdd_info (h : HasFullNorm X a V') (indep : Independent Z Z')
    (hV : V.FactorsThrough Z) (hV' : V'.FactorsThrough Z') (le : a ≤ ϱ • 1) :
    condProj Z' (digitPoint a (V + V') ∔ ϱ • info X Z) = digitPoint a V' := by
  -- Beside `ϱ 𝓘(Z)` the summand `V` may be dropped; then the projection removes the independent
  -- term.
  rw [add_comm, h.digitPoint_add_coneAdd_info (indep.symm.mono hV' .rfl) hV le, coneAdd_comm]
  exact indep.condProj_coneAdd_eq_right (dependsOnVar_info.nnreal_smul ϱ)
    (dependsOnVar_digitPoint.mono hV')

/-- **Acuteness.** The digit point of a vector of full norm has a nonnegative inner product with
every centered point `x` that depends on finitely many sites (`IsFinitelySupported`). The last
hypothesis is needed: if `ζ a V = 𝓘(E) ≠ 0` for a uniform `E`, the centered point that serves as
`-𝓘(E)` (`oppositeInfo`) has a negative inner product with it.
It lets one drop a term from `⟪x ∔ x', ζ a V⟫ ≥ ⟪x, ζ a V⟫ + ⟪x', ζ a V⟫` (`Zeta.FixedPrime`). -/
theorem inner_digitPoint_nonneg (h : HasFullNorm X a V) {x : X} [IsCentered x]
    (hx : IsFinitelySupported x) : 0 ≤ ⟪x, digitPoint a V⟫ := by
  -- Let `x` and `V` depend only on `Z`. Let `D`, `S` be independent of `Z`, with `D + V` nearly
  -- equal to `S`.
  obtain ⟨I, hI⟩ := hx
  let Z := pair (pattern I) V
  have hZ : DependsOnFinite Z := (dependsOnFinite_pattern I).prodMk h.dependsOnFinite
  replace hI : DependsOnVar x Z := hI.pair_left V
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  suffices ∀ δ > 0, 0 ≤ ⟪digitPoint a V, x⟫ + 2 * ϱ * δ * ‖x‖ by
    simpa [inner_comm] using le_apply_zero this
  intro δ δ_pos
  obtain ⟨D, S, fresh : Independent D Z, indep : Independent S Z, carry⟩ :=
    hZ.exists_sqrt_entropy_add_sub_le (factorsThrough_pair_right ..) δ_pos
  have near : dist (X.digitPoint a (D + V)) (digitPoint a S) ≤ 2 * ϱ * δ := by
    grw [X.dist_digitPoint_le_mul_sqrt_entropy
      (fresh.left.add h.dependsOnFinite) indep.left bounded, carry]
  -- The point `x` does not see `n = ϱ 𝓘(D)`, and beside `n` the summand `D` may be dropped.
  let n := ϱ • info X D
  have on_D : DependsOnVar n D := dependsOnVar_info.nnreal_smul ϱ
  have absorbed := calc ⟪x, digitPoint a (D + V)⟫
    _ = ⟪x, digitPoint a (D + V)⟫ + ⟪x, n⟫ := by rw [fresh.symm.inner_eq_zero hI on_D, add_zero]
    _ ≤ ⟪x, digitPoint a V ∔ n⟫ := by
        grw [inner_add_inner_le, add_comm D,
          h.digitPoint_add_coneAdd_info fresh.of_pair_right.symm .rfl bounded]
    _ = ⟪digitPoint a V, x⟫ := by
        rw [inner_comm, coneAdd_comm,
          fresh.inner_coneAdd_left on_D (dependsOnVar_digitPoint.pair_right _) hI]
  calc 0 = ⟪digitPoint a S, x⟫ := (indep.inner_eq_zero dependsOnVar_digitPoint hI).symm
    _ ≤ ⟪digitPoint a (D + V), x⟫ + 2 * ϱ * δ * ‖x‖ := inner_le_inner_add_of_dist_le near x
    _ ≤ _ := by grw [inner_comm, absorbed]

/-- **Absorption beside a centered point.** Let `V` have full norm for the weights `a ≤ ϱ` on its
digits and be independent of `Z`, let `V'` be a function of `Z`, and let the centered point `y`
depend only on `Z`. Then `ζ a (V + V') ∔ y ∔ ϱ 𝓘(Z) = ζ a V ∔ (y ∔ ϱ 𝓘(Z))`. The case `y = 0` is
`digitPoint_add_coneAdd_info`; the general case needs an argument, as `∔` is not associative. -/
theorem digitPoint_add_coneAdd_coneAdd_info (h : HasFullNorm X a V) (indep : Independent V Z)
    (hV' : V'.FactorsThrough Z) (le : a ≤ ϱ • 1) {y : X} [IsCentered y] (hy : DependsOnVar y Z) :
    X.digitPoint a (V + V') ∔ y ∔ ϱ • info X Z = X.digitPoint a V ∔ (y ∔ ϱ • info X Z) := by
  -- Put `x = ζ a (V + V')` and `n = ϱ 𝓘(Z)`. Beside `n` the point `x` is `ζ a V`, which `y` does
  -- not see, and `y` is acute to `x`. So `n, x` split `y`: add `y` last.
  have absorbs := h.digitPoint_add_coneAdd_info indep hV' le
  have on_V : DependsOnVar (X.digitPoint a V) V := dependsOnVar_digitPoint
  have hn : DependsOnVar (ϱ • info X Z) Z := dependsOnVar_info.nnreal_smul ϱ
  set x := X.digitPoint a (V + V')
  set n := ϱ • info X Z
  have acute : 0 ≤ ⟪y, x⟫ := (h.add_of_independent (indep.mono .rfl hV')).inner_digitPoint_nonneg
    (hy.isFinitelySupported indep.right)
  have splits : Splits n x y := .of_le <|
    calc ⟪y, n ∔ x⟫ = ⟪digitPoint a V ∔ n, y⟫ := by rw [coneAdd_comm, absorbs, inner_comm]
      _ ≤ ⟪n, y⟫ := indep.inner_coneAdd_le on_V hn hy
      _ ≤ ⟪y, n⟫ + ⟪y, x⟫ := by grw [← acute, add_zero, inner_comm]
  calc x ∔ y ∔ n = n ∔ x ∔ y := by rw [splits.coneAdd_assoc, coneAdd_comm]
    _ = digitPoint a V ∔ n ∔ y := by rw [coneAdd_comm n, absorbs]
    _ = digitPoint a V ∔ (y ∔ n) := by rw [indep.coneAdd_assoc on_V hn hy, coneAdd_comm n]

end HasFullNorm

/-! ### Images of a ring element under splitting homomorphisms

The running example is `R = (𝓞 F) ^ ι` for Galois `F`, with the conjugates `C` of the entries
(`SplittingHoms`; the maps are called *sheets*) and an integral basis; another is `ℤ ^ κ` with
its coordinates. From here on `V`, `U` take values in `R`, and `C ∘ V` is the vector of the images
of `V` in `𝓞 F`. A prime over `p` is fixed;
*reduced* means reduced at that prime, while digits are still read at primes that tend to infinity.
`UniformMod m V Z` says that the class of `V` modulo `m` is uniform and independent of `Z`;
the variable `Z` is carried along so that the hypothesis can be used as it arises. `boxRep` takes
least residues as coordinates, and `C.prod ∘ pair V U` joins the images of `V` and `U`. The weights
`θ` are a sum of `r` *periods* `(t, p t]` (`IsPeriodSum p r θ`), and `a` lies *under* `θ` if `θ` is
one wherever some `a k` is nonzero (`(a k).IsSupportedIn θ`). Some lemmas
in `IsPeriodSum` restate those in `HasFullNorm` for uniform `V`. -/

variable {R : Type} [CommRing R] {C : SplittingHoms F R κ} {U V T : SampleSpace → R} {p q r : ℕ}

/-- If the images of the pair `(V, U)` have full norm for `(a, b)`, their point is
`ζ a V ∔ ζ b U`. -/
theorem HasFullNorm.digitPoint_prod (h : HasFullNorm X (Sum.elim a b) (C.prod ∘ pair V U)) :
    X.digitPoint (Sum.elim a b) (C.prod ∘ pair V U) =
      X.digitPoint a (C ∘ V) ∔ X.digitPoint b (C ∘ U) :=
  digitPoint_sumElim (V := C ∘ V) h

/-- Beside the point `𝓘(Z)`, of squared norm the entropy of `Z`, an independent variable may be
scaled and translated by a function of `Z`. Let `V`, `T` be random elements of the ring `R`, and `C`
the ring maps that take them to vectors over `𝓞 F` (`SplittingHoms`). Let `C ∘ V` have full norm
for digit weights `a ≤ 1`, let `V` be independent of `Z`, `T` a function of `Z`, and `q ≠ 0` a
natural number. Then `ζ a (C ∘ (T + q V)) ∔ 𝓘(Z) = ζ a (C ∘ V) ∔ 𝓘(Z)` for the cone's sum `∔`. -/
theorem SplittingHoms.digitPoint_add_smul_coneAdd_info (h : HasFullNorm X a (C ∘ V))
    (indep : Independent V Z) (hT : T.FactorsThrough Z) (hq : q ≠ 0) (le : a ≤ 1) :
    X.digitPoint a (C ∘ (T + q • V)) ∔ info X Z = X.digitPoint a (C ∘ V) ∔ info X Z := by
  -- The vector `W` of the images of `q V` has the same point as that of `V`, so it has full norm.
  -- Beside `𝓘(Z)` its translation by the images of `T` is absorbed.
  let W := (q : 𝓞 F) • C ∘ V
  have apart : Independent W Z := indep.comp_left ((q : 𝓞 F) • C ·)
  have same : X.digitPoint a W = X.digitPoint a (C ∘ V) :=
    digitPoint_smul_right h.dependsOnFinite (mod_cast hq)
  have full : HasFullNorm X a W := h.of_norm_eq apart.left congr(‖$same‖)
  have image : C ∘ (T + q • V) = W + C ∘ T := by simp [W, funext_iff, add_comm]
  calc X.digitPoint a (C ∘ (T + q • V)) ∔ info X Z
    _ = X.digitPoint a (W + C ∘ T) ∔ info X Z := by rw [image]
    _ = X.digitPoint a W ∔ info X Z := by
        simpa using full.digitPoint_add_coneAdd_info (ϱ := 1) apart (hT.comp_left _) (by simpa)
    _ = X.digitPoint a (C ∘ V) ∔ info X Z := by rw [same]

namespace IsPeriodSum

variable {θ : DigitProfile}

/-- **Digits read residues modulo `p ^ r`.** Let `𝔭` be a prime of `F` over `p`, `θ` a sum of `r`
periods `(t, p t]` (`IsPeriodSum`), and `V` a random element of `R` that is uniform modulo `p ^ r`
(given any `Z`, which plays no part). Give the weights `θ` to each of the images `C ∘ V` of `V` in
`𝓞 F` (`SplittingHoms`). Their digit point and `𝓘(V mod p ^ r)` have the same reduction at `𝔭`; the
class is read as the residues of the coordinates of `V` in the `ℤ`-basis `C.basis` of `R`. -/
theorem red_digitPoint {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} (h : IsPeriodSum 𝔭.p r θ)
    (hV : UniformMod (𝔭.p ^ r) V Z) :
    𝔭.red (X.digitPoint (fun _ => θ) (C ∘ V)) =
      𝔭.red (info X (coordMod C.basis (𝔭.p ^ r) ∘ V)) := by
  -- The images of `V` are `T` times its integer coordinates `N`, and `T` is nonsingular. For equal
  -- weights on all sheets this is a symmetry, and the digits of `N` read its residues.
  classical
  let ω := C.basis
  let T := (Matrix.of fun k j => C (ω j) k).toLin'
  let N (o k) : 𝓞 F := ω.repr (V o) k
  have det : T.det ≠ 0 := by simpa [T] using C.det_ne_zero
  have image (o k) : C (V o) k = T (N o) k :=
    calc _ = C (∑ j, ω.repr (V o) j • ω j) k := by rw [ω.sum_repr]
      _ = _ := by simp [T, N, Matrix.mulVec, dotProduct, mul_comm]
  have local_N : DependsOnFinite N := hV.dependsOnFinite.comp fun x k => (ω.repr x k : 𝓞 F)
  calc _ = 𝔭.red (X.digitPoint (fun _ => θ) (T ∘ N)) :=
        congr(𝔭.red (X.digitPoint _ $(funext₂ image)))
    _ = 𝔭.red (X.digitPoint (fun _ => θ) N) := by rw [X.digitPoint_linearMap local_N det (by simp)]
    _ = _ := X.red_digitPoint_pi (ZMod.ker_intCastRingHom_pow _) (fun _ => h)
        (hV.dependsOnFinite.comp ω.equivFun) hV.uniform

variable (h : IsPeriodSum p r θ)
include h

/-- A variable uniform modulo `p ^ r` has a digit point of the largest possible norm for weights
that describe this residue. Let `R` be a ring with a `ℤ`-basis and ring maps `C` to
`𝓞 F` that split it (`SplittingHoms`), both indexed by `κ`, so that `C ∘ V` is the vector of the
images of `V`, for example its conjugates. If `IsPeriodSum p r θ` and `V` is uniform modulo `p ^ r`,
the digit point of `C ∘ V` with the weights `θ` on all coordinates has the `L²` norm of these
weights (`HasFullNorm`). -/
theorem hasFullNorm_hom (hV : UniformMod (p ^ r) V Z) :
    HasFullNorm X (fun _ => θ) (C ∘ V) := by
  -- Modulo a prime over `p` the digit point is the information point of the class.
  have := Fact.mk h.prime
  obtain ⟨v, rfl⟩ := exists_prime_above F p
  exact (hasFullNorm_and_reduce_eq_of_red_eq (fun _ => h) (hV.dependsOnFinite.comp _) hV.uniform
    (by simp [Nat.card_fun]) (h.red_digitPoint hV)).1

/-- If `E` is a uniform class modulo `p ^ r`, the digit point of its least representative (`boxRep`)
for a period sum of `r` periods is `𝓘(E)`. -/
theorem digitPoint_eq_info {E : SampleSpace → κ → ZMod (p ^ r)} (hE : Uniform E) :
    X.digitPoint (fun _ => θ) (C ∘ boxRep C.basis ∘ E) = info X E :=
  have full := h.hasFullNorm_hom (uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit)
  full.digitPoint_eq_info_of_isPeriodSum (fun _ => h) hE (.comp_left .rfl (C ∘ boxRep _))

/-- **Uniform boxes have full norm.** The least representatives of a uniform vector of residues
modulo `p ^ r` have full norm for a period sum of `r` periods, such as the weight one on `n` digits
over an interval of ratio `p ^ w` with `r = n w`. They serve as independent summands (noise). -/
theorem hasFullNorm_val {E : SampleSpace → κ → ZMod (p ^ r)} (hE : Uniform E) :
    HasFullNorm X (fun _ => θ) fun o k => (E o k).val := by
  -- The least representatives are an integer vector `V`, uniform modulo `p ^ r`, read in `𝓞 F`.
  have := Fact.mk h.prime
  let V := boxRep (Pi.basisFun ℤ κ) ∘ E
  have flat : UniformMod (p ^ r) V := uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit
  have image : SplittingHoms.intCoordinates F κ ∘ V = fun o k => ((E o k).val : 𝓞 F) := by
    simp [V, funext_iff, boxRep, SplittingHoms.intCoordinates]
  exact image ▸ h.hasFullNorm_hom flat

variable (ha : ∀ k, (a k).IsSupportedIn θ)
include ha

/-- If `V` is uniform modulo `p ^ r`, it has full norm for all profiles under `θ`, as these are at
most a multiple of `θ`. -/
theorem hasFullNorm (hV : UniformMod (p ^ r) V Z) : HasFullNorm X a (C ∘ V) :=
  (h.hasFullNorm_hom hV).of_isSupportedIn ha

/-- **Change of variables.** Let the pair `(V, U)` of random elements of `R` be uniform modulo
`p ^ r`, let `θ` be a sum of `r` periods `(t, p t]` (`IsPeriodSum`) that equals one wherever some
`a k` is nonzero (`ha`), and let `b ≤ a`. For the vectors of images under `C` (`SplittingHoms`),
`ζ b (C ∘ (U + V)) ∔ ζ a (C ∘ V) = ζ b (C ∘ U) ∔ ζ a (C ∘ V)`: beside the digits of `V` weighted by
`a`, the smaller weights `b` do not see the translation by `V`. -/
theorem digitPoint_add_coneAdd (le : b ≤ a) (uniform : UniformMod (p ^ r) (pair V U)) :
    X.digitPoint b (C ∘ (U + V)) ∔ X.digitPoint a (C ∘ V) =
      X.digitPoint b (C ∘ U) ∔ X.digitPoint a (C ∘ V) := by
  -- The pair and both members have full norm, so the points of `V` and `U` are orthogonal. Then
  -- the point of `V` absorbs `V`.
  have hV : HasFullNorm X a (C ∘ V) := h.hasFullNorm ha uniform.fst
  have hb (k) : (b k).IsSupportedIn θ := (ha k).of_le (le k)
  have hU : HasFullNorm X b (C ∘ U) := h.hasFullNorm hb uniform.snd
  have both : HasFullNorm X (Sum.elim a b) (C.prod ∘ pair V U) :=
    h.hasFullNorm (Sum.rec ha hb) uniform
  set x := X.digitPoint a (C ∘ V)
  set y := X.digitPoint b (C ∘ U)
  have pythagoras : ‖x ∔ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    rw [← both.digitPoint_prod, both.norm_sq_eq, profileInner_sumElim, hV.norm_sq_eq,
      hU.norm_sq_eq]
  have orthogonal : ⟪y, x⟫ = 0 := by linarith [norm_coneAdd_sq x y, inner_comm x y]
  have absorbed : X.digitPoint b (C ∘ U + C ∘ V) ∔ x = y ∔ x :=
    hU.digitPoint_add_coneAdd_of_absorbsTranslation (hV.absorbsTranslation.of_le le)
      hV.dependsOnFinite orthogonal.le
  rwa [← map_comp_add] at absorbed

variable (hb : ∀ k, (b k).IsSupportedIn θ)
include hb

/-- If `V` is uniform modulo `p ^ r` and `a`, `b` lie under `θ`, then
`ζ (a + b) V = ζ a V ∔ ζ b V`. -/
theorem digitPoint_add (hV : UniformMod (p ^ r) V Z) :
    X.digitPoint (a + b) (C ∘ V) = X.digitPoint a (C ∘ V) ∔ X.digitPoint b (C ∘ V) :=
  (h.hasFullNorm (fun k => (ha k).add (hb k)) hV).digitPoint_add

/-- If `V` is uniform modulo `p ^ r` and `a`, `b` lie under `θ`, the inner product of `ζ a V` and
`ζ b V` is that of `a` and `b`. -/
theorem inner_digitPoint_eq_profileInner (hV : UniformMod (p ^ r) V Z) :
    ⟪X.digitPoint a (C ∘ V), X.digitPoint b (C ∘ V)⟫ = profileInner a b :=
  (h.hasFullNorm (fun k => (ha k).add (hb k)) hV).inner_digitPoint

end IsPeriodSum

end FiltrationCone

