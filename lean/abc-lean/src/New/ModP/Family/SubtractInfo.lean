import New.ModP.Family.Order

/-!
# Subtracting a multiple of the information family

A CAT(0) cone has no subtraction. This file shows, for `Entropy` and `Steps`, when `θ 𝓘` can be
subtracted from a family, as a constant from a function that is at least that constant. A family
(`CenteredFamily`) attaches a point `x E` of an entropy cone, with sum `∔`, to each uniform variable
`E`, and `𝓘`, written `1`, is `E ↦ info X E`. The relation `x ≤_f y` (`LeAlong`) means
`x (E + f D) ∔ y D = x E ∔ y D` for independent uniform `E`, `D`.

Main result (`exists_coneAdd_smul_one_eq`): if `θ 𝓘 ≤ y`, the case `f = id`, then `y = z ∔ θ 𝓘` for
some family `z`. (It is unique, as adding `θ 𝓘` is an isometry, `dist_add_smul_one`.) The idea is to
add to `y D` a substitute for `-θ 𝓘(D)` and to show that the sum depends only on `D`. Let `D` be the
symbols at a finite set `I` of sites (coordinates of the sample space); then `F⁻(I)`, the point of
the coefficients `-1` on `I`, stands for `-𝓘(D)`. A local permutation that fixes `D` involves,
besides `I`, a finite set `J` of sites, and permutes their symbols `A` in a way that depends on `D`.
Now `y D ∔ θ F⁻(I) = (y D ∔ θ 𝓘(A)) ∔ θ F⁻(J ∪ I)`, as `𝓘(A)` cancels the coefficients `-1` on `J`.
The permutation fixes the last term, as it acts within `J ∪ I`, and the bracket by hypothesis
(`LeAlong.coneAdd_smul_info_eq`).
-/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [Nonempty Δ] {θ : ℝ≥0}

/-! ### Families above `θ 𝓘`

A family `y` lies *above* `θ 𝓘` along `f` if `θ 𝓘 ≤_f y`. In the section below this is the
standing hypothesis `h`. -/

variable [AddCommGroup Γ] {x : CenteredFamily X Γ} {y : CenteredFamily X Δ} {f : Δ → Γ}
  {M : Type} [Finite M] [AddCommGroup M]

/-- If `x ∔ θ 𝓘 ≤_f y ∔ θ 𝓘` up to an error `δ` in the distance, then `x ≤_f y` up to `δ`: the shear
`(E, D) ↦ (E + f D, D)` fixes `θ 𝓘(E, D)`, and adding this point is an isometry. -/
theorem LeAlong.of_add_smul_one {δ : ℝ} (h : LeAlong f (x ∔ θ • 1) (y ∔ θ • 1) δ) :
    LeAlong f x y δ := by
  rwa [leAlong_iff_dist, ← prod_add_prod, prod_smul_one, comap_add, comap_smul,
    comap_one _ (bijective_shear f),
    dist_add_smul_one, ← leAlong_iff_dist] at h

/-- If `y` absorbs `f` and `f'` in `θ 𝓘`, then it absorbs the pair `(f, f')` in `θ 𝓘`. -/
theorem LeAlong.prodMk {f' : Δ → M} (h : LeAlong f (θ • 1) y) (h' : LeAlong f' (θ • 1) y) :
    LeAlong (fun d => (f d, f' d)) (θ • 1) y := by
  simpa only [prod_smul_one] using! h.prod_left h'

section

variable (h : LeAlong f (θ • 1) y)
include h

/-- Invariance under translations gives invariance under permutations. Write `𝓘(E)` for the point
`info X E` that records `E`, and `∔` for the sum of the cone. Let `θ 𝓘 ≤_f y` (the standing
hypothesis `h`): `θ 𝓘(E + f D) ∔ y D = θ 𝓘(E) ∔ y D` for independent uniform `E : Γ` and `D : Δ`.
For each `c : Γ` let `κ c` be a permutation of a finite abelian group `M`. Then the family
`(A, D) ↦ θ 𝓘(A) ∔ y D` on `M × Δ` equals its pull-back along `(A, D) ↦ (κ (f D) A, D)`. Both terms
`θ • 1` of the statement are families on `M`. -/
theorem LeAlong.comap_perm_prod_eq (κ : Γ → Equiv.Perm M) :
    (CenteredFamily.prod (θ • 1) y).comap _
      (.of_bijective (Equiv.prodCongrLeft (κ ∘ f)).bijective) = .prod (θ • 1) y := by
  -- Take a uniform function `R : Γ → M` (the table) and a uniform `a : Γ` (the index), and read `A`
  -- as the entry `R a`. Our family is the push-forward of `w = θ 𝓘(R, a) ∔ y D` to `(R a, D)`.
  have reindex : Bijective fun p : (Γ → M) × Γ => (fun c => p.1 (c + p.2), p.2) :=
    (Equiv.prodCongrLeft fun a => (Equiv.addRight a).symm.arrowCongr (.refl M)).bijective
  let read (p : (Γ → M) × Γ) := p.1 (0 + p.2)
  have entry : IsBalanced read :=
    ((isBalanced_eval 0).comp isBalanced_fst).comp (.of_bijective reindex)
  let w := (θ • 1 : CenteredFamily X ((Γ → M) × Γ)).prod y
  have pushed : w.map _ (entry.prodMap isBalanced_id) = .prod (θ • 1) y := by
    rw [map_prod entry isBalanced_id, map_id, map_smul, one_map]
  -- To add `± f D` to the index fixes `w`. So does the permutation `τ` of the pairs `(R, a)` that
  -- applies `κ (c - a)` to each entry `R c`.
  let shift (g : Δ → Γ) (q : ((Γ → M) × Γ) × Δ) := (q.1 + (0, g q.2), q.2)
  have index {g} (h : LeAlong g (θ • 1) y) :
      w.comap (shift g) (isBalanced_shear (0, g ·)) = w :=
    leAlong_iff_comap_shear_prod_eq.1 ((zero (Γ := Γ → M)).prodMk h)
  let τ : Equiv.Perm ((Γ → M) × Γ) := .prodCongrLeft fun a => .piCongrRight (κ <| · - a)
  have permutes : IsBalanced τ := .of_bijective τ.bijective
  have table := calc w.comap _ (permutes.prodMap isBalanced_id)
    _ = (θ • (1 : CenteredFamily X _).comap τ permutes).prod y := by
      simp [w, CenteredFamily.prod, comap_comap, comp_def]
    _ = w := by rw [comap_one _ τ.bijective]
  -- Subtract `f D` from the index, apply `τ`, and add `f D` again. The composite `u` fixes `w`.
  let u := shift f ∘ Prod.map τ id ∘ shift (-f)
  have hu : IsBalanced u := (isBalanced_shear (0, f ·)).comp <|
    (permutes.prodMap isBalanced_id).comp (isBalanced_shear (0, (-f) ·))
  have fixed : w.comap u hu = w := by
    conv_rhs => rw [← index h.neg, ← table, ← index h, comap_comap, comap_comap]
  -- It applies `κ (f D)` to the entry `R a`, so the push-forward of `w` is fixed by `κ (f D)`.
  have cover : Prod.map read id ∘ u = Equiv.prodCongrLeft (κ ∘ f) ∘ Prod.map read id :=
    funext (by simp [read, u, shift, τ])
  rw [← pushed, ← map_comap_comm_of_bijective _ hu (Equiv.bijective _) cover, fixed]

/-- If `y` absorbs `f` in `θ 𝓘` on `Γ` (the standing hypothesis `h`), then it absorbs in `θ 𝓘` on
`M` every `M`-valued function `ψ` of `f`. So for `θ 𝓘` only the information in the absorbed
variable matters, not the group; `New.ModP.Family.Entropy` uses this to change coordinates. -/
theorem LeAlong.of_factorsThrough {ψ : Δ → M} (known : ψ.FactorsThrough f) :
    LeAlong ψ (θ • 1) y := by
  obtain ⟨κ, rfl⟩ := (factorsThrough_iff ψ).1 known
  exact leAlong_iff_comap_shear_prod_eq.2 (h.comap_perm_prod_eq (.addRight ∘ κ))

end

/-- **A variable may be recoded, given `D`.** Write `𝓘(A)` for the point `info X A` that records
`A`, and `∔` for the sum of the cone. Let `θ 𝓘 ≤ y`, that is, `θ 𝓘(E + D) ∔ y D = θ 𝓘(E) ∔ y D` for
independent uniform `E`, `D`. Let `A`, `A'` have values in the same finite abelian group `M`, let
`(A, D)` and `(A', D)` be uniform, and let `A'` be a function of `A` and `D`. Then
`y D ∔ θ 𝓘(A') = y D ∔ θ 𝓘(A)`. -/
theorem LeAlong.coneAdd_smul_info_eq {y : CenteredFamily X Γ} (above : θ • 1 ≤ y)
    {A A' : SampleSpace → M} {D} (hA : Uniform (pair A D)) (hA' : Uniform (pair A' D))
    (known : A'.FactorsThrough (pair A D)) :
    y D ∔ θ • info X A' = y D ∔ θ • info X A := by
  -- Write `A' = ψ (A, D)`. As `(A', D)` takes all values, `ψ` permutes `M` for each `d`.
  obtain ⟨ψ, rfl⟩ := (factorsThrough_iff _).1 known
  have onto : Surjective fun q => (ψ q, q.2) := .of_comp hA'.surjective
  have permutes (d) : Bijective (ψ ⟨·, d⟩) :=
    Finite.surjective_iff_bijective.1 fun a => by simpa using onto (a, d)
  -- These permutations do not change `w (A, D) = θ 𝓘(A) ∔ y D`.
  let w : CenteredFamily X (M × Γ) := .prod (θ • 1) y
  have value {A} (hA : Uniform (pair A D)) : y D ∔ θ • info X A = w (pair A D) := by
    simp [w, prod_pair hA, hA.fst, coneAdd_comm]
  have invariant : w.comap (fun q => (ψ q, q.2)) _ = w :=
    above.comap_perm_prod_eq fun d => .ofBijective _ (permutes d)
  rw [value hA, value hA']
  exact (comap_apply _ _ _ hA).symm.trans congr($invariant _)

/-- **A family above `θ 𝓘` is a sum with `θ 𝓘`.** A family `y` attaches a point `y E` of the cone
`X`, with sum `∔`, to each uniform variable `E`. The family `1` is `𝓘(E)`, the point whose squared
norm is the entropy of `E`. If `θ 𝓘 ≤ y` in the order of families (to add `D` to `E` does not change
`θ 𝓘(E) ∔ y D`, for independent `E`, `D`), then `y = z ∔ θ 𝓘` for some family `z`, the difference
`y - θ 𝓘`. For example `c 𝓘 = (c - θ) 𝓘 ∔ θ 𝓘` if `θ ≤ c`. -/
theorem exists_coneAdd_smul_one_eq {y : CenteredFamily X Γ} (above : θ • 1 ≤ y) :
    ∃ z, z ∔ θ • 1 = y := by
  -- The point `o L = θ F⁻(L)` is opposite to `n L = θ F(L)`, and the pair splits the points on `L`.
  let n (L) := θ • info X (pattern L)
  let o (L) := θ • EntropyCone.point X (.block (-1) L)
  have opposite (L) : IsOpposite (o L) (n L) := (isOpposite_block L).symm.smul θ
  have splits {L} {v : X} [IsCentered v] (hv : DependsOnVar v (pattern L)) : Splits (o L) (n L) v :=
    ((isOpposite_block L).splits_of_nonneg <| neg_le_iff_add_nonneg'.1 <|
      hv.neg_inner_info_le_inner_block (dependsOnFinite_pattern L) L).symm.smul_pair θ θ
  -- Let `D` carry the same information as the pattern on a finite set `I` of sites. It suffices
  -- that `u = y D ∔ o I` depends on `D` only, that is, the local permutations that fix `D` fix `u`.
  obtain ⟨I, -, D, hD, word_eq : Setoid.ker D = .ker (pattern I)⟩ :=
    exists_uniform_ker_eq_ker_pattern Γ ∅
  have on_I : DependsOnVar (y D) (pattern I) := (y.dependsOnVar hD).mono word_eq.ge
  suffices DependsOnVar (y D ∔ o I) D by
    obtain ⟨c, eq : c D = y D ∔ o I⟩ := exists_apply_eq_of_dependsOnVar hD this
    have restored : y D ∔ o I ∔ n I = y D := (splits on_I).coneAdd_coneAdd_eq_self (opposite I)
    exact ⟨c, eq_of_apply_eq D (by simpa [eq, hD, info_congr word_eq] using restored)⟩
  -- Let the local permutation `g` fix `D`, and let `J` be its other sites.
  intro g (fixes : g • D = D)
  obtain ⟨J, disjoint, hg⟩ : ∃ J, Disjoint J I ∧ g.1 ∈ localPermsOn (J ∪ I) :=
    have ⟨T, large⟩ := g.eventually_mem_localPermsOn.exists_forall_of_atTop
    ⟨T \ I, Finset.sdiff_disjoint, large _ (by simp)⟩
  -- Then `u = y D ∔ n J ∔ o (J ∪ I)`, as the pair of `J ∪ I` splits `y D` and `n J`.
  have terms : Splits (y D) (n J) (o (J ∪ I)) := .of_isOpposite (opposite _)
    (splits (on_I.mono (.pattern_mono .rfl (by simp))))
    (splits ((dependsOnVar_info.nnreal_smul θ).mono (.pattern_mono .rfl (by simp))))
  have split : y D ∔ o I = y D ∔ n J ∔ o (J ∪ I) := by
    rw [terms.coneAdd_assoc, ← smul_coneAdd, ← block_neg_eq_coneAdd disjoint]
  -- As `g` acts within `J ∪ I`, it fixes the last term. It remains to see that it fixes the others.
  have fixed_block : g • o (J ∪ I) = o (J ∪ I) := by
    rw [smul_comm, EntropyCone.smul_point, PartitionProfile.smul_block hg]
  suffices g • (y D ∔ n J) = y D ∔ n J by rw [split, group_smul_coneAdd, this, fixed_block]
  -- It fixes `D` and moves the pattern `A` on `J` to a function of `A` and `D`.
  let A := pattern J
  have hA : Uniform (pair A D) :=
    ((independent_pattern disjoint).mono .rfl word_eq.ge).uniform_pair (uniform_pattern J) hD
  have whole : (pattern (J ∪ I)).FactorsThrough (pair A D) := fun ω ω' eq => by
    have same : pattern I ω = pattern I ω' := word_eq.le (congrArg Prod.snd eq)
    simp_all [A, funext_iff, pattern, or_imp]
  have known : (g • A).FactorsThrough (pair A D) := fun _ _ eq =>
    factorsThrough_smul hg (.pattern_mono .rfl (by simp)) (whole eq)
  have moved : Uniform (pair (g • A) D) := fixes ▸ hA.smul g
  calc g • (y D ∔ θ • info X A)
    _ = y D ∔ θ • info X (g • A) := by
      rw [group_smul_coneAdd, smul_apply_eq_apply_smul _ g hD, fixes, smul_comm,
        smul_info _ hA.fst.dependsOnFinite]
    _ = y D ∔ θ • info X A := above.coneAdd_smul_info_eq hA moved known

end ModP.CenteredFamily
