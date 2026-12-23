import Lib.Probability.LatticeBox
import New.ModP.Family.SubtractInfo
import New.ModP.Family.Lattice

/-!
# Families at variables that are not uniform

This file gives families values at random variables that are not uniform, for `Defs` (the main file,
with the plan of the folder) and for `New.Lift.DigitPoint.DigitFiltration`; it belongs to step 5 of
the overview (*Digits*).

`X` is an entropy cone (`EntropyCone`), a CAT(0) cone with sum `∔` in which nearest points replace
conditional expectations, and `Γ` is a finite abelian group. A family `v` gives a point `v B` for
each uniform `Γ`-valued `B`. Any other variable that reads finitely many sites is `ψ T`, for a map
`ψ` on a finite set and a uniform `T`.
Let `B` be independent of `T`, let `S = B + ψ T`, and let `z` be a family of `T`. The
join `v.joinAlong z ψ` is the projection of `v S ∔ z T ∔ v B` to the points that depend only on `T`;
for self-absorbing families and additive `ψ` it is the least upper bound of
`New.ModP.Family.Lattice`. For `z = 0` it is `v.restrict ψ`, which serves as the *value* of `v` at
`ψ T`. Alone, `v B` and `v S` project to `0`, but the projection is not additive, and together they
record `S - B`: for `v = 𝓘` and uniform `ψ T`, `𝓘(B) ∔ 𝓘(S) = 𝓘(B) ∔ 𝓘(ψ T)` projects to `𝓘(ψ T)`.

Main results: the value depends only on the variable (`restrict_apply_eq`) and is no longer than
`v` (`norm_restrict_le`, in `Lattice`). If `y` *absorbs* `ψ` in a family `m`, that is,
`m S ∔ y T = m B ∔ y T` (`LeAlong ψ m y`), then the join `j` has
`d(j, y)² ≤ d(v, m)² + d(z, y)²` (`LeAlong.dist_joinAlong_sq_le`, in `Lattice`). So lower bounds
for inner products pass from uniform variables to `ψ T` (`LeAlong.inner_le_inner_restrict`), as
`New.Lift.DigitPoint` needs for the limits of these values. If the value of `v` loses little norm
(`restrictLoss`), adding `v B` and projecting nearly exchanges the values at `ψ T` and at `S` of
each self-absorbing family `m` with `LeAlong id m v` (`LeAlong.dist_condProj_coneAdd_le`).
-/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ α : Type}
  [Finite Γ] [AddCommGroup Γ] [Finite Δ] [Finite Θ] [Nonempty Θ]
  {x m v : CenteredFamily X Γ} {y : CenteredFamily X Θ} {ψ ψ' : Θ → Γ} {B : SampleSpace → Γ}
  {T : SampleSpace → Θ} {Z : SampleSpace → α}

/-! ### The absorption bound

The families `x`, `v`, `m` live on `Γ`, and `y`, `z` on the set of values of `T`. The family
`v ⊗[ψ] z` is `(B, T) ↦ v S ∔ z T`. A map `IsBalanced` if its fibres have equal size, so that it
takes uniform variables to uniform ones. -/

variable (v ψ) in
/-- The *loss* of `v` at the variable `ψ T`: the number `ε ≥ 0` with `ε² = ‖v‖² - ‖e‖²`, where `e =
v.restrict ψ` is the value of `v` at `ψ T`. It measures how far `ψ T` is from a uniform variable, as
seen by `v`, and is the error in the bounds below. For `ψ = 0` it is `‖v‖`; for `v = 𝓘` and uniform
`ψ T` it is zero. -/
noncomputable abbrev restrictLoss : ℝ := √(‖v‖ ^ 2 - ‖v.restrict ψ‖ ^ 2)

variable (v) in
/-- **The absorption bound for families**: inner products at a uniform variable bound those at a
variable `ψ T` that need not be uniform. Let `B`, `T` be independent and uniform, `S = B + ψ T`, and
`e = v.restrict ψ`, the projection of the sum `v B ∔ v S` to the points that depend only on `T`. If
`m S ∔ y T = m B ∔ y T` (`LeAlong ψ m y`), then `⟪v, m⟫ ≤ ⟪e, y⟫ + ε ‖m‖`, where `ε² = ‖v‖² - ‖e‖²`
is the squared norm lost in the projection (`restrictLoss`). -/
theorem LeAlong.inner_le_inner_restrict (le : LeAlong ψ m y) :
    ⟪v, m⟫ ≤ ⟪v.restrict ψ, y⟫ + v.restrictLoss ψ * ‖m‖ := by
  -- As `t y` absorbs `ψ` in `t m`, the point `e` lies in a ball about `t y`. Expand, and take the
  -- best `t` in this quadratic inequality.
  set e := v.restrict ψ
  have quadratic (t : ℝ≥0) :
      2 * (t * (⟪v, m⟫ - ⟪e, y⟫)) ≤ (t * ‖m‖) ^ 2 + v.restrictLoss ψ ^ 2 := by
    have ball : dist e (t • y) ^ 2 ≤ dist v (t • m) ^ 2 + ‖t • y‖ ^ 2 := by
      grw [(le.smul t).dist_joinAlong_sq_le, dist_comm 0, norm_def]
    rw [dist_sq_eq, dist_sq_eq, CatZeroCone.inner_smul_right, CatZeroCone.inner_smul_right,
      CatZeroCone.norm_smul t m] at ball
    grw [Real.sq_sqrt', ← le_max_left]
    linarith
  linarith [Real.le_mul_of_forall_two_mul_le_sq_add_sq (CatZeroCone.norm_nonneg _)
    (Real.sqrt_nonneg _) quadratic]

/-! ### The value of a family at a variable -/

/-- The value of `x` at `ψ T` as a formula in `ψ T`: for `B` uniform and independent of `T`, it is
the projection of `x B ∔ x (B + ψ T)` to the points that depend only on `ψ T`. -/
theorem restrict_apply (joint : Uniform (pair B T)) :
    x.restrict ψ T = condProj (ψ ∘ T) (x B ∔ x (B + ψ ∘ T)) := by
  -- The sum depends only on `(ψ T, B)`, and `B` is independent of `T`.
  have first : DependsOnVar (x B) (pair (ψ ∘ T) B) := (x.dependsOnVar joint.fst).pair_right _
  have second : DependsOnVar (x (B + ψ ∘ T)) (pair (ψ ∘ T) B) :=
    (x.dependsOnVar (joint.shear ψ).fst).mono fun _ _ => congrArg fun q : Γ × Γ => q.2 + q.1
  calc x.restrict ψ T = condProj T ((x ⊗[ψ] 0 ∔ x.prod 0) (pair B T)) :=
        map_apply _ _ isBalanced_snd joint
    _ = condProj T (x B ∔ x (B + ψ ∘ T)) := by
        simp [prod_pair joint, shear_pair joint, coneAdd_comm]
    _ = _ :=
        condProj_eq_of_independent joint.independent (.comp_left .rfl ψ) (first.coneAdd second)

/-- The value of `x` at a variable does not depend on the way of writing it as `ψ T` with `T`
uniform. -/
theorem restrict_apply_eq [Nonempty Δ] {φ : Δ → Γ} {T'} (hT : Uniform T) (hT' : Uniform T')
    (eq : ψ ∘ T = φ ∘ T') : x.restrict ψ T = x.restrict φ T' := by
  obtain ⟨B, hB, fresh⟩ :=
    (hT.dependsOnFinite.prodMk hT'.dependsOnFinite).exists_uniform_independent Γ
  rw [restrict_apply (fresh.of_pair_left.uniform_pair hB hT),
    restrict_apply (fresh.of_pair_right.uniform_pair hB hT'), eq]

/-- The restriction of a pull-back along an onto homomorphism `f` is the restriction along the
composite with `f`. -/
theorem restrict_comap [AddCommGroup Δ] (x : CenteredFamily X Δ) (f : Γ →+ Δ) (hf : IsBalanced f) :
    (x.comap f hf).restrict ψ = x.restrict (f ∘ ψ) := by
  refine .trans ?_ (map_comp_comap isBalanced_snd (hf.prodMap isBalanced_id))
  simp only [joinAlong, prod, comap_add, comap_comap, comap_zero, comp_def, map_add]
  rfl

/-- The value at the constant variable zero is zero. -/
@[simp] theorem restrict_zero : x.restrict (0 : Θ → Γ) = 0 := by
  simpa using (LeAlong.zero (x := x) (y := 0)).dist_joinAlong_le x

/-- Let `y` absorb the difference `ψ - ψ'` in `x`, that is, `x (B + (ψ - ψ') T) ∔ y T = x B ∔ y T`
for independent uniform `B`, `T` (`LeAlong`). Then the families `T ↦` value of `x` at `ψ T` and at
`ψ' T` are within `2 ‖y‖` of each other: a short absorber makes the two values close. -/
theorem LeAlong.dist_restrict_restrict_le (le : LeAlong (ψ - ψ') x y) :
    dist (x.restrict ψ) (x.restrict ψ') ≤ 2 * ‖y‖ := by
  -- The points `x (B + ψ T)` and `x (B + ψ' T)` have the same sum with `y T`. So the joins with `y`
  -- along `ψ` and `ψ'` agree. Each value is within `‖y‖` of its join, as projecting and adding a
  -- common term do not increase distances.
  have same : x.joinAlong y ψ' = x.joinAlong y ψ := by
    rw [joinAlong, joinAlong, le.shear_eq]
  have near (φ) : dist (x.restrict φ) (x.joinAlong y φ) ≤ ‖y‖ := calc
    _ ≤ dist (x.prod 0) (x.prod y) := by
        grw [restrict, joinAlong, joinAlong, dist_map_le, dist_coneAdd_right_le, dist_comap]
    _ = ‖y‖ := by simp [CenteredFamily.prod, dist_self_coneAdd]
  grw [dist_triangle_right _ _ (x.joinAlong y ψ'), near, same, near, two_mul]

/-- Let `T` be uniform, let `e = x.restrict ψ T` be the value of `x` at `ψ T`, and let `Z` be any
variable. Then `⟪e, 𝓘⁻(Z)⟫ ≥ -⟪x, 1⟫`. Here `𝓘⁻(Z)` (`oppositeInfo`) is the substitute for the
negative of the information point `𝓘(Z)`, and `⟪x, 1⟫`, the product with the family `𝓘`, is the mass
of `x`. For uniform `Z` and `x Z` in place of `e` equality holds (`inner_apply_oppositeInfo`).
`New.Lift.DigitPoint.Basic` passes the bound to limits of digit filtrations. -/
theorem neg_le_inner_restrict (hT : Uniform T) :
    -⟪x, 1⟫ ≤ ⟪x.restrict ψ T, oppositeInfo X Z⟫ := by
  -- The restriction `e` forgets `B` in `x S ∔ x B`, so it has at most the mass of `x S`.
  set e := x.restrict ψ
  have forgets : e = (x ⊗[ψ] 0 ∔ x.comap _ isBalanced_fst).map _ isBalanced_snd := by
    simp [e, joinAlong, prod]
  have mass := calc ⟪e, 1⟫
    _ ≤ ⟪x ⊗[ψ] 0, 1⟫ := forgets ▸ inner_map_add_comap_one_le Prod.swap_bijective ..
    _ = ⟪x, 1⟫ := by simp
  -- The point `e T` depends only on `T`.
  calc -⟪x, 1⟫ ≤ -⟪e T, info X T⟫ := by grw [e.inner_apply_info hT, mass]
    _ ≤ _ := (e.dependsOnVar hT).neg_inner_info_le Z hT.dependsOnFinite

/-! ### Noise

Let `B`, `T` be independent and uniform. The *noise* is `B`: it makes `S = B + ψ T` uniform,
whatever `ψ` is. The sum of `v B` and the value at `ψ T` pairs fully with the value at `S`, while
`v B` alone is hardly seen from `S`. So adding `v B` and projecting nearly exchanges the two values.
Thus `New.Lift.DigitPoint.DigitFiltration` compares random integers with uniform residues. -/

variable (joint : Uniform (pair B T))
include joint

/-- Let `e` be the value of `v` at `ψ T`. The projection of `v B` to the points that depend only on
`S` has norm at most the loss `√(‖v‖² - ‖e‖²)`. For uniform `ψ T` it is zero, as `B` and `S` are
independent. -/
theorem norm_condProj_le_restrictLoss : ‖condProj (B + ψ ∘ T) (v B)‖ ≤ v.restrictLoss ψ := by
  -- Let `p` be this projection. As `p ∔ v S` depends only on `S`, which is independent of `T`, it
  -- projects to `0` given `T`, while `v B ∔ v S` projects to `e`. So `p` is at least `‖e‖` away
  -- from `v B`, and it is short by Pythagoras' theorem.
  set S := B + ψ ∘ T
  set p := condProj S (v B)
  have sheared : Uniform (pair S T) := joint.shear ψ
  have zero : condProj (ψ ∘ T) (p ∔ v S) = 0 := (sheared.independent.comp id ψ).condProj_eq_zero
    ((dependsOnVar_condProj S (v B)).coneAdd (v.dependsOnVar sheared.fst))
  have far : ‖v.restrict ψ‖ ≤ dist (v B) p := by
    grw [← norm_apply _ T, restrict_apply joint, norm_def, ← zero,
      dist_condProj_condProj_le, dist_coneAdd_right_le]
  have pythagoras : dist (v B) p ^ 2 + ‖p‖ ^ 2 ≤ ‖v B‖ ^ 2 :=
    (DependsOnVar.zero S).dist_condProj_sq_add_le _
  refine Real.le_sqrt_of_sq_le ?_
  grw [le_sub_iff_add_le', far, pythagoras, norm_apply]
  exact CatZeroCone.norm_nonneg _

/-- **Noise exchanges the value at a variable with the value at a uniform one.** Let `B` (the noise)
and `T` be independent and uniform, so that `S = B + ψ T` is uniform. Let the family `v` determine
what the family `m` reads of a uniform variable (`m ≤ v`), as does `m` itself (`IsSelfAbsorbing`).
Let `s` be `m` at `S`, and `e` its substitute at `ψ T` (`restrict`). Then the projection
(`condProj`) of `v B ∔ e` to the points that depend only on `S` is within `δ` of `s`, and that of
`v B ∔ s` to the points that depend only on `T` is within `δ` of `e`. Here
`δ = √(ε (ε + 2 ‖v‖))`, and `ε² = ‖v‖² - ‖v.restrict ψ‖²` is the squared norm that `v` loses at
`ψ T` (`restrictLoss`). So a variable at which `v` loses little norm acts like a uniform one, for
all such `m`. -/
theorem LeAlong.dist_condProj_coneAdd_le [m.IsSelfAbsorbing] (le : LeAlong id m v) :
    let S := B + ψ ∘ T
    let s := m S
    let e := m.restrict ψ T
    let ε := v.restrictLoss ψ
    let δ := √(ε * (ε + 2 * ‖v‖))
    dist (condProj S (v B ∔ e)) s ≤ δ ∧ dist (condProj T (v B ∔ s)) e ≤ δ := by
  -- The sum `v B ∔ e` is within `‖s‖` of `v B` and pairs fully with `s`. But `v B` alone is hardly
  -- seen from `S`, on which `s` depends.
  intro S s e ε δ
  have near : dist (v B ∔ e) (v B) ≤ ‖s‖ := by
    grw [dist_comm, dist_self_coneAdd, norm_apply, norm_apply, norm_restrict_le]
  -- In `m`, `v B` absorbs `B` and `e` absorbs `ψ T`. So the sum absorbs the uniform `S`.
  have absorbs : LeAlong (fun t => t.1 + ψ t.2) m (v.prod (m.restrict ψ)) :=
    le.prod_right leAlong_joinAlong_left
  have hs : IsBalanced fun t : Γ × Θ => t.1 + ψ t.2 := isBalanced_fst.comp (isBalanced_shear ψ)
  have full := calc ‖s‖ ^ 2
    _ = ⟪m, m⟫ := by rw [norm_apply, inner_self]
    _ ≤ ⟪m.comap _ hs, v.prod (m.restrict ψ)⟫ :=
        absorbs.inner_le_inner_comap IsSelfAbsorbing.le_self hs
    _ = ⟪v B ∔ e, s⟫ := by
        rw [← inner_apply _ _ (pair B T), comap_apply _ _ _ joint, prod_pair joint, inner_comm]
        rfl
  have faint : ‖condProj S (v B)‖ ≤ ε := norm_condProj_le_restrictLoss joint
  have on_S : DependsOnVar s S := m.dependsOnVar (joint.shear ψ).fst
  -- As `m ≤ v`, the value `s` is no longer than `v`.
  have s_le : ε * ‖s‖ ≤ ε * ‖v‖ := by
    gcongr
    simpa [s] using le.norm_le
  constructor <;> refine Real.le_sqrt_of_sq_le ?_
  · -- The projection `y` of the sum still pairs fully with `s`, and it is at most `ε` longer than
    -- `s`.
    set y := condProj S (v B ∔ e)
    have paired : ‖s‖ ^ 2 ≤ ⟪y, s⟫ := full.trans (on_S.inner_le_inner_condProj _)
    have short := calc ‖y‖
      _ ≤ dist y (condProj S (v B)) + ‖condProj S (v B)‖ := dist_triangle ..
      _ ≤ ‖s‖ + ε := by grw [dist_condProj_condProj_le, near, faint]
    linarith [dist_sq_eq y s, pow_le_pow_left₀ (CatZeroCone.norm_nonneg y) short 2]
  · -- The sum `v B ∔ e` projects to `e`. It is close to `v B ∔ s`, as `s` is nearly obtuse to
    -- `v B`.
    have drop : condProj T (v B ∔ e) = e := joint.independent.condProj_coneAdd_eq_right
      (v.dependsOnVar joint.fst) (dependsOnVar _ joint.snd)
    have obtuse : ⟪v B, s⟫ ≤ ε * ‖s‖ := by
      grw [on_S.inner_le_inner_condProj, inner_le_norm_mul_norm, faint]
      exact CatZeroCone.norm_nonneg _
    calc dist (condProj T (v B ∔ s)) e ^ 2
      _ ≤ dist (v B ∔ e) (v B ∔ s) ^ 2 := by
          gcongr
          simpa [drop, dist_comm] using dist_condProj_condProj_le T (v B ∔ e) (v B ∔ s)
      _ ≤ ‖s‖ ^ 2 + ‖s‖ ^ 2 - 2 * (‖s‖ ^ 2 - ε * ‖s‖) := by
          grw [dist_coneAdd_sq_le, near, inner_comm s, inner_comm s, ← full, obtuse]
      _ ≤ ε * (ε + 2 * ‖v‖) := by linarith [mul_self_nonneg ε]

end ModP.CenteredFamily
