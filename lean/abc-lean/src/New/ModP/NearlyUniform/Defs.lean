import New.ModP.NearlyUniform.Extension

/-!
# Variables that act like uniform ones

This folder ends step 5 of the overview (*Digits*) and prepares step 6 (*Lift*). Digits are recorded
by families, which have values at uniform random variables only, while the small random integers
that lift to a number field are far from uniform modulo `pⁿ`. `Extension` gives families values at
arbitrary variables, and this file, the main one, measures how nearly such a variable acts on a
family like a uniform one. That the points of large boxes do so for low digits is proved in
`New.Lift.DigitPoint.SmallIntegers`.

A *family* `v` attaches to each uniform `E` in a finite abelian group `Γ` a point `v E` of an
entropy cone, with sum `∔`; an example is `𝓘(E)`, written `1`, whose squared norm is the entropy of
`E`. A variable is `ψ T`, with `T` uniform on a finite set. A family `z` *absorbs* `ψ` in `v`
(`LeAlong ψ v z`) if `v (E + ψ T) ∔ z T = v E ∔ z T` for independent `E`, `T`, as if `z T`
determined what `v` reads of `ψ T`. For `ψ = id` this is written `v ≤ z`, and it is not reflexive;
`v` is *self-absorbing* if `v ≤ v ≤ ϱ 𝓘` for some `ϱ`, as `𝓘(E mod H)` is.

Call `ψ` *nearly uniform* for `v` up to `δ` (`NearlyUniform`) if `‖v‖² ≤ ‖z‖² + δ` for all `z` that
absorb `ψ` in `v`; so `δ` imitates an entropy defect. Main results, for self-absorbing `v`: an
independent summand does not raise `δ` (`NearlyUniform.add`), and defects add over a pair of
variables (`NearlyUniform.norm_sq_add_le`). The proofs project to one of two independent variables,
as in a conditional expectation. `New.Lift.DigitPoint.SmallIntegers` applies this to integers in a
box.
-/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ Θ' : Type}
  [Finite Γ] [AddCommGroup Γ] [Finite Δ] [AddCommGroup Δ]
  [Finite Θ] [Nonempty Θ] [Finite Θ'] [Nonempty Θ'] {x v : CenteredFamily X Γ}
      {x' : CenteredFamily X Δ}
  {ψ ψ' : Θ → Γ} {y z : CenteredFamily X Θ} {δ δ' η : ℝ}

variable (v ψ δ) in
/-- The variable `ψ T`, for uniform `T`, is *nearly uniform* for the family `v` up to `δ`: every
family `z` with `v (E + ψ T) ∔ z T = v E ∔ z T` for independent uniform `E` (`LeAlong`) has
`‖z‖² ≥ ‖v‖² - δ`. This is always true for `δ = ‖v‖²`, and for `ψ = 0` no smaller `δ` works. For
`v = 𝓘` the family `T ↦ 𝓘(ψ T)` is such a `z`, so `δ` is at least the entropy defect
`log |Γ| - H(ψ T)`.

The error depends on what `v` reads. On `ℤ/pⁿ`, an integer uniform in `[0, p ^ k)`, `k ≤ n`, is
nearly uniform for `𝓘(E mod p ^ k)` with `δ = 0`, but for `𝓘` it needs `δ ≥ (n - k) log p`. -/
def NearlyUniform : Prop := ∀ ⦃z⦄, LeAlong ψ v z → ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 + δ

/-- If the value of `v` at `ψ T` loses `ε ^ 2` in the squared norm (`restrictLoss`), then `ψ` is
nearly uniform for `v` up to `2 ε ‖v‖`, by the absorption bound. -/
theorem nearlyUniform_restrictLoss :
    v.NearlyUniform ψ (2 * (v.restrictLoss ψ * ‖v‖)) := fun z absorbs => by
  -- Double the absorption bound, and use that the restriction is no longer than `v`.
  have absorption : ‖v‖ ^ 2 ≤ ⟪v.restrict ψ, z⟫ + v.restrictLoss ψ * ‖v‖ :=
    (inner_self v).ge.trans (absorbs.inner_le_inner_restrict v)
  have expansion : 2 * ⟪v.restrict ψ, z⟫ ≤ ‖v‖ ^ 2 + ‖z‖ ^ 2 := by
    grw [two_mul_inner_le, pow_le_pow_left₀ (CatZeroCone.norm_nonneg _) norm_restrict_le]
  linarith

namespace NearlyUniform

/-- Near uniformity may be checked with `π T` in place of `T`, where all fibres of `π` have the same
size (`IsBalanced`), so that `π T` is again uniform. -/
theorem of_comp {π : Θ' → Θ} (h : v.NearlyUniform (ψ ∘ π) δ) (hπ : IsBalanced π) :
    v.NearlyUniform ψ δ := fun _ le => by simpa using h (le.comap_right hπ)

variable (h : v.NearlyUniform ψ δ)
include h

theorem mono (le : δ ≤ δ') : v.NearlyUniform ψ δ' := fun _ hz => by grw [h hz, le]

variable [v.IsSelfAbsorbing]

/-! ### Stability under perturbation -/

/-- Let `ψ` be nearly uniform for the self-absorbing `v` up to `δ`. A family within `η` of one that
absorbs `ψ` in `v` has squared norm at least `‖v‖² - δ - 2 η ‖v‖`. -/
theorem norm_sq_le_of_dist_le (absorbs : LeAlong ψ v z) (near : dist z y ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) := by
  -- Either `z` or the restriction of `v` along `ψ` absorbs `ψ` and is no longer than both
  -- `z` and `v`. This family `u` has `‖u‖² ≥ ‖v‖² - δ`.
  obtain ⟨u, hu, le_z, le_v⟩ : ∃ u, LeAlong ψ v u ∧ ‖u‖ ≤ ‖z‖ ∧ ‖u‖ ≤ ‖v‖ :=
    (le_total ‖z‖ ‖v‖).elim (⟨z, absorbs, le_rfl, ·⟩) fun le =>
      ⟨_, leAlong_joinAlong_left, norm_restrict_le.trans le, norm_restrict_le⟩
  have le_y : ‖u‖ ≤ η + ‖y‖ := by grw [le_z, ← near, norm_def, norm_def, dist_triangle z y]
  nlinarith [h hu, CatZeroCone.norm_nonneg u, dist_nonneg.trans near, sq_nonneg (‖u‖ - ‖y‖)]

/-- Let `ψ` be nearly uniform for the self-absorbing `v` up to `δ`. A family `y` that absorbs `ψ` in
some `x` within `η` of `v` has squared norm at least `‖v‖² - δ - 2 η ‖v‖`. Proof: the join
(`joinAlong`) of `v` and `y` absorbs `ψ` in `v`, and it is within `η` of `y`. -/
theorem norm_sq_le_of_leAlong (absorbs : LeAlong ψ x y) (near : dist v x ≤ η) :
    ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ + 2 * η * ‖v‖) :=
  h.norm_sq_le_of_dist_le leAlong_joinAlong_left ((absorbs.dist_joinAlong_le v).trans near)

/-- Let `ψ` be nearly uniform for the self-absorbing `v` up to `δ`. If a family of norm at most `η`
absorbs `ψ - ψ'` in `v`, then `ψ'` is nearly uniform for `v` up to `δ + 2 η ‖v‖`. -/
theorem of_leAlong_sub (absorbs : LeAlong (ψ - ψ') v z) (le : ‖z‖ ≤ η) :
    v.NearlyUniform ψ' (δ + 2 * η * ‖v‖) := fun y hy =>
  have sum : LeAlong ψ v (z ∔ y) := by simpa using absorbs.add_coneAdd hy
  h.norm_sq_le_of_dist_le sum (by rwa [dist_coneAdd_self])

/-! ### Independent variables -/

variable {κ : Θ' → Γ} {y : CenteredFamily X (Θ × Θ')}

/-- Let `T`, `T'` be independent, let `κ` be any map to `Γ`, and let `ψ` be nearly uniform for the
self-absorbing `v` up to `δ`. If `y (T, T')` absorbs `ψ T + κ T'` in `v`, its squared distance from
any family `(T, T') ↦ w T'` (written `prod 0 w`) is at least `‖v‖² - δ`. The least such squared
distance plays the conditional entropy given `T'`, and the model is
`H(ψ T + κ T' | T') = H(ψ T)`. -/
theorem norm_sq_le_dist_sq (absorbs : LeAlong (fun q => ψ q.1 + κ q.2) v y)
    (w : CenteredFamily X Θ') :
    ‖v‖ ^ 2 ≤ dist y (prod 0 w) ^ 2 + δ := by
  -- The value `f` of `v` at `κ T'` absorbs `κ T'`, so `y ∔ f` absorbs `ψ T`. Project to `T`, which
  -- takes `w T' ∔ f` to zero.
  let f : CenteredFamily X (Θ × Θ') := prod 0 (v.restrict κ)
  have noise : LeAlong (κ ∘ Prod.snd) v f := leAlong_joinAlong_left.prod_snd
  have both : LeAlong (ψ ∘ Prod.fst) v (y ∔ f) := (absorbs.add_coneAdd noise.neg).congr (by simp)
  let z := (y ∔ f).map _ isBalanced_fst
  have short := calc ‖z‖
    _ = dist z ((prod 0 w ∔ f).map _ isBalanced_fst) := by
        rw [prod_add_prod, map_fst_prod, coneAdd_zero, norm_def]
    _ ≤ dist y (prod 0 w) := by grw [dist_map_le, dist_coneAdd_right_le]
  calc ‖v‖ ^ 2 ≤ ‖z‖ ^ 2 + δ := h both.map_right
    _ ≤ _ := by grw [pow_le_pow_left₀ (CatZeroCone.norm_nonneg z) short]

/-- If `ψ T` is nearly uniform for a self-absorbing `v` up to `δ`, so is its sum with a function
`κ T'` of an independent uniform variable. -/
theorem add (κ : Θ' → Γ) :
    v.NearlyUniform (fun q : Θ × Θ' => ψ q.1 + κ q.2) δ := fun _ absorbs => by
  simpa [prod, norm_def] using h.norm_sq_le_dist_sq absorbs 0

/-- **Defects add**, as in the chain rule for entropy. Let `T`, `T'` be independent. Let `ψ T` be
nearly uniform for the self-absorbing `v` up to `δ`, and `φ T'` for `x'` up to `δ'`. If `y (T, T')`
absorbs `φ T'` in `x'` and `ψ T + κ T'` in `v`, for any map `κ`, then
`‖y‖² ≥ ‖x'‖² + ‖v‖² - δ' - δ`. In other words the pair `(φ T', ψ T + κ T')` is nearly uniform for
the independent sum of `x'` and `v` up to `δ' + δ`. Here `‖y‖²` plays the joint entropy, and the
model is `H(φ T', ψ T + κ T') ≥ H(φ T') + H(ψ T + κ T' | T') = H(φ T') + H(ψ T)`. -/
theorem norm_sq_add_le {φ : Θ' → Δ} (h' : x'.NearlyUniform φ δ')
    (first : LeAlong (φ ∘ Prod.snd) x' y) (second : LeAlong (fun q => ψ q.1 + κ q.2) v y) :
    ‖x'‖ ^ 2 + ‖v‖ ^ 2 ≤ ‖y‖ ^ 2 + (δ' + δ) := by
  -- The projection `w` of `y` to `T'` is long, and it is far from `y`.
  let w := y.map _ isBalanced_snd
  have pythagoras : dist y (prod 0 w) ^ 2 + ‖w‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [prod, norm_def] using! (isConeEmbedding_comap _ isBalanced_snd).dist_sq_add_le y 0
  linarith [h' (z := w) first.map_right, h.norm_sq_le_dist_sq second w]

end NearlyUniform

end ModP.CenteredFamily
