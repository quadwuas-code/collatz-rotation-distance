import New.Foundations.RankModule.Filtration
import New.Foundations.Filtration.Split

/-!
# Finite gradings and the levels of a splitting

This file recovers a finite grading and an action of `𝔾_m` from two opposite filtrations of a
`RankModule` `W`. Think of a graded space `⨁ W_b`, `b ∈ ℝ`, with degree `X`. A `Splitting` `n` is a
pair of filtrations with `n.up ∔ n.down = 0`, like those of `X` and `-X`. The step `{X ≥ a}` of
`n.up` has the complement `n.below a = {X < a}`. If `n.Splits z`, each step `S` of `z` is graded,
`S = S ∩ {X ≥ a} + S ∩ {X < a}`. Splittings `m`, `n` are *gradings of one filtration* if
`m.up = n.up`. The letters `r`, `k`, `l` are integers.

Main result (`completeOrthogonalIdempotents_level`): `W` is the direct sum of the *levels*
`0, …, r`, level `k` being the part `k ≤ X < k + 1`, extended to `-∞` for `k = 0` and to `+∞` for
`k = r` (compare Deligne, Théorie de Hodge II, 1971, Prop. 1.2.5). The *torus*
`T_n(τ)` acts on level `k` by `τ ^ k`. For two gradings of one filtration the *transition*
`T_m(τ) T_n(τ)⁻¹` is a polynomial in `τ`, invertible also at `τ = 0`; for polynomials graded by the
powers of `Y - z` and of `Y - z'` it is a translation. Step 5 uses tori
(`ModP.SpectralMeasure.Orbit.LinearTorus`), and step 8 composes transitions to translate Witt
vectors (`JetDuality.WittAction.Translation`).
-/

open ValuedModule

variable {R : Type} [CommRing R] {M : RankModule R}

/-- The algebra of the endomorphisms of `W` that map each step of each member of a set `𝒮` of
filtrations into itself, like the upper triangular matrices for one flag. -/
def RankModule.stabilizer (𝒮 : Set M.Filtration) : Subalgebra R (Module.End R M.Carrier) where
  carrier := {u | ∀ x ∈ 𝒮, ∀ a, ∀ v ∈ (x.step a).toSubmodule, u v ∈ (x.step a).toSubmodule}
  mul_mem' h h' x hx a v hv := h x hx a _ (h' x hx a v hv)
  add_mem' h h' x hx a v hv := add_mem (h x hx a v hv) (h' x hx a v hv)
  algebraMap_mem' c _ _ _ _ hv := Submodule.smul_mem _ c hv

namespace RealFiltration.Splitting

open Submodule (projection_apply_mem sub_projection_mem projection_apply_of_mem_left
  projection_apply_of_mem_right)

variable (n : Splitting (M.Sub Unit)) {m : Splitting (M.Sub Unit)} (a : ℝ) {v : M.Carrier}

/-! ### The projections of a splitting -/

/-- The module is the direct sum of `{X ≥ a}` and `{X < a}`. The latter is the join of the steps of
`n.down`, the filtration of `-X`, at the `b > -a`. -/
theorem isCompl_step_below : IsCompl (n.up.step a).toSubmodule (n.below a).toSubmodule := by
  -- The zero filtration is split, so its step `W` at `0` is graded.
  have splits : n.Splits 0 := by simp [Splits, CatZeroCone.Splits]
  have spans : n.up.step a ⊔ n.below a = ⊤ := by
    simpa [step_zero] using splits.step_le_inf_sup_inf 0 a
  refine ⟨disjoint_iff.2 ?_, codisjoint_iff_le_sup.2 fun v _ => ?_⟩
  · rw [← Sub.toSubmodule_inf, (n.disjoint_step_below a).eq_bot, Sub.toSubmodule_bot]
  · simp [← Sub.toSubmodule_sup, spans]

/-- The projection `e_a` of `W` onto the step `{X ≥ a}` along its complement `{X < a}`. -/
noncomputable def projection : Module.End R M.Carrier :=
  Submodule.projection _ _ (n.isCompl_step_below a)

/-- The projection `e_a` maps each step of each filtration split by `n` into itself. So these steps
are graded, unlike the line through `e₀ + e₁` in `K e₀ ⊕ K e₁`. -/
theorem projection_mem : n.projection a ∈ M.stabilizer {x | n.Splits x} := fun x hx c v hv => by
  -- A vector of the step is `u + d` with `u`, `d` in the step and in `{X ≥ a}`, `{X < a}`.
  obtain ⟨u, hu, d, hd, rfl⟩ :=
    Submodule.mem_sup.1 ((Sub.toSubmodule_sup ..).le (hx.step_le_inf_sup_inf c a hv))
  have compl := n.isCompl_step_below a
  rw [map_add, projection, projection_apply_of_mem_left compl (Sub.mem_inf.1 hu).2,
    projection_apply_of_mem_right compl (Sub.mem_inf.1 hd).2, add_zero]
  exact (Sub.mem_inf.1 hu).1

/-! ### Levels -/

variable (r : ℕ)

/-- The projection onto the level `l`: the part of `W` where the degree `X` lies in `[l, l + 1)`,
with no lower bound if `l = 0` and no upper bound if `l = r`. It is the difference of the
projections onto `{X ≥ l}` and `{X ≥ l + 1}`. For a grading in the degrees `0, …, r` it projects
onto the summand of degree `l`. -/
noncomputable def level (l : Fin (r + 1)) : Module.End R M.Carrier :=
  (if l = 0 then 1 else n.projection l) - if l = .last r then 0 else n.projection (l + 1)

variable {r} {k l : Fin (r + 1)}

/-- The projections onto levels map each step of each filtration split by `n` into itself. -/
theorem level_mem_stabilizer : n.level r l ∈ M.stabilizer {x | n.Splits x} :=
  sub_mem (ite_mem.2 ⟨fun _ => one_mem _, fun _ => n.projection_mem _⟩)
    (ite_mem.2 ⟨fun _ => zero_mem _, fun _ => n.projection_mem _⟩)

variable {n}

/-- The component of `v` on the level `l` lies in `{X ≥ l}`, provided that `l > 0` or that `v` lies
in `{X ≥ 0}`. -/
theorem level_apply_mem_step (hv : l = 0 → v ∈ (n.up.step 0).toSubmodule) :
    n.level r l v ∈ (n.up.step l).toSubmodule := by
  have above (a : ℝ) (le : l ≤ a) : n.projection a v ∈ (n.up.step l).toSubmodule :=
    n.up.antitone_step le (projection_apply_mem (n.isCompl_step_below a) v)
  -- Each of the two terms is such a projection, or zero, or `v` itself if `l = 0`.
  refine sub_mem ?_ ?_ <;> split_ifs <;> simp_all

/-- For `l < r` and `a ≥ l + 1` the vectors of `{X ≥ a}` have zero component on the level `l`. -/
theorem step_le_ker_level (ne : l ≠ .last r) (above : l + 1 ≤ a) :
    (n.up.step a).toSubmodule ≤ (n.level r l).ker := fun v hv => by
  have fixed (b : ℝ) (le : b ≤ l + 1) : n.projection b v = v :=
    projection_apply_of_mem_left _ (n.up.antitone_step (le.trans above) hv)
  simp [level, ne, DFunLike.ite_apply, fixed]

/-- For two gradings `m`, `n` of one filtration, the vectors of the level `l` of `m` have zero
component on the levels `k < l` of `n`. -/
theorem level_mul_level (up : m.up = n.up) (lt : k < l) : n.level r k * m.level r l = 0 :=
  LinearMap.ext fun _ => step_le_ker_level l (ne_top_of_lt lt) (mod_cast Nat.succ_le_of_lt lt) <|
    up ▸ level_apply_mem_step (absurd · (ne_bot_of_gt lt))

/-- For `l < r` the component of `v` on the level `l` lies in `{X < l + 1}`. -/
theorem level_apply_mem_below (ne : l ≠ .last r) :
    n.level r l v ∈ (n.below (l + 1)).toSubmodule := by
  have rest (a : ℝ) (le : a ≤ l + 1) : v - n.projection a v ∈ (n.below (l + 1)).toSubmodule :=
    n.below_mono le (sub_projection_mem (n.isCompl_step_below a) v)
  -- The component is `(v - e_(l + 1) v) - (v - e_l v)`, without the second term if `l = 0`.
  obtain rfl | pos := eq_or_ne l 0
  · simpa [level, ne] using rest _ le_rfl
  · simpa [level, ne, pos] using sub_mem (rest _ le_rfl) (rest l (by simp))

/-- For `l > 0` and `a ≤ l` the vectors of `{X < a}` have zero component on the level `l`. -/
theorem below_le_ker_level (ne : l ≠ 0) (below : a ≤ l) :
    (n.below a).toSubmodule ≤ (n.level r l).ker := fun v hv => by
  have zero (b : ℝ) (le : l ≤ b) : n.projection b v = 0 :=
    projection_apply_of_mem_right _ (n.below_mono (below.trans le) hv)
  simp [level, ne, DFunLike.ite_apply, zero]

variable (n r) in
/-- **Levels.** The projections onto the levels `0, …, r` of a splitting are orthogonal idempotents
with sum one, so `W` is the direct sum of the levels. They are the consecutive differences of
`1, e_1, …, e_r, 0`, where `e_a` projects onto `{X ≥ a}` along `{X < a}`. -/
theorem completeOrthogonalIdempotents_level : CompleteOrthogonalIdempotents (n.level r) := by
  refine .iff_ortho_complete.2 ⟨fun k l ne => ?orthogonal, ?complete⟩
  case orthogonal =>
    -- The level `l` lies in `{X ≥ l}` and in `{X < l + 1}`.
    obtain lt | lt := ne.lt_or_gt
    · exact level_mul_level rfl lt
    · exact LinearMap.ext fun _ => below_le_ker_level (l + 1) (ne_bot_of_gt lt)
        (mod_cast Nat.succ_le_of_lt lt) (level_apply_mem_below (ne_top_of_lt lt))
  case complete =>
    -- The sum telescopes: it is `(1 + e_1 + … + e_r) - (e_1 + … + e_r + 0)`.
    simp only [level, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    simp

/-! ### Tori, and the passage from one grading to another -/

variable (m n : Splitting (M.Sub Unit)) (r : ℕ) (τ : R)

/-- The operator that acts on the level `l` as the scalar `τ ^ l`. For units `τ` these operators
form the torus of the grading by levels. -/
noncomputable def torus : Module.End R M.Carrier := ∑ l : Fin _, τ ^ (l : ℕ) • n.level r l

/-- The transition `m.transition n r τ`: take the component of a vector on the level `l` of `n`,
then the component of that on the level `k` of `m`, multiply by `τ ^ (k - l)`, and sum over `k`
and `l`. If `m` and `n` grade one filtration (`n.up = m.up`), the terms with `k < l` vanish
(`level_mul_level`), so the truncated subtraction does no harm, and for a unit `τ` this is the
quotient `T_m(τ) T_n(τ)⁻¹` of the tori (`transition_eq_torus_mul_torus`). Example: on the
polynomials of degree at most `r` let the level `l` be spanned by `(Y - z) ^ (r - l)` for `n` and by
`(Y - z') ^ (r - l)` for `m`. The transition is `f(Y) ↦ f(Y + (τ - 1) (z' - z))`. -/
noncomputable def transition : Module.End R M.Carrier :=
  ∑ k : Fin _, ∑ l : Fin _, τ ^ (k - l : ℕ) • (m.level r k * n.level r l)

variable {m n} (up : n.up = m.up)
include up

/-- For two gradings of one filtration and a unit `t`, the transition is the torus of `m` at `t`
after the torus of `n` at `1 / t`. -/
theorem transition_eq_torus_mul_torus (t : Rˣ) :
    m.transition n r t = m.torus r t * n.torus r (t⁻¹ : Rˣ) := by
  -- Expand the product of the tori and compare the terms of the levels `k` of `m` and `l` of `n`.
  simp only [torus, transition, Finset.sum_mul_sum, smul_mul_smul_comm]
  congr! 2 with k _ l
  obtain lt | le := lt_or_ge k l
  · -- For `k < l` the product of the two projections is zero.
    simp [level_mul_level up lt]
  · -- For `l ≤ k` the scalars agree.
    have scalar : t ^ (k - l : ℕ) = t ^ (k : ℕ) * t⁻¹ ^ (l : ℕ) := by rw [pow_sub t le, inv_pow]
    norm_cast
    rw [scalar]

/-- The transitions between two gradings of one filtration are inverse to each other, also for
`τ = 0`. -/
theorem transition_mul_transition : m.transition n r τ * n.transition m r τ = 1 := by
  -- A path from the level `l` through `j` to `k` is zero or has the factor `τ ^ (k - l)`.
  have hm := m.completeOrthogonalIdempotents_level r
  have hn := n.completeOrthogonalIdempotents_level r
  let path (k j l) := m.level r k * n.level r j * m.level r l
  have factor (k j l : Fin _) : τ ^ (k - j + (j - l) : ℕ) • path k j l =
      τ ^ (k - l : ℕ) • path k j l := by
    obtain lt | le := lt_or_ge k j
    · simp [path, level_mul_level up lt]
    obtain lt | le' := lt_or_ge j l
    · simp [path, mul_assoc, level_mul_level up.symm lt]
    · rw [Nat.sub_add_sub_cancel le le']
  calc _ = ∑ j : Fin _, ∑ l : Fin _, ∑ k : Fin _, τ ^ (k - j + (j - l) : ℕ) • path k j l := by
        simp [transition, path, Finset.sum_mul, Finset.mul_sum, mul_assoc, pow_add, smul_smul,
          ← mul_assoc (n.level r _), hn.mul_eq, Finset.smul_sum, mul_comm]
    _ = ∑ l : Fin _, ∑ k : Fin _, τ ^ (k - l : ℕ) • ∑ j, path k j l := by
        simp only [factor, Finset.smul_sum]
        exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)
    _ = 1 := by simp [path, ← Finset.sum_mul, ← Finset.mul_sum, hn.complete, hm.mul_eq, hm.complete]

end RealFiltration.Splitting
