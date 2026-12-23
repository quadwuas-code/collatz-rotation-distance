import New.Foundations.Place.Pairing
import New.Foundations.Sections.JetFiltration

/-!
# Jet filtrations depend only on the point modulo the prime

This file serves step 6 of the overview (Lift), not step 5: with it `New.Lift.Pencil.DiscPairing`
bounds the local terms of a parabolic degree at all points of the line that are congruent modulo a
prime `π` by one number. Let `E` be a filtration of a module over a commutative ring `O` whose
subspaces have a real dimension (a rank module). Its steps `E_a` decrease, and the members of `E_a`
are said to have weight at least `a`. The example is `E_a = πᵃ o / πⁿ o` for a lattice `o`. The *jet
filtration* of `E` at `t` (`jetFiltration`, in `New.Foundations.Sections.Parabolic`) filters the
polynomials of degree `< d`; its step `a` consists of the `∑ wᵢ (T - t) ^ i` with `wᵢ ∈ E_(a-i)`.

Main result (`jetFiltration_eq_of_map_step_le`): if multiplication by `(s - t) ^ n` maps `E_a` into
`E_(a+n)`, as it does in the example when `s ≡ t` modulo `π`, the jet filtrations of `E` at `s` and
`t` agree. For `d = 2` and `w` of weight `a`, in `w (T - t) = w (T - s) + (s - t) w` both terms on
the right have weight at least `a + 1` at `s`. This gives one inclusion, which is an equality as the
sums of all weights, counted with dimension, agree.
-/

open ParabolicBundle RankModule ValuedModule RealFiltration PlaceModule CatZeroCone
open scoped NNReal

noncomputable section

variable {O : Type} [CommRing O] {s t : O}

/-- **Independence of the point.** If multiplication by `(s - t) ^ n` maps each step `E_a` into
`E_(a+n)`, for all `n`, the jet filtrations of `E` at `t` and at `s` agree. -/
theorem ParabolicBundle.jetFiltration_eq_of_map_step_le (d : ℕ) {N : RankModule O}
    {E : N.Filtration} (raises : ∀ (n : ℕ) a, (E.step a).map ((s - t) ^ n • 1) ≤ E.step (a + n)) :
    jetFiltration (t : OnePoint O) d E = jetFiltration (s : OnePoint O) d E := by
  -- The means agree, so one inclusion is enough.
  refine eq_of_le_of_mean_le (fun a v hv => ?_) (by simp [mean_jetFiltration])
  have powers (n : ℕ) {c v} (hv : v ∈ (E.step c).toSubmodule) :
      (s - t) ^ n • v ∈ (E.step (c + n)).toSubmodule := by
    simpa using! Sub.map_le_iff_forall_onTuples_mem.1 (raises n c) _ hv
  -- The jets at `s` come from those at `t` by the substitution `T ↦ T + (s - t)`. So the jet `i`
  -- enters the jet `j` with a multiple of `(s - t) ^ (i - j)`, which makes up for its lower weight.
  have shift : jetMatrix (s : OnePoint O) d = jetMatrix ↑(s - t) d * jetMatrix ↑t d := by
    simp [jetMatrix, substMatrix_mul_substMatrix, val_frame]
  refine Sub.mem_comap.2 (Sub.mem_box.2 fun j => ?_)
  rw [shift, Matrix.onTuples_mul, Matrix.onTuples_apply]
  refine sum_mem fun i _ => ?_
  have order_le : (i : ℝ) ≤ j + (i - j : ℕ) := mod_cast le_add_tsub
  have steps : E.step (a - i + (i - j : ℕ)) ≤ E.step (a - j) := E.antitone_step (by linarith)
  rw [jetMatrix_coe_apply, mul_comm, mul_smul]
  exact Submodule.smul_mem _ _ (steps (powers _ (Sub.mem_box.1 (Sub.mem_comap.1 hv) i)))
