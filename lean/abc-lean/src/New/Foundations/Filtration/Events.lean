import New.Foundations.Filtration.Split

/-!
# Steps of filtrations as events: union bound and Chebyshev

This file carries elementary probability over to filtrations. It serves jet duality in step 8 (the
Witt vanishing theorem): there the filtrations read digits of random residues, and the union bound
finds a cell of values of probability bounded below (`New.WittVanishing.JetDuality.Cell`).

Let `L` be an order lattice with a modular dimension `val` (`CompleteMetricLattice`), such as the
subspaces of a space. A filtration `x` is a random variable `X`, its step `x_a ∈ L` is `{X ≥ a}`,
`val ⊤` is the total probability, `‖x‖²` is `E X²`, and `coneSum s u` is `∑ u i`, formed with `∔` in
a fixed order. As `L` need not be Boolean, an *event* is a pair `(V, J)`, read as `V ∖ J`:
* its probability is `relVal V J = val V - val (V ⊓ J)`, and it is *nonempty* if `V ≰ J`;
* `H ∈ L` *holds* on it if `V ≤ H` and *fails* on it if `H ≤ J`; so `H` fails with probability
  `relVal ⊤ H`;
* it *lies in* the event `(A, B)` if `A` holds and `B` fails on it.

Main result (`RealFiltration.relVal_le_add_sum_of_cover`): cut `[-R, R)` into intervals. If every
outcome on which a bad event `H` fails lies in one of finitely many cells, then `H` fails with at
most the total probability of the cells, plus a Chebyshev bound for the values outside `[-R, R)`.
The steps and `H` must lie in one distributive sublattice (see `IsFlat.exists_isDistributive`),
where cutting an event along a step is additive.
-/

open Set MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

open Finset

/-- **Covering lemma**, the union bound in a distributive lattice. Read a pair `(V, J)` as the event
`V ∖ J`, with probability `relVal V J = val V - val (V ⊓ J)`. Let `V`, `J` and the members of a
finite set `U ⊆ L` lie in a distributive sublattice. Call `(V', J')` an *outcome* if it is nonempty
(`V' ≰ J'`), lies in `(V, J)` (`V' ≤ V`, `J' ≥ J`), and each `X ∈ U` holds (`V' ≤ X`) or fails
(`X ≤ J'`) on it. For sets, an outcome is a nonempty part of `V ∖ J` inside one atom of the algebra
that `U` generates. Suppose that each outcome lies in one of the events `(A t, B t)`. Then the
probability of `(V, J)` is at most the sum of those of its intersections `(V ⊓ A t, J ⊔ B t)` with
these events. -/
theorem Sublattice.IsDistributive.relVal_le_sum {L T : Type*} [Lattice L] [ValuedLattice L]
    [Fintype T] {D : Sublattice L} (h : D.IsDistributive) {U : Set L} (finite : U.Finite)
    (sub : U ⊆ D) {A B : T → L} {V J : L} (hV : V ∈ D) (hJ : J ∈ D)
    (cover : ∀ V' ≤ V, ∀ J' ≥ J, ¬V' ≤ J' → (∀ X ∈ U, V' ≤ X ∨ X ≤ J') → ∃ t, V' ≤ A t ∧ B t ≤ J') :
    relVal V J ≤ ∑ t, relVal (V ⊓ A t) (J ⊔ B t) := by
  induction U, finite using Set.Finite.induction_on generalizing V J with
  | empty =>
    have nonneg (t) (_ : t ∈ Finset.univ) := relVal_nonneg (V ⊓ A t) (J ⊔ B t)
    by_cases le : V ≤ J
    · exact (relVal_of_le le).trans_le (sum_nonneg nonneg)
    obtain ⟨t, le, ge⟩ := cover V le_rfl J le_rfl le (by simp)
    grw [← single_le_sum nonneg (mem_univ t), inf_of_le_left le, sup_of_le_left ge]
  | @insert X U _ _ ih =>
    -- Cut along `X`, which is decided on the outcomes in either part. On the left the probabilities
    -- of the parts add up to that of the whole, by distributivity; on the right to at most that.
    obtain ⟨hX, sub⟩ := Set.insert_subset_iff.1 sub
    have inside := ih sub (D.inf_mem hV hX) hJ (by grind [le_inf_iff])
    have outside := ih sub hV (D.sup_mem hX hJ) (by grind [sup_le_iff])
    have additive : relVal V J = relVal (V ⊓ X) J + relVal V (X ⊔ J) := by
      rw [relVal, relVal, relVal, h V hV X hX J hJ, inf_assoc, inf_inf_distrib_left V X]
      linarith [val_sup_add_val_inf (V ⊓ X) (V ⊓ J)]
    have parts (t) : relVal (V ⊓ X ⊓ A t) (J ⊔ B t) + relVal (V ⊓ A t) (X ⊔ J ⊔ B t) ≤
        relVal (V ⊓ A t) (J ⊔ B t) := by
      simp only [relVal, inf_right_comm V X, inf_assoc (V ⊓ A t), sup_assoc]
      linarith [val_inf_supermodular (V ⊓ A t) X (J ⊔ B t)]
    grw [additive, inside, outside, ← sum_add_distrib, parts]

namespace RealFiltration

variable {L ι : Type*} [CompleteMetricLattice L] {u : ι → RealFiltration L} {c : ι → ℝ}
    {s : Finset ι} {V J : L}

/-- If `V` lies in the step of each `u i` at `c i`, it lies in the step of the sum at `∑ c i`: where
all `u i ≥ c i`, the sum is at least `∑ c i`. -/
theorem le_step_coneSum (h : ∀ i, V ≤ (u i).step (c i)) : V ≤ (coneSum s u).step (∑ i ∈ s, c i) :=
  coneSum_induction_on (P := fun t x => V ≤ step x (∑ i ∈ t, c i)) s
    (by simp [step_zero]) fun i _ _ _ _ ih => by
    grw [sum_cons, ← step_inf_step_le_step_coneAdd, ← ih, ← h, inf_idem]

/-- If `J` contains the steps of each `u i` above `c i`, it contains the steps of the sum above
`∑ c i`: where the sum exceeds `∑ c i`, some `u i` exceeds `c i`. -/
theorem step_coneSum_le (h : ∀ i, ∀ a > c i, (u i).step a ≤ J) :
    ∀ a > ∑ i ∈ s, c i, (coneSum s u).step a ≤ J := by
  refine coneSum_induction_on
    (P := fun t x => ∀ a > ∑ i ∈ t, c i, step x a ≤ J) s ?_ fun i _ t _ _ ih a lt => ?_
  · simp +contextual [step_zero, ← not_lt]
  · rw [sum_cons] at lt
    obtain ⟨b, low, high⟩ := exists_between (lt_sub_iff_add_lt.2 lt)
    grw [← add_sub_cancel b a, step_coneAdd_le_sup, h i b low, ih _ (lt_sub_comm.1 high), sup_idem]

variable [Fintype ι] {R : ℝ} (pos : 0 < R)
include pos

/-- **Chebyshev's inequality**: the event that some `u i` is below `-R` has probability at most
`∑ ‖u i‖² / R²`. -/
theorem relVal_iInf_step_le : relVal ⊤ (⨅ i, (u i).step (-R)) ≤ (∑ i, ‖u i‖ ^ 2) / R ^ 2 := by
  -- Each event `u i < -R` is a tail of `u i`; take the union bound.
  have chebyshev (i) : relVal ⊤ ((u i).step (-R)) * R ^ 2 ≤ ‖u i‖ ^ 2 := by
    simpa [tail_eq, relVal, pos.le] using (u i).tail_mul_sq_le (-R)
  grw [← inf_univ_eq_iInf, relVal_finset_inf_le_sum, le_div_iff₀ (by positivity), sum_mul,
    chebyshev]

/-- **Chebyshev's inequality**: the event that some `u i` is at least `R` has probability at most
`∑ ‖u i‖² / R²`. -/
theorem val_iSup_step_le : val (⨆ i, (u i).step R) ≤ (∑ i, ‖u i‖ ^ 2) / R ^ 2 := by
  grw [← sup_univ_eq_iSup, val_finset_sup_le_sum, le_div_iff₀ (by positivity), sum_mul]
  exact sum_le_sum fun i _ => by simpa [tail_eq, pos.not_ge] using (u i).tail_mul_sq_le R

/-- **The union bound for cells of values.** Read finitely many filtrations `u i` as random
variables, and cut `[-R, R)` at the points `e 0, …, e n`. Let `(A t, B t)` be finitely many events,
the *cells*: `A t` holds and `B t` fails, with probability `relVal (A t) (B t)`. Let `H` be a bad
event, and suppose the following.
* All steps and `H` lie in a distributive sublattice `D`.
* Let `(V, J)` be a nonempty event on which `H` fails and each `u i` stays between two consecutive
  points, `e (k i) ≤ u i < e (k i + 1)`. Then this event lies in a cell (`cover`).

Then the probability that `H` fails is at most `2 ∑ ‖u i‖² / R²` plus the sum of the probabilities
of the cells. The first term is Chebyshev's bound for leaving `[-R, R)` at either end.

Example: for one variable and `H = ⊥` take the cells `e k ≤ u < e (k + 1)`. The probabilities of
the `n` intervals add up to at least the total probability less `2 ‖u‖² / R²`. -/
theorem relVal_le_add_sum_of_cover [Nonempty ι] {D : Sublattice L} (distrib : D.IsDistributive)
    (mem : ∀ i, (u i).StepsIn D) {H : L} (hH : H ∈ D) {n : ℕ} {e : ℕ → ℝ} (first : e 0 = -R)
    (last : e n = R) {T : Type*} [Fintype T] {A B : T → L}
    (cover : ∀ (V J : L) (k : ι → Fin n) (_nonempty : ¬V ≤ J) (_fails : H ≤ J)
      (_above : ∀ i, V ≤ (u i).step (e (k i)))
      (_below : ∀ i, (u i).step (e (k i + 1)) ≤ J),
      ∃ t, V ≤ A t ∧ B t ≤ J) :
    relVal ⊤ H ≤ 2 * (∑ i, ‖u i‖ ^ 2) / R ^ 2 + ∑ t, relVal (A t) (B t) := by
  -- `V₀` says that all `u i ≥ -R`, and `J₀` that some `u i ≥ R`. So on the event `(V₀, J₀)` all
  -- values lie in `[-R, R)`. Cut it along the steps at the points `e k`.
  let V₀ := ⨅ i, (u i).step (-R)
  let J₀ := ⨆ i, (u i).step R
  let U := Set.range fun q : ι × Fin (n + 1) => (u q.1).step (e q.2)
  have covered (V) (le : V ≤ V₀) (J) (ge : J₀ ⊔ H ≤ J) (ne : ¬V ≤ J)
      (decided : ∀ X ∈ U, V ≤ X ∨ X ≤ J) : ∃ t, V ≤ A t ∧ B t ≤ J := by
    -- For each `i` take the last of these steps that lies above `V`.
    have interval (i) : ∃ k : Fin n, V ≤ (u i).step (e k) ∧ (u i).step (e (k + 1)) ≤ J := by
      by_contra! climb
      have all (k : Fin (n + 1)) : V ≤ (u i).step (e k) := by
        induction k using Fin.induction with
        | zero => exact first ▸ le_iInf_iff.1 le i
        | succ k ih => exact (decided _ ⟨(i, k.succ), rfl⟩).resolve_right (climb k ih)
      exact ne ((all (.last n)).trans (last ▸ iSup_le_iff.1 (le_sup_left.trans ge) i))
    choose k above below using interval
    exact cover V J k ne (le_sup_right.trans ge) above below
  have hV : V₀ ∈ D := D.infClosed.iInf_mem_of_nonempty fun _ => mem ..
  have hJ : J₀ ∈ D := D.supClosed.iSup_mem_of_nonempty fun _ => mem ..
  have union : relVal V₀ (J₀ ⊔ H) ≤ ∑ t, relVal (V₀ ⊓ A t) (J₀ ⊔ H ⊔ B t) :=
    distrib.relVal_le_sum U.toFinite (range_subset_iff.2 fun _ => mem ..) hV
      (D.sup_mem hJ hH) covered
  -- Where `H` fails, either `V₀` fails, or `J₀` holds, or the outcome lies in a cell.
  calc relVal ⊤ H ≤ relVal ⊤ V₀ + (relVal V₀ (J₀ ⊔ H) + val J₀) := by
        grw [relVal_triangle ⊤ V₀, relVal_le_relVal_sup_add_val V₀ H J₀]
    _ ≤ _ := by
        grw [relVal_iInf_step_le pos, val_iSup_step_le pos, union,
          relVal_mono inf_le_right le_sup_right]
        exact le_of_eq (by ring)

end RealFiltration
