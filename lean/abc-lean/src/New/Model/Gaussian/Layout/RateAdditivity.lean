import New.Model.Gaussian.Layout.TwistedProduct

/-!
# Additivity of the GHZ rate

This file shows that the GHZ rate of compact plane sets is additive under Minkowski sums, like half
the perimeter of the convex hull; step 3 (the Gaussian model) computes rates of sums by it. Let `F`
be a geodesic functional (`GeodesicFunctional`), a multiplicative real function of tensors over the
integers `𝓞 K` of a number field whose legs sit at points of `ℝ²`, and let it be homogeneous:
dilating by `t` raises values to the power `t`. For a nonempty compact `S ⊆ ℝ²` the rate
`V(S) = F.ghzRateOn S` is such that `m ^ V(S)` is the supremum of `F` on the unit (GHZ) tensors
`∑_{i < m} eᵢ ⊗ ⋯ ⊗ eᵢ` with legs at points of `S`; for two points it is their distance `F.dist`.
On compact sets `+` is the Minkowski sum and `⊔` the union.

Main result (`ghzRateOn_add`): `V(S + T) = V(S) + V(T)`. The inequality `≤` is `ghzRateOn_add_le`.
For `≥` the tool is submodularity, `V(S ∪ T) + V(I) ≤ V(S) + V(T)` for `I ⊆ S ∩ T`
(`ghzRateOn_submodular`). The sets `T` that add their rate to every `S` include the points and are
closed under limits. As finite sets are dense, it suffices to treat a union `Q = T ∪ T'` of two
such sets. The sets `S + Q + T` and `S + Q + T'` have the union `S + Q + Q` and contain
`S + T + T'`, of rate `V(S) + V(T) + V(T')`. So `V(S + Q + Q) + V(S) ≤ 2 V(S + Q)` for all `S`, and
by induction `V(S + n Q) ≤ V(S) + n (V(S + Q) - V(S))`. The left side is at least `n V(Q)`, as
`S + n Q` contains a translate of the dilate `n Q`. Read by `Rank.Edge` and the folders `Spreading`
and `ProductFormula`.
-/

open Real Gaussian Layout TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)

namespace Tensor.GeodesicFunctional

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] (S T : NonemptyCompacts Plane)

variable {S T} in
/-- **Submodularity.** For a nonempty compact `I ⊆ S ∩ T` (so `S` and `T` meet) the GHZ rate `V` has
`V(S ∪ T) + V(I) ≤ V(S) + V(T)`. -/
theorem ghzRateOn_submodular {I} (left : I ≤ S) (right : I ≤ T) :
    F.ghzRateOn (S ⊔ T) + F.ghzRateOn I ≤ F.ghzRateOn S + F.ghzRateOn T := by
  -- Take a bit that is known on `S`, so on `I ⊆ T`, and refine the partitions on `T` by it.
  let bit := discreteOn S Bool
  have le := calc exp (F.ghzRateOn (S ⊔ T) * log (card Bool))
    _ ≤ (bit.refineByFibres id T).size F 1 :=
        exp_le_size F fun _ mem _ _ ⟨old, new⟩ => mem.elim old new
    _ ≤ bit.size F 1 * exp ((F.ghzRateOn T - F.ghzRateOn I) * log (card Bool)) :=
        size_refineByFibres_le_mul_exp_sub F (fun _ mem _ _ known => known (left mem)) right
  simpa [bit, size_discreteOn, ← exp_add, ← add_mul, log_pos, ← add_sub_assoc,
    le_sub_iff_add_le] using le

/-- Let `V(S + Q + Q) - V(S + Q) ≤ V(S + Q) - V(S)` for all `S`: adding `Q` a second time never
raises the GHZ rate more than the first time. Then `V(S) + V(Q) ≤ V(S + Q)`. -/
theorem add_ghzRateOn_le_of_concave {Q : NonemptyCompacts Plane}
    (second : ∀ S, F.ghzRateOn (S + Q + Q) + F.ghzRateOn S ≤ 2 * F.ghzRateOn (S + Q)) :
    F.ghzRateOn S + F.ghzRateOn Q ≤ F.ghzRateOn (S + Q) := by
  -- Adding `Q` up to `n` times raises the rate by at most `n` times the first step.
  set V := F.ghzRateOn
  have steps (n : ℕ) (S) : V (S + (n : ℝ) • Q) ≤ V S + n * (V (S + Q) - V S) := by
    induction n generalizing S with
    | zero => simp
    | succ n ih =>
      have split : S + (1 + n : ℝ) • Q ≤ S + Q + (n : ℝ) • Q := by
        grw [add_smul_le, one_smul, add_assoc]
      rw [n.cast_succ, add_comm _ (1 : ℝ)]
      linear_combination F.ghzRateOn_mono split + ih (S + Q) + (n : ℝ) * second S
  -- The result contains a translate of `n Q`, whose rate is `n V(Q)`.
  obtain ⟨p, hp⟩ := S.nonempty
  have contains (n : ℕ) : n * V Q ≤ V (S + (n : ℝ) • Q) := by
    grw [← F.ghzRateOn_smul Q n.cast_nonneg, ← F.ghzRateOn_singleton_add _ p, singleton_le_iff.2 hp]
  exact le_of_forall_nat_mul_le_add (c := V S) fun n => by linarith [steps n S, contains n]

/-- **Additivity.** The GHZ rate of a Minkowski sum is the sum of the rates:
`V(S + T) = V(S) + V(T)`. -/
theorem ghzRateOn_add : F.ghzRateOn (S + T) = F.ghzRateOn S + F.ghzRateOn T := by
  -- The sets `T` that add their rate to all `S` form a closed family that holds the points.
  set V := F.ghzRateOn
  induction T using induction_of_isClosed generalizing S with
  | closed => simpa only [Set.ofPred_forall] using
      isClosed_iInter fun S => isClosed_eq (by fun_prop) (by fun_prop)
  | point => simp [V, add_comm S]
  | union T hT T' hT' =>
    -- Let `Q = T ∪ T'`. It suffices that `V(S + Q + Q) + V(S) ≤ 2 V(S + Q)` for all `S`. This is
    -- submodularity, after the rates of `T` and `T'` are cancelled.
    set Q := T ⊔ T'
    refine (F.ghzRateOn_add_le S Q).antisymm (F.add_ghzRateOn_le_of_concave S fun S => ?_)
    have submodular : V (S + Q + Q) + V (S + T + T') ≤ V (S + Q + T) + V (S + Q + T') := by
      have left : S + T + T' ≤ S + Q + T := by grw [add_right_comm, show T' ≤ Q from le_sup_right]
      have right : S + T + T' ≤ S + Q + T' := by grw [show T ≤ Q from le_sup_left]
      exact add_sup (S + Q) T T' ▸ F.ghzRateOn_submodular left right
    simp only [hT, hT'] at submodular
    linarith

end Tensor.GeodesicFunctional
