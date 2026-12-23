import Mathlib

/-!
# Northcott's theorem in projective space

Projective space over a number field `K` has finitely many `K`-points of bounded height; the field
is fixed, and points of bounded degree over all fields are not treated. Mathlib has this
for the affine line (`NumberField.finite_setOfPred_logHeight₁_le`); here it is deduced for
projective space, with the bound on the ratios of the coordinates or on the height of the point.
It turns each bound for the height of the solutions of an equation into a
finiteness theorem.
-/

open NumberField Height

namespace Theorems.Bridge

variable (K : Type*) [Field K] [NumberField K] (ι : Type*) [Finite ι]

/-- There are finitely many projective points whose ratios of coordinates have bounded height. -/
theorem finite_setOf_logHeight₁_div_le (B : ℝ) :
    {P : Projectivization K (ι → K) |
      ∀ i j, P.rep i ≠ 0 → logHeight₁ (P.rep j / P.rep i) ≤ B}.Finite := by
  -- Dividing by a nonzero coordinate gives a representative with coordinates of bounded height.
  have finite_vectors : {x : ι → K | ∀ j, logHeight₁ (x j) ≤ B}.Finite :=
    Set.Finite.pi' fun _ ↦ finite_setOfPred_logHeight₁_le K B
  refine ((finite_vectors.preimage Subtype.val_injective.injOn).image
    (Projectivization.mk' K)).subset fun P hP ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, P.rep i ≠ 0 := Function.ne_iff.1 P.rep_ne_zero
  refine ⟨⟨(P.rep i)⁻¹ • P.rep, smul_ne_zero (inv_ne_zero hi) P.rep_ne_zero⟩, fun j ↦ ?_, ?_⟩
  · simpa [div_eq_inv_mul] using hP i j hi
  · conv_rhs => rw [← P.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' K _ _ _ _).2 ⟨_, rfl⟩

/-- **Northcott's theorem** over a fixed number field, with the height taken on the chosen
representative of a point. -/
theorem finite_setOf_logHeight_rep_le (B : ℝ) :
    {P : Projectivization K (ι → K) | logHeight P.rep ≤ B}.Finite := by
  refine (finite_setOf_logHeight₁_div_le K ι B).subset fun P hP i j _ ↦ ?_
  calc logHeight₁ (P.rep j / P.rep i) = logHeight (P.rep ∘ ![j, i]) := by
        rw [logHeight₁_div_eq_logHeight, ← FinVec.map_eq]
        rfl
    _ ≤ logHeight P.rep := logHeight_comp_le _ _
    _ ≤ B := hP

/-- **Northcott's theorem** over a fixed number field `K`. Projective space has finitely many
`K`-points of bounded height. -/
theorem finite_setOf_logHeight_le (B : ℝ) :
    {P : Projectivization K (ι → K) | P.logHeight ≤ B}.Finite := by
  refine (finite_setOf_logHeight_rep_le K ι B).subset fun P hP ↦ ?_
  rwa [Set.mem_ofPred_eq, ← Projectivization.logHeight_mk P.rep_ne_zero, P.mk_rep]

end Theorems.Bridge
