import Mathlib

/-!
# Chains of subspaces

This file bounds the first index at which a chain of subspaces of a finite-dimensional vector space
`V` has two equal consecutive terms. For an increasing chain `F 0 ≤ F 1 ≤ ⋯` there is `j ≤ dim V`
with `F (j + 1) = F j` (`exists_succ_le_of_monotone`), and likewise for a decreasing chain
(`exists_le_succ_of_antitone`). Each strict inclusion changes the dimension by at least one; the
decreasing case follows from the increasing one by passing to annihilators. A matrix that lowers a
chain from `0` to the whole space is nilpotent (`Matrix.isNilpotent_of_mulVec_mem`).

The bounds are used where a space is built by repeated products, brackets or derivatives, as in
`Lib.Lie.Nilpotent.Engel` and `New.Vojta.Foliation.Algebraicity`.
-/

open Matrix Module

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If `F` is an increasing chain of subspaces of `V`, then `F (j + 1) ≤ F j`, that is
`F (j + 1) = F j`, for some `j ≤ dim V`. -/
theorem exists_succ_le_of_monotone {F : ℕ → Submodule K V} (mono : Monotone F) :
    ∃ j ≤ finrank K V, F (j + 1) ≤ F j := by
  -- Otherwise the dimension grows at each step, up to `dim V + 1`.
  by_contra! grows
  have strict : StrictMonoOn (finrank K <| F ·) (.Iic (finrank K V + 1)) :=
    strictMonoOn_Iic_of_lt_succ fun j hj ↦
      finrank_lt_finrank_of_lt ((mono j.le_succ).lt_of_not_ge (grows j (by omega)))
  linarith [strict.Iic_id_le _ le_rfl, (F (finrank K V + 1)).finrank_le]

/-- If `W` is a decreasing chain of subspaces of `V` and `dim V ≤ k`, then `W j ≤ W (j + 1)`, that
is `W j = W (j + 1)`, for some `j ≤ k`. -/
theorem exists_le_succ_of_antitone {W : ℕ → Submodule K V} (antitone : Antitone W) {k : ℕ}
    (finrank_le : finrank K V ≤ k) : ∃ j ≤ k, W j ≤ W (j + 1) :=
  (exists_succ_le_of_monotone fun _ _ le ↦ dualAnnihilator_anti (antitone le)).imp fun _ ↦
    .imp (·.trans (Subspace.dual_finrank_eq.trans_le finrank_le))
      Subspace.dualAnnihilator_le_dualAnnihilator_iff.1

end Submodule

/-- A matrix that lowers a finite chain of submodules from `0` to the whole space by one step is
nilpotent. -/
theorem Matrix.isNilpotent_of_mulVec_mem {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι R} {F : ℕ → Submodule R (ι → R)} {N : ℕ}
    (bot : F 0 = ⊥) (top : F N = ⊤)
    (lowers : ∀ k : ℕ, ∀ v ∈ F (k + 1), M *ᵥ v ∈ F k) : IsNilpotent M := by
  have kills (k : ℕ) : ∀ v ∈ F k, M ^ k *ᵥ v = 0 := by
    induction k with
    | zero => simp [bot]
    | succ k ih => exact fun v hv ↦ by rw [pow_succ, ← mulVec_mulVec, ih _ (lowers k v hv)]
  exact ⟨N, ext_iff_mulVec.2 fun v ↦ by simpa [top] using kills N v⟩

