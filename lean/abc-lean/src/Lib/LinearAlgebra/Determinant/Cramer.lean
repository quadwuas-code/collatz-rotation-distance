import Lib.LinearAlgebra.Determinant.BestBasis
import Lib.LinearAlgebra.Rank.Factorization

/-!
# Cramer's rule for systems of any rank

This file solves a homogeneous linear system `A x = 0` over a field by determinants in the entries
of the rectangular matrix `A`. All solutions are spanned by those that are a column of the adjugate
of a square matrix whose rows lie in any given set that contains the rows of `A` and the unit
vectors (`Matrix.isSpannedBy_adjugate_col`). Extend a basis among the rows of `A` to an invertible
such matrix `G`, and expand `det G • x`, for a solution `x`, in the columns of the adjugate.
For an invertible system that holds modulo a submodule there is `Matrix.mem_of_sum_smul_mem`. For
one relation between `n + 1` vectors in `Kⁿ` there is `Matrix.exists_det_succAbove_eq`.

The file is used to bound the solutions of linear systems, as in `Lib.Height.Linear` and
`Lib.LinearAlgebra.Small.Span`.

Reference: Cramer's rule; textbook.
-/

open Module Function

/-- A linear map that is nonzero at some element of the span of `s` is nonzero at some element of
`s`. -/
theorem Submodule.exists_apply_ne_zero_of_mem_span {R M N : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid N] [Module R N] {s : Set M} {x : M} (hx : x ∈ span R s)
    (f : M →ₗ[R] N) (ne_zero : f x ≠ 0) : ∃ y ∈ s, f y ≠ 0 := by
  contrapose! ne_zero
  exact (span_le (p := f.ker)).2 ne_zero hx

namespace Matrix

variable {m n R : Type*} [CommRing R]

open scoped Matrix.Module in
/-- If `M` is invertible and the entries of `M v` lie in a submodule, then so do those of `v`. -/
theorem mem_of_sum_smul_mem [Fintype n] [DecidableEq n] {V : Type*} [AddCommGroup V] [Module R V]
    {N : Submodule R V} {M : Matrix n n R} (unit : IsUnit M.det) {v : n → V}
    (mem : ∀ i, ∑ k, M i k • v k ∈ N) (j) : v j ∈ N := by
  have image : (M⁻¹ • M • v) j ∈ N := sum_mem fun i _ ↦ N.smul_mem _ (mem i)
  rwa [smul_smul, nonsing_inv_mul M unit, one_smul] at image

/-- **Cramer's rule for kernels.** Let `T` be a set of vectors over a field that contains the rows
of `A` and the unit vectors. The solutions of `A x = 0` are spanned by those that are a column of
the adjugate of a square matrix with rows in `T`. -/
theorem isSpannedBy_adjugate_col {K : Type*} [Field K] [Fintype n] [DecidableEq n]
    (A : Matrix m n K) {T : Set (n → K)} (rows : ∀ i, A i ∈ T) (units : ∀ i, Pi.single i 1 ∈ T) :
    A.mulVecLin.ker.IsSpannedBy
      fun v ↦ ∃ G : Matrix n n K, (∀ i, G i ∈ T) ∧ ∃ j, v = G.adjugate.col j := by
  intro x solves
  -- Extend a basis `s` among the rows of `A` to a basis in `T`, the rows of an invertible `G`.
  obtain ⟨s, among, spans, independent⟩ := exists_linearIndependent K (Set.range A.row)
  let e := Pi.basisFun K n
  obtain ⟨b, extended : s ⊆ Set.range b, mem : Set.range b ⊆ T⟩ :=
    e.exists_subset_range_subset independent (among.trans (Set.range_subset_iff.2 rows))
      (e.span_eq.ge.trans (Submodule.span_mono (by simpa [e, Set.range_subset_iff])))
  let G := of b
  have det_ne : G.det ≠ 0 := b.linearIndependent.det_ne_zero
  -- To solve `A v = 0` is to be orthogonal to `s`, which has the same span as the rows.
  have solves_iff {v} : A *ᵥ v = 0 ↔ ∀ y ∈ s, y ⬝ᵥ v = 0 := funext_iff.trans <| by
    simpa [mem_perp_span] using! congr(v ∈ perp 1 $spans).symm.to_iff
  -- Expand `x` in the columns of the adjugate.
  have expand := calc G.det • x
    _ = G.adjugate *ᵥ G *ᵥ x := by simp [adjugate_mul, smul_mulVec]
    _ = ∑ j, (b j ⬝ᵥ x) • G.adjugate.col j := by
      simpa only [op_smul_eq_smul] using! G.adjugate.mulVec_eq_sum _
  rw [← Submodule.smul_mem_iff _ det_ne, expand]
  refine sum_mem fun j _ ↦ ?_
  by_cases inside : b j ∈ s
  · -- The row `j` of `G` lies in `s`, so the coefficient is zero.
    simp [solves_iff.1 solves _ inside]
  -- The column `j` is orthogonal to the other rows of `G`, so to `s`.
  have solution : A *ᵥ G.adjugate.col j = 0 := solves_iff.2 fun y hy ↦ by
    obtain ⟨l, rfl⟩ := extended hy
    have other : l ≠ j := ne_of_apply_ne b (ne_of_mem_of_not_mem hy inside)
    simpa [other] using! congr($G.mul_adjugate l j)
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨solution, G, fun i ↦ mem ⟨i, rfl⟩, j, rfl⟩)

/-- **Cramer's rule for one relation.** Let `n + 1` vectors in `Kⁿ` satisfy a linear relation whose
coefficients `t` are not all zero. Then the determinant of the vectors other than the `l`-th is
`± t l * W`, with the same `W` for all `l`. -/
theorem exists_det_succAbove_eq {K : Type*} [Field K] {n : ℕ} {r : Fin (n + 1) → Fin n → K}
    {t : Fin (n + 1) → K} {o} (ho : t o ≠ 0) (relation : ∑ l, t l • r l = 0) :
    ∃ W, ∀ l : Fin (n + 1), (-1) ^ l.1 * (of (r ∘ l.succAbove)).det = t l * W := by
  -- Add a first column to get a square matrix `B` with `t B = (1, 0, …, 0)`. Then `t * det B` is
  -- the first row of the adjugate, which consists of these determinants.
  let B := of fun i ↦ vecCons (if i = o then (t o)⁻¹ else 0) (r i)
  have image : t ᵥ* B = Pi.single 0 1 := by
    refine funext (Fin.cases ?_ fun j ↦ ?_)
    · simp [B, vecMul, dotProduct, ho]
    · simpa [B, vecMul, dotProduct] using congrFun relation j
  have cramer : B.adjugate.row 0 = B.det • t := by
    simpa [mul_adjugate, vecMul_smul] using congr($image.symm ᵥ* B.adjugate)
  refine ⟨B.det, fun l ↦ ?_⟩
  simpa [adjugate_fin_succ_eq_det_submatrix, mul_comm (t l)] using! congrFun cramer l

end Matrix
