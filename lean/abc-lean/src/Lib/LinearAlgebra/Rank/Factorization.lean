import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Rank.Basic
import Lib.LinearAlgebra.Determinant.Bounds
import Lib.Polynomial.Multivariate.TotalDegree

/-!
# Rank factorisations of matrices

This file writes a matrix as a product through a space whose dimension is its rank. Over a principal
ideal domain `R`, a matrix of rank at most `d` is a product `C D`, where `C` has `d` columns and `D`
has `d` rows (`exists_mul_eq_of_rank_le`): let the columns of `C` span the column space. An
integer matrix of size `n` and rank at most `n - k` modulo a prime `p` has a determinant divisible
by `p ^ k` (`pow_dvd_det_of_add_rank_le`).

Let `M = C D` be a matrix over a field with `M² = a M`, and let `C` have no more columns than the
rank of `M`. Then `D C = a` (`mul_eq_smul_one_of_card_le_rank`).
-/

namespace Matrix

variable {R K m n r : Type*} [CommRing R] [Field K] [Fintype n] [Fintype r] {d : ℕ}

omit [Fintype n] in
/-- One has `N = M A` for some `A` if and only if the columns of `N` lie in the image of `M`. -/
theorem exists_eq_mul_iff_forall_col_mem {M : Matrix m r R} {N : Matrix m n R} :
    (∃ A : Matrix r n R, N = M * A) ↔ ∀ j, N.col j ∈ M.mulVecLin.range := by
  constructor
  · rintro ⟨A, rfl⟩ j
    exact ⟨A.col j, rfl⟩
  · intro mem
    choose v hv using mem
    exact ⟨(of v)ᵀ, ext fun i j ↦ (congrFun (hv j) i).symm⟩

/-- If the column space of `N` lies in that of `M`, then `N = M A` for some `A`. -/
theorem exists_mul_eq_of_range_mulVecLin_le {M : Matrix m r R} {N : Matrix m n R}
    (le : N.mulVecLin.range ≤ M.mulVecLin.range) :
    ∃ A : Matrix r n R, M * A = N := by
  classical
  simpa only [eq_comm] using exists_eq_mul_iff_forall_col_mem.2 fun j ↦
    le ⟨Pi.single j 1, N.mulVec_single_one j⟩

variable [Fintype m] [IsDomain R] [IsPrincipalIdealRing R]

/-- An integer matrix that divides a nonzero scalar matrix is nonsingular. -/
theorem det_ne_zero_of_dvd_intCast [DecidableEq m] {C : Matrix m m ℤ} {a : ℤ} (ne : a ≠ 0)
    (dvd : C ∣ a) : C.det ≠ 0 :=
  ne_zero_of_dvd_ne_zero (by simp [← diagonal_intCast, ne]) (map_dvd detMonoidHom dvd)

/-- **Rank factorisation.** Over a principal ideal domain `R`, a matrix of rank at most `d` is a
product `C D` that factors through `R ^ d`. -/
theorem exists_mul_eq_of_rank_le {M : Matrix m n R} (hM : M.rank ≤ d) :
    ∃ (C : Matrix m (Fin d) R) (D : Matrix (Fin d) n R), C * D = M :=
  (exists_range_mulVecLin_eq_of_finrank_le (by simpa)).imp fun _ eq ↦
    exists_mul_eq_of_range_mulVecLin_le eq.ge

/-- If an integer matrix of size `n` has rank at most `n - k` over a field of characteristic `p`,
then `p ^ k` divides its determinant. -/
theorem pow_dvd_det_of_add_rank_le [DecidableEq n] {p k : ℕ} [Fact p.Prime] [CharP K p]
    {M : Matrix n n ℤ} (le : (M.map ((↑) : ℤ → K)).rank + k ≤ Fintype.card n) :
    (p : ℤ) ^ k ∣ M.det := by
  -- The rank `r` over the prime field is no larger. Lift a factorisation through `𝔽_p ^ r`.
  let r := (M.map ((↑) : ℤ → ZMod p)).rank
  have rank_le : r ≤ (M.map ((↑) : ℤ → K)).rank := by
    have minor := le_rank_iff_exists_submatrix_det_ne_zero.1 (le_refl r)
    rw [le_rank_iff_exists_submatrix_det_ne_zero]
    simpa only [submatrix_map, ← Int.cast_det, Ne, CharP.intCast_eq_zero_iff _ p] using minor
  obtain ⟨C, D, factor : C * D = M.map (↑)⟩ := exists_mul_eq_of_rank_le (le_refl r)
  let lift : ZMod p → ℤ := ZMod.cast
  have congruent (i j) : (M - C.map lift * D.map lift) i j ∈ Ideal.span {(p : ℤ)} := by
    rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa [lift, Matrix.mul_apply, sub_eq_zero] using congr($factor i j).symm
  calc (p : ℤ) ^ k ∣ p ^ (Fintype.card n - r) := pow_dvd_pow _ (by omega)
    _ ∣ M.det := by
        simpa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
          det_mem_pow_of_sub_mul_mem congruent

variable [DecidableEq r]

/-- Over a field, let `C` be a left inverse of the matrix `F` with `d` columns. Then a matrix `B` of
the same size is `F` times an invertible matrix if and only if it has rank `d` and is fixed by the
projection `F C` onto the column space of `F`. -/
theorem exists_eq_mul_iff_of_leftInverse {C : Matrix (Fin d) m K} {F B : Matrix m (Fin d) K}
    (inverse : C * F = 1) :
    (∃ u : Matrix (Fin d) (Fin d) K, u.det ≠ 0 ∧ B = F * u) ↔ F * (C * B) = B ∧ B.rank = d := by
  -- Rank `d` means that `B` has a left inverse.
  have full : B.rank = d ↔ ∃ A : Matrix (Fin d) m K, A * B = 1 := by
    simpa using vecMul_surjective_iff_rank_eq_card.symm.trans
      (vecMul_surjective_iff_exists_left_inverse (A := B))
  rw [full]
  refine ⟨?_, fun ⟨fixed, A, left⟩ ↦ ⟨C * B, ?_, fixed.symm⟩⟩
  · -- `u⁻¹ C` is a left inverse of `F u`.
    rintro ⟨u, hu, rfl⟩
    have cancel : C * (F * u) = u := by simp [← C.mul_assoc, inverse]
    exact ⟨by rw [cancel], u⁻¹ * C, by simp [Matrix.mul_assoc, cancel, hu]⟩
  · -- `A F` is a left inverse of `C B`.
    exact det_ne_zero_of_left_inverse (B := A * F) (by rw [Matrix.mul_assoc, fixed, left])

/-- Let `M = C D` satisfy `M² = a M`, and let the number of columns of `C` be at most the rank of
`M`. Then `D C = a • 1`. -/
theorem mul_eq_smul_one_of_card_le_rank {C : Matrix m r K} {D : Matrix r m K} {a : K}
    (idem : C * D * (C * D) = a • (C * D)) (le : Fintype.card r ≤ (C * D).rank) :
      D * C = a • 1 := by
  -- `C` and `D` have full rank, so `C` has a left inverse and `D` has a right inverse.
  obtain ⟨A, left : A * C = 1⟩ := vecMul_surjective_iff_exists_left_inverse.1 <|
    vecMul_surjective_iff_rank_eq_card.2 <|
      C.rank_le_card_width.antisymm (le.trans (rank_mul_le_left C D))
  obtain ⟨B, right : D * B = 1⟩ := mulVec_surjective_iff_exists_right_inverse.1 <|
    mulVec_surjective_iff_rank_eq_card.2 <|
      D.rank_le_card_height.antisymm (le.trans (rank_mul_le_right C D))
  simpa [Matrix.mul_assoc, right, ← A.mul_assoc, left] using congr(A * $idem * B)

end Matrix
