import Mathlib

/-!
# Integer matrices over other rings

This file transfers identities between integer matrices to an arbitrary ring `R`, and finds left
inverses up to a factor. If an integer matrix `A` is injective on real vectors, then `B A = k` for
an integer matrix `B` and an integer `k > 0` (`Matrix.exists_mul_eq_smul_one_of_injective`): the
Gram matrix `Aᵀ A` is positive definite, so one can take `B = adj (Aᵀ A) Aᵀ`. The image of a square
matrix `B` with nonzero determinant has the index `|det B|`
(`Matrix.natCard_quotient_range_mulVecLin`). The file ends with a case of Siegel's lemma: a small
integer solution of at most `n / 2` equations in `n` unknowns
(`Int.exists_dotProduct_eq_zero_norm_le`).

This is used for homomorphisms of complex tori, as in `Lib.Theta.LineBundle.ZeroClosure`.
-/

namespace Matrix

/-- Matrices with entries in a torsion-free module form a torsion-free module. -/
instance instIsTorsionFree {m n R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [Module.IsTorsionFree R M] : Module.IsTorsionFree R (Matrix m n M) :=
  inferInstanceAs (Module.IsTorsionFree R (m → n → M))

/-! ### Casts -/

variable {l m n : Type} [Fintype m]

/-- The product of an integer matrix and an integer vector commutes with the map from `ℤ` to any
ring. -/
theorem intCast_comp_mulVec {ι κ R : Type*} [Fintype ι] [Ring R] (A : Matrix κ ι ℤ) (a : ι → ℤ) :
    ((↑) ∘ (A *ᵥ a) : κ → R) = A.map (↑) *ᵥ ((↑) ∘ a) :=
  funext ((Int.castRingHom R).map_mulVec A a)

/-- The adjugate of an integer matrix commutes with the map from `ℤ` to any commutative ring. -/
theorem map_intCast_adjugate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι ℤ) : A.adjugate.map ((↑) : ℤ → R) = (A.map (↑)).adjugate :=
  (Int.castRingHom R).map_adjugate A

/-- Two integer matrices have the same reduction modulo `N` if and only if they differ by `N` times
an integer matrix. -/
theorem map_zmod_eq_iff {ι κ : Type*} {Y Z : Matrix ι κ ℤ} {N : ℕ} :
    Y.map ((↑) : ℤ → ZMod N) = Z.map (↑) ↔ ∃ A, Z - Y = N • A := by
  simp only [← ext_iff, map_apply, ZMod.intCast_eq_intCast_iff_dvd_sub, dvd_def, Classical.skolem]
  rfl

/-- An integer matrix reduces to the identity modulo `N` if and only if it has the form
`1 + N A`. -/
theorem map_zmod_eq_one_iff {l : Type*} [DecidableEq l] {T : Matrix l l ℤ} {N : ℕ} :
    T.map ((↑) : ℤ → ZMod N) = 1 ↔ ∃ A, T = 1 + N • A := by
  simp only [← sub_eq_iff_eq_add', ← map_zmod_eq_iff]
  simp [eq_comm]

/-- An integer matrix that is divisible by arbitrarily large integers is zero. -/
theorem eq_zero_of_forall_exists_eq_nsmul {ι κ : Type*} {A : Matrix ι κ ℤ}
    (divisible : ∀ d : ℕ, ∃ N > d, ∃ Y, A = N • Y) : A = 0 := by
  ext i k
  obtain ⟨N, lt, Y, eq⟩ := divisible (A i k).natAbs
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨Y i k, congrFun₂ eq i k⟩ lt

/-! ### Cancellation -/

/-- A matrix that is injective on vectors can be cancelled on the left. -/
theorem mul_left_cancel_of_mulVec_injective {R : Type*} [Semiring R] {A : Matrix l m R}
    (injective : Function.Injective A.mulVec) {X Y : Matrix m n R} (mul_eq : A * X = A * Y) :
    X = Y :=
  ext_col fun j ↦ injective (funext fun i ↦ congrFun₂ mul_eq i j)

/-- An integer matrix with nonzero determinant is invertible over every field of characteristic
zero. -/
theorem isUnit_map_intCast [DecidableEq m] (K : Type) [Field K] [CharZero K] {G : Matrix m m ℤ}
    (det : G.det ≠ 0) : IsUnit (G.map (Int.cast : ℤ → K)) := by
  rwa [isUnit_iff_isUnit_det, ← Int.cast_det, isUnit_iff_ne_zero, Int.cast_ne_zero]

/-- A square integer matrix with nonzero determinant acts bijectively on real vectors. -/
theorem bijective_mulVec_map_intCast [DecidableEq m] {ψ : Matrix m m ℤ} (det_ne : ψ.det ≠ 0) :
    Function.Bijective (ψ.map (Int.cast : ℤ → ℝ)).mulVec :=
  have unit := isUnit_map_intCast ℝ det_ne
  ⟨mulVec_injective_of_isUnit unit, mulVec_surjective_iff_isUnit.mpr unit⟩

theorem natAbs_det_nsmul [DecidableEq m] (k : ℕ) (B : Matrix m m ℤ) :
    (k • B).det.natAbs = k ^ Fintype.card m * B.det.natAbs := by
  rw [← natCast_zsmul, det_smul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

/-- The image of a square integer matrix `B` with nonzero determinant has the index `|det B|` in the
group of integer vectors. -/
theorem natCard_quotient_range_mulVecLin [DecidableEq m] {B : Matrix m m ℤ} (det_ne : B.det ≠ 0) :
    Nat.card ((m → ℤ) ⧸ B.mulVecLin.range) = B.det.natAbs := by
  rw [← LinearMap.det_toLin' B]
  exact (B.mulVecLin.range.natAbs_det_equiv
    (LinearEquiv.ofInjective _ (mulVec_injective_of_det_ne_zero det_ne))).symm

variable [Fintype l]

/-- If an integer matrix `A` is injective on real vectors, then `B A = k` for some integer matrix
`B` and some integer `k > 0`. -/
theorem exists_mul_eq_smul_one_of_injective [DecidableEq m] {A : Matrix l m ℤ}
    (injective : Function.Injective (A.map (Int.cast : ℤ → ℝ)).mulVec) :
    ∃ (k : ℕ) (_ : NeZero k) (B : Matrix m l ℤ), B * A = k • 1 := by
  have posDef : ((Aᵀ * A).map (Int.cast : ℤ → ℝ)).PosDef := by
    simpa [map_mul_intCast, transpose_map] using PosDef.conjTranspose_mul_self _ injective
  have det_pos : 0 < (Aᵀ * A).det := by
    simpa only [← Int.cast_det, Int.cast_pos] using posDef.det_pos
  refine ⟨(Aᵀ * A).det.natAbs, ⟨by positivity⟩, (Aᵀ * A).adjugate * Aᵀ, ?_⟩
  rw [Matrix.mul_assoc, adjugate_mul, ← natCast_zsmul, Int.natAbs_of_nonneg det_pos.le]

end Matrix

/-- **Siegel's lemma** for at most `n / 2` equations in `n ≥ 1` unknowns: if the coefficients are
integers of absolute value at most `U ≥ 1`, there is a nonzero integral solution with entries of
absolute value at most `n U`. -/
theorem Int.exists_dotProduct_eq_zero_norm_le {μ : Type} [Fintype μ] [Nonempty μ] {d : ℕ}
    {M : Fin d → μ → ℤ} (half : 2 * d ≤ Fintype.card μ) {U : ℝ} (hU : 1 ≤ U)
    (hM : ∀ j, ‖M j‖ ≤ U) :
    ∃ c ≠ 0, (∀ j, M j ⬝ᵥ c = 0) ∧ ‖c‖ ≤ Fintype.card μ * U := by
  set n := Fintype.card μ
  have hn : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos
  obtain rfl | pos := d.eq_zero_or_pos
  · exact ⟨1, one_ne_zero, by simp, by simpa using by bound⟩
  obtain ⟨c, ne, zero, le⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le (.of M) (by simpa using by omega) (by simpa)
  have d_le : (d : ℝ) ≤ n - d := le_sub_iff_add_le.2 (mod_cast by omega)
  refine ⟨c, ne, congrFun zero, ?_⟩
  calc ‖c‖ ≤ (n * max 1 ‖M‖) ^ (d / (n - d) : ℝ) := by simpa using! le
    _ ≤ n * max 1 ‖M‖ := Real.rpow_le_self_of_one_le (by bound)
        (div_le_one_of_le₀ d_le (d.cast_nonneg.trans d_le))
    _ ≤ n * U := by grw [(pi_norm_le_iff_of_nonneg (by positivity)).2 hM, max_eq_right hU]
