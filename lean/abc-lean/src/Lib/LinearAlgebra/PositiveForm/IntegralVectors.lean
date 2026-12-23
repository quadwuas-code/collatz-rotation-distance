import Lib.LinearAlgebra.Denominator.Basic
import Lib.LinearAlgebra.Integral.IntegerMatrix
import Lib.LinearAlgebra.PositiveForm.Determinant

/-!
# Positive definite forms on integral vectors

This file treats the values of a positive definite real matrix `Y`, as a quadratic form, on the
lattice `ℤⁿ` of integral vectors.

The form has a positive lower bound on the nonzero integral vectors
(`PosDef.exists_pos_le_dotProduct_intCast`), as it is at least a positive multiple of the standard
form. Its ellipsoids are compact, so they contain finitely many integral vectors. The definition
`gramCols Q P` is the Gram matrix `Pᵀ Q P` of the columns of an integer matrix `P`; it expresses a
change of lattice basis. An isometry `1 + c W` of `Y` with `W` integral and `c > 2` is the identity
(`PosDef.eq_one_of_isometry`), by a look at a shortest vector that `W` does not kill; so is an
integral isometry that is congruent to the identity modulo `M ≥ 3`. The file is used in reduction
theory and for homomorphisms of complex tori.

Reference: Minkowski, Zur Theorie der positiven quadratischen Formen, J. Reine Angew. Math. 101,
1887.
-/

/-- The absolute value of an integer is at most its square. -/
theorem Int.abs_cast_le_sq (m : ℤ) : |(m : ℝ)| ≤ (m : ℝ) ^ 2 := by
  exact_mod_cast Int.natCast_natAbs m ▸ Int.natAbs_le_self_sq m

namespace Matrix

variable {ι κ : Type*} [Fintype ι] {Y : Matrix ι ι ℝ}

/-- A nonzero integral vector has length at least one. -/
theorem one_le_intCast_dotProduct_self {r : ι → ℤ} (ne : r ≠ 0) :
    1 ≤ (Int.cast ∘ r : ι → ℝ) ⬝ᵥ Int.cast ∘ r := by
  have one_le : 1 ≤ r ⬝ᵥ r := dotProduct_self_star_pos_iff.2 ne
  simpa [dotProduct] using Int.cast_mono (R := ℝ) one_le

/-- A positive definite form has a positive lower bound on the nonzero integral vectors. -/
theorem PosDef.exists_pos_le_dotProduct_intCast (hY : Y.PosDef) :
    ∃ c > (0 : ℝ), ∀ r : ι → ℤ, r ≠ 0 → c ≤ (Int.cast ∘ r) ⬝ᵥ Y *ᵥ (Int.cast ∘ r) := by
  obtain ⟨c, hc, le⟩ := hY.exists_pos_mul_dotProduct_self_le
  exact ⟨c, hc, fun r hr =>
    (le_mul_of_one_le_right hc.le (one_le_intCast_dotProduct_self hr)).trans (le _)⟩

/-- The ellipsoid `Y(r, r) ≤ b` of a positive definite form contains finitely many integral
vectors. -/
theorem PosDef.finite_setOf_int_dotProduct_mulVec_le (hY : Y.PosDef) (b : ℝ) :
    {r : ι → ℤ | (Int.cast ∘ r) ⬝ᵥ Y *ᵥ (Int.cast ∘ r) ≤ b}.Finite := by
  classical
  have closed := Topology.IsClosedEmbedding.piMap fun _ : ι ↦ Int.isClosedEmbedding_coe_real
  exact (closed.isCompact_preimage (hY.isCompact_setOf_dotProduct_le b)).finite_of_discrete

/-- Only finitely many integer matrices have an operator norm at most `√c` from a form `X` to a
positive definite form `Y`, as their columns are short. -/
theorem PosDef.finite_setOf_int_form_mulVec_le [Fintype κ] (hY : Y.PosDef) (X : Matrix κ κ ℝ)
    (c : ℝ) : {e : Matrix ι κ ℤ |
      ∀ v, (e.map (↑) *ᵥ v) ⬝ᵥ Y *ᵥ (e.map (↑) *ᵥ v) ≤ c * (v ⬝ᵥ X *ᵥ v)}.Finite := by
  classical
  have columns := Set.Finite.pi' fun j ↦ hY.finite_setOf_int_dotProduct_mulVec_le (c * X j j)
  refine (columns.preimage transpose_injective.injOn).subset fun e bounded j ↦ ?_
  simpa using! bounded (Pi.single j 1)

/-! ### Gram matrices of integral vectors -/

/-- The Gram matrix `Pᵀ Q P` of the columns of an integer matrix `P` for the real form `Q`. It is
the pull-back of `Q` along `P`; for invertible `P` it is the matrix of `Q` in the lattice basis
formed by the columns. -/
def gramCols (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ) : Matrix κ κ ℝ :=
  (P.map ((↑) : ℤ → ℝ))ᵀ * Q * P.map ((↑) : ℤ → ℝ)

/-- The entry `(i, j)` of the Gram matrix is the value of `Q` on the columns `i` and `j`. -/
theorem gramCols_apply (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ) (i j : κ) :
    Q.gramCols P i j = (Int.cast ∘ P.col i) ⬝ᵥ Q *ᵥ (Int.cast ∘ P.col j) := by
  rw [gramCols, Matrix.mul_assoc]
  rfl

theorem gramCols_one [DecidableEq ι] (Q : Matrix ι ι ℝ) : Q.gramCols (1 : Matrix ι ι ℤ) = Q := by
  simp [gramCols]

/-- Pulling a form back along `P P'` is pulling it back along `P` and then along `P'`. -/
theorem gramCols_mul [Fintype κ] {μ : Type*} (Q : Matrix ι ι ℝ) (P : Matrix ι κ ℤ)
    (P' : Matrix κ μ ℤ) : Q.gramCols (P * P') = (Q.gramCols P).gramCols P' := by
  simp only [gramCols, map_mul_intCast, transpose_mul, Matrix.mul_assoc]

/-- A positive definite form has a positive definite matrix in every basis of `ℤⁿ`. -/
theorem PosDef.gramCols [DecidableEq ι] {Q : Matrix ι ι ℝ} (hQ : Q.PosDef) (P : GL ι ℤ) :
    (Q.gramCols P.1).PosDef := by
  have unit : IsUnit (P.1.map ((↑) : ℤ → ℝ)) := P.isUnit.map (Int.castRingHom ℝ).mapMatrix
  exact hQ.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit unit)

/-- The determinant of a form is the same in every basis of `ℤⁿ`. -/
theorem det_gramCols [DecidableEq ι] (Y : Matrix ι ι ℝ) (U : GL ι ℤ) :
    (Y.gramCols U.val).det = Y.det := by
  rw [gramCols, det_mul, det_mul, det_transpose, ← Int.cast_det]
  rcases Int.isUnit_iff.1 (isUnits_det_units U) with det_eq | det_eq <;> simp [det_eq]

/-- **Minkowski's lemma** for isometries. An isometry `T = 1 + c W` of a positive definite form,
with `W` an integer matrix and `c > 2`, is the identity. -/
theorem PosDef.eq_one_of_isometry [DecidableEq ι] (hY : Y.PosDef) {T : Matrix ι ι ℝ}
    (isometry : Tᵀ * Y * T = Y) {W : Matrix ι ι ℤ} {c : ℝ} (two_lt : 2 < c)
    (eq : T = 1 + c • W.map (↑)) : T = 1 := by
  -- Expand `Y(T x, T y) = Y(x, y)` and divide by `c`.
  let B (x y : ι → ℤ) : ℝ := Int.cast ∘ x ⬝ᵥ Y *ᵥ Int.cast ∘ y
  have expand (x y) : c * B (W *ᵥ x) (W *ᵥ y) + B (W *ᵥ x) y + B x (W *ᵥ y) = 0 := by
    have keeps := dotProduct_transpose_mul_mul_mulVec Y T T (Int.cast ∘ x) (Int.cast ∘ y)
    rw [isometry, eq] at keeps
    simp [add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ← intCast_comp_mulVec] at keeps
    exact mul_left_cancel₀ (by positivity : c ≠ 0) (by linear_combination -keeps)
  -- If `W ≠ 0`, let `v` be a shortest integral vector with `w = W v ≠ 0`.
  suffices ∀ v, W *ᵥ v = 0 by simp [eq, show W = 0 from ext_iff_mulVec.2 (by simpa)]
  by_contra! moved
  have : Northcott fun v ↦ B v v := ⟨hY.finite_setOf_int_dotProduct_mulVec_le⟩
  obtain ⟨v, w_ne, least⟩ :=
    Northcott.exists_min_image (fun v ↦ B v v) {v | W *ᵥ v ≠ 0} moved
  set w := W *ᵥ v
  have pos : 0 < B w w := hY.dotProduct_mulVec_pos fun zero ↦
    w_ne (funext fun i ↦ Int.cast_eq_zero.1 (congrFun zero i))
  -- The identity at `(v, v)` and `Y(v + w, v + w) ≥ 0` give `(c - 1) Y(w, w) ≤ Y(v, v)`. So `w` is
  -- shorter than `v`, and `W w = 0`.
  have nonneg : 0 ≤ B v v + B w v + (B v w + B w w) := by
    simp only [B, ← mulVec_add, ← dotProduct_add, ← add_dotProduct]
    exact hY.posSemidef.dotProduct_mulVec_nonneg _
  have shorter : B w w < B v v := by nlinarith [expand v v]
  have killed : W *ᵥ w = 0 := by_contra fun ne ↦ shorter.not_ge (least w ne)
  -- Now the identity at `(w, v)` says that `w` has length zero.
  exact pos.ne' (by simpa [killed, B] using expand w v)

/-- An integer matrix `T` with `Tᵀ Y T = Y` that is congruent to the identity modulo `M ≥ 3` is the
identity. -/
theorem PosDef.eq_one_of_isometry_of_map_eq_one [DecidableEq ι] (hY : Y.PosDef) {T : Matrix ι ι ℤ}
    {M : ℕ} (hM : 3 ≤ M) (congruent : T.map ((↑) : ℤ → ZMod M) = 1) (isometry : Y.gramCols T = Y) :
    T = 1 := by
  obtain ⟨W, rfl⟩ := map_zmod_eq_one_iff.1 congruent
  have one := hY.eq_one_of_isometry isometry (c := M) (mod_cast hM) (map_one_add_nsmul ..)
  exact map_injective Int.cast_injective (one.trans (by simp))

end Matrix
