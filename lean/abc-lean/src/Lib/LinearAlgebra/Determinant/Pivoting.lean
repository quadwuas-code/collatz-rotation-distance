import Mathlib

/-!
# Triangular families and triangular matrices

If a linear form is attached to each vector, then subspaces of large enough dimensions contain
nonzero vectors such that the form of each vanishes at the earlier ones
(`Submodule.exists_ne_zero_apply_eq_zero`). The
determinant of a block triangular matrix depends only on the diagonal blocks
(`Matrix.BlockTriangular.det_congr`). A matrix that is triangular after its indices are sorted by a
*level* function has the product of its diagonal as determinant
(`Matrix.det_eq_prod_diag_of_triangular`).

The results are used for orthonormal bases (`Lib.GeometricField.Degree`) and for matrices of jets
(`Lib.Complex.Disc.Jet`), among others.
-/

variable {ι : Type*}

/-- Attach a linear form `π y` to each vector `y`, and let the subspace `U i`, for `i < n`, have
dimension at least `n - i`. Then there are vectors `u i ≠ 0` in `U i` such that the form of each
`u j` vanishes at the earlier `u i`. -/
theorem Submodule.exists_ne_zero_apply_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] {n : ℕ} {U : Fin n → Submodule K V}
    (large : ∀ i, n ≤ Module.finrank K (U i) + i) (π : V → Module.Dual K V) :
    ∃ u : Fin n → V, ∀ i, u i ≠ 0 ∧ u i ∈ U i ∧ ∀ j > i, π (u j) (u i) = 0 := by
  induction n with
  | zero => exact ⟨0, nofun⟩
  | succ n ih =>
    -- Choose the later vectors first. Their `n` forms are fewer than the dimension of `U 0`.
    obtain ⟨u, hu⟩ := ih (U := Fin.tail U) fun i ↦ Nat.le_of_succ_le_succ (large i.succ)
    let forms : U 0 →ₗ[K] Fin n → K := .pi fun j ↦ (π (u j)).domRestrict (U 0)
    have fewer : Module.finrank K (Fin n → K) < Module.finrank K (U 0) := by simpa using large 0
    obtain ⟨x, zero : forms x = 0, ne⟩ :=
      (Submodule.ne_bot_iff _).1 (forms.ker_ne_bot_of_finrank_lt fewer)
    refine ⟨Fin.cons x u, Fin.cases ?_ ?_⟩
    · simpa [Fin.forall_fin_succ, ne, forms, funext_iff] using zero
    · simpa [Fin.forall_fin_succ, Fin.tail] using hu

/-- A matrix that agrees with a block triangular matrix `B` in and below the diagonal blocks has the
same determinant as `B`. -/
theorem Matrix.BlockTriangular.det_congr {R α : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    [LinearOrder α] {A B : Matrix ι ι R} {b : ι → α} (hB : B.BlockTriangular b)
    (eq : ∀ i j, b j ≤ b i → A i j = B i j) : A.det = B.det := by
  have hA : A.BlockTriangular b := fun i j lt => (eq i j lt.le).trans (hB lt)
  have blocks (a : α) : A.toSquareBlock b a = B.toSquareBlock b a :=
    Matrix.ext fun i j => eq i j (j.2.trans i.2.symm).le
  simp only [hA.det, hB.det, blocks]

/-- If every nonzero entry `t i j` off the diagonal has `level j < level i`, then the determinant of
`t` is the product of its diagonal entries. The levels need only be partially ordered. -/
theorem Matrix.det_eq_prod_diag_of_triangular {R α : Type*} [CommRing R] [PartialOrder α]
    [Fintype ι] [DecidableEq ι] {t : Matrix ι ι R} (level : ι → α)
    (triangular : ∀ i j, t i j ≠ 0 → i = j ∨ level j < level i) : t.det = ∏ i, t i i := by
  -- Sort the indices by a linear extension of the order of the levels.
  rw [← det_diagonal]
  refine (blockTriangular_diagonal (b := OrderDual.toDual ∘ toLinearExtension ∘ level) _).det_congr
    fun i j le => ?_
  have : ¬ level j < level i := fun lt =>
    (toLinearExtension.monotone.strictMono_of_injective Function.injective_id lt).not_ge le
  grind [diagonal_apply]
