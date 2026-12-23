import Mathlib

/-!
# Sylvester rank functions of labelled matrices

This file derives the usual inequalities for the rank of block matrices from a few axioms. Let `O`
be a commutative ring and `Λ` a preordered set. Each row and each column of a matrix over `O` has a
*label* in `Λ`. A matrix *respects labels* (`Matrix.RespectsLabels`) if at each nonzero entry the
label of the column is at most that of the row. A *Sylvester rank function* (`SylvesterRank`) is a
real function `rk` of labelled matrices that is subadditive, is superadditive on the diagonal blocks
of a block triangular matrix, and has `rk (p m q) ≤ rk m` if `pᵀ` and `q` respect labels. The model
is the rank over a field, with a single label; but we do not require `rk 1 = 1`.

Such a function is additive on direct sums (`rank_fromBlocks_zero_zero`) and submodular in the
columns (`add_rank_fromCols_le`). The proofs write one block matrix as a sum or product of others.
`New.Model.Gaussian.Rank.Defs` uses these rank functions, and
`New.Foundations.RankModule.LogVolume` the matrices that respect labels.

Reference: Malcolmson, Determining homomorphisms to skew fields, 1980; Schofield, Representations of
Rings over Skew Fields, 1985, ch. 7; Li, arXiv 1901.07158, §2.
-/

open Matrix

section Labels

variable {R T : Type} [CommRing R] {ι κ μ : Type} [Preorder T]

/-- The matrix `θ` respects the labels `a` of its columns and `b` of its rows: at each nonzero entry
the label of the column is at most that of the row. If the labels `t` index submodules `U t` that
grow with `t`, such a matrix maps `∏ U (a i)` into `∏ U (b k)`. -/
def Matrix.RespectsLabels (θ : Matrix κ ι R) (a : ι → T) (b : κ → T) : Prop :=
  ∀ k i, θ k i ≠ 0 → a i ≤ b k

/-- The identity matrix respects column labels `a` and row labels `b` if `a i ≤ b i` for all `i`. -/
theorem Matrix.RespectsLabels.one [DecidableEq ι] {a b : ι → T} (le : a ≤ b := by exact le_rfl) :
    (1 : Matrix ι ι R).RespectsLabels a b :=
  fun _ i ne => not_imp_comm.1 one_apply_ne ne ▸ le i

/-- Every matrix respects one label common to all rows and columns. -/
theorem Matrix.RespectsLabels.const {θ : Matrix κ ι R} {a : T} :
    θ.RespectsLabels (fun _ => a) fun _ => a := fun _ _ _ => le_rfl

/-- If `θ` respects the labels `a`, `b` and `θ'` the labels `b`, `c`, then `θ' * θ` respects the
labels `a`, `c`. -/
theorem Matrix.RespectsLabels.mul [Fintype κ] {θ' : Matrix μ κ R} {θ : Matrix κ ι R}
    {a : ι → T} {b c} (h' : θ'.RespectsLabels b c) (h : θ.RespectsLabels a b) :
    (θ' * θ).RespectsLabels a c := fun m i ne => by
  obtain ⟨k, -, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact (h k i (right_ne_zero_of_mul ne)).trans (h' m k (left_ne_zero_of_mul ne))

end Labels

/-- A Sylvester rank function: a real function of matrices over `O`, with rows and columns labelled
in `Λ`, that obeys the inequalities of the rank for products, sums and block triangular matrices. No
value is prescribed for the identity. An example is the rank over a field, with a single label. -/
structure SylvesterRank (O Λ : Type) [CommRing O] [Preorder Λ] where
  /-- The rank of `m` with row labels `b` and column labels `a`. -/
  rank : ∀ {κ ι : Type} [Fintype κ] [Fintype ι], (κ → Λ) → (ι → Λ) → Matrix κ ι O → ℝ
  /-- Row and column operations that raise no label do not raise the rank. The conditions say that
  `b' k' ≤ b k` if `p k' k ≠ 0`, and `a' i' ≤ a i` if `q i i' ≠ 0`. -/
  rank_mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {b : κ → Λ}
    {b' : κ' → Λ} {a : ι → Λ} {a' : ι' → Λ} (m : Matrix κ ι O) {p : Matrix κ' κ O}
    {q : Matrix ι ι' O}, pᵀ.RespectsLabels b' b → q.RespectsLabels a' a →
    rank b' a' (p * m * q) ≤ rank b a m
  /-- The rank is subadditive for fixed labels. -/
  rank_sum_le : ∀ {κ ι J : Type} [Fintype κ] [Fintype ι] [Fintype J] (b : κ → Λ) (a : ι → Λ)
    (m : J → Matrix κ ι O), rank b a (∑ j, m j) ≤ ∑ j, rank b a (m j)
  /-- Let `c` and `c'` sort the rows and the columns into numbered blocks, and let `m` be block
  lower triangular: `c' i ≤ c k` if `m k i ≠ 0`. The rank of `m` is at least the sum of the ranks of
  its diagonal blocks, each filled up with zeros to the size of `m`. -/
  sum_le_rank : ∀ {κ ι : Type} [Fintype κ] [Fintype ι] {n : ℕ} (b : κ → Λ) (a : ι → Λ)
    (m : Matrix κ ι O) (c : κ → Fin n) (c' : ι → Fin n), m.RespectsLabels c' c →
    ∑ j, rank b a (of fun k i => if c k = j ∧ c' i = j then m k i else 0) ≤ rank b a m

namespace SylvesterRank

variable {O Λ κ ι κ' ι' : Type} [CommRing O] [Preorder Λ] (N : SylvesterRank O Λ)
  [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι']

/-- The rank of a sum of two matrices is at most the sum of their ranks. -/
theorem rank_add_le (b : κ → Λ) (a : ι → Λ) (m m' : Matrix κ ι O) :
    N.rank b a (m + m') ≤ N.rank b a m + N.rank b a m' := by
  simpa using N.rank_sum_le b a ![m, m']

/-- Column operations that respect the labels do not raise the rank. -/
theorem rank_mul_right_le (b : κ → Λ) (a : ι → Λ) (a' : ι' → Λ) (m : Matrix κ ι O)
    (q : Matrix ι ι' O) (hq : q.RespectsLabels a' a) : N.rank b a' (m * q) ≤ N.rank b a m := by
  classical
  simpa using N.rank_mul_mul_le m (b := b) (b' := b) (p := 1) (by simpa using .one) hq

/-- Selecting rows and columns, possibly with repetitions and with lower labels, does not increase
the rank. -/
theorem rank_submatrix_le (b : κ → Λ) (a : ι → Λ) (m : Matrix κ ι O) (g : κ' → κ) (f : ι' → ι)
    {b' a'} (rows : ∀ k, b' k ≤ b (g k) := by simp) (columns : ∀ i, a' i ≤ a (f i) := by simp) :
    N.rank b' a' (m.submatrix g f) ≤ N.rank b a m := by
  classical
  have factor : m.submatrix g f =
      (1 : Matrix κ κ O).submatrix g id * m * (1 : Matrix ι ι O).submatrix id f := by
    simp [← ext_iff, Matrix.mul_apply, Matrix.one_apply]
  rw [factor]
  apply N.rank_mul_mul_le <;> simp [Matrix.one_apply, RespectsLabels] <;> grind

/-! ### Block matrices -/

section Blocks

variable (b : κ → Λ) (b' : κ' → Λ) (a : ι → Λ) (a' : ι' → Λ) (m : Matrix κ ι O)

/-- The rank of a block triangular matrix is at least the sum of those of its diagonal blocks. -/
theorem le_rank_triangular (m' : Matrix κ' ι' O) (u : Matrix κ ι' O) :
    N.rank b a m + N.rank b' a' m' ≤ N.rank (Sum.elim b b') (Sum.elim a a')
      (fromBlocks m u 0 m') := by
  -- Give the block `m'` the number `0` and the block `m` the number `1`.
  grw [← N.sum_le_rank (n := 2) _ _ (fromBlocks m u 0 m') (Sum.elim 1 0) (Sum.elim 1 0)
    (by simp [RespectsLabels]), Fin.sum_univ_two, add_comm]
  exact add_le_add (.trans_eq' (N.rank_submatrix_le _ _ _ Sum.inr Sum.inr) rfl)
    (.trans_eq' (N.rank_submatrix_le _ _ _ Sum.inl Sum.inl) rfl)

/-- The rank is additive on direct sums. -/
theorem rank_fromBlocks_zero_zero (m' : Matrix κ' ι' O) :
    N.rank (Sum.elim b b') (Sum.elim a a') (fromBlocks m 0 0 m') =
      N.rank b a m + N.rank b' a' m' := by
  refine le_antisymm ?_ (N.le_rank_triangular ..)
  -- The matrix is the sum of its two blocks, each moved into place by operations.
  classical
  have sum_eq : fromBlocks m 0 0 m' =
      fromRows (1 : Matrix κ κ O) 0 * m * fromCols (1 : Matrix ι ι O) 0 +
        fromRows 0 (1 : Matrix κ' κ' O) * m' * fromCols 0 (1 : Matrix ι' ι' O) := by
    simp [← Matrix.ext_iff]
  grw [sum_eq, N.rank_add_le]
  gcongr <;> apply N.rank_mul_mul_le <;> simp +contextual [Matrix.one_apply, RespectsLabels]

/-- The rank of a block matrix is at least the sum of those of its diagonal blocks, less that of the
lower left block. -/
theorem add_le_rank_fromBlocks_add (m' : Matrix κ' ι' O) (u) (w : Matrix κ' ι O) :
    N.rank b a m + N.rank b' a' m' ≤
      N.rank (Sum.elim b b') (Sum.elim a a') (fromBlocks m u w m') + N.rank b' a w := by
  -- Subtract the block `w`, moved into place by operations. This leaves a triangular matrix.
  classical
  have sum_eq : fromBlocks m u 0 m' = fromBlocks m u w m' +
      fromRows 0 (-1 : Matrix κ' κ' O) * w * fromCols (1 : Matrix ι ι O) 0 := by
    simp [← Matrix.ext_iff]
  grw [N.le_rank_triangular _ _ _ _ _ _ u, sum_eq, N.rank_add_le]
  gcongr
  apply N.rank_mul_mul_le <;> simp +contextual [Matrix.one_apply, RespectsLabels]

/-- **The rank is submodular in the columns.** For matrices `m`, `m'`, `w` with the same rows,
`rk w + rk [m | m'] ≤ rk [m | w] + rk [m' | w]`, where `[m | w]` is `m` and `w` side by side. -/
theorem add_rank_fromCols_le (c : κ' → Λ) (m' w) :
    N.rank b c w + N.rank b (Sum.elim a a') (fromCols m m') ≤
      N.rank b (Sum.elim a c) (fromCols m w) + N.rank b (Sum.elim a' c) (fromCols m' w) := by
  -- In the direct sum of `[m | w]` and `[m' | w]` add the upper rows to the lower ones, and replace
  -- the two groups of columns `w` by their difference. This gives a triangular matrix.
  classical
  let P : Matrix (κ ⊕ κ) (κ ⊕ κ) O := fromBlocks 1 0 1 1
  let Q : Matrix ((ι ⊕ κ') ⊕ ι' ⊕ κ') (κ' ⊕ ι ⊕ ι') O :=
    fromBlocks (fromRows 0 1) (fromBlocks 1 0 0 0) (fromRows 0 (-1)) (fromBlocks 0 1 0 0)
  have factor : fromBlocks w (fromCols m 0) 0 (fromCols m m') =
      P * fromBlocks (fromCols m w) 0 0 (fromCols m' w) * Q := by
    simp [P, Q, fromBlocks_multiply, fromCols_mul_fromRows, fromCols_mul_fromBlocks,
      ← Matrix.ext_iff]
  grw [N.le_rank_triangular, factor, ← N.rank_fromBlocks_zero_zero]
  apply N.rank_mul_mul_le <;> simp +contextual [P, Q, Matrix.one_apply, RespectsLabels]

end Blocks

/-- The rank of an identity matrix is the sum of the ranks of its diagonal entries, each taken as a
`1 × 1` matrix with the labels of its row and its column. -/
theorem rank_one [DecidableEq ι] (b a : ι → Λ) : N.rank b a (1 : Matrix ι ι O) =
    ∑ i, N.rank (fun _ : Unit => b i) (fun _ : Unit => a i) 1 := by
  apply le_antisymm
  · -- The identity is the sum of its entries, and each is a column times `1` times a row.
    have sum_eq : (1 : Matrix ι ι O) =
        ∑ i, single i () (1 : O) * (1 : Matrix Unit Unit O) * single () i (1 : O) := by
      simp [sum_single_one]
    grw [sum_eq, N.rank_sum_le]
    gcongr with i
    apply N.rank_mul_mul_le <;> simp +contextual [RespectsLabels, single_apply]
  · -- Number the indices, and let each be a block. The entry at `i` is a submatrix of its block.
    let e := Fintype.equivFin ι
    grw [← N.sum_le_rank b a 1 e e .one, ← e.sum_comp]
    gcongr with i
    have entry_eq : (1 : Matrix Unit Unit O) = submatrix (of fun k l =>
        if e k = e i ∧ e l = e i then (1 : Matrix ι ι O) k l else 0) (fun _ => i) fun _ => i := by
      ext
      simp
    rw [entry_eq]
    exact N.rank_submatrix_le b a _ _ _

end SylvesterRank
