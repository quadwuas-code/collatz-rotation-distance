import Lib.Growth.Scale
import Lib.LinearAlgebra.Determinant.Cramer
import Lib.LinearAlgebra.Small.EntryBound
import Lib.LinearAlgebra.Determinant.Pivoting
import Lib.LinearAlgebra.PositiveForm.Determinant

/-!
# Maximal minors and Plücker coordinates

This file treats the maximal minors of a matrix `A` (`Matrix.maximalMinor`, one for each choice of
as many columns as there are rows), classically the Plücker coordinates of the span of its rows.
Over a field, they are not all zero if and only if the rows are independent
(`Matrix.maximalMinor_ne_zero_iff`), and up to a factor they depend only on the span
(`Matrix.exists_maximalMinor_eq_smul`).

For a point `y` and vectors `v₁, …, v_m`, `frameMinor y v` is the family of maximal minors of the
rows `y ∧ v₁, …, y ∧ v_m`: homogeneous coordinates of `m` tangent vectors of projective space at
`[y]`. It is used for heights of abelian varieties (`Lib.Theta.Height.ArakelovInequality`).

Reference: Plücker coordinates; textbook.
-/

open Matrix

variable {m n R S F K : Type*} [Fintype m] [DecidableEq m] [CommRing R] [CommRing S] [FunLike F R S]
  [RingHomClass F R S] (φ : F) [Field K]

namespace Matrix

/-- Maximal minors commute with ring homomorphisms. -/
theorem maximalMinor_map (A : Matrix m n R) : (A.map φ).maximalMinor = φ ∘ A.maximalMinor :=
  funext fun I ↦ ((φ : R →+* S).map_det (A.submatrix id I)).symm

/-- Multiplying a matrix with `r` rows by `c` multiplies its maximal minors by `c ^ r`. -/
theorem maximalMinor_smul (c : R) (A : Matrix m n R) :
    (c • A).maximalMinor = c ^ Fintype.card m • A.maximalMinor :=
  funext fun I ↦ det_smul (A.submatrix id I) c

variable {A A' : Matrix m n K}

/-- The rows of a matrix are independent if and only if some maximal minor is not zero. -/
theorem maximalMinor_ne_zero_iff : A.maximalMinor ≠ 0 ↔ LinearIndependent K A.row :=
  Function.ne_iff.trans linearIndependent_iff_exists_det_ne_zero.symm

open Set Submodule in
/-- If the rows of `A'` lie in the span of the rows of `A`, then the maximal minors of `A'` are
those of `A` times one common factor. -/
theorem exists_maximalMinor_eq_smul (mem : ∀ i, A'.row i ∈ span K (range A.row)) :
    ∃ c : K, A'.maximalMinor = c • A.maximalMinor := by
  -- Write `A' = C A`. The factor is `det C`.
  choose C eq using fun i ↦ (range_vecMulLinear A).ge (mem i)
  obtain rfl : of C * A = A' := funext eq
  exact ⟨(of C).det, funext fun I ↦ det_mul _ (A.submatrix id I)⟩

end Matrix

/-! ### A point and a frame -/

/-- The bilinear map `(y, v) ↦ y ∧ v`, with `y ∧ v` given by its coordinates `y i * v j - y j * v i`
for all pairs `(i, j)`. For `y ≠ 0` over a field, `y ∧ v` represents `v` modulo `y`, a tangent
vector of projective space at `[y]`. -/
def Matrix.wedge : (n → R) →ₗ[R] (n → R) →ₗ[R] n × n → R := by
  refine .mk₂ R (fun y v p ↦ y p.1 * v p.2 - y p.2 * v p.1) ?_ ?_ ?_ ?_
  all_goals
    intros
    ext
    simp
    ring

theorem Matrix.wedge_apply (y v : n → R) (p : n × n) :
    wedge y v p = y p.1 * v p.2 - y p.2 * v p.1 := rfl

/-- The wedge is alternating. -/
@[simp]
theorem Matrix.wedge_self (y : n → R) : wedge y y = 0 :=
  funext fun _ ↦ sub_eq_zero.2 (mul_comm ..)

/-- The minors of the frame `v` at the point `y`: the maximal minors of the matrix with the rows
`y ∧ v s`. For a choice of `m` pairs `(i, j)`, this is the determinant of the `m` forms
`y_i dy_j - y_j dy_i` evaluated on the `m` vectors `v s`. For one vector these are the
`y i * v j - y j * v i`. -/
def frameMinor (y : n → R) (v : m → n → R) : (m → n × n) → R :=
  (of fun s ↦ wedge y (v s)).maximalMinor

/-- The minors of a frame commute with ring homomorphisms. -/
theorem frameMinor_map (y : n → R) (v : m → n → R) :
    frameMinor (φ ∘ y) (fun s ↦ φ ∘ v s) = φ ∘ frameMinor y v := by
  rw [frameMinor, frameMinor, ← maximalMinor_map]
  congr 1
  ext s p
  simp [wedge_apply]

/-- If a linearly independent family `w` lies in the span of a family `v` with the same finite index
set, then `w i = ∑ j, g i j • v j` for a matrix `g` with nonzero determinant. -/
theorem LinearIndependent.exists_det_ne_zero_of_mem_span {V : Type*} [AddCommGroup V] [Module K V]
    {v w : m → V} (hw : LinearIndependent K w) (mem : ∀ i, w i ∈ Submodule.span K (Set.range v)) :
    ∃ g : Matrix m m K, g.det ≠ 0 ∧ ∀ i, ∑ j, g i j • v j = w i := by
  choose g hg using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).1 (mem i)
  have rows : LinearIndependent K g := .of_comp (Fintype.linearCombination K v) <| by
    simpa [Function.comp_def, Fintype.linearCombination_apply, hg] using hw
  exact ⟨of g, rows.det_ne_zero, hg⟩
