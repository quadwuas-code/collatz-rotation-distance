import Lib.LinearAlgebra.Determinant.Bounds
import Lib.LinearAlgebra.Determinant.AlternatingMap
import Lib.LinearAlgebra.Determinant.Pivoting
import Lib.LinearAlgebra.Rank.Basic

/-!
# Bases of largest determinant

This file chooses columns of a matrix `A` with independent rows, over a field `K`, in terms of which
all columns have bounded coordinates. Scalars are measured by a multiplicative map `v`, such as an
absolute value or a valuation. Some columns `p j` form an invertible matrix `B` such that the
entries of `B⁻¹ A` have size at most `1` (`Matrix.exists_abs_inv_mul_le_one`). The proof takes those
of largest determinant: by Cramer's rule, exchanging the column `p j` for the column `i` multiplies
the determinant by the entry `(j, i)`. The file also defines the maximal minors of a matrix
(`Matrix.maximalMinor`).

Users include `Lib.Analysis.Normed.Auerbach` and `Lib.LinearAlgebra.Subspace.EchelonBasis`.

Reference: Auerbach's lemma; Mikhalev, Oseledets, Rectangular maximum-volume submatrices and their
applications, arXiv 1502.07838, Def. 1 and (1).
-/

open Module Set Submodule

variable {K V F Γ ι κ : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace Module.Basis

variable [Fintype ι] [DecidableEq ι]

section Ring

variable {R : Type*} [CommRing R] [Module R V] (e : Basis ι R V)

/-- **Cramer's rule.** The vector `x` times the determinant of a family `θ` is the combination of
the `θ l` whose coefficients are the determinants of `θ` with `θ l` replaced by `x`. -/
theorem det_smul_eq_sum (θ : ι → V) (x : V) :
    e.det θ • x = ∑ l, e.det (Function.update θ l x) • θ l := by
  refine e.ext_elem fun i ↦ ?_
  simpa [det_apply, toMatrix_update, Matrix.mulVec, dotProduct, Matrix.cramer_apply, toMatrix_apply,
    mul_comm] using congrFun ((e.toMatrix θ).mulVec_cramer (e.repr x)).symm i

/-- Replacing the member `b i` of a basis by `x` multiplies the determinant by the `i`-th coordinate
of `x` in this basis. This is the `i`-th coordinate of Cramer's rule. -/
theorem det_update (b : Basis ι R V) (i : ι) (x : V) :
    e.det (Function.update b i x) = e.det b * b.repr x i := by
  simpa [Finsupp.single_apply] using congr(b.repr $(e.det_smul_eq_sum b x) i).symm

/-- A family whose determinant relative to a basis is a unit is itself a basis. -/
theorem exists_coe_eq {x : ι → V} (unit : IsUnit (e.det x)) : ∃ b : Basis ι R V, ⇑b = x :=
  have ⟨independent, spans⟩ := e.is_basis_iff_det.2 unit
  ⟨.mk independent spans.ge, Basis.coe_mk ..⟩

end Ring

end Module.Basis

namespace Matrix

variable {R : Type*} [CommRing R] [Fintype κ] [DecidableEq κ] (A : Matrix κ ι R) (I : κ → ι)

/-- The determinant of the square matrix formed by the columns `I k` of `A`, with all the rows. As a
function of `I`, these are the Plücker coordinates of the rows of `A`. -/
def maximalMinor : R := (A.submatrix id I).det

/-- **Cramer's rule.** Let `B` be the square matrix of the columns `I` of `A`. The entry `(j, c)` of
`adj B * A` is the determinant of `B` with its column `j` replaced by the column `c` of `A`. -/
theorem adjugate_submatrix_mul_apply_eq_maximalMinor (j : κ) (c : ι) :
    ((A.submatrix id I).adjugate * A) j c = A.maximalMinor (Function.update I j c) := by
  have columns :
      A.submatrix id (Function.update I j c) = (A.submatrix id I).updateCol j (A · c) :=
    funext fun i ↦ Function.comp_update (A i) I j c
  rw [maximalMinor, columns, ← cramer_apply, cramer_eq_adjugate_mulVec]
  rfl

/-- **Cramer's rule.** The coordinates of a column in the basis of the columns `I` are ratios of
maximal minors. If these columns are not a basis, both sides are the junk value `0`. -/
theorem inv_submatrix_mul_apply (A : Matrix κ ι K) (j : κ) (c : ι) :
    ((A.submatrix id I)⁻¹ * A) j c =
      A.maximalMinor (Function.update I j c) / A.maximalMinor I := by
  show _ = _ / (A.submatrix id I).det
  simp [inv_def, ← adjugate_submatrix_mul_apply_eq_maximalMinor, inv_mul_eq_div]

end Matrix

/-- **The echelon basis at given coordinates.** Let `A` have the rows `φ (e j)`, and let its columns
`p j` form an invertible matrix `B`. Changing the basis `e` by `B⁻¹` gives a basis `b` such that
`φ (b j)` is `1` at `p j` and `0` at the other `p l`; the `φ (b j)` are the rows of `B⁻¹ A`. -/
theorem Module.Basis.exists_echelon_of_maximalMinor_ne_zero [Fintype κ] [DecidableEq κ]
    (e : Basis κ K V) (φ : V →ₗ[K] ι → K) {A : Matrix κ ι K} {p : κ → ι}
    (ne : A.maximalMinor p ≠ 0) (rows : ∀ j, φ (e j) = A j) :
    ∃ b : Basis κ K V, (∀ j l, φ (b j) (p l) = if j = l then 1 else 0) ∧
      ∀ j i, φ (b j) i = ((A.submatrix id p)⁻¹ * A) j i := by
  set B := A.submatrix id p
  obtain ⟨b, hb⟩ := e.exists_coe_eq (x := fun j ↦ ∑ l, B⁻¹ j l • e l) <| by
    simpa [e.det.map_sum_smul_eq_det_smul, e.det_self] using! ne
  have entry (j i) : φ (b j) i = (B⁻¹ * A) j i := by simp [hb, rows, Matrix.mul_apply]
  exact ⟨b, fun j l ↦ (entry ..).trans congr($(B.nonsing_inv_mul ne.isUnit) j l), entry⟩

variable [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ] [ZeroLEOneClass Γ]
  [FunLike F K Γ] [MonoidWithZeroHomClass F K Γ] (v : F) [Fintype κ] [DecidableEq κ] [Finite ι]

/-- **Auerbach's lemma for matrices.** A finite matrix `A` with independent rows has an invertible
square submatrix `B`, made of some of its columns, such that `v` is at most `1` on all entries of
`B⁻¹ A`. -/
theorem Matrix.exists_abs_inv_mul_le_one {A : Matrix κ ι K} (hA : LinearIndependent K A.row) :
    ∃ p : κ → ι, (A.submatrix id p).det ≠ 0 ∧ ∀ j i, v (((A.submatrix id p)⁻¹ * A) j i) ≤ 1 := by
  -- Take the columns `p` of largest determinant, relative to some nonzero minor.
  obtain ⟨p₀, ne : A.maximalMinor p₀ ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1 hA
  have : Nonempty (κ → ι) := ⟨p₀⟩
  obtain ⟨p, largest⟩ := Finite.exists_max fun p ↦ v (A.maximalMinor p / A.maximalMinor p₀)
  have pos : 0 < v (A.maximalMinor p / A.maximalMinor p₀) := (largest p₀).trans_lt' (by simp [ne])
  refine ⟨p, fun zero : A.maximalMinor p = 0 ↦ by simp [zero] at pos, fun j i ↦ ?_⟩
  -- By Cramer's rule the entry is the ratio of another minor to the largest one.
  rw [inv_submatrix_mul_apply, ← div_div_div_cancel_right₀ ne, map_div₀, div_eq_inv_mul,
    inv_mul_le_one₀ pos]
  exact largest _

/-- An echelon basis with entries bounded for the multiplicative map `v`. Let `φ` embed `V` into
`K^ι`, with `ι` finite. There are a basis `b` of `V`, indexed like a given one, and coordinates
`p j` such that `φ (b j)` is `1` at `p j` and `0` at the other `p l`, and `v` is at most `1` on all
its entries. -/
theorem Module.Basis.exists_echelon_le_one (e : Basis κ K V) {φ : V →ₗ[K] ι → K}
    (hφ : Function.Injective φ) : ∃ (b : Basis κ K V) (p : κ → ι),
      (∀ j i, v (φ (b j) i) ≤ 1) ∧ ∀ j l, φ (b j) (p l) = if j = l then 1 else 0 := by
  -- Take the echelon basis at the best columns of the matrix with the rows `φ (e j)`.
  obtain ⟨p, det_ne, small⟩ := (Matrix.of (φ ∘ e)).exists_abs_inv_mul_le_one v
    (e.linearIndependent.map' φ (LinearMap.ker_eq_bot.2 hφ))
  obtain ⟨b, dual, entry⟩ := e.exists_echelon_of_maximalMinor_ne_zero φ det_ne fun _ ↦ rfl
  exact ⟨b, p, by simpa only [entry] using small, dual⟩
