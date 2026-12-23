import Mathlib

/-!
# Matrices acting on tuples of elements of a module

This file lets a matrix of scalars act on tuples of vectors. For a commutative ring `R` and an
`R`-module `W`, a `κ × ι` matrix `t` over `R` defines the linear map `W ^ ι → W ^ κ` that sends `x`
to the tuple of the sums `∑ i, t k i • x i` (`Matrix.onTuples`), linearly in `t`. Products of
matrices act by composition (`Matrix.onTuples_mul`), the action commutes with linear maps of `W`
(`Matrix.onTuples_comp`), and block matrices act block by block. The *selection matrix* of a map `f`
of index sets is the matrix of zeros and ones that acts by `x ↦ x ∘ f` (`Matrix.selectionMatrix`).

The action is used in `New.Foundations.RankModule`, to state linear equations with
coefficients in `R` and unknowns in `W`.
-/

universe u

namespace Sum

variable {α β γ : Type*} {p : (α ⊕ β → γ) → Prop}

theorem exists_fun_iff_exists_elim : (∃ z, p z) ↔ ∃ x y, p (Sum.elim x y) := exists_sum p

theorem forall_fun_iff_forall_elim : (∀ z, p z) ↔ ∀ x y, p (Sum.elim x y) := forall_sum

theorem elim_eq_zero_iff [Zero γ] {x : α → γ} {y : β → γ} : Sum.elim x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← elim_zero_zero, elim_eq_iff]

end Sum

namespace Matrix

variable {R : Type} [CommRing R] {ι κ μ ν : Type}

/-- The linear map `W ^ ι → W ^ κ` defined by a matrix `t` of scalars, for any module `W`: the entry
`k` of the image of `x` is `∑ i, t k i • x i`. It is linear in `t` too. For `W = R` it is the
product of a matrix and a vector. -/
def onTuples {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] :
    Matrix κ ι R →ₗ[R] (ι → W) →ₗ[R] (κ → W) :=
  .mk₂ R (fun t x k => ∑ i, t k i • x i)
    (by simp [funext_iff, add_smul, Finset.sum_add_distrib])
    (by simp [funext_iff, mul_smul, Finset.smul_sum])
    (by simp [funext_iff, Finset.sum_add_distrib])
    (fun c => by simp [funext_iff, Finset.smul_sum, smul_comm c])

open Classical in
/-- The matrix that picks out the coordinates `f k`, so that it maps `x` to `x ∘ f`. Its row `k` has
a one in the column `f k` and zeros elsewhere. -/
noncomputable def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R :=
  of fun k i => if i = f k then 1 else 0

variable {W : Type u} [AddCommGroup W] [Module R W] [Fintype ι] [Fintype κ]

theorem onTuples_apply (t : Matrix μ ι R) (x : ι → W) (k : μ) :
    t.onTuples x k = ∑ i, t k i • x i := rfl

attribute [local simp] onTuples_apply Matrix.one_apply

/-- A product of matrices acts on tuples by composition. -/
theorem onTuples_mul (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    (s * t).onTuples x = s.onTuples (t.onTuples x) := by
  ext m
  simpa [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul] using Finset.sum_comm

@[simp] theorem onTuples_one [DecidableEq ι] (x : ι → W) :
    (1 : Matrix ι ι R).onTuples x = x := by
  simp [funext_iff]

/-- The action of a matrix on tuples commutes with linear maps of the module. -/
theorem onTuples_comp {W' : Type u} [AddCommGroup W'] [Module R W'] (f : W →ₗ[R] W')
    (t : Matrix μ ι R) (x : ι → W) : t.onTuples (f ∘ x) = f ∘ t.onTuples x := by
  simp [funext_iff]

/-! ### Block matrices -/

theorem onTuples_fromCols (s : Matrix μ ι R) (t : Matrix μ κ R) (x : ι ⊕ κ → W) :
    (fromCols s t).onTuples x = s.onTuples (x ∘ Sum.inl) + t.onTuples (x ∘ Sum.inr) := by
  simp [funext_iff]

theorem onTuples_fromRows (s : Matrix μ ι R) (t : Matrix ν ι R) (x : ι → W) :
    (fromRows s t).onTuples x = Sum.elim (s.onTuples x) (t.onTuples x) := by
  simp [funext_iff]

/-- If the columns are partitioned into blocks by `e`, the action of `t` is the sum of the actions
of its blocks of columns on the corresponding parts of the tuple. -/
theorem onTuples_eq_sum_onTuples_submatrix {τ : κ → Type} [∀ j, Fintype (τ j)] (e : (Σ j, τ j) ≃ ι)
    (t : Matrix μ ι R) (x : ι → W) :
    t.onTuples x = ∑ j, (t.submatrix id (e ∘ .mk j)).onTuples (x ∘ e ∘ .mk j) := by
  simp [funext_iff, ← e.sum_comp, Fintype.sum_sigma]

/-! ### Selection matrices -/

open scoped Classical

@[simp] theorem onTuples_selectionMatrix (f : μ → ι) (x : ι → W) :
    (selectionMatrix R f).onTuples x = x ∘ f := by
  simp [funext_iff, selectionMatrix]

/-- Multiplying on the left by the selection matrix of `f` picks out the rows `f k`. -/
theorem selectionMatrix_mul (f : μ → ι) (t : Matrix ι ν R) :
    selectionMatrix R f * t = t.submatrix f id := by
  simp [← ext_iff, selectionMatrix, Matrix.mul_apply]

theorem selectionMatrix_map {S : Type} [CommRing S] (φ : R →+* S) (f : μ → ν) :
    (selectionMatrix R f).map φ = selectionMatrix S f := by
  simp [← ext_iff, selectionMatrix]

end Matrix
