import Lib.LinearAlgebra.Spectrum.Diagonalizable
import Lib.LinearAlgebra.Spectrum.Semisimple
import Lib.LinearAlgebra.BlockMatrix.TensorPower
import Lib.LinearAlgebra.BaseChange.MatrixSpan
import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.LinearAlgebra.Rank.Basic
import Lib.LinearAlgebra.Nilpotent.Basic
import Lib.Polynomial.Homogeneous.Direction
import Lib.CommAlg.Submodule.Pow

/-!
# The degree of the minimal polynomial

This file finds matrices whose minimal polynomial has the largest degree in a linear family; they
serve as generic elements. For a square matrix `A` over a field `K`, the degree of `A`
(`minpolyDegree`) means the degree of its minimal polynomial.

The degree is the number of linearly independent powers of `A`, so a lower bound for it is the
nonvanishing of a minor (`le_minpolyDegree_iff`). Hence the minimal polynomial, and over perfect
fields semisimplicity, do not change under an extension of the field (`isSemisimple_map_iff`), and
in characteristic zero a linear family attains its largest degree on every large enough grid
(`exists_grid_point_le_minpolyDegree`). The main result, in characteristic zero, is that if `B`
commutes with a semisimple `A` and no `c A + B` has a larger degree than `A`, then `B` is a
polynomial in `A` (`mem_adjoin_of_minpolyDegree_smul_add_le`). The reason is that both are
polynomials in `c A + B` for a general `c`.

This is used for Cartan subalgebras (`Lib.Lie.Subalgebra.Cartan`), special points
(`Lib.Hermitian.SpecialPoint.Basic`) and Frobenius elements (`New.Period.GaloisImage`).
-/

open Polynomial Module

noncomputable section

namespace Matrix

variable {ι K K' : Type} [Fintype ι] [DecidableEq ι] [Field K] [Field K']
    {A B : Matrix ι ι K} {m : ℕ}

/-- The degree of the minimal polynomial of `A`, called the degree of `A` in this file. For a
diagonalisable matrix it is the number of distinct eigenvalues. -/
abbrev minpolyDegree (A : Matrix ι ι K) : ℕ := (minpoly K A).natDegree

/-- The minimal polynomial of an `n × n` matrix has degree at most `n`. -/
theorem minpolyDegree_le_card : A.minpolyDegree ≤ Fintype.card ι := by
  simpa using natDegree_le_of_dvd A.minpoly_dvd_charpoly A.charpoly_monic.ne_zero

/-- Conjugate matrices have minimal polynomials of the same degree. -/
theorem minpolyDegree_conj (W : GL ι K) : (W.1 * A * W⁻¹.1).minpolyDegree = A.minpolyDegree :=
  congrArg natDegree
    (minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv K _ (ConjAct.toConjAct W)) A)

/-- The dimension of the algebra of the polynomials in `A` is the degree of its minimal
polynomial. -/
theorem finrank_adjoin_singleton : finrank K (Algebra.adjoin K {A}) = A.minpolyDegree := by
  have iso : (K[X] ⧸ Ideal.span {minpoly K A}) ≃ₐ[K] (aeval A).range :=
    (Ideal.quotientEquivAlgOfEq K (minpoly.ker_aeval_eq_span_minpoly K A)).symm.trans
      (Ideal.quotientKerEquivRange _)
  rw [Algebra.adjoin_singleton_eq_range_aeval, ← iso.toLinearEquiv.finrank_eq,
    finrank_quotient_span_eq_natDegree]

/-- If `B` is a polynomial in `A`, then the degree of `B` is at most that of `A`. -/
theorem minpolyDegree_le_of_mem_adjoin (mem : B ∈ Algebra.adjoin K {A}) :
    B.minpolyDegree ≤ A.minpolyDegree := by
  simpa only [← finrank_adjoin_singleton] using! Submodule.finrank_mono
    (s := (Algebra.adjoin K {B}).toSubmodule) (t := (Algebra.adjoin K {A}).toSubmodule)
      (Algebra.adjoin_singleton_le mem)

/-! ### Minors of the powers -/

/-- The degree of `A` is at least `m` if and only if the matrix whose rows list the entries of
`1, A, …, A ^ (m - 1)` has a nonzero `m × m` minor. -/
theorem le_minpolyDegree_iff :
    m ≤ A.minpolyDegree ↔ ∃ r : Fin m → ι × ι, det (of fun i j ↦ (A ^ i.1).vec (r j)) ≠ 0 := by
  have independent_iff : m ≤ A.minpolyDegree ↔ LinearIndependent K fun i : Fin m ↦ A ^ i.1 := by
    refine ⟨fun le ↦ (linearIndependent_pow (K := K) A).comp _ (Fin.castLE_injective le),
      fun independent ↦ ?_⟩
    let a : Algebra.adjoin K {A} := ⟨A, Algebra.self_mem_adjoin_singleton K A⟩
    have inside : LinearIndependent K fun i : Fin m ↦ a ^ i.1 :=
      .of_comp (Subalgebra.val _).toLinearMap independent
    simpa [finrank_adjoin_singleton] using inside.fintype_card_le_finrank
  rw [independent_iff, ← (vecEquiv ι K).toLinearMap.linearIndependent_iff (by simp)]
  exact linearIndependent_iff_exists_det_ne_zero

/-- The degree of the minimal polynomial does not change under an extension of the field. -/
theorem minpolyDegree_map (φ : K →+* K') : (A.map φ).minpolyDegree = A.minpolyDegree := by
  refine eq_of_forall_le_iff fun m ↦ ?_
  simp only [le_minpolyDegree_iff, ← Matrix.map_pow, ← map_ne_zero φ (a := det _), φ.map_det]
  rfl

/-- The minimal polynomial itself does not change under an extension of the field. -/
theorem minpoly_map (φ : K →+* K') : minpoly K' (A.map φ) = (minpoly K A).map φ :=
  -- It divides the old one, which has the same degree.
  .symm <| eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic (isIntegral _))
    ((minpoly.monic A.isIntegral).map φ) (minpoly.dvd _ _ (by simp [← map_aeval]))
    (by simpa using (minpolyDegree_map φ).ge)

section Forms

open MvPolynomial hiding X C eval aeval

variable {κ : Type} [Fintype κ] (g : (κ → K) →ₗ[K] Matrix ι ι K) (x : κ → K)

/-- Take a linear family `g` of `n × n` matrices with parameters in `K^κ`, and a parameter `x`. Some
homogeneous polynomial of degree at most `n ^ 2` in the parameters is nonzero at `x`, and nonzero
only where the degree of the minimal polynomial is at least as large as at `x`. -/
theorem exists_isHomogeneous_forall_minpolyDegree_le :
    ∃ d ≤ Fintype.card ι ^ 2, ∃ P : MvPolynomial κ K, P.IsHomogeneous d ∧ P.eval x ≠ 0 ∧
      ∀ y, P.eval y ≠ 0 → (g x).minpolyDegree ≤ (g y).minpolyDegree := by
  -- Take the minor of the powers of the generic member `G` of the family that is nonzero at `x`.
  classical
  set m := (g x).minpolyDegree
  obtain ⟨r, ne⟩ := le_minpolyDegree_iff.1 (le_refl m)
  let M := LinearMap.toMatrix' ((vecEquiv ι K).toLinearMap ∘ₗ g)
  let G := of fun a b ↦ M.toMvPolynomial (b, a)
  let P := det (of fun i j ↦ (G ^ i.1).vec (r j))
  have value (y) : P.eval y = det (of fun i j ↦ (g y ^ i.1).vec (r j)) := by
    have generic : (MvPolynomial.eval y).mapMatrix G = g y :=
      ext (by simp [G, M, toMvPolynomial_eval_eq_apply])
    simp only [P, RingHom.map_det, ← generic, ← map_pow]
    rfl
  have degree_le := calc ∑ i : Fin m, i.1
    _ ≤ m * m := by simpa using Finset.sum_le_card_nsmul .univ _ _ fun (i : Fin m) _ ↦ i.is_le'
    _ ≤ Fintype.card ι ^ 2 := by grw [sq, show m ≤ _ from minpolyDegree_le_card]
  exact ⟨_, degree_le, P, isHomogeneous_det_of_rows fun i j ↦
    isHomogeneous_pow_apply (fun _ _ ↦ M.toMvPolynomial_isHomogeneous _) .., value x ▸ ne,
    fun y ne ↦ le_minpolyDegree_iff.2 ⟨r, value y ▸ ne⟩⟩

/-- In characteristic zero, take a linear family of `n × n` matrices with parameters in `K^κ`, and a
parameter `x`. At some point of every grid `x₀ + {0, …, n²}^κ` the degree of the minimal polynomial
is at least as large as at `x`. -/
theorem exists_grid_point_le_minpolyDegree [CharZero K] (x₀ : κ → K) :
    ∃ k : κ → ℕ, (∀ j, k j ≤ Fintype.card ι ^ 2) ∧
      (g x).minpolyDegree ≤ (g fun j ↦ x₀ j + k j).minpolyDegree := by
  -- A nonzero polynomial of degree at most `n²` does not vanish on the whole grid.
  obtain ⟨d, d_le, P, form, ne, detects⟩ := exists_isHomogeneous_forall_minpolyDegree_le g x
  obtain ⟨k, k_le, value_ne⟩ := exists_eval_add_natCast_ne_zero (ne_zero_of_map ne)
    (form.totalDegree_le.trans d_le) Nat.cast_injective.injOn x₀
  exact ⟨k, k_le, detects _ value_ne⟩

/-- For an `n × n` matrix `A` there is a linear form on the `d`-th tensor powers, for some
`d ≤ n ^ 2`, that is nonzero at `A`, and nonzero only at matrices whose minimal polynomial has at
least the degree of that of `A`. So a linear condition in a representation detects a large
degree. -/
theorem exists_apply_tensorPower_ne_zero (A : Matrix ι ι K) :
    ∃ d ≤ Fintype.card ι ^ 2, ∃ f : Matrix (Fin d → ι) (Fin d → ι) K →ₗ[K] K,
      f (tensorPower _ A) ≠ 0 ∧
      ∀ B : Matrix ι ι K, f (tensorPower _ B) ≠ 0 → A.minpolyDegree ≤ B.minpolyDegree := by
  -- Take the family of all matrices. A form of degree `d` in the entries is a combination of
  -- products of `d` entries, which are the entries of the tensor power.
  obtain ⟨d, d_le, P, form, ne, detects⟩ :=
    exists_isHomogeneous_forall_minpolyDegree_le (vecEquiv ι K).symm.toLinearMap A.vec
  obtain ⟨c, eq⟩ : ∃ c : (Fin d → ι × ι) → K, ∑ s, c s • ∏ i, .X (s i) = P := by
    rw [← Submodule.mem_span_range_iff_exists_fun, ← Submodule.span_range_pow]
    exact Submodule.mem_span_range_pow_iff.2 ⟨P, form, by simp⟩
  let f := ∑ s, c s • entryLinearMap K K (fun i ↦ (s i).2) fun i ↦ (s i).1
  have value (B) : f (tensorPower _ B) = P.eval B.vec := by simp [f, ← eq, piKronecker]
  have member (B) : (vecEquiv ι K).symm B.vec = B := (vecEquiv ι K).symm_apply_apply B
  exact ⟨d, d_le, f, value A ▸ ne, fun B ↦ by simpa [value, member] using detects B.vec⟩

end Forms

/-! ### Semisimple matrices -/

/-- A matrix over a perfect field is semisimple if and only if its minimal polynomial is
separable. -/
theorem isSemisimple_mulVecLin_iff [PerfectField K] :
    End.IsSemisimple A.mulVecLin ↔ (minpoly K A).Separable := by
  rw [PerfectField.separable_iff_squarefree, ← minpoly_toLin' A]
  exact ⟨fun h ↦ h.minpoly_squarefree,
    fun h ↦ End.isSemisimple_of_squarefree_aeval_eq_zero h (minpoly.aeval K _)⟩

/-- A matrix over a perfect field is semisimple if and only if it is semisimple over a perfect
extension field. -/
theorem isSemisimple_map_iff [PerfectField K] [PerfectField K'] (φ : K →+* K') :
    End.IsSemisimple (A.map φ).mulVecLin ↔ End.IsSemisimple A.mulVecLin := by
  simp only [isSemisimple_mulVecLin_iff, minpoly_map, separable_map]

variable [CharZero K]

/-- Over an algebraically closed field of characteristic zero, a diagonalisable `A` that commutes
with `B` is a polynomial in `c A + B` for some natural number `c`. -/
theorem IsDiagonalizable.exists_mem_adjoin_smul_add_of_commute [IsAlgClosed K]
    (hA : A.IsDiagonalizable) (commute : Commute A B) :
    ∃ c : ℕ, A ∈ Algebra.adjoin K {(c : K) • A + B} := by
  -- For general `c` the sum `c a + b` of two eigenvalues determines `a`.
  let T := spectrum K A ×ˢ spectrum K B
  have finite : T.Finite := A.finite_spectrum.prod B.finite_spectrum
  obtain ⟨c, general⟩ : ∃ c : ℕ, ↑c ∉ T.image2 (fun p q ↦ (q.2 - p.2) / (p.1 - q.1)) T :=
    ((finite.image2 _ finite).preimage Nat.cast_injective.injOn).exists_notMem
  -- A common eigenvector of `A` and `C = c A + B` is one of `B`.
  let C := (c : K) • A + B
  have pair {a μ : K} : (∃ v ≠ 0, A *ᵥ v = a • v ∧ C *ᵥ v = μ • v) → (a, μ - c * a) ∈ T := by
    rintro ⟨v, ne, eigen, eigen'⟩
    have eigen_B : B *ᵥ v = (μ - c * a) • v := by
      simp [C, sub_smul, ← eigen', add_mulVec, smul_mulVec, eigen, mul_smul]
    exact ⟨mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen⟩,
      mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen_B⟩⟩
  have commute' : Commute A C := ((Commute.refl A).smul_right _).add_right commute
  refine ⟨c, hA.mem_adjoin_of_commute commute' fun μ a ha b hb ↦ by_contra fun ne ↦ ?_⟩
  exact general ⟨_, pair ha, _, pair hb, div_eq_of_eq_mul (sub_ne_zero.2 ne) (by ring)⟩

/-- In characteristic zero, let `B` commute with a semisimple `A`. If no `c A + B` has a minimal
polynomial of larger degree than that of `A`, then `B` is a polynomial in `A`. -/
theorem mem_adjoin_of_minpolyDegree_smul_add_le (hA : End.IsSemisimple A.mulVecLin)
    (commute : Commute A B)
    (largest : ∀ c : K, (c • A + B).minpolyDegree ≤ A.minpolyDegree) :
    B ∈ Algebra.adjoin K {A} := by
  -- The algebra of `A` lies in that of some `C = c A + B`, whose dimension is no larger.
  let φ := algebraMap K (AlgebraicClosure K)
  obtain ⟨c, mem⟩ := IsDiagonalizable.exists_mem_adjoin_smul_add_of_commute
    ((isSemisimple_map_iff φ).2 hA).isDiagonalizable (commute.map φ.mapMatrix)
  let C := (c : K) • A + B
  have le : Algebra.adjoin K {A} ≤ Algebra.adjoin K {C} := Algebra.adjoin_singleton_le <|
    mem_adjoin_of_map_mem (AlgebraicClosure K) (by simpa [C, Matrix.map_add, Matrix.map_smul'])
  have eq : Algebra.adjoin K {A} = Algebra.adjoin K {C} :=
    Subalgebra.eq_of_le_of_finrank_le le (by simpa only [finrank_adjoin_singleton] using largest c)
  simpa [C] using sub_mem (eq.ge (Algebra.self_mem_adjoin_singleton K C))
    (Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton K A) c)

end Matrix
