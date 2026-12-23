import Lib.LinearAlgebra.Determinant.BestBasis
import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Rank.Basic

/-!
# Diagonalisable matrices and functions of a matrix

This file provides simultaneous diagonalisation and the functional calculus for square matrices over
a field `K`. A matrix is diagonalisable, with eigenvalues in a set `S`, if its eigenspaces for `S`
span (`Matrix.IsDiagonalizable`). For an interval of integers, in characteristic zero, this says
that the product of the `X - j` annihilates the matrix (`isDiagonalizable_iff_aeval_eq_zero`).
Commuting diagonalisable matrices have the form `P diag(d) P⁻¹` (`conjDiagonal P d`) with one `P`
(`exists_forall_eq_conjDiagonal_of_commute`), since their joint eigenvectors span. The set of the
eigenvalues of `T` is Mathlib's `spectrum K T`.

For any function `f : K → K`, the matrix `f(T)` (`Matrix.applyFun`) is a polynomial in `T`, found by
Lagrange interpolation, that acts by `f a` on the eigenspace of each eigenvalue `a`.
For diagonalisable `T`, indicator functions give the spectral projections (`Matrix.eigenProj`), and
the identities of this calculus are checked on eigenvectors (`IsDiagonalizable.ext`).

The files `Integer`, `MinimalDegree` and `Real` of this folder build on it, as do `Lib.Lie`,
`Lib.Chevalley` and `Lib.Hermitian`.
-/

open Polynomial Module.End

/-- For distinct scalars `μ t`, the kernel of the product of the `f - μ t` is the sum of the
eigenspaces of `f` for the `μ t`, as the factors are coprime. -/
theorem Module.End.ker_aeval_prod_X_sub_C {K V τ : Type*} [Field K] [AddCommGroup V] [Module K V]
    (f : End K V) {μ : τ → K} (injective : μ.Injective) (s : Finset τ) :
    (aeval f (∏ t ∈ s, (X - C (μ t)))).ker = ⨆ t ∈ s, f.eigenspace (μ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [one_eq_id]
  | insert t s notMem ih =>
    have coprime : IsCoprime (X - C (μ t)) (∏ t ∈ s, (X - C (μ t))) := .prod_right fun _ mem ↦
      pairwise_coprime_X_sub_C injective (ne_of_mem_of_not_mem mem notMem).symm
    rw [Finset.prod_insert notMem, ← sup_ker_aeval_eq_ker_aeval_mul_of_coprime _ coprime, ih,
      Finset.iSup_insert]
    simp [eigenspace_def, Algebra.algebraMap_eq_smul_one]

/-! ### Diagonalisable matrices -/

namespace Matrix

variable {K ι τ : Type*} [Field K] [Fintype ι] [DecidableEq ι] {T M M' : Matrix ι ι K} {S : Set K}
  {f : K → K} {a : K} {v : ι → K}

/-- `T` is diagonalisable with eigenvalues in `S`, which by default is all of `K`: the sum of its
eigenspaces for the elements of `S` is the whole space. -/
def IsDiagonalizable (T : Matrix ι ι K) (S : Set K := .univ) : Prop :=
  ⨆ a ∈ S, eigenspace T.mulVecLin a = ⊤

omit [DecidableEq ι] in
/-- A nonzero eigenvector in the sum of the eigenspaces for `S` has its eigenvalue in `S`, as
eigenspaces are independent. -/
theorem mem_of_mem_biSup_eigenspace (mem : v ∈ ⨆ b ∈ S, eigenspace T.mulVecLin b) (ne : v ≠ 0)
    (eigen : T *ᵥ v = a • v) : a ∈ S := by
  contrapose ne with notMem
  exact ((eigenspaces_iSupIndep T.mulVecLin).disjoint_biSup notMem).le_bot
    ⟨mem_eigenspace_iff.2 eigen, mem⟩

/-- If the eigenspaces for `S` span, there is no other eigenvalue. -/
theorem IsDiagonalizable.spectrum_subset (hT : T.IsDiagonalizable S) : spectrum K T ⊆ S := by
  intro a ha
  obtain ⟨v, ne, eigen⟩ := mem_spectrum_iff_exists_mulVec_eq.1 ha
  exact mem_of_mem_biSup_eigenspace (hT.ge trivial) ne eigen

/-- A subspace that contains the eigenvectors of a diagonalisable matrix is the whole space. -/
theorem IsDiagonalizable.eq_top (hT : T.IsDiagonalizable S) {W : Submodule K (ι → K)}
    (mem : ∀ a ∈ spectrum K T, ∀ v, T *ᵥ v = a • v → v ∈ W) : W = ⊤ := by
  refine top_unique (hT.ge.trans (iSup₂_le fun a _ v hv ↦ ?_))
  obtain rfl | ne := eq_or_ne v 0
  · exact W.zero_mem
  have eigen : T *ᵥ v = a • v := mem_eigenspace_iff.1 hv
  exact mem a (mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, eigen⟩) v eigen

/-- Matrices that agree on the eigenvectors of a diagonalisable matrix are equal. -/
theorem IsDiagonalizable.ext (hT : T.IsDiagonalizable S)
    (agree : ∀ a ∈ spectrum K T, ∀ v, T *ᵥ v = a • v → M *ᵥ v = M' *ᵥ v) : M = M' :=
  toLin'.injective (LinearMap.eqLocus_eq_top.1 (hT.eq_top agree))

/-! ### Criteria -/

omit [DecidableEq ι] in
/-- Over an algebraically closed field, a semisimple matrix is diagonalisable. -/
theorem _root_.Module.End.IsSemisimple.isDiagonalizable [IsAlgClosed K]
    (semisimple : IsSemisimple T.mulVecLin) : T.IsDiagonalizable :=
  iSup_univ.trans semisimple.iSup_eigenspace_eq_top

/-- A diagonalisable matrix is semisimple, as the product of the `X - a` over its eigenvalues is
squarefree and annihilates it. -/
theorem IsDiagonalizable.isSemisimple (hT : T.IsDiagonalizable S) : IsSemisimple T.mulVecLin := by
  let p := Lagrange.nodal T.finite_spectrum.toFinset id
  have kills : aeval T p = 0 := hT.ext fun a ha v hv ↦ by
    have root : p.eval a = 0 := Lagrange.eval_nodal_at_node (v := id) (by simpa)
    simp [aeval_mulVec_eq_eval_smul hv, root]
  exact isSemisimple_of_squarefree_aeval_eq_zero (p := p)
    (separable_prod_X_sub_C_iff'.2 (Set.injOn_id _)).squarefree (by simp [aeval_mulVecLin, kills])

/-- In characteristic zero, `T` is diagonalisable with integer eigenvalues between `a` and `b` if
and only if the product of the `T - j` over these integers is zero. -/
theorem isDiagonalizable_iff_aeval_eq_zero [CharZero K] {a b : ℤ} :
    T.IsDiagonalizable ((↑) '' Set.Icc a b) ↔
      aeval T (∏ j ∈ Finset.Icc a b, (X - C j : ℤ[X])) = 0 := by
  have ker_eq : (aeval T (∏ j ∈ Finset.Icc a b, (X - C j : ℤ[X]))).mulVecLin.ker =
      ⨆ j ∈ Set.Icc a b, eigenspace T.mulVecLin (j : K) := by
    simpa [← aeval_map_algebraMap K T, Polynomial.map_prod, aeval_mulVecLin] using
      ker_aeval_prod_X_sub_C T.mulVecLin Int.cast_injective (Finset.Icc a b)
  rw [IsDiagonalizable, iSup_image, ← ker_eq, LinearMap.ker_eq_top]
  exact toLin'.map_eq_zero_iff

/-- In characteristic zero, `T` is diagonalisable with eigenvalues among `-1, 0, 1` if and only if
`T³ = T`. -/
theorem isDiagonalizable_iff_pow_three [CharZero K] :
    T.IsDiagonalizable ((↑) '' Set.Icc (-1 : ℤ) 1) ↔ T ^ 3 = T := by
  have prod_eq : ∏ j ∈ Finset.Icc (-1 : ℤ) 1, (X - C j : ℤ[X]) = X ^ 3 - X := by
    simp [show Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} from rfl]
    ring
  rw [isDiagonalizable_iff_aeval_eq_zero, prod_eq]
  simp [sub_eq_zero]

/-! ### Simultaneous diagonalisation -/

/-- The matrix `P diag(d) P⁻¹`, which has the eigenvalue `d i` on the `i`-th column of `P`, as an
algebra homomorphism in `d`. -/
def conjDiagonal (P : GL ι K) : (ι → K) →ₐ[K] Matrix ι ι K :=
  (MulSemiringAction.toAlgHom K _ (ConjAct.toConjAct P)).comp (diagonalAlgHom K)

theorem conjDiagonal_apply (P : GL ι K) (d : ι → K) :
    conjDiagonal P d = P.1 * diagonal d * P⁻¹.1 := rfl

/-- In the basis of the columns of `P`, the matrix `P diag(d) P⁻¹` multiplies the coordinates by
`d`. -/
theorem conjDiagonal_mulVec_mulVec (P : GL ι K) (d x : ι → K) :
    conjDiagonal P d *ᵥ P.1 *ᵥ x = P.1 *ᵥ (d * x) := by
  rw [mulVec_mulVec, conjDiagonal_apply, Units.inv_mul_cancel_right, ← mulVec_mulVec]
  exact congrArg _ (funext (mulVec_diagonal d x))

theorem conjDiagonal_injective (P : GL ι K) : Function.Injective (conjDiagonal P) :=
  (MulAction.injective (ConjAct.toConjAct P)).comp diagonal_injective

@[simp] theorem trace_conjDiagonal (P : GL ι K) (d : ι → K) :
    (conjDiagonal P d).trace = ∑ i, d i := by
  rw [conjDiagonal_apply, trace_units_conj, trace_diagonal]

@[simp] theorem spectrum_conjDiagonal (P : GL ι K) (d : ι → K) :
    spectrum K (conjDiagonal P d) = Set.range d := by
  rw [conjDiagonal_apply, spectrum.units_conjugate, spectrum_diagonal]

/-- The `i`-th column of `P` is an eigenvector of `P diag(d) P⁻¹` with eigenvalue `d i`. -/
theorem conjDiagonal_mulVec_col (P : GL ι K) (d : ι → K) (i : ι) :
    conjDiagonal P d *ᵥ P.1.col i = d i • P.1.col i := by
  simpa [← Pi.single_mul_right] using conjDiagonal_mulVec_mulVec P d (Pi.single i 1)

/-- The matrix `T` acts on the columns of `B` by `P diag(d) P⁻¹` if and only if it has the
eigenvalue `d j` on the image under `B` of the `j`-th column of `P`. -/
theorem mul_eq_mul_conjDiagonal_iff {κ} [Fintype κ] {T : Matrix κ κ K} {B : Matrix κ ι K} {P d} :
    T * B = B * conjDiagonal P d ↔ ∀ j, T *ᵥ B *ᵥ P.1.col j = d j • B *ᵥ P.1.col j := by
  simp_rw [← mulVec_smul, ← conjDiagonal_mulVec_col, mulVec_mulVec]
  exact ⟨fun eq j ↦ congr($eq *ᵥ _), (mul_left_injective_of_inv _ _ P.mul_inv <| ext_col ·)⟩

/-- A matrix that has the eigenvalue `d i` on the `i`-th column of `P` is `P diag(d) P⁻¹`. -/
theorem eq_conjDiagonal {P : GL ι K} {d : ι → K} (eigen : ∀ i, T *ᵥ P.1.col i = d i • P.1.col i) :
    T = conjDiagonal P d :=
  P.mul_left_inj.1 (ext_col fun i ↦ (eigen i).trans (conjDiagonal_mulVec_col P d i).symm)

/-- The matrix `P diag(d) P⁻¹` is diagonalisable, with eigenvalues in any set that holds the
`d i`. -/
theorem isDiagonalizable_conjDiagonal (P : GL ι K) (d : ι → K) (S : Set K := .univ)
    (mem : ∀ i, d i ∈ S := by simp) : (conjDiagonal P d).IsDiagonalizable S := by
  have spans : P.1.mulVecLin.range = ⊤ :=
    LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 P.isUnit)
  rw [IsDiagonalizable, eq_top_iff, ← spans, range_mulVecLin, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact le_biSup (eigenspace _) (mem i) (mem_eigenspace_iff.2 (conjDiagonal_mulVec_col P d i))

/-- **Simultaneous diagonalisation**: commuting diagonalisable matrices are diagonal in one
basis. -/
theorem exists_forall_eq_conjDiagonal_of_commute {A : τ → Matrix ι ι K}
    (hA : ∀ t, (A t).IsDiagonalizable S) (commute : ∀ t t', Commute (A t) (A t')) :
    ∃ (P : GL ι K) (d : τ → ι → K), ∀ t, A t = conjDiagonal P (d t) := by
  -- The joint generalised eigenspaces span, and they are the joint eigenspaces.
  have eq (t) := (hA t).isSemisimple.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace
  have spans : ⨆ χ : τ → K, ⨅ t, eigenspace (A t).mulVecLin (χ t) = ⊤ := by
    simpa only [eq] using
      iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      (fun t ↦ (A t).mulVecLin) (fun t t' _ ↦ (commute t t').map toLinAlgEquiv')
      (by simpa only [eq] using! fun t ↦ top_unique ((hA t).ge.trans (iSup₂_le_iSup _ _)))
  -- Take a basis of joint eigenvectors as the columns of `P`.
  obtain ⟨b, joint⟩ :
      ∃ b : Module.Basis ι K (ι → K), ∀ i, ∃ χ : τ → K, ∀ t, A t *ᵥ b i = χ t • b i := by
    rw [Submodule.iSup_eq_span] at spans
    simpa using (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top spans
  choose χ eigen using joint
  have unit : IsUnit (of b)ᵀ := linearIndependent_col_iff_isUnit.1 b.linearIndependent
  exact ⟨unit.unit, fun t i ↦ χ i t, fun t ↦ eq_conjDiagonal (eigen · t)⟩

/-- A diagonalisable matrix has the form `P diag(d) P⁻¹`. -/
theorem IsDiagonalizable.exists_eq_conjDiagonal (hT : T.IsDiagonalizable S) :
    ∃ (P : GL ι K) (d : ι → K), T = conjDiagonal P d := by
  obtain ⟨P, d, eq⟩ :=
    exists_forall_eq_conjDiagonal_of_commute (fun _ : Unit => hT) fun _ _ => .refl T
  exact ⟨P, d (), eq ()⟩

/-! ### Functions of a matrix -/

open scoped Classical in
/-- The matrix `f(T)`: the value at `T` of the polynomial that interpolates `f` at the eigenvalues.
For `T = P diag(d) P⁻¹` it is `P diag(f ∘ d) P⁻¹`. -/
noncomputable def applyFun (T : Matrix ι ι K) (f : K → K) : Matrix ι ι K :=
  aeval T (Lagrange.interpolate T.finite_spectrum.toFinset id f)

/-- The matrix `f(T)` is a polynomial in `T`. -/
theorem applyFun_mem_adjoin (T : Matrix ι ι K) (f : K → K) : T.applyFun f ∈ Algebra.adjoin K {T} :=
  aeval_mem_adjoin_singleton K T

/-- If `T v = a v`, then `f(T) v = f(a) v`. -/
theorem applyFun_mulVec_of_mulVec_eq_smul (hv : T *ᵥ v = a • v) (f : K → K) :
    T.applyFun f *ᵥ v = f a • v := by
  classical
  obtain rfl | ne := eq_or_ne v 0
  · simp
  rw [applyFun, aeval_mulVec_eq_eval_smul hv]
  exact congr($(Lagrange.eval_interpolate_at_node f (Set.injOn_id _)
    (T.finite_spectrum.mem_toFinset.2 (mem_spectrum_iff_exists_mulVec_eq.2 ⟨v, ne, hv⟩))) • v)

/-- A subspace invariant under `T` is invariant under `f(T)`. -/
theorem applyFun_mulVec_mem_of_invariant {U : Submodule K (ι → K)} (hU : ∀ x ∈ U, T *ᵥ x ∈ U)
    (f : K → K) (hv : v ∈ U) : T.applyFun f *ᵥ v ∈ U :=
  mulVec_mem_of_mem_adjoin_singleton (T.applyFun_mem_adjoin f) hU v hv

/-- A function `f` takes `P diag(d) P⁻¹` to `P diag(f ∘ d) P⁻¹`. -/
theorem applyFun_conjDiagonal (P : GL ι K) (d : ι → K) (f : K → K) :
    (conjDiagonal P d).applyFun f = conjDiagonal P (f ∘ d) :=
  eq_conjDiagonal fun i ↦ applyFun_mulVec_of_mulVec_eq_smul (conjDiagonal_mulVec_col P d i) f

/-- If the eigenvalues `d i` determine the eigenvalues `e i`, then `P diag(e) P⁻¹` is a polynomial
in `P diag(d) P⁻¹`. -/
theorem conjDiagonal_mem_adjoin (P : GL ι K) {d e : ι → K} (determines : e.FactorsThrough d) :
    conjDiagonal P e ∈ Algebra.adjoin K {conjDiagonal P d} := by
  obtain ⟨f, rfl⟩ := (Function.factorsThrough_iff _).1 determines
  exact applyFun_conjDiagonal P d f ▸ applyFun_mem_adjoin _ f

/-- The spectral projection of `T` at `a`: the identity on the eigenspace of `a` and zero on the
others. If `T` is not diagonalisable, it need not be idempotent. -/
noncomputable def eigenProj (T : Matrix ι ι K) (a : K) : Matrix ι ι K :=
  T.applyFun (Set.indicator {a} 1)

/-- The spectral projection at `b` fixes the eigenvectors for `b` and annihilates the eigenvectors
for the other eigenvalues. -/
theorem eigenProj_mulVec_of_mulVec_eq [DecidableEq K] (hv : T *ᵥ v = a • v) (b : K) :
    T.eigenProj b *ᵥ v = if a = b then v else 0 := by
  simp [eigenProj, applyFun_mulVec_of_mulVec_eq_smul hv, Pi.single_apply]

/-- In a common basis of eigenvectors, let `ν = c` exactly where `d = a` and `d' = a'`. Then the
product of the projections for `d` at `a` and for `d'` at `a'` is the projection for `ν` at `c`. -/
theorem eigenProj_conjDiagonal_mul {P : GL ι K} {d d' ν : ι → K} {a a' c : K}
    (both : ∀ s, ν s = c ↔ d s = a ∧ d' s = a') :
    (conjDiagonal P d).eigenProj a * (conjDiagonal P d').eigenProj a' =
      (conjDiagonal P ν).eigenProj c := by
  classical
  simp only [eigenProj, applyFun_conjDiagonal, ← map_mul]
  exact congrArg _ (funext fun s ↦ by simp [Pi.single_apply, both, ← ite_and, and_comm])

namespace IsDiagonalizable

variable (hT : T.IsDiagonalizable S)
include hT

/-- For diagonalisable `T`, the spectral projection at `a` has its values in the eigenspace of
`a`. -/
theorem mulVec_eigenProj_mulVec (a : K) (v : ι → K) :
    T *ᵥ T.eigenProj a *ᵥ v = a • T.eigenProj a *ᵥ v := by
  classical
  suffices eq : T * T.eigenProj a = a • T.eigenProj a by rw [mulVec_mulVec, eq, smul_mulVec]
  refine hT.ext fun b _ v hv ↦ ?_
  rw [← mulVec_mulVec, smul_mulVec, eigenProj_mulVec_of_mulVec_eq hv]
  obtain rfl | ne := eq_or_ne b a <;> simp [*]

/-- For diagonalisable `T`, a vector is the sum of its components in the eigenspaces. -/
theorem sum_eigenProj_mulVec (v : ι → K) :
    ∑ a ∈ T.finite_spectrum.toFinset, T.eigenProj a *ᵥ v = v := by
  classical
  suffices eq : ∑ a ∈ T.finite_spectrum.toFinset, T.eigenProj a = 1 by
    rw [← sum_mulVec, eq, one_mulVec]
  exact hT.ext fun a ha v hv ↦ by simp [sum_mulVec, eigenProj_mulVec_of_mulVec_eq hv, ha]

/-- Let `T` be diagonalisable. If `M` maps the eigenspace of each `a` into that of `f a`, for an
injective `f`, then it takes the component of a vector at `a` to the component of its image at
`f a`. -/
theorem eigenProj_mulVec_mulVec (injective : f.Injective)
    (maps : ∀ a v, T *ᵥ v = a • v → T *ᵥ M *ᵥ v = f a • M *ᵥ v) (a : K) (v : ι → K) :
    T.eigenProj (f a) *ᵥ M *ᵥ v = M *ᵥ T.eigenProj a *ᵥ v := by
  classical
  suffices eq : T.eigenProj (f a) * M = M * T.eigenProj a by simp only [mulVec_mulVec, eq]
  refine hT.ext fun b _ v hv ↦ ?_
  simp only [← mulVec_mulVec, eigenProj_mulVec_of_mulVec_eq hv,
    eigenProj_mulVec_of_mulVec_eq (maps b v hv), injective.eq_iff, apply_ite (M *ᵥ ·), mulVec_zero]

/-- The last step of the trace lemma for **Cartan's criterion**: in characteristic zero, a
diagonalisable `T` is zero if `tr (T φ(T)) = 0` for every `ℚ`-linear form `φ : K → ℚ`. -/
theorem eq_zero_of_forall_trace_mul_applyFun [CharZero K]
    (orthogonal : ∀ φ : K →ₗ[ℚ] ℚ, (T * T.applyFun (φ ·)).trace = 0) : T = 0 := by
  -- For the eigenvalues `d i` the trace is `∑ φ(d i) d i`. Apply `φ`: the `φ(d i)` vanish.
  obtain ⟨P, d, rfl⟩ := hT.exists_eq_conjDiagonal
  suffices d = 0 by simp [this]
  refine funext fun i ↦ (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun φ ↦ ?_
  have trace_eq : ∑ i, φ (d i) • d i = 0 := by
    simpa [applyFun_conjDiagonal, ← _root_.map_mul, trace_conjDiagonal, Rat.smul_def, mul_comm]
      using orthogonal φ
  have sum_sq : ∑ i, φ (d i) * φ (d i) = 0 := by simpa using congrArg φ trace_eq
  exact (Finset.sum_mul_self_eq_zero_iff ..).1 sum_sq i (by simp)

/-- Over an algebraically closed field let `M` commute with the diagonalisable `T`. If on common
eigenvectors the eigenvalue of `M` determines that of `T`, then `T` is a polynomial in `M`. -/
theorem mem_adjoin_of_commute [IsAlgClosed K] (commute : Commute T M)
    (determines : ∀ μ : K, {a : K | ∃ v ≠ 0, T *ᵥ v = a • v ∧ M *ᵥ v = μ • v}.Subsingleton) :
    T ∈ Algebra.adjoin K {M} := by
  -- Let `p a` be the minimal polynomial of the restriction `R a` of `M` to the eigenspace `V a` of
  -- `T`.
  let V (a) := eigenspace T.mulVecLin a
  have maps (a) : Set.MapsTo M.mulVecLin (V a) (V a) :=
    mapsTo_genEigenspace_of_comm (commute.map toLinAlgEquiv') a 1
  let R (a) : Module.End K (V a) := M.mulVecLin.restrict (maps a)
  let p (a) := minpoly K (R a)
  -- A root `μ` of `p a` is an eigenvalue of `M` on `V a`, so determines `a`: the `p a` are coprime.
  have root {a μ : K} (zero : aeval μ (p a) = 0) : ∃ v ≠ 0, T *ᵥ v = a • v ∧ M *ᵥ v = μ • v := by
    obtain ⟨v, eigen⟩ := (hasEigenvalue_of_isRoot (by simpa using zero)).exists_hasEigenvector
    exact ⟨v, by simpa using eigen.2, mem_eigenspace_iff.1 v.2, congr($eigen.apply_eq_smul)⟩
  have coprime {a b} (ne : a ≠ b) : IsCoprime (Ideal.span {p a}) (Ideal.span {p b}) := by
    rw [Ideal.isCoprime_span_singleton_iff, isCoprime_iff_aeval_ne_zero_of_isAlgClosed K K]
    by_contra! ⟨μ, zero, zero'⟩
    exact ne (determines μ (root zero) (root zero'))
  -- By the Chinese remainder theorem there is `q` with `q ≡ a` modulo `p a`. Then `T = q(M)`.
  obtain ⟨q, congruent⟩ : ∃ q, ∀ a : spectrum K T, q - C a.1 ∈ Ideal.span {p a} :=
    Ideal.exists_forall_sub_mem_ideal (fun _ _ ne ↦ coprime (Subtype.coe_ne_coe.2 ne)) _
  suffices eq : T = aeval M q from eq ▸ aeval_mem_adjoin_singleton K M
  refine hT.ext fun a ha v eigen ↦ ?_
  have scalar : aeval (R a) q = algebraMap K _ a := by
    simpa [p, Ideal.mem_span_singleton, minpoly.dvd_iff, sub_eq_zero] using congruent ⟨a, ha⟩
  simpa [scalar, eigen, aeval_mulVecLin] using apply_aeval (T := (V a).subtype) (f := R a)
    (g := M.mulVecLin) (fun _ ↦ rfl) q ⟨v, mem_eigenspace_iff.2 eigen⟩

end IsDiagonalizable

end Matrix
