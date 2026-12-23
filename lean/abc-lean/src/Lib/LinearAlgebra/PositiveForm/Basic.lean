import Mathlib

/-!
# The quadratic form of a positive matrix

This file collects the basic inequalities for the form `Q(u, v) = u ⬝ᵥ Q *ᵥ v` of a positive
definite or semidefinite matrix `Q`, real unless said otherwise. The form of `Q⁻¹` is called the
dual form.

The Cauchy–Schwarz inequality (`PosSemidef.dotProduct_mulVec_sq_le`), applied to `Q` and its dual,
bounds the coordinates of a vector by its length, and gives `N(x, x) ≤ tr (Q⁻¹ N) Q(x, x)` for `Q`
definite and `N` semidefinite (`PosDef.dotProduct_mulVec_le_trace_mul`). So `tr (a b) > 0` if `b` is
the adjoint of `a ≠ 0` (`PosDef.trace_mul_adjoint_pos`). Positive definiteness on a subspace is an
open condition (`eventually_pos_on`), as the unit sphere is compact. Hence in a
connected family of nondegenerate symmetric forms on a subspace all are positive definite if one is
(`pos_of_isPreconnected`). The file is used in the geometry of numbers, for regulators, for Siegel
space and for Hodge forms.
-/

open Filter Topology
open scoped ComplexOrder MatrixOrder

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n]

/-- The value of `Aᵀ Q B` at `(u, v)` is `Q(A u, B v)`. For `A = B` it is the pull-back of `Q`. -/
theorem dotProduct_transpose_mul_mul_mulVec [CommSemiring R] (Q : Matrix m m R)
    (A B : Matrix m n R) (u v : n → R) : u ⬝ᵥ (Aᵀ * Q * B) *ᵥ v = A *ᵥ u ⬝ᵥ Q *ᵥ B *ᵥ v := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

/-- If `Aᵀ Q = Q A'`, then `Q(A u, v) = Q(u, A' v)`. -/
theorem mulVec_dotProduct_of_adjoint [CommSemiring R] {Q A A' : Matrix n n R}
    (adjoint : Aᵀ * Q = Q * A') (u v : n → R) : A *ᵥ u ⬝ᵥ Q *ᵥ v = u ⬝ᵥ Q *ᵥ A' *ᵥ v := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, adjoint, mulVec_mulVec]

/-- For a symmetric matrix, `S(u - v, u - v) = S(u, u) - 2 S(v, u) + S(v, v)`. -/
theorem IsSymm.sub_dotProduct_mulVec_sub [CommRing R] {S : Matrix n n R} (hS : S.IsSymm)
    (u v : n → R) :
    (u - v) ⬝ᵥ S *ᵥ (u - v) = u ⬝ᵥ S *ᵥ u - 2 * (v ⬝ᵥ S *ᵥ u) + v ⬝ᵥ S *ᵥ v := by
  simp only [mulVec_sub, sub_dotProduct, dotProduct_sub,
    hS.dotProduct_mulVec_comm (x := u) (y := v)]
  ring

/-- A positive definite real matrix is positive definite as a complex matrix. -/
theorem PosDef.map_ofReal [DecidableEq n] {Y : Matrix n n ℝ} (hY : Y.PosDef) :
    (Y.map Complex.ofReal).PosDef := by
  refine (PosSemidef.posDef_iff_isUnit ?_).2 (hY.isUnit.map Complex.ofRealHom.mapMatrix)
  obtain ⟨U, rfl : Y = Uᴴ * U⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hY.posSemidef.nonneg
  convert posSemidef_conjTranspose_mul_self (U.map Complex.ofReal)
  ext i j
  simp [Matrix.mul_apply]

/-! ### The Cauchy–Schwarz inequality -/

section OrderedRing

variable [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R] [TrivialStar R]

/-- **Cauchy–Schwarz** for a positive semidefinite matrix over an ordered ring such as `ℤ` or `ℝ`:
`Q(u, v)² ≤ Q(u, u) Q(v, v)`. -/
theorem PosSemidef.dotProduct_mulVec_sq_le {Q : Matrix n n R} (hQ : Q.PosSemidef) (u v : n → R) :
    (u ⬝ᵥ Q *ᵥ v) ^ 2 ≤ (u ⬝ᵥ Q *ᵥ u) * (v ⬝ᵥ Q *ᵥ v) := by
  classical
  have symm : Q.toBilin'.IsSymm := isSymm_toBilin'_iff_isSymm.2 (by simpa using hQ.isHermitian)
  simpa only [toBilin'_apply'] using Q.toBilin'.apply_sq_le_of_symm
    (fun w ↦ by simpa [toBilin'_apply'] using hQ.dotProduct_mulVec_nonneg w)
    (LinearMap.BilinForm.isSymm_iff.1 symm) u v

/-- A bound for the diagonal of a positive semidefinite matrix bounds all its entries. -/
theorem PosSemidef.abs_apply_le {H : Matrix n n R} (hH : H.PosSemidef) {b : R}
    (diag_le : ∀ i, H i i ≤ b) (i j : n) : |H i j| ≤ b := by
  classical
  have schwarz : H i j ^ 2 ≤ H i i * H j j := by
    simpa using hH.dotProduct_mulVec_sq_le (Pi.single i 1) (Pi.single j 1)
  have nonneg := hH.diag_nonneg.trans (diag_le i)
  refine abs_le_of_sq_le_sq ?_ nonneg
  grw [schwarz, diag_le i, diag_le j, sq]
  exact hH.diag_nonneg

end OrderedRing

/-- For a positive semidefinite form, `Q(u + v, u + v) ≤ 2 (Q(u, u) + Q(v, v))`. -/
theorem PosSemidef.add_dotProduct_mulVec_add_le {Q : Matrix n n ℝ} (hQ : Q.PosSemidef)
    (u v : n → ℝ) : (u + v) ⬝ᵥ Q *ᵥ (u + v) ≤ 2 * (u ⬝ᵥ Q *ᵥ u + v ⬝ᵥ Q *ᵥ v) := by
  have nonneg := hQ.dotProduct_mulVec_nonneg (u - v)
  simp only [star_trivial, mulVec_add, mulVec_sub, dotProduct_add, dotProduct_sub, add_dotProduct,
    sub_dotProduct] at nonneg ⊢
  linarith

/-! ### The dual form -/

section Inverse

variable [DecidableEq n] {Q : Matrix n n ℝ}

/-- For a positive definite matrix, `Q (Q⁻¹ v) = v`. -/
theorem PosDef.mulVec_inv_mulVec (hQ : Q.PosDef) (v : n → ℝ) : Q *ᵥ Q⁻¹ *ᵥ v = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ hQ.det_pos.ne'.isUnit, one_mulVec]

/-- **Cauchy–Schwarz** for a positive definite form and its dual: `(v ⬝ᵥ x)² ≤ Q⁻¹(v, v) Q(x,
x)`. -/
theorem PosDef.dotProduct_sq_le_inv_mul (hQ : Q.PosDef) (v x : n → ℝ) :
    (v ⬝ᵥ x) ^ 2 ≤ (v ⬝ᵥ Q⁻¹ *ᵥ v) * (x ⬝ᵥ Q *ᵥ x) := by
  simpa only [hQ.mulVec_inv_mulVec, dotProduct_comm _ v, mul_comm]
    using hQ.posSemidef.dotProduct_mulVec_sq_le x (Q⁻¹ *ᵥ v)

/-- For a positive definite form, the square of the coordinate `x i` is at most `Q⁻¹ i i` times
`Q(x, x)`. -/
theorem PosDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec (hQ : Q.PosDef) (x : n → ℝ) (i : n) :
    x i ^ 2 ≤ Q⁻¹ i i * (x ⬝ᵥ Q *ᵥ x) := by
  simpa using hQ.dotProduct_sq_le_inv_mul (Pi.single i 1) x

/-- The ellipsoid `Q(v, v) ≤ b` of a positive definite form is compact. -/
theorem PosDef.isCompact_setOf_dotProduct_le (hQ : Q.PosDef) (b : ℝ) :
    IsCompact {v | v ⬝ᵥ Q *ᵥ v ≤ b} := by
  refine (isCompact_univ_pi fun i ↦ isCompact_closedBall (0 : ℝ) √(Q⁻¹ i i * b)).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun v hv i _ ↦ ?_
  rw [mem_closedBall_zero_iff]
  exact Real.abs_le_sqrt
    ((hQ.sq_apply_le_inv_diag_mul_dotProduct_mulVec v i).trans
      (mul_le_mul_of_nonneg_left hv hQ.inv.diag_pos.le))

/-- If `Q` is positive definite and `N` positive semidefinite, then `N(x, x) ≤ tr (Q⁻¹ N) Q(x,
x)`. -/
theorem PosDef.dotProduct_mulVec_le_trace_mul {N : Matrix n n ℝ} (hQ : Q.PosDef) (hN : N.PosSemidef)
    (x : n → ℝ) : x ⬝ᵥ N *ᵥ x ≤ (Q⁻¹ * N).trace * (x ⬝ᵥ Q *ᵥ x) := by
  -- `N` is a sum of squares of linear forms, and Cauchy–Schwarz bounds each of them.
  obtain ⟨B, rfl : N = Bᵀ * B⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hN.nonneg
  calc x ⬝ᵥ (Bᵀ * B) *ᵥ x = ∑ i, (B i ⬝ᵥ x) ^ 2 := by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        simp only [sq]
        rfl
    _ ≤ ∑ i, (B i ⬝ᵥ Q⁻¹ *ᵥ B i) * (x ⬝ᵥ Q *ᵥ x) := by grw [hQ.dotProduct_sq_le_inv_mul (B _) x]
    _ = (Q⁻¹ * (Bᵀ * B)).trace * (x ⬝ᵥ Q *ᵥ x) := by
        rw [← Finset.sum_mul, ← Matrix.mul_assoc, trace_mul_comm]
        rfl

/-- The Hilbert–Schmidt norm bounds the operator norm: if `b` is the adjoint of `a` as a map from
the space of `Q` to that of `R`, then `R(a x, a x) ≤ tr (a b) Q(x, x)`. -/
theorem PosDef.form_mulVec_le_trace_mul (hQ : Q.PosDef) {R : Matrix m m ℝ} (hR : R.PosSemidef)
    {a : Matrix m n ℝ} {b : Matrix n m ℝ} (adjoint : aᵀ * R = Q * b) (x : n → ℝ) :
    (a *ᵥ x) ⬝ᵥ R *ᵥ (a *ᵥ x) ≤ (a * b).trace * (x ⬝ᵥ Q *ᵥ x) := by
  have := hQ.isUnit.invertible
  have trace_eq : (a * b).trace = (Q⁻¹ * (aᵀ * R * a)).trace := by
    rw [adjoint, Matrix.mul_assoc, inv_mul_cancel_left_of_invertible, trace_mul_comm]
  rw [trace_eq, ← dotProduct_transpose_mul_mul_mulVec]
  exact hQ.dotProduct_mulVec_le_trace_mul (hR.conjTranspose_mul_mul_same a) x

/-- Taking adjoints is a positive involution: if `b` is the adjoint of `a ≠ 0` for a positive
definite form, then `tr (a b) > 0`. -/
theorem PosDef.trace_mul_adjoint_pos {a b : Matrix n n ℝ} (hQ : Q.PosDef) (adjoint : aᵀ * Q = Q * b)
    (ne : a ≠ 0) : 0 < (a * b).trace := by
  obtain ⟨x, moves⟩ : ∃ x, a *ᵥ x ≠ 0 := by simpa [ext_iff_mulVec] using ne
  -- We have `0 < Q(a x, a x) ≤ tr (a b) Q(x, x)`.
  have pos : 0 < (a * b).trace * (x ⬝ᵥ Q *ᵥ x) :=
    (hQ.dotProduct_mulVec_pos moves).trans_le (hQ.form_mulVec_le_trace_mul hQ.posSemidef adjoint x)
  exact pos_of_mul_pos_left pos (hQ.posSemidef.dotProduct_mulVec_nonneg x)

/-- Inversion reverses the order of positive definite forms: if `A ≤ c B` with `c ≥ 0`, then
`B⁻¹ ≤ c A⁻¹`. -/
theorem PosDef.dotProduct_inv_mulVec_le_mul {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (le : ∀ v, v ⬝ᵥ A *ᵥ v ≤ c * (v ⬝ᵥ B *ᵥ v)) (e : n → ℝ) :
    e ⬝ᵥ B⁻¹ *ᵥ e ≤ c * (e ⬝ᵥ A⁻¹ *ᵥ e) := by
  have nonneg : 0 ≤ e ⬝ᵥ A⁻¹ *ᵥ e := hA.inv.posSemidef.dotProduct_mulVec_nonneg e
  have schwarz : (e ⬝ᵥ B⁻¹ *ᵥ e) ^ 2 ≤ (e ⬝ᵥ A⁻¹ *ᵥ e) * (c * (e ⬝ᵥ B⁻¹ *ᵥ e)) := by
    grw [hA.dotProduct_sq_le_inv_mul e, le, hB.mulVec_inv_mulVec, dotProduct_comm _ e]
  nlinarith [mul_nonneg hc nonneg]

end Inverse

/-! ### Small perturbations -/

/-- A positive definite form is at least a positive multiple of the standard form. -/
theorem PosDef.exists_pos_mul_dotProduct_self_le {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∃ c > (0 : ℝ), ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ Q *ᵥ v := by
  classical
  obtain ⟨c, pos, small⟩ := exists_pos_mul_lt one_pos Q⁻¹.trace
  refine ⟨c, pos, fun v ↦ ?_⟩
  have le : v ⬝ᵥ v ≤ Q⁻¹.trace * (v ⬝ᵥ Q *ᵥ v) := by
    simpa using hQ.dotProduct_mulVec_le_trace_mul .one v
  grw [le, ← mul_assoc, mul_comm c, small, one_mul]
  exact hQ.posSemidef.dotProduct_mulVec_nonneg v

/-- To be positive definite on a subspace `V` is an open condition on a continuous family of real
bilinear forms. -/
theorem eventually_pos_on {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℝ} {x : X}
    {V : Submodule ℝ (n → ℝ)} (continuous : Continuous A)
    (pos : ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A x *ᵥ v) :
    ∀ᶠ z in 𝓝 x, ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A z *ᵥ v := by
  -- The unit sphere of `V` is compact.
  have form : Continuous fun p : X × (n → ℝ) ↦ p.2 ⬝ᵥ A p.1 *ᵥ p.2 := by fun_prop
  have compact := (isCompact_sphere 0 1).inter_right V.isClosed_of_finiteDimensional
  have near : ∀ᶠ z in 𝓝 x, ∀ v ∈ Metric.sphere 0 1 ∩ V, 0 < v ⬝ᵥ A z *ᵥ v :=
    compact.eventually_forall_of_forall_eventually fun v hv ↦
      (form.tendsto (x, v)).eventually_const_lt
        (pos v hv.2 (Metric.ne_of_mem_sphere hv.1 one_ne_zero))
  filter_upwards [near] with z pos v hv ne
  simpa [mulVec_smul, ne] using pos (‖v‖⁻¹ • v) ⟨by simp [norm_smul, ne], V.smul_mem _ hv⟩

/-- A positive definite form `Q` is at most twice the form of any matrix near `Q`, symmetric or
not. -/
theorem PosDef.eventually_le_two_mul {Q : Matrix n n ℝ} (hQ : Q.PosDef) :
    ∀ᶠ Q' in 𝓝 Q, ∀ v, v ⬝ᵥ Q *ᵥ v ≤ 2 * (v ⬝ᵥ Q' *ᵥ v) := by
  -- The form `2 Q' - Q` is positive definite at `Q' = Q`, hence nearby.
  have near : ∀ᶠ Q' in 𝓝 Q, ∀ v ∈ (⊤ : Submodule ℝ _), v ≠ 0 → 0 < v ⬝ᵥ ((2 : ℝ) • Q' - Q) *ᵥ v :=
    eventually_pos_on (by fun_prop) fun v _ ne ↦ by
      simpa [two_smul] using hQ.dotProduct_mulVec_pos ne
  filter_upwards [near] with Q' pos v
  obtain rfl | ne := eq_or_ne v 0
  · simp
  · simpa [sub_mulVec, smul_mulVec] using (pos v trivial ne).le

/-- Positive definiteness is an open condition on symmetric matrices. -/
theorem PosDef.eventually_posDef {A : Matrix n n ℝ} (hA : A.PosDef) :
    ∀ᶠ B in 𝓝 A, B.IsHermitian → B.PosDef := by
  filter_upwards [eventually_pos_on (V := ⊤) continuous_id fun v _ ↦ hA.dotProduct_mulVec_pos]
    with B pos hB using .of_dotProduct_mulVec_pos hB (pos · trivial)

/-- Let a continuous family of real bilinear forms over a connected set be symmetric and
nondegenerate on the subspace `V`. If one of them is positive definite on `V`, all are. -/
theorem pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {A : X → Matrix n n ℝ} {C : Set X}
    {V : Submodule ℝ (n → ℝ)} (connected : IsPreconnected C) (continuous : Continuous A)
    (symm : ∀ z ∈ C, ∀ u ∈ V, ∀ v ∈ V, u ⬝ᵥ A z *ᵥ v = v ⬝ᵥ A z *ᵥ u)
    (regular : ∀ z ∈ C, ∀ v ∈ V, (∀ u ∈ V, u ⬝ᵥ A z *ᵥ v = 0) → v = 0) {x y : X} (hx : x ∈ C)
    (hy : y ∈ C) (pos : ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A x *ᵥ v) :
    ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A y *ᵥ v := by
  -- To be definite is an open condition. It is also closed: a limit of definite forms is
  -- semidefinite, and by Cauchy–Schwarz its null vectors are orthogonal to `V`.
  let P := {z | ∀ v ∈ V, v ≠ 0 → 0 < v ⬝ᵥ A z *ᵥ v}
  have isOpen : IsOpen P := isOpen_iff_eventually.2 fun z ↦ eventually_pos_on continuous
  refine connected.subset_of_closure_inter_subset isOpen ⟨x, hx, pos⟩ ?_ hy
  rintro z ⟨limit, hz⟩ v hv ne
  have nonneg (u) (hu : u ∈ V) : 0 ≤ u ⬝ᵥ A z *ᵥ u := by
    obtain rfl | ne := eq_or_ne u 0
    · simp
    · exact continuousWithinAt_const.closure_le limit (by fun_prop) fun _ pos ↦ (pos u hu ne).le
  refine (nonneg v hv).lt_of_ne' fun null ↦ ne (regular z hz v hv fun u hu ↦ ?_)
  have schwarz : (u ⬝ᵥ A z *ᵥ v) ^ 2 ≤ (u ⬝ᵥ A z *ᵥ u) * (v ⬝ᵥ A z *ᵥ v) := by
    classical
    simpa [toBilin'_apply'] using ((A z).toBilin'.restrict V).apply_sq_le_of_symm
      (by simpa [toBilin'_apply']) ⟨by simpa [toBilin'_apply'] using symm z hz⟩ ⟨u, hu⟩ ⟨v, hv⟩
  simpa [null] using schwarz

end Matrix
