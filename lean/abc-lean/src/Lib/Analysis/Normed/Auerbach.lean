import Lib.LinearAlgebra.Determinant.BestBasis

/-!
# Auerbach's lemma

A finite-dimensional real or complex normed space has a basis in the unit ball in which all points
of the ball have coordinates of modulus at most one (`Module.exists_basis_norm_repr_le`). Any family
in the ball whose determinant has the largest modulus will do, by Cramer's rule. This compares a
norm with the largest coordinate (`Seminorm.exists_linearEquiv_mem_Icc`), for instance in
`Lib.Hermitian.BoundedDomain.Holomorphic`. The same argument gives interpolation nodes for a space
of bounded functions (`LinearMap.exists_lagrange_basis`). The file ends with a bound of a norm by a
quadratic form (`exists_sq_norm_le_mul_apply`).

Reference: Auerbach, thesis, Lwów, 1930; Banach, Théorie des opérations linéaires, 1932, Remarks to
ch. VII.
-/

open Module Set

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Auerbach's lemma.** A real or complex normed space of dimension `n` has a basis of vectors of
norm at most one in which every coordinate of every vector `x` has modulus at most `‖x‖`. -/
theorem Module.exists_basis_norm_repr_le {n : ℕ} (finrank_eq : finrank 𝕜 E = n) :
    ∃ b : Basis (Fin n) 𝕜 E, (∀ i, ‖b i‖ ≤ 1) ∧ ∀ x i, ‖b.repr x i‖ ≤ ‖x‖ := by
  -- Take a family `b` in the unit ball whose determinant in some basis `e` is largest.
  have := FiniteDimensional.proper_rclike 𝕜 E
  let e := finBasisOfFinrankEq 𝕜 E finrank_eq
  have continuous : Continuous (‖e.det ·‖) := e.continuous_toMatrix.matrix_det.norm
  obtain ⟨x, hx, largest⟩ := (isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 1).exists_isMaxOn
    ⟨0, by simp⟩ continuous.continuousOn
  -- It is not zero, as the unit vectors along `e` have a nonzero determinant.
  have pos : 0 < ‖e.det x‖ := (largest fun i _ ↦ mem_closedBall_zero_iff.2
    (norm_smul_inv_norm (𝕜 := 𝕜) (e.ne_zero i)).le).trans_lt' <| by
      simp [e.det.map_smul_univ, e.det_self, Finset.prod_pos, e.ne_zero]
  obtain ⟨b, rfl⟩ := e.exists_coe_eq (norm_pos_iff.1 pos).isUnit
  -- Putting a vector of the ball in the place of `b i` multiplies the determinant by its
  -- coordinate.
  have small (i) (y) (hy : y ∈ Metric.closedBall 0 1) : ‖b.coord i y‖ ≤ 1 := by
    simpa [e.det_update, pos] using largest ((update_mem_pi_iff_of_mem hx).2 fun _ ↦ hy)
  exact ⟨b, by simpa using hx, fun y i ↦ by
    simpa using (b.coord i).bound_of_ball_bound' one_pos 1 (small i) y⟩

/-- A function that is bounded above on `s`, and positive at some point of `s`, exceeds half of its
supremum somewhere on `s`. -/
theorem Real.exists_forall_lt_two_mul {X : Type*} {f : X → ℝ} {s : Set X}
    (bounded : ∃ C, ∀ x ∈ s, f x ≤ C) {a} (ha : a ∈ s) (pos : 0 < f a) :
    ∃ x ∈ s, ∀ y ∈ s, f y < 2 * f x := by
  -- The supremum `M` is positive, so some value exceeds `M / 2`.
  obtain ⟨M, sup⟩ := Real.exists_isLUB (.image f ⟨a, ha⟩) (bounded.imp fun _ ↦ forall_mem_image.2)
  have half_lt : M / 2 < M := half_lt_self (pos.trans_le (sup.1 ⟨a, ha, rfl⟩))
  obtain ⟨_, ⟨x, hx, rfl⟩, large : M / 2 < f x, -⟩ := sup.exists_between half_lt
  exact ⟨x, hx, fun y hy ↦ by linarith [sup.1 ⟨y, hy, rfl⟩]⟩

/-- **Lagrange interpolation at approximate Fekete points.** Let `S` embed the finite-dimensional
space `V` into the bounded functions on `X`. Then `V` has a basis `ℓ j` of modulus less than two,
and there are points `p j` such that `ℓ j` is `1` at `p j` and `0` at the other points. -/
theorem LinearMap.exists_lagrange_basis {X V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {S : V →ₗ[𝕜] X → 𝕜} (injective : Function.Injective S)
    (bounded : ∀ f, ∃ C, ∀ x, ‖S f x‖ ≤ C) :
    ∃ (p : Fin (finrank 𝕜 V) → X) (ℓ : Basis (Fin (finrank 𝕜 V)) 𝕜 V),
      (∀ i j, S (ℓ j) (p i) = if i = j then 1 else 0) ∧ ∀ j x, ‖S (ℓ j) x‖ < 2 := by
  -- Let the rows of `A` be the functions of a basis `e`. Its maximal minors are bounded and not all
  -- zero. Take points `p` whose minor exceeds half of the supremum.
  let e := finBasis 𝕜 V
  let A := Matrix.of (S ∘ e)
  obtain ⟨p₀, ne : A.maximalMinor p₀ ≠ 0⟩ := linearIndependent_iff_exists_det_ne_zero.1
    (e.linearIndependent.map' S (ker_eq_bot.2 injective))
  choose C le_C using fun j ↦ bounded (e j)
  obtain ⟨M, le_M⟩ := Finite.exists_le C
  have minor_le : ∃ B, ∀ p ∈ univ, ‖A.maximalMinor p‖ ≤ B := ⟨_, fun p _ ↦ Matrix.det_le
    (abv := NormedField.toAbsoluteValue 𝕜) fun i j ↦ (le_C i (p j)).trans (le_M i)⟩
  obtain ⟨p, -, half : ∀ q ∈ univ, ‖A.maximalMinor q‖ < 2 * ‖A.maximalMinor p‖⟩ :=
    Real.exists_forall_lt_two_mul minor_le (mem_univ p₀) (norm_pos_iff.2 ne)
  have pos : 0 < ‖A.maximalMinor p‖ := by linarith [half p trivial]
  -- Take the echelon basis at these points.
  obtain ⟨ℓ, dual, value⟩ :=
    e.exists_echelon_of_maximalMinor_ne_zero S (norm_pos_iff.1 pos) fun _ ↦ rfl
  refine ⟨p, ℓ, fun i j ↦ ?_, fun j x ↦ ?_⟩
  · simpa only [eq_comm (a := i)] using dual j i
  · -- By Cramer's rule the values are ratios of minors.
    rw [value, A.inv_submatrix_mul_apply, norm_div, div_lt_iff₀ pos]
    exact half _ trivial

/-- Let `p` be a norm on a space of dimension `n`, given as a seminorm that vanishes only at zero.
In suitable coordinates `v` it lies between `max |v i|` and `n max |v i|`. -/
theorem Seminorm.exists_linearEquiv_mem_Icc {E : Type*} [AddCommGroup E] [Module 𝕜 E]
    [FiniteDimensional 𝕜 E] (p : Seminorm 𝕜 E) (definite : ∀ x, p x = 0 → x = 0) {n : ℕ}
    (finrank_eq : finrank 𝕜 E = n) :
    ∃ e : (Fin n → 𝕜) ≃ₗ[𝕜] E, ∀ v, p (e v) ∈ Icc ‖v‖ (n * ‖v‖) := by
  -- Take an Auerbach basis `b` for the norm `p`.
  let : NormedAddCommGroup E := AddGroupNorm.toNormedAddCommGroup ⟨p.toAddGroupSeminorm, definite⟩
  let : NormedSpace 𝕜 E := ⟨fun c x ↦ (map_smul_eq_mul p c x).le⟩
  obtain ⟨b, norm_le, repr_le⟩ := Module.exists_basis_norm_repr_le finrank_eq
  have lower (x) : ‖b.equivFun x‖ ≤ ‖x‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 (repr_le x)
  have upper (x) : ‖x‖ ≤ n * ‖b.equivFun x‖ := by
    simpa using norm_sum_le_of_le .univ fun i _ ↦ show ‖b.equivFun x i • b i‖ ≤ ‖b.equivFun x‖ by
      grw [norm_smul, norm_le_pi_norm _ i, norm_le, mul_one]
  exact ⟨b.equivFun.symm, b.equivFun.surjective.forall.2 fun x ↦ by simpa using! ⟨lower x, upper x⟩⟩

open scoped NNReal in
/-- A real space of finite dimension has a linear isomorphism `J` onto its dual with
`‖d‖² ≤ c * J d d` for a constant `c` and all `d`. Any inner product gives one. -/
theorem exists_sq_norm_le_mul_apply (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ (J : E ≃L[ℝ] (E →L[ℝ] ℝ)) (c : ℝ≥0), ∀ d, ‖d‖ ^ 2 ≤ c * J d d := by
  -- In euclidean coordinates `e` put `J d d' = ⟪e d, e d'⟫`, and square `‖d‖ ≤ ‖e⁻¹‖ ‖e d‖`.
  let e := toEuclidean (E := E)
  refine ⟨e.trans ((InnerProductSpace.toDual ℝ _).toContinuousLinearEquiv.trans
    (e.symm.arrowCongr (.refl ..))), ‖e.symm.toContinuousLinearMap‖₊ ^ 2, fun d ↦ ?_⟩
  simpa [← mul_pow] using
    pow_le_pow_left₀ (norm_nonneg _) (e.symm.toContinuousLinearMap.le_opNorm (e d)) 2
