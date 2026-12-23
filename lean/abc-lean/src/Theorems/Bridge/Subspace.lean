import Theorems.Bridge.Northcott
import New.Corollaries.Subspace.LinearForms

/-!
# From the effective subspace theorem to finitely many subspaces

Let `K` be a number field and `H` the multiplicative height on `K ^ n`, relative to `K`. Given
`n ≥ 2` independent linear forms at each infinite place and at finitely many primes, the nonzero
points at which the normalized product of the forms is at most `H x ^ (-n - ε)` lie in finitely many
proper subspaces (`exists_finite_subspaces`): `Subspace.exists_hyperplane_of_prod_le` bounds the
height of the point or of a hyperplane through it, and Northcott's theorem leaves finitely many of
each. The other lemmas bring this down to `ℚ` for `Theorems.schmidt_subspace`.
-/

namespace Theorems.Bridge

open Height NumberField Module

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

section Forms

variable {S : Finset (FinitePlace K)} {L : InfinitePlace K → Fin n → Fin n → K}
  {M : FinitePlace K → Fin n → Fin n → K}
  (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
  (finite_independent : ∀ v ∈ S, LinearIndependent K (M v)) {ε : ℝ} (hε : 0 < ε)
include infinite_independent finite_independent hε

/-- The effective subspace theorem without its constants: a solution `x` of the inequality has
bounded height or lies on a hyperplane `y ⬝ᵥ x = 0` of bounded height. -/
theorem exists_logHeight_le_or_hyperplane :
    ∃ B : ℝ, ∀ x : Fin n → K, x ≠ 0 →
      (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
        ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ mulHeight x ^ (-(n + ε)) →
      logHeight x ≤ B ∨ ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y ≤ B := by
  -- Collect all the forms, bound their heights by `η`, and choose `t` with `1 / (t + 1) < ε`.
  classical
  obtain ⟨t, ht⟩ := exists_nat_one_div_lt hε
  let forms := Finset.univ.image₂ L Finset.univ ∪ S.image₂ M Finset.univ
  obtain ⟨η, hη⟩ := (forms.image affineAbsLogHeight).exists_le
  have effective (x : Fin n → K) := Subspace.exists_hyperplane_of_prod_le (forms := forms) (x := x)
    (H := mulHeight x) (by simp [forms])
    (fun v hv i ↦ Finset.mem_union_right _ (Finset.mem_image₂_of_mem hv (by simp)))
    infinite_independent finite_independent (fun l hl ↦ hη _ (Finset.mem_image_of_mem _ hl)) t
  generalize Subspace.subspaceThreshold _ _ _ _ * (_ : ℝ) = B₁ at effective
  generalize 4 ^ n * _ * (_ : ℝ) = B₂ at effective
  refine ⟨finrank ℚ K * max B₁ B₂, fun x hx small ↦ ?_⟩
  rcases le_total (absLogHeight x) B₁ with le | large
  · left
    grw [← finrank_mul_absLogHeight, le, ← le_max_left]
  · right
    obtain ⟨y, hy, hyx, le⟩ := effective x hx le_rfl
      (small.trans (Real.rpow_le_rpow_of_exponent_le (one_le_mulHeight x) (by linarith)))
      (large.trans_eq (absLogHeight_eq_logHeight_div_finrank x))
    refine ⟨y, hy, hyx, ?_⟩
    grw [← finrank_mul_absLogHeight, le, ← le_max_right]

/-- For `n ≥ 2` the solutions of the inequality lie in finitely many proper subspaces. -/
theorem exists_finite_subspaces (two_le : 2 ≤ n) :
    ∃ T : Set (Submodule K (Fin n → K)), T.Finite ∧ ⊤ ∉ T ∧ ∀ x : Fin n → K, x ≠ 0 →
      (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
        ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ mulHeight x ^ (-(n + ε)) →
      ∃ W ∈ T, x ∈ W := by
  -- Take the line `P` and the hyperplane orthogonal to it, for the points `P` of bounded height.
  obtain ⟨B, hB⟩ := exists_logHeight_le_or_hyperplane infinite_independent finite_independent hε
  let low := {P : Projectivization K (Fin n → K) | P.logHeight ≤ B}
  have finite : low.Finite := finite_setOf_logHeight_le K (Fin n) B
  refine ⟨Projectivization.submodule '' low ∪
    (fun P ↦ LinearMap.ker (dotProductBilin K K P.rep)) '' low,
    (finite.image _).union (finite.image _), ?_, fun x hx small ↦ ?_⟩
  · rintro (⟨P, -, line⟩ | ⟨P, -, hyperplane⟩)
    · have one : finrank K P.submodule = 1 := P.finrank_submodule
      rw [line, finrank_top, finrank_fin_fun] at one
      omega
    · exact P.rep_ne_zero (dotProduct_eq_zero _ fun u ↦
        LinearMap.congr_fun (LinearMap.ker_eq_top.1 hyperplane) u)
  · rcases hB x hx small with le | ⟨y, hy, hyx, le⟩
    · exact ⟨_, .inl ⟨.mk K x hx, le, rfl⟩, Submodule.mem_span_singleton_self x⟩
    · obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep K y hy
      exact ⟨_, .inr ⟨.mk K y hy, le, rfl⟩, by simp [← hc, hyx]⟩

end Forms

/-- The rational points of finitely many proper subspaces of `K ^ n` lie in finitely many proper
subspaces of `ℚ ^ n`. -/
theorem exists_finset_submodule_rat {T : Set (Submodule K (Fin n → K))} (finite : T.Finite)
    (top_notMem : ⊤ ∉ T) :
    ∃ T' : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ T', V ≠ ⊤) ∧ ∀ x : Fin n → ℚ,
      (∃ W ∈ T, (fun j ↦ (x j : K)) ∈ W) → ∃ V ∈ T', x ∈ V := by
  -- A subspace that holds all rational points holds the standard basis.
  let cast : (Fin n → ℚ) →ₗ[ℚ] Fin n → K := (Algebra.linearMap ℚ K).compLeft (Fin n)
  refine ⟨(finite.image fun W ↦ (W.restrictScalars ℚ).comap cast).toFinset, ?_, ?_⟩
  · simp only [Set.Finite.mem_toFinset, Set.forall_mem_image]
    intro W hW top
    refine ne_of_mem_of_not_mem hW top_notMem ?_
    rw [Submodule.eq_top_iff_forall_basis_mem (Pi.basisFun K (Fin n))]
    intro i
    have mem : cast (Pi.single i 1) ∈ W := Submodule.eq_top_iff'.1 top _
    convert mem
    ext j
    simp [cast, Pi.single_apply, apply_ite]
  · rintro x ⟨W, hW, hx⟩
    exact ⟨_, (Set.Finite.mem_toFinset _).2 ⟨W, hW, rfl⟩, hx⟩

omit [NumberField K] in
/-- At an infinite place, the largest absolute value of a coordinate of an integer point `x` is
`‖x‖`. -/
theorem iSup_infinitePlace_intCast (w : InfinitePlace K) (x : Fin n → ℤ) :
    ⨆ j, w (x j) = ‖x‖ := by
  simp only [InfinitePlace.map_intCast]
  refine le_antisymm (Real.iSup_le (norm_le_pi_norm x) (norm_nonneg x)) ?_
  exact (pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).2
    (le_ciSup (f := fun j ↦ ‖x j‖) (Finite.bddAbove_range _))

/-- The height relative to `K` of a nonzero integer point `x` is at most `‖x‖ ^ [K : ℚ]`. -/
theorem mulHeight_intCast_le {x : Fin n → ℤ} (hx : (fun j ↦ (x j : K)) ≠ 0) :
    mulHeight (fun j ↦ (x j : K)) ≤ ‖x‖ ^ finrank ℚ K := by
  -- Integers have absolute value at most `1` at the finite places.
  have finite_part : ∏ᶠ v : FinitePlace K, ⨆ j, v (x j) ∈ Set.Icc (0 : ℝ) 1 := by
    refine finprod_induction (· ∈ Set.Icc (0 : ℝ) 1) (by simp)
      (fun a b ha hb ↦
        ⟨mul_nonneg ha.1 hb.1, (mul_le_of_le_one_left hb.1 ha.2).trans hb.2⟩) fun v ↦ ?_
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    exact ⟨Real.iSup_nonneg fun _ ↦ apply_nonneg v _, Real.iSup_le
      (fun j ↦ hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v))
      zero_le_one⟩
  simp only [NumberField.mulHeight_eq hx, iSup_infinitePlace_intCast,
    Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  exact mul_le_of_le_one_right (by positivity) finite_part.2

/-- Finitely many algebraic numbers lie in the image of every complex embedding of a suitable
number field: the splitting field of a polynomial that vanishes at all of them. -/
theorem exists_numberField_forall_mem_range {ι : Type*} [Finite ι] {a : ι → ℂ}
    (algebraic : ∀ i, IsAlgebraic ℚ (a i)) :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K), ∀ (φ : K →+* ℂ) (i : ι), a i ∈ φ.range := by
  have := Fintype.ofFinite ι
  choose p hp root using algebraic
  have hq : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ ↦ hp i
  refine ⟨(∏ i, p i).SplittingField, inferInstance, {}, fun φ i ↦ ?_⟩
  refine (Polynomial.SplittingField.splits _).mem_range_of_isRoot (Polynomial.map_ne_zero hq) ?_
  rw [Polynomial.map_map, Subsingleton.elim (φ.comp _) (algebraMap ℚ ℂ), Polynomial.IsRoot,
    Polynomial.eval_map_algebraMap, map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (root i)

end Theorems.Bridge
