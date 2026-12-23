import Dyadic
import Growth92

/-!
Coordinate bounds for any basis of selected unit axes in the rational quotient.
All entries after clearing the common dyadic denominator are bounded together.
-/
namespace End92

open Module Submodule DyadicAudit

variable {A : Type} [Fintype A] [DecidableEq A] {D d h c : ℕ}
  {ev : (A → ℚ) →ₗ[ℚ] ℚ}

theorem dyadic_J_eq_heightBudget (D h : ℕ) : J D h = heightBudget D h := by
  unfold J heightBudget bits
  rw [Nat.log2_eq_log_two]

/-- The Cramer determinants and the denominator enlarged by the input
clearing factor all fit in the same budget. -/
private theorem budget_det92 {n : ℕ} (hn : n ≤ D) (hc : 3*(c+1) ≤ h) :
    (n.factorial : ℤ) * ((2 : ℤ)^h)^n * 2^c ≤ 2^(heightBudget D h) := by
  have hfac : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have hsmall : n*n + h*n + c ≤ heightBudget D h := by
    calc
      n*n + h*n + c ≤ D*D + h*D + h := by gcongr; omega
      _ ≤ heightBudget D h := by
        unfold heightBudget
        nlinarith [Nat.zero_le (h * D^2), Nat.zero_le (bits D * D^2),
          Nat.zero_le (bits D * D)]
  have hfac' : (n.factorial : ℤ) ≤ ((2 : ℤ)^n)^n := by exact_mod_cast hfac
  calc
    (n.factorial : ℤ) * (2^h)^n * 2^c ≤ ((2 : ℤ)^n)^n * (2^h)^n * 2^c := by gcongr
    _ = (2 : ℤ)^(n*n+h*n+c) := by rw [pow_add, pow_add, pow_mul, pow_mul]
    _ ≤ 2^(heightBudget D h) := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hsmall

/-- Choose a free basis consisting of the selected axes and bounded defining
relations. Each coordinate on the quotient pulls back to a coordinate on it. -/
private theorem lift_basis92
    (b : Basis (Fin d) ℚ ((A → ℚ) ⧸ span ℚ (relations h ev)))
    (axis : Fin d → A)
    (hb : ∀ i, b i = (span ℚ (relations h ev)).mkQ (Pi.single (axis i) 1)) :
    ∃ u : Basis A ℚ (A → ℚ), (∀ i, Small h (u i)) ∧
      ∀ j, ∃ i, ∀ x, b.repr ((span ℚ (relations h ev)).mkQ x) j = u.repr x i := by
  classical
  let R := span ℚ (relations h ev)
  let a := fun i => (Pi.single (axis i) 1 : A → ℚ)
  let S := relations h ev ∪ Set.range a
  have hs : ∀ x ∈ S, Small h x := by
    rintro x (hx | ⟨i, rfl⟩)
    · exact hx.1
    · intro k
      unfold a
      rw [Pi.single_apply]
      split
      · exact ⟨1, by simp, by simpa using (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := h))⟩
      · exact ⟨0, by simp, by simp⟩
  have hspan : ∀ x, x ∈ span ℚ S := by
    intro x
    let y := ∑ i, b.repr (R.mkQ x) i • a i
    have hy : y ∈ span ℚ S := by
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (subset_span (Or.inr ⟨i, rfl⟩))
    have hb' : ∀ i, R.mkQ (a i) = b i := fun i => (hb i).symm
    have hyx : R.mkQ y = R.mkQ x := by
      unfold y
      simp only [map_sum, map_smul, hb', b.sum_repr]
    have hdif : x - y ∈ R := by
      apply (Submodule.Quotient.mk_eq_zero R).mp
      change R.mkQ (x-y) = 0
      rw [map_sub, hyx, sub_self]
    have hle : R ≤ span ℚ S := span_mono Set.subset_union_left
    simpa using (span ℚ S).add_mem (hle hdif) hy
  obtain ⟨u, hu, hu'⟩ := extendSmall h S hs
  have hmem : ∀ i, u i ∈ S := by
    intro i
    by_contra hnot
    have hz := hu' (u i) (hspan _) i hnot
    simp at hz
  refine ⟨u, hu, ?_⟩
  intro j
  let f := (b.coord j).comp R.mkQ
  have hf : f (a j) = 1 := by
    change b.repr ((span ℚ (relations h ev)).mkQ (Pi.single (axis j) 1)) j = 1
    rw [← hb, b.repr_self_apply, ite_eq_left rfl]
  have hz : ∀ k, u k ≠ a j → f (u k) = 0 := by
    intro k hk
    rcases hmem k with hrel | ⟨l, hl⟩
    · have hq : R.mkQ (u k) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr (subset_span hrel)
      rw [show f = (b.coord j).comp R.mkQ from rfl, LinearMap.comp_apply, hq, map_zero]
    · have hlj : l ≠ j := fun h => hk (hl.symm.trans (congrArg a h))
      rw [← hl]
      change b.repr ((span ℚ (relations h ev)).mkQ (Pi.single (axis l) 1)) j = 0
      rw [← hb, b.repr_self_apply, ite_eq_right hlj]
  have hx : ∃ i, u i = a j := by
    by_contra! hx
    have hzero : f = 0 := by
      apply u.ext
      intro i
      exact hz i (hx i)
    rw [hzero, LinearMap.zero_apply] at hf
    exact zero_ne_one hf
  obtain ⟨i, hi⟩ := hx
  have hcoord : f = u.coord i := by
    apply u.ext
    intro k
    rw [u.coord_apply, u.repr_self_apply]
    split
    · subst k
      rw [hi, hf]
    · next hki => exact hz k (fun he => hki (u.injective (he.trans hi.symm)))
  exact ⟨i, fun x => DFunLike.congr_fun hcoord x⟩


/-- One clearing determinant shared by every coordinate, with separate bounds
on the replacement determinants. -/
private theorem cramer_free92
    (u : Basis A ℚ (A → ℚ)) (hu : ∀ i, Small h (u i))
    (x : A → ℚ) (hx : Small h x) :
    ∃ q : ℤ, q ≠ 0 ∧ |q| ≤ (Fintype.card A).factorial * ((2 : ℤ)^h)^(Fintype.card A) ∧
      ∀ i, ∃ z : ℤ, |z| ≤ (Fintype.card A).factorial * ((2 : ℤ)^h)^(Fintype.card A) ∧
        (q : ℚ) * u.repr x i = (z : ℚ) := by
  obtain ⟨q, hq, hqle⟩ := smallDet u hu
  refine ⟨q, ?_, hqle, ?_⟩
  · intro hzero
    apply ((Pi.basisFun ℚ A).isUnit_det u).ne_zero
    rw [hq, hzero, Int.cast_zero]
  intro i
  have hv : ∀ k, Small h ((Function.update (⇑u) i x) k) := by
    intro k
    rw [Function.update_apply]
    split
    · exact hx
    · exact hu k
  obtain ⟨z, hz, hzle⟩ := smallDet _ hv
  refine ⟨z, hzle, ?_⟩
  rw [← hq, ← hz]
  have hdet := (Pi.basisFun ℚ A).det_smul_mk_coord_eq_det_update
    u.linearIndependent u.span_eq.ge i
  have hue : Basis.mk u.linearIndependent u.span_eq.ge = u := by
    ext k : 1
    exact Basis.mk_apply _ _ _
  rw [hue] at hdet
  exact DFunLike.congr_fun hdet x

private theorem natAbs_bound92 {z : ℤ} {k : ℕ} (hz : |z| ≤ 2^k) :
    z.natAbs ≤ 2^k := by
  have h' : (z.natAbs : ℤ) ≤ 2^k := by rwa [Int.natCast_natAbs]
  exact_mod_cast h'

/-- Quotient coordinates with one integer denominator under the §5 budget. -/
theorem cramer92
    (hd : Fintype.card A ≤ D) (hc : 3*(c+1) ≤ h)
    (b : Basis (Fin d) ℚ ((A → ℚ) ⧸ span ℚ (relations h ev)))
    (axis : Fin d → A)
    (hb : ∀ i, b i = (span ℚ (relations h ev)).mkQ (Pi.single (axis i) 1))
    (x : A → ℚ)
    (hx : ∀ i, ∃ z : ℤ, (2 : ℚ)^c * x i = (z : ℚ) ∧ |z| ≤ 2^(2*c+1)) :
    ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^(heightBudget D h) ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^(heightBudget D h)) ∧
      ∀ j, (q : ℚ) * b.repr ((span ℚ (relations h ev)).mkQ x) j = (z j : ℚ) := by
  obtain ⟨u, hu, hu'⟩ := lift_basis92 b axis hb
  have hx' : Small h ((2 : ℚ)^c • x) := by
    intro i
    obtain ⟨z, hz, hle⟩ := hx i
    exact ⟨z, hz, hle.trans (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega))⟩
  obtain ⟨q, hq, hqle, hcoord⟩ := cramer_free92 u hu _ hx'
  choose z hzle hz using hcoord
  choose t ht using hu'
  refine ⟨q * 2^c, mul_ne_zero hq (by positivity), natAbs_bound92 ?_, z ∘ t, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2^c)]
    exact (mul_le_mul_of_nonneg_right hqle (by positivity)).trans (budget_det92 hd hc)
  · intro j
    exact natAbs_bound92 ((hzle (t j)).trans ((le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := c))).trans
      (budget_det92 hd hc)))
  · intro j
    simp only [Function.comp_apply, ← hz, ht, map_smul, Finsupp.smul_apply, smul_eq_mul,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat, mul_assoc]

/-- A unit axis also satisfies the raw coefficient hypothesis, including c = 0. -/
theorem cramer_axis92
    (hd : Fintype.card A ≤ D) (hc : 3*(c+1) ≤ h)
    (b : Basis (Fin d) ℚ ((A → ℚ) ⧸ span ℚ (relations h ev)))
    (axis : Fin d → A)
    (hb : ∀ i, b i = (span ℚ (relations h ev)).mkQ (Pi.single (axis i) 1))
    (a : A) :
    ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^(heightBudget D h) ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^(heightBudget D h)) ∧
      ∀ j, (q : ℚ) * b.repr ((span ℚ (relations h ev)).mkQ (Pi.single a 1)) j = (z j : ℚ) := by
  apply cramer92 hd hc b axis hb
  intro i
  rw [Pi.single_apply]
  split
  · refine ⟨2^c, by simp, ?_⟩
    rw [abs_of_pos (by positivity : (0 : ℤ) < 2^c)]
    exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
  · exact ⟨0, by simp, by simp⟩

#print axioms cramer92
#print axioms cramer_axis92
end End92

