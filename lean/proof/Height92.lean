import V06Point
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The first basis supplies the point, and coordinates of the second supply
the finite-place frame. Two bounded-coordinate forms whose evaluations
have ratio 2^a lower-bound the projective height, even if the point has
a large gcd.
-/

open Height Module Finset
namespace End92

variable {V : Type*} [AddCommGroup V] [Module ℚ V] {d : ℕ}

theorem basisRowsLI92 (b c : Basis (Fin d) ℚ V) :
    LinearIndependent ℚ (fun i j => b.repr (c i) j) :=
  c.linearIndependent.map' b.equivFun.toLinearMap b.equivFun.ker

theorem basisEval92 (b : Basis (Fin d) ℚ V) (eval : V →ₗ[ℚ] ℚ)
    (X : Fin d → ℕ) (hX : ∀ i, eval (b i) = (X i : ℚ)) (y : V) :
    (fun j => b.repr y j) ⬝ᵥ (fun i => (X i : ℚ)) = eval y := by
  have h := congrArg eval (b.sum_repr y)
  simpa only [map_sum, map_smul, hX, smul_eq_mul, dotProduct] using h

/-- Clear a coordinate row against an integral point whose common factor is g. -/
private theorem clearPointRow92 {J g : ℕ} (b : Basis (Fin d) ℚ V) (eval : V →ₗ[ℚ] ℚ)
    (X Y : Fin d → ℕ) (hX : ∀ i, eval (b i) = (X i : ℚ))
    (hy : ∀ i, X i = g * Y i) (y : V)
    (h : ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^J ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^J) ∧ ∀ j, (q : ℚ) * b.repr y j = (z j : ℚ)) :
    ∃ q n : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^J ∧ n.natAbs ≤ d * (2^J * univ.sup Y) ∧
      (q : ℚ) * eval y = (g : ℚ) * n := by
  obtain ⟨q, hq, hqb, z, hz, he⟩ := h
  refine ⟨q, ∑ i, z i * (Y i : ℤ), hq, hqb, ?_, ?_⟩
  · apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin d, 2^J * univ.sup Y := by
        apply Finset.sum_le_sum
        intro i _
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul (hz i) (Finset.le_sup (mem_univ i))
      _ = _ := by simp
  · rw [← basisEval92 b eval X hX y, dotProduct, Finset.mul_sum, Int.cast_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, he, hy, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    ring

private theorem ratioEstimate92 {a g d J M : ℕ} {x₀ x₁ : ℚ} {q₀ q₁ n₀ n₁ : ℤ}
    (hg : 0 < g) (hn : x₀ ≠ 0) (hr : x₁ = (2:ℚ)^a * x₀)
    (hq₀ : q₀ ≠ 0) (hq₁ : q₁ ≠ 0)
    (he₀ : (q₀ : ℚ) * x₀ = (g : ℚ) * n₀)
    (he₁ : (q₁ : ℚ) * x₁ = (g : ℚ) * n₁)
    (hb₀ : q₀.natAbs ≤ 2^J) (hb₁ : n₁.natAbs ≤ d * (2^J * M)) :
    2^a ≤ 2^(2*J) * d * M := by
  have hg' : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg.ne'
  have hn₀ : n₀ ≠ 0 := by
    intro h
    apply mul_ne_zero (Int.cast_ne_zero.mpr hq₀) hn
    rw [he₀, h, Int.cast_zero, mul_zero]
  have he : (2 : ℤ)^a * (q₁ * n₀) = q₀ * n₁ := by
    have e : (2 : ℚ)^a * ((q₁ : ℚ) * n₀) = (q₀ : ℚ) * n₁ := by
      apply mul_left_cancel₀ hg'
      calc
        _ = (2 : ℚ)^a * q₁ * ((g : ℚ) * n₀) := by ring
        _ = (q₀ : ℚ) * ((q₁ : ℚ) * x₁) := by rw [← he₀, hr]; ring
        _ = _ := by rw [he₁]; ring
    exact_mod_cast e
  calc
    2^a ≤ 2^a * (q₁ * n₀).natAbs :=
      Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (mul_ne_zero hq₁ hn₀))
    _ = ((2 : ℤ)^a * (q₁ * n₀)).natAbs := by rw [Int.natAbs_mul ((2:ℤ)^a), Int.natAbs_pow]; rfl
    _ = q₀.natAbs * n₁.natAbs := by rw [he, Int.natAbs_mul]
    _ ≤ 2^J * (d * (2^J * M)) := Nat.mul_le_mul hb₀ hb₁
    _ = _ := by rw [two_mul, pow_add]; ring


private theorem logEstimate92 {a D J M : ℕ} (hd : d ≤ D)
    (ha : 2 * (2 * J + (Nat.log 2 D + 1) + 1) ≤ a)
    (h : 2^a ≤ 2^(2*J) * d * M) : (a:ℝ) / 4 ≤ Real.log (M : ℝ) := by
  let u := 2 * J + (Nat.log 2 D + 1)
  have hu : 2 * (u + 1) ≤ a := ha
  have hmd : d ≤ 2 ^ (Nat.log 2 D + 1) :=
    hd.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) D).le
  have hM : 2^(a - u) ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^u)
    rw [← pow_add, Nat.add_sub_of_le (by omega : u ≤ a)]
    unfold u
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmd))
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^(a-u))
    (by exact_mod_cast hM : (2:ℝ)^(a-u) ≤ M)
  rw [Real.log_pow] at hlog
  have hl : (1:ℝ)/2 ≤ Real.log 2 := by
    have htwo := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
    norm_num at htwo
    exact htwo
  have hc : (a:ℝ) ≤ 2 * (↑(a-u) : ℝ) := by exact_mod_cast (by omega : a ≤ 2*(a-u))
  linarith only [hc, hlog, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) (a-u))]

/-- A pair of bounded rows in dyadic ratio supplies the lower log height. -/
theorem pointHeightLower92 {a D J : ℕ} [NeZero d] (X : Fin d → ℕ)
    (hx : ∀ i, 0 < X i) (hd : d ≤ D)
    (ha : 2 * (2 * J + (Nat.log 2 D + 1) + 1) ≤ a)
    (b : Basis (Fin d) ℚ V) (eval : V →ₗ[ℚ] ℚ) (hX : ∀ i, eval (b i) = (X i : ℚ))
    (y₀ y₁ : V) (hn : eval y₀ ≠ 0) (hr : eval y₁ = (2:ℚ)^a * eval y₀)
    (h₀ : ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^J ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^J) ∧ ∀ j, (q : ℚ) * b.repr y₀ j = (z j : ℚ))
    (h₁ : ∃ q : ℤ, q ≠ 0 ∧ q.natAbs ≤ 2^J ∧ ∃ z : Fin d → ℤ,
      (∀ j, (z j).natAbs ≤ 2^J) ∧ ∀ j, (q : ℚ) * b.repr y₁ j = (z j : ℚ)) :
    (a : ℝ) / 4 ≤ Real.log (mulHeight (fun i => (X i : ℚ))) := by
  obtain ⟨Y, hY, h1⟩ := univ.extract_gcd X univ_nonempty
  have hy : ∀ i, X i = univ.gcd X * Y i := fun i => hY i (mem_univ i)
  rw [pointPrimitive92 X hx Y hy h1]
  obtain ⟨q₀, n₀, hq₀, hb₀, _, he₀⟩ := clearPointRow92 b eval X Y hX hy y₀ h₀
  obtain ⟨q₁, n₁, hq₁, _, hb₁, he₁⟩ := clearPointRow92 b eval X Y hX hy y₁ h₁
  exact logEstimate92 hd ha
    (ratioEstimate92 (pointGcdPos92 X hx) hn hr hq₀ hq₁ he₀ he₁ hb₀ hb₁)

end End92
