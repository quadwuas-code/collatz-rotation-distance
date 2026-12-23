import V13Log
import V13Places
import V06Point

/-! The normalized product in the exact type required by rationalST_of_effective. -/
open Finset NumberField Height Module RotationV13 Real
namespace End92

theorem product92 {a e t d n : ℕ} [NeZero d]
    (lo hi : Fin d → ℕ) (di L E C : Fin n → ℕ)
    (owner : ℕ → Fin n) (label : Fin d → Option (Fin n)) (X Y : Fin d → ℕ)
    (rows : Fin d → Fin d → ℚ)
    (ha : 0 < a) (he : 0 < e) (ht : 0 < t)
    (hlo : ∀ j, lo j ≤ 32 * a) (hhi : ∀ j, hi j ≤ 32 * a)
    (hfib : ∀ i, ((range (32 * a)).filter fun u => owner u = i).card = L i)
    (hgain : ∀ u ∈ range (32 * a), 98 * e + 100 * di (owner u) +
      100 * countAbove lo u ≤ 100 * countAbove hi u)
    (hdi : ∀ i, di i ≤ e)
    (hz : (univ.filter fun j => label j = none).card ≤ 2 * e)
    (hd : ∀ i, (univ.filter fun j => label j = some i).card = di i)
    (hex : ∑ i, E i ≤ 32 * a)
    (hcpos : ∀ i, 0 < C i) (hcost : ∀ i, C i ≤ 3^(L i) * 2^(E i))
    (hx : ∀ j, 0 < X j) (hy : ∀ j, 0 < Y j)
    (haxis : ∀ j, ∃ m z : ℕ, X j = 2^m * z ∧
      z ≤ (match label j with | none => 2^(5*a) | some i => C i) * 3 ^ lo j)
    (hthree : ∀ j, 3^(hi j) ∣ Y j)
    (hmax : ∀ j, X j ≤ 2^(t*a))
    (hrow : ∀ i, rows i ⬝ᵥ (fun j => (X j : ℚ)) = (Y i : ℚ)) :
    ∀ v₂ v₃ : FinitePlace ℚ, v₂ (2 : ℚ) * 2 = 1 → v₃ (3 : ℚ) * 3 = 1 →
      (∏ i, Rat.infinitePlace (X i : ℚ) / ⨆ j, Rat.infinitePlace (X j : ℚ)) *
      ((∏ i, v₂ (X i : ℚ) / ⨆ j, v₂ (X j : ℚ)) *
      (∏ i, v₃ (rows i ⬝ᵥ (fun j => (X j : ℚ))) / ⨆ j, v₃ (X j : ℚ))) ≤
        mulHeight (fun j => (X j : ℚ)) ^ (-(d + 1 / (t:ℝ)) : ℝ) := by
  intro v₂ v₃ h₂ h₃
  rw [v13_place_product X Y rows hrow v₂ v₃ h₂ h₃,
    show (-(d + 1 / (t:ℝ)) : ℝ) = -(d : ℝ) - 1 / (t:ℝ) by ring]
  have hs := log_product92 lo hi di L E C owner label X Y ha he hlo hhi hfib hgain
    hdi hz hd hex hcpos hcost hx hy haxis hthree
  have hg := pointGcdPos92 X hx
  have hS : 0 < (↑(univ.sup X) : ℝ) := by
    exact_mod_cast (hx 0).trans_le (Finset.le_sup (f := X) (mem_univ 0))
  have hH : 0 < mulHeight (fun i => (X i : ℚ)) := by
    rw [pointHeight92 X hx]
    positivity
  have hu := logb_le_logb_of_le (b := 2) (by norm_num) hH (pointHeightUpper92 X hx hmax)
  rw [logb_pow, logb_self_eq_one (by norm_num), mul_one, Nat.cast_mul] at hu
  have hm := integral_maxima X (↑(univ.sup X) : ℝ)
    (⨆ i, pn 2 (X i)) (⨆ i, pn 3 (X i)) hg hS.le
    (fun j => Finite.le_ciSup (fun i => pn 2 (X i)) j)
    (fun j => Finite.le_ciSup (fun i => pn 3 (X i)) j)
  refine RotationV13.normalize a e d t _ _ _ he ht ?_ hH
    ((pointHeight92 X hx).le.trans hm) hu hs
  exact prod_pos fun j _ => mul_pos
    (mul_pos (Nat.cast_pos.mpr (hx j)) (pn_pos 2 _ (hx j))) (pn_pos 3 _ (hy j))

end End92
