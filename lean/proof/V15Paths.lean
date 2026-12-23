import Core92
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring

/-!
Multiplication by the dyadic shift for a given block, simultaneously
for a full comparison and for its suffix. The subtraction is in ℚ.
-/

open Finset

namespace End92.Paths
variable {a s n : ℕ} (P : Paths a s n)

theorem scaled_cut (i : Fin n) (r : Bool) (m : ℕ) (J : Finset (Fin n)) (z : ℕ)
    (h : 2^(32*P.b) * P.Z r = (∑ j ∈ J, 2^(P.u j r) * (3^(P.v j)*P.C j)) + z) :
    (2:ℚ)^(m+(2*(32*P.b)-P.u i r)) * P.Z r +
      (∑ j ∈ J, -((2:ℚ)^(m+(32*P.b-P.u i r+P.u j r)) * (3^(P.v j)*P.C j))) =
      (2:ℚ)^(m+(32*P.b-P.u i r)) * z := by
  have hn :
      2^(m+(2*(32*P.b)-P.u i r)) * P.Z r =
        (∑ j ∈ J, 2^(m+(32*P.b-P.u i r+P.u j r)) * (3^(P.v j)*P.C j)) +
          2^(m+(32*P.b-P.u i r)) * z := by
    have hex : m+(2*(32*P.b)-P.u i r) = m+(32*P.b-P.u i r)+32*P.b := by
      have hu := P.umax i r
      omega
    rw [hex, Nat.pow_add, Nat.mul_assoc, h, Nat.mul_add, mul_sum]
    apply congrArg (· + 2^(m+(32*P.b-P.u i r)) * z)
    refine sum_congr rfl fun j _ => ?_
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_assoc]
  have hc := congrArg (Nat.cast : ℕ → ℚ) hn
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hc
  rw [sum_neg_distrib, hc]
  ring

theorem scaled_tail (i : Fin n) (r : Bool) (m : ℕ) :
    (2:ℚ)^(m+(2*(32*P.b)-P.u i r)) * P.Z r +
      (∑ j ∈ univ.filter (i ≤ ·),
        -((2:ℚ)^(m+(32*P.b-P.u i r+P.u j r)) * (3^(P.v j)*P.C j))) =
      (2:ℚ)^(m+32*P.b) * 3^(P.v i+P.L i) * P.X i r := by
  rw [P.scaled_cut i r m _ _ (P.tail i r)]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_assoc, Nat.sub_add_cancel (P.umax i r)]

end End92.Paths
