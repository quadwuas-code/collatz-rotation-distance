import Shifts92
import Generators92
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Order

noncomputable section
open Finset
namespace End92
abbrev Label (n : ℕ) := Bool ⊕ Fin n
abbrev Axis (n : ℕ) (S : Finset ℕ) := Label n × ↥S
abbrev Free (n : ℕ) (S : Finset ℕ) := Axis n S → ℚ

variable {a s n : ℕ} (P : Paths a s n)
def valLabel : Label n → ℕ
  | .inl r => P.Z r
  | .inr i => 3^(P.v i) * P.C i

def wtLabel : Label n → ℕ
  | .inl _ => 0
  | .inr i => P.v i

def tagLabel : Label n → Option (Fin n)
  | .inl _ => none
  | .inr i => some i

def keyLabel : Label n → ℕ
  | .inl _ => 0
  | .inr i => P.v i + 1

variable (S : Finset ℕ)

def valAxis (z : Axis n S) : ℕ := 2^z.2.val * valLabel P z.1

def ev92 : Free n S →ₗ[ℚ] ℚ where
  toFun x := ∑ z, x z * (valAxis P S z : ℚ)
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' q x := by simp [mul_sum, mul_assoc]

def ax92 (z : Axis n S) : Free n S := Pi.single z 1

@[simp] theorem ev_ax92 (z : Axis n S) :
    ev92 P S (ax92 S z) = (valAxis P S z : ℚ) := by
  simp [ev92, ax92, Pi.single_apply]

end End92
