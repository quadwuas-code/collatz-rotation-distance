import V02Affine
import V16Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace End92.Affine

open Finset

theorem fee_eq (e : ℕ → ℕ) (he : ∀ i, 0 < e i) (p k : ℕ) :
    fee e p k = k + excess e p k := by
  induction k with
  | zero => simp [fee, excess]
  | succ k ih =>
    unfold fee excess at *
    rw [sum_range_succ, sum_range_succ, ih]
    have h := he (p+k)
    omega

theorem fee_split (e : ℕ → ℕ) (p k : ℕ) :
    (∑ d ∈ range (p+k), e d) = (∑ d ∈ range p, e d) + fee e p k := by
  exact sum_range_add e _ _

theorem excess_mono (e : ℕ → ℕ) (p : ℕ) {k l : ℕ} (h : k ≤ l) :
    excess e p k ≤ excess e p l := by
  exact sum_le_sum_of_subset (range_mono h)

theorem offset_bound_aux (e : ℕ → ℕ) (p k E : ℕ)
    (h : ∀ m < k, fee e p m ≤ m + E) :
    offset e p k + 2 ^ k * 2 ^ E ≤ 3 ^ k * 2 ^ E := by
  induction k with
  | zero => simp [offset]
  | succ k ih =>
    have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (h k (by omega))
    rw [pow_add] at h1
    have h2 := ih (fun m hm => h m (by omega))
    rw [offset, pow_succ, pow_succ]
    calc
      _ ≤ 3 * offset e p k + 2 ^ k * 2 ^ E + 2 ^ k * 2 * 2 ^ E :=
        Nat.add_le_add_right (Nat.add_le_add_left h1 _) _
      _ = 3 * (offset e p k + 2 ^ k * 2 ^ E) := by ring
      _ ≤ 3 * (3 ^ k * 2 ^ E) := Nat.mul_le_mul_left 3 h2
      _ = _ := by ring

theorem offset_bound (e : ℕ → ℕ) (he : ∀ i, 0 < e i) (p k : ℕ) :
    offset e p k ≤ 3 ^ k * 2 ^ excess e p (k-1) := by
  refine le_trans (Nat.le_add_right _ _) (offset_bound_aux _ _ _ _ ?_)
  intro m hm
  rw [fee_eq _ he]
  exact Nat.add_le_add_left (excess_mono _ _ (by omega)) _

theorem state_bound (x e : ℕ → ℕ) (he : ∀ i, 0 < e i)
    (step : ∀ i, 2 ^ e i * x (i+1) = 3*x i + 1)
    (p a : ℕ) (ha : 0 < a) (close : x (p+a) = x p)
    (hb : fee e p a ≤ 2*a) : x p ≤ 2 ^ (5*a) := by
  have eq := compose x e step p a
  rw [close] at eq
  have pos := offset_pos e p a ha
  have hlt : 3 ^ a < 2 ^ fee e p a := by
    by_contra! h
    have := Nat.mul_le_mul_right (x p) h
    omega
  have hx : x p ≤ offset e p a := by
    have h := Nat.mul_le_mul_right (x p) (Nat.succ_le_of_lt hlt)
    rw [Nat.succ_mul] at h
    omega
  have hex : excess e p (a-1) ≤ a := by
    have := excess_mono e p (Nat.sub_le a 1)
    rw [fee_eq _ he] at hb
    omega
  calc
    _ ≤ offset e p a := hx
    _ ≤ 3 ^ a * 2 ^ excess e p (a-1) := offset_bound e he p a
    _ ≤ (2 ^ 2) ^ a * 2 ^ a := Nat.mul_le_mul
        (Nat.pow_le_pow_left (by decide) a) (Nat.pow_le_pow_right (by decide) hex)
    _ = 2 ^ (2*a+a) := by rw [pow_add, pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

end End92.Affine
