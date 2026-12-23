import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Find

/-! Enumerate cuts by first attainment of the number of marked positions.
    The last position of each period is marked, so every period ends at a cut. -/
namespace End92
open Finset

theorem sum_cycle_window {f : ℕ → ℕ} {a : ℕ} (periodic : ∀ i, f (i+a) = f i)
    (p : ℕ) : (∑ i ∈ range a, f (p+i)) = ∑ i ∈ range a, f i := by
  have h : (∑ i ∈ range (p+a), f i) = ∑ i ∈ range (a+p), f i :=
    by rw [Nat.add_comm p]
  rw [sum_range_add, sum_range_add] at h
  have h' : (∑ i ∈ range p, f (a+i)) = ∑ i ∈ range p, f i := by
    apply sum_congr rfl
    intro i _
    rw [Nat.add_comm, periodic]
  rw [h'] at h
  omega

theorem sum_cycle_mul {f : ℕ → ℕ} {a b : ℕ} (window : ∀ p, (∑ i ∈ range a, f (p+i)) = b)
    (c p : ℕ) : (∑ i ∈ range (p+c*a), f i) = (∑ i ∈ range p, f i) + c*b := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, sum_range_add, window, ih, Nat.succ_mul, Nat.add_assoc]

structure Marks (a d : ℕ) where
  ha : 0 < a
  hd : 0 < d
  signal : ℕ → ℕ
  bit : ∀ i, signal i ≤ 1
  window : ∀ p, (∑ i ∈ range a, signal (p+i)) = d
  terminal : signal (a-1) = 1

namespace Marks
variable {a d : ℕ} (z : Marks a d)

def count (k : ℕ) := ∑ i ∈ range k, z.signal i

theorem count_zero : z.count 0 = 0 := by simp [count]

theorem count_succ (k : ℕ) : z.count (k+1) = z.count k + z.signal k :=
  sum_range_succ z.signal k

theorem count_le {k l : ℕ} (h : k ≤ l) : z.count k ≤ z.count l := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold count
  rw [sum_range_add]
  exact Nat.le_add_right _ _

theorem count_add (k : ℕ) : z.count (k+a) = z.count k + d := by
  unfold count
  rw [sum_range_add, z.window]

theorem exists_count (i : ℕ) : ∃ k, i ≤ z.count k := by
  refine ⟨0+i*a, ?_⟩
  unfold count
  rw [sum_cycle_mul z.window, sum_range_zero, Nat.zero_add]
  exact Nat.le_mul_of_pos_right i z.hd

noncomputable def cut (i : ℕ) : ℕ := Nat.find (z.exists_count i)

theorem reached (i : ℕ) : i ≤ z.count (z.cut i) := Nat.find_spec (z.exists_count i)

theorem first {i k : ℕ} (h : i ≤ z.count k) : z.cut i ≤ k :=
  Nat.find_min' (z.exists_count i) h

theorem cut_zero : z.cut 0 = 0 := Nat.eq_zero_of_le_zero (z.first (Nat.zero_le _))

theorem cut_exact (i : ℕ) : z.count (z.cut i) = i := by
  have hi := z.reached i
  cases he : z.cut i with
  | zero =>
    rw [he, z.count_zero] at hi
    rw [z.count_zero]
    omega
  | succ k =>
    have h : z.count k < i := Nat.lt_of_not_ge (fun h => by have := z.first h; omega)
    rw [he] at hi
    rw [z.count_succ] at hi ⊢
    have := z.bit k
    omega

theorem cut_incr (i : ℕ) : z.cut i < z.cut (i+1) := by
  apply Nat.lt_of_not_ge
  intro bad
  have h := z.count_le bad
  rw [z.cut_exact, z.cut_exact] at h
  omega

theorem cut_pre {i k : ℕ} (hlo : z.cut i ≤ k) (hhi : k + 1 < z.cut (i+1)) :
    z.signal k = 0 := by
  by_contra bad
  have h := z.count_le hlo
  rw [z.cut_exact] at h
  have h' : i+1 ≤ z.count (k+1) := by rw [z.count_succ]; omega
  exact (Nat.not_le.mpr hhi) (z.first h')

theorem cut_add (i : ℕ) : z.cut (i+d) = z.cut i + a := by
  apply Nat.le_antisymm
  · apply z.first
    rw [z.count_add, z.cut_exact]
  · have hr := z.reached (i+d)
    have hlo : a ≤ z.cut (i+d) := by
      by_contra bad
      have h := z.count_le (show z.cut (i+d) ≤ a-1 by omega)
      have hh := z.count_succ (a-1)
      rw [Nat.sub_add_cancel z.ha, z.terminal] at hh
      have ht := z.count_add 0
      rw [z.count_zero, Nat.zero_add, Nat.zero_add] at ht
      omega
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hlo
    rw [Nat.add_comm a p] at hp
    rw [hp, z.count_add] at hr
    rw [hp]
    exact Nat.add_le_add_right (z.first (by omega : i ≤ z.count p)) a

theorem cut_mul (i c : ℕ) : z.cut (i+c*d) = z.cut i + c*a := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, z.cut_add, ih, Nat.succ_mul, Nat.add_assoc]

theorem cut_last : z.cut (32*d) = 32*a := by simpa [z.cut_zero] using z.cut_mul 0 32

theorem decomp (i : ℕ) : z.cut i = z.cut (i % d) + (i / d)*a := by
  have h := z.cut_mul (i % d) (i / d)
  rw [Nat.mul_comm (i / d) d, Nat.mod_add_div] at h
  exact h

end Marks
end End92


