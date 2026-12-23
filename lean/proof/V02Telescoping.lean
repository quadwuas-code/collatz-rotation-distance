import V02Cost
import Mathlib.Data.Fintype.Basic

/-! A natural-number telescope across an arbitrary suffix of the cut list. -/

open Finset

namespace End92

theorem cut_telescope {n : ℕ} (f : ℕ → ℕ) (w : Fin n → ℕ)
    (step : ∀ i : Fin n, f (i.val+1) = w i + f i.val) (k : ℕ) (hk : k ≤ n) :
    f n = (∑ i ∈ univ.filter (fun i : Fin n => k ≤ i.val), w i) + f k := by
  induction hk using Nat.decreasingInduction with
  | self =>
    have h : univ.filter (fun i : Fin n => n ≤ i.val) = ∅ := by
      ext i
      simp [Nat.not_le_of_lt i.isLt]
    rw [h, sum_empty, zero_add]
  | of_succ k hk ih =>
    let i : Fin n := ⟨k, hk⟩
    have h : univ.filter (fun j : Fin n => k ≤ j.val) =
        insert i (univ.filter (fun j : Fin n => k+1 ≤ j.val)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff, i]
      omega
    have hnot : i ∉ univ.filter (fun j : Fin n => k+1 ≤ j.val) := by simp [i]
    have hs : f (k+1) = w i + f k := step i
    rw [h, sum_insert hnot, ih, hs]
    omega

theorem cut_telescope_all {n : ℕ} (f : ℕ → ℕ) (w : Fin n → ℕ)
    (step : ∀ i : Fin n, f (i.val+1) = w i + f i.val) :
    f n = (∑ i, w i) + f 0 := by
  simpa using cut_telescope f w step 0 (Nat.zero_le n)

namespace Cuts

variable {a b n : ℕ} (c : Cuts a b n)

theorem cut_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : c.pos i ≤ c.pos j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact le_trans (ih (by omega)) (c.increasing k hj).le

theorem cut_max {i : ℕ} (hi : i ≤ n) : c.pos i ≤ 32*a :=
  (c.cut_mono hi le_rfl).trans_eq c.posLast

def v (i : Fin n) := 32*a - c.pos (i.val+1)

theorem v_add (i : Fin n) : c.v i + c.L i = 32*a - c.pos i.val := by
  have h : c.pos (i.val+1) ≤ 32*a := c.cut_max i.isLt
  have := c.pos_add i
  unfold v
  omega

theorem v_gap (i j : Fin n) (h : j < i) : c.v i + c.L i ≤ c.v j := by
  rw [c.v_add]
  exact Nat.sub_le_sub_left (c.cut_mono (Nat.succ_le_of_lt h) i.isLt.le) _

theorem length_sum : ∑ i, c.L i = 32*a := by
  have h := cut_telescope_all c.pos c.L (fun i => (c.pos_add i).trans (Nat.add_comm _ _))
  rw [c.posLast, c.pos0, add_zero] at h
  exact h.symm

theorem u_le (i : Fin n) (r : Bool) : c.u i r ≤ 32*b := by
  rw [← c.total r]
  exact sum_le_sum_of_subset (range_mono (c.cut_max i.isLt.le))

end Cuts
end End92

