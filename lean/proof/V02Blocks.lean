import V02Telescoping

/-! Exact affine identities at cut boundaries on the two synchronized paths. -/

open Finset

namespace End92.Cuts

open Affine

variable {a b n : ℕ} (c : Cuts a b n)

def E (i : Fin n) := excess (c.e false) (c.pos i.val) (c.L i - 1)
def C (i : Fin n) := offset (c.e false) (c.pos i.val) (c.L i)
def paid (r : Bool) (j : ℕ) := ∑ d ∈ range (c.pos j), c.e r d
def charge (i : Fin n) (r : Bool) := fee (c.e r) (c.pos i.val) (c.L i)

theorem paid_succ (r : Bool) (i : Fin n) :
    c.paid r (i.val+1) = c.u i r + c.charge i r := by
  rw [paid, c.pos_add i, fee_split]
  rfl

theorem paid_last (r : Bool) : c.paid r n = 32*b := by
  rw [paid, c.posLast, c.total]

theorem paid_zero (r : Bool) : c.paid r 0 = 0 := by simp [paid, c.pos0]

theorem charge_sum (r : Bool) : ∑ i, c.charge i r = 32*b := by
  have h := cut_telescope_all (c.paid r) (fun i => c.charge i r)
    (fun i => (c.paid_succ r i).trans (Nat.add_comm _ _))
  rw [c.paid_last, c.paid_zero, add_zero] at h
  exact h.symm

theorem E_sum (hb : b ≤ 2*a) : ∑ i, c.E i ≤ 32*a := by
  have h : (∑ i, (c.L i + c.E i)) ≤ ∑ i, c.charge i false := by
    apply sum_le_sum
    intro i _
    rw [charge, fee_eq _ (c.posE false)]
    exact Nat.add_le_add_left (excess_mono _ _ (Nat.sub_le _ _)) _
  rw [sum_add_distrib, c.length_sum, c.charge_sum] at h
  omega

theorem common_C (i : Fin n) (r : Bool) :
    offset (c.e r) (c.pos i.val) (c.L i) = c.C i := by
  cases r with
  | false => rfl
  | true =>
    exact offset_congr _ _ _ _ _ (fun m hm => (c.match_pre i m (by omega)).symm)

theorem block_step (i : Fin n) (r : Bool) :
    2 ^ c.charge i r * c.x r (c.pos (i.val+1)) =
      3 ^ c.L i * c.x r (c.pos i.val) + c.C i := by
  rw [charge, c.pos_add i, compose _ _ (c.step r), c.common_C]

def balance (r : Bool) (j : ℕ) :=
  2 ^ c.paid r j * 3 ^ (32*a - c.pos j) * c.x r (c.pos j)

def term (r : Bool) (i : Fin n) := 2 ^ c.u i r * (3 ^ c.v i * c.C i)

theorem balance_start (i : Fin n) (r : Bool) :
    c.balance r i.val =
      2 ^ c.u i r * 3 ^ (c.v i + c.L i) * c.x r (c.pos i.val) := by
  rw [c.v_add]
  rfl

theorem balance_succ (r : Bool) (i : Fin n) :
    c.balance r (i.val+1) = c.term r i + c.balance r i.val := by
  rw [c.balance_start, balance, c.paid_succ, pow_add]
  calc
    _ = 2 ^ c.u i r * 3 ^ c.v i *
        (2 ^ c.charge i r * c.x r (c.pos (i.val+1))) := by unfold v; ring
    _ = _ := by rw [c.block_step, pow_add, term]; ring

theorem balance_last (r : Bool) :
    c.balance r n = 2 ^ (32*b) * c.x r (32*a) := by
  simp [balance, c.paid_last, c.posLast]

theorem balance_zero (r : Bool) : c.balance r 0 = 3 ^ (32*a) * c.x r 0 := by
  simp [balance, c.paid_zero, c.pos0]

theorem identity_full (r : Bool) (h : c.x r 0 = c.x r (32*a)) :
    2 ^ (32*b) * c.x r (32*a) =
      (∑ i, 2 ^ c.u i r * (3 ^ c.v i * c.C i)) + 3 ^ (32*a) * c.x r (32*a) := by
  have eq := cut_telescope_all (c.balance r) (c.term r) (c.balance_succ r)
  rw [c.balance_last, c.balance_zero, h] at eq
  exact eq

theorem identity_tail (i : Fin n) (r : Bool) :
    2 ^ (32*b) * c.x r (32*a) =
      (∑ j ∈ univ.filter (i ≤ ·), 2 ^ c.u j r * (3 ^ c.v j * c.C j)) +
      2 ^ c.u i r * 3 ^ (c.v i + c.L i) * c.x r (c.pos i.val) := by
  have eq := cut_telescope (c.balance r) (c.term r) (c.balance_succ r) i.val i.isLt.le
  rw [c.balance_last, c.balance_start] at eq
  exact eq

theorem endpoint_le (ha : 0 < a) (hb : b ≤ 2*a) (r : Bool) :
    c.x r (32*a) ≤ 2 ^ (5*a) := by
  exact state_bound _ _ (c.posE r) (c.step r) _ _ ha (c.closed r) ((c.tail r).trans_le hb)

end End92.Cuts
