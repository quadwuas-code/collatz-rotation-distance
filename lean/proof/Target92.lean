import Ordinary92

/-!
The ordinary orbit uses the original Collatz functions. The cyclic fee word starts
at the first odd state, including the initial state if it is odd. The compression
proof identifies its period and total number of steps by counting the odd inputs
of actual ordinary iterates. Neither least period of the fee word nor a lower
bound on its rotation distance is taken as a hypothesis.
-/

namespace End92

open Collatz

/-- Number of odd inputs among the first k ordinary steps. -/
def oddCount (n k : ℕ) : ℕ :=
  ((Finset.range k).filter fun t => iterate t n % 2 = 1).card

/-- On a positive input, return the number of halvings and the resulting odd state. -/
def strip (n : ℕ) : ℕ × ℕ :=
  if h : 0 < n ∧ n % 2 = 0 then
    let p := strip (n / 2)
    (p.1 + 1, p.2)
  else (0, n)
termination_by n
decreasing_by omega

/-- Successive odd inputs, starting at the first odd state reached from n. -/
def oddInput (n : ℕ) : ℕ → ℕ
  | 0 => (strip n).2
  | i+1 => (strip (3 * oddInput n i + 1)).2

/-- Number of consecutive divisions following the i-th odd input, indexed from 0. -/
def fee (n i : ℕ) : ℕ := (strip (3 * oddInput n i + 1)).1

/-- The ordinary-cycle assertion. The shift is proper, so even the standard
cycle is harmless. There is no existence claim for such a shift. -/
def Target92 : Prop :=
  ∀ (n k j s : ℕ), 0 < n → 0 < k → iterate k n = n →
    (∀ t, 0 < t → t < k → iterate t n ≠ n) →
    0 < j → j < oddCount n k → 1 ≤ s →
    ((Finset.range (oddCount n k)).filter fun i =>
      fee n i ≠ fee n ((i+j) % oddCount n k)).card ≤ s →
    oddCount n k ≤ 2 ^ (2 ^ (2 ^ (92*s)))

theorem strip_spec {n : ℕ} (hn : 0 < n) :
    2 ^ (strip n).1 * (strip n).2 = n ∧ (strip n).2 % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [strip]
    split
    · obtain ⟨he, ho⟩ := ih (n / 2) (by omega) (by omega)
      refine ⟨?_, ho⟩
      change 2 ^ ((strip (n / 2)).1 + 1) * (strip (n / 2)).2 = n
      rw [pow_succ, Nat.mul_right_comm, he]
      omega
    · simp only [pow_zero, one_mul, true_and]
      omega

private theorem run_add (r t n : ℕ) :
    iterate (r+t) n = iterate t (iterate r n) := by
  induction r generalizing n with
  | zero => simp [iterate]
  | succ r ih => rw [Nat.succ_add, iterate, iterate]; exact ih (step n)

private theorem count_add (n r t : ℕ) :
    oddCount n (r+t) = oddCount n r + oddCount (iterate r n) t := by
  simp only [oddCount, Finset.card_filter, Finset.sum_range_add, run_add]

private theorem count_mono (n : ℕ) {r t : ℕ} (le : r ≤ t) :
    oddCount n r ≤ oddCount n t := by
  have h := count_add n r (t-r)
  rw [Nat.add_sub_of_le le] at h
  omega

private theorem count_strict {n r t : ℕ} (lt : r < t)
    (odd : iterate r n % 2 = 1) : oddCount n r < oddCount n t := by
  have h := count_mono n (show r+1 ≤ t from lt)
  rw [count_add, show oddCount (iterate r n) 1 = 1 by
    simp [oddCount, Finset.card_filter, iterate, odd]] at h
  exact h

private theorem halving_run (d z : ℕ) :
    iterate d (2^d*z) = z ∧ oddCount (2^d*z) d = 0 := by
  induction d with
  | zero => simp [iterate, oddCount]
  | succ d ih =>
    have pair : 2^(d+1)*z = 2*(2^d*z) := by rw [pow_succ]; ring
    rw [pair, Nat.add_comm d 1, run_add, count_add]
    simpa [iterate, step, oddCount] using ih

theorem oddInput_odd {n : ℕ} (hn : 0 < n) (i : ℕ) :
    oddInput n i % 2 = 1 := by
  cases i with
  | zero => exact (strip_spec hn).2
  | succ i => exact (strip_spec (show 0 < 3 * oddInput n i + 1 by omega)).2

theorem fee_step (n i : ℕ) :
    2 ^ fee n i * oddInput n (i+1) = 3 * oddInput n i + 1 :=
  (strip_spec (show 0 < 3 * oddInput n i + 1 by omega)).1

theorem fee_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < fee n i := by
  by_contra! h
  have h0 := fee_step n i
  rw [show fee n i = 0 by omega, pow_zero, one_mul] at h0
  have := oddInput_odd hn i
  have := oddInput_odd hn (i+1)
  omega

private theorem one_hop {n : ℕ} (hn : 0 < n) (i : ℕ) :
    iterate (1 + fee n i) (oddInput n i) = oddInput n (i+1) ∧
    oddCount (oddInput n i) (1 + fee n i) = 1 := by
  have odd := oddInput_odd hn i
  have h1 : iterate 1 (oddInput n i) = 3 * oddInput n i + 1 := by
    simp [iterate, step, odd]
  have hc : oddCount (oddInput n i) 1 = 1 := by
    simp [oddCount, Finset.card_filter, iterate, odd]
  rw [run_add, count_add, hc, h1, ← fee_step n i]
  simpa only [Nat.add_eq_left] using halving_run (fee n i) (oddInput n (i+1))

/-- Exact ordinary clock for j consecutive odd moves from odd position i. -/
def clock (n i j : ℕ) : ℕ := j + ∑ r ∈ Finset.range j, fee n (i+r)

theorem clock_spec {n : ℕ} (hn : 0 < n) (i j : ℕ) :
    iterate (clock n i j) (oddInput n i) = oddInput n (i+j) ∧
    oddCount (oddInput n i) (clock n i j) = j := by
  induction j with
  | zero => simp [clock, iterate, oddCount]
  | succ j ih =>
    have hc : clock n i (j+1) = clock n i j + (1 + fee n (i+j)) := by
      simp only [clock, Finset.sum_range_succ]
      omega
    have hh := one_hop hn (i+j)
    rw [hc, run_add, count_add, ih.1, ih.2, hh.1, hh.2, Nat.add_assoc]
    exact ⟨rfl, rfl⟩

end End92

namespace End92

open Collatz

private theorem phase {n : ℕ} (hn : 0 < n) (i : ℕ) :
    ∃ r, iterate r n = oddInput n i := by
  have h := (halving_run (strip n).1 (strip n).2).1
  rw [(strip_spec hn).1] at h
  change iterate (strip n).1 n = oddInput n 0 at h
  refine ⟨(strip n).1 + clock n 0 i, ?_⟩
  rw [run_add, h, (clock_spec hn 0 i).1, Nat.zero_add]

private theorem at_phase {n k : ℕ} (ret : iterate k n = n) (r : ℕ) :
    iterate k (iterate r n) = iterate r n ∧
    oddCount (iterate r n) k = oddCount n k := by
  constructor
  · rw [← run_add, Nat.add_comm, run_add, ret]
  · have he := count_add n r k
    rw [Nat.add_comm r k, count_add n k r, ret] at he
    omega

private theorem least_at_phase {n k : ℕ} (hk : 0 < k) (ret : iterate k n = n)
    (least : ∀ t, 0 < t → t < k → iterate t n ≠ n) (r : ℕ)
    (t : ℕ) (ht : 0 < t) (small : t < k) :
    iterate t (iterate r n) ≠ iterate r n := by
  intro h
  have hr : iterate (r*k) n = n := by
    clear h
    induction r with
    | zero => simp [iterate]
    | succ r ih => rw [Nat.succ_mul, run_add, ih, ret]
  have back : iterate (r*k-r) (iterate r n) = n := by
    rw [← run_add, Nat.add_sub_of_le (Nat.le_mul_of_pos_right r hk), hr]
  have he := (at_phase h (r*k-r)).1
  rw [back] at he
  exact least t ht small he

/-- The compressed clock reaches the next full ordinary period exactly. -/
theorem clock_turn {n k : ℕ} (hn : 0 < n) (ret : iterate k n = n) (i : ℕ) :
    clock n i (oddCount n k) = k := by
  obtain ⟨r, hr⟩ := phase hn i
  obtain ⟨he, hc⟩ := at_phase ret r
  rw [hr] at he hc
  obtain ⟨he', hc'⟩ := clock_spec hn i (oddCount n k)
  rcases lt_trichotomy (clock n i (oddCount n k)) k with lt | eq | gt
  · have odd := oddInput_odd hn (i + oddCount n k)
    rw [← he'] at odd
    have := count_strict lt odd
    omega
  · exact eq
  · have odd : iterate k (oddInput n i) % 2 = 1 := by
      rw [he]
      exact oddInput_odd hn i
    have := count_strict gt odd
    omega

theorem ordinary_periodic {n k : ℕ} (hn : 0 < n) (ret : iterate k n = n) (i : ℕ) :
    oddInput n (i + oddCount n k) = oddInput n i := by
  obtain ⟨r, hr⟩ := phase hn i
  rw [← (clock_spec hn i (oddCount n k)).1, clock_turn hn ret, ← hr]
  exact (at_phase ret r).1

theorem ordinary_distinct {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (ret : iterate k n = n)
    (least : ∀ t, 0 < t → t < k → iterate t n ≠ n)
    (i j : ℕ) (hj : 0 < j) (small : j < oddCount n k) :
    oddInput n i ≠ oddInput n (i+j) := by
  obtain ⟨r, hr⟩ := phase hn i
  have hc := (at_phase ret r).2
  rw [hr] at hc
  obtain ⟨he', hc'⟩ := clock_spec hn i j
  have hsmall : clock n i j < k := by
    by_contra! h
    have := count_mono (oddInput n i) h
    omega
  have hp : 0 < clock n i j := by unfold clock; omega
  have bad := least_at_phase hk ret least r (clock n i j) hp hsmall
  rw [hr, he'] at bad
  exact Ne.symm bad

theorem ordinary_fee_mod {n k : ℕ} (hn : 0 < n) (ret : iterate k n = n) (i : ℕ) :
    fee n (i % oddCount n k) = fee n i := by
  have hm (m : ℕ) : oddInput n (i % oddCount n k + oddCount n k * m) =
      oddInput n (i % oddCount n k) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, ordinary_periodic hn ret, ih]
  have he := hm (i / oddCount n k)
  rw [Nat.mod_add_div] at he
  unfold fee
  rw [he]

/-- Every least positive cycle gives an exact realized word. The input count,
the entire fee sequence and the ordinary return time are preserved. -/
theorem compress {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (ret : iterate k n = n)
    (least : ∀ t, 0 < t → t < k → iterate t n ≠ n) :
    ∃ w : Word (oddCount n k), w.X = oddInput n ∧ w.e = fee n ∧
      oddCount n k + w.b = k := by
  refine ⟨⟨oddInput n, fee n, ?_, fee_pos hn, ordinary_periodic hn ret, ?_,
    fee_step n, ordinary_distinct hn hk ret least⟩, rfl, rfl, ?_⟩
  · intro i
    have := oddInput_odd hn i
    omega
  · intro i
    unfold fee
    rw [ordinary_periodic hn ret]
  · change oddCount n k + (∑ i ∈ Finset.range (oddCount n k), fee n i) = k
    simpa only [clock, Nat.zero_add] using clock_turn hn ret 0

theorem target92_of_word
    (h : ∀ (a : ℕ) (w : Word a) (j s : ℕ), 0 < j → j < a → 1 ≤ s →
      w.distance j ≤ s → a ≤ 2 ^ (2 ^ (2 ^ (92*s)))) : Target92 := by
  intro n k j s hn hk ret least hj small hs distance
  obtain ⟨w, _, he, _⟩ := compress hn hk ret least
  apply h (oddCount n k) w j s hj small hs
  unfold Word.distance
  rw [he]
  simpa only [ordinary_fee_mod hn ret] using distance

end End92
