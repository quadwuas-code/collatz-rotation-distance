import V16Defs
import V16Mark
import V01Distance

/-! Starting just after a discrepancy, enumerate the endpoints of the
    common-offset blocks over 32 turns. No coprimality assumption is used. -/
namespace End92
open Finset

namespace Word
variable {a j : ℕ} (w : Word a)

def mismatch (j i : ℕ) := if w.e i ≠ w.e (i+j) then 1 else 0

theorem mismatch_per (j i : ℕ) : w.mismatch j (i+a) = w.mismatch j i := by
  unfold mismatch
  rw [show i+a+j=i+j+a by omega, w.fee_periodic, w.fee_periodic]

theorem mismatch_count (j p : ℕ) :
    (∑ i ∈ range a, w.mismatch j (p+i)) = w.distance j := by
  rw [sum_cycle_window (w.mismatch_per j), distance, card_filter]
  rfl

def marks (q : ℕ) (hq : q < a) (hneq : w.e q ≠ w.e (q+j)) : Marks a (w.distance j) where
  ha := by omega
  hd := by
    apply card_pos.mpr
    exact ⟨q, mem_filter.mpr ⟨mem_range.mpr hq, hneq⟩⟩
  signal i := w.mismatch j (q+1+i)
  bit i := by unfold mismatch; split <;> omega
  window p := by
    simp only [← Nat.add_assoc]
    exact w.mismatch_count j (q+1+p)
  terminal := by
    rw [show q+1+(a-1) = q+a by omega, w.mismatch_per]
    exact ite_eq_left hneq

def startAt (j p : ℕ) (r : Bool) := if r then p+j else p

theorem fee_window (j p : ℕ) (r : Bool) (l : ℕ) :
    (∑ i ∈ range a, w.e (startAt j p r + (l+i))) = w.b := by
  simp only [← Nat.add_assoc]
  exact w.window _

noncomputable def cutPath (hj : 0 < j) (hja : j < a)
    (q : ℕ) (hq : q < a) (hneq : w.e q ≠ w.e (q+j)) :
    Cuts a w.b (32*w.distance j) where
  x r i := w.X (startAt j (q+1) r + i)
  e r i := w.e (startAt j (q+1) r + i)
  pos := (w.marks q hq hneq).cut
  pos0 := (w.marks q hq hneq).cut_zero
  posLast := (w.marks q hq hneq).cut_last
  increasing i _ := (w.marks q hq hneq).cut_incr i
  common i _ k hlo hhi := by
    have h := (w.marks q hq hneq).cut_pre hlo hhi
    change w.mismatch j (q+1+k) = 0 at h
    change w.e (q+1+k) = w.e (q+1+j+k)
    rw [show q+1+j+k=q+1+k+j by omega]
    by_contra bad
    rw [mismatch, ite_eq_left bad] at h
    omega
  posX _ _ := w.pos _
  posE _ _ := w.fee_pos _
  step r i := by rw [← Nat.add_assoc]; exact w.step _
  distinct i := by
    change w.X (q+1+i) ≠ w.X (q+1+j+i)
    rw [show q+1+j+i=q+1+i+j by omega]
    exact w.distinct _ j hj hja
  total r := by
    have h := sum_cycle_mul (f := fun i => w.e (startAt j (q+1) r + i))
      (w.fee_window j (q+1) r) 32 0
    simpa only [Nat.zero_add, sum_range_zero] using h
  closed r := by rw [← Nat.add_assoc, w.periodic]
  tail r := w.fee_window j (q+1) r _

theorem repeated (p c : ℕ) : w.X (p+c*a) = w.X p := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, w.periodic, ih]

end Word


/-- The two first-turn prefix lists omit exactly the index zero.
    Equal prefix values across paths may reduce the size of their union. -/
theorem Marks.prefixes {a b d s : ℕ} (z : Marks a d) (hds : d ≤ s)
    (f : Bool → ℕ → ℕ) (window : ∀ r p, (∑ i ∈ range a, f r (p+i)) = b) :
    ∃ U : Finset ℕ, U.card + 2 ≤ 2*s ∧
      ∀ (i : Fin (32*d)) (r : Bool), ∃ k x : ℕ, k ≤ 31 ∧ (x = 0 ∨ x ∈ U) ∧
      (∑ l ∈ range (z.cut i.val), f r l) = k*b + x := by
  let F (r : Bool) (i : ℕ) := ∑ l ∈ range (z.cut i), f r l
  let U (r : Bool) := (range (d-1)).image (fun i => F r (i+1))
  have hc (r : Bool) : (U r).card ≤ d-1 := by
    exact card_image_le.trans (le_of_eq (card_range _))
  refine ⟨U false ∪ U true, ?_, ?_⟩
  · have h := card_union_le (U false) (U true)
    have hf := hc false
    have ht := hc true
    have hp := z.hd
    omega
  · intro i r
    refine ⟨i.val / d, F r (i.val % d), ?_, ?_, ?_⟩
    · have h := (Nat.div_lt_iff_lt_mul z.hd).mpr i.isLt
      omega
    · by_cases h : i.val % d = 0
      · left
        simp [F, h, z.cut_zero]
      · right
        have hm : F r (i.val % d) ∈ U r := by
          apply mem_image.mpr
          refine ⟨i.val % d - 1, mem_range.mpr ?_, ?_⟩
          · have := Nat.mod_lt i.val z.hd
            omega
          · rw [Nat.sub_add_cancel (by omega : 1 ≤ i.val % d)]
        cases r with
        | false => exact mem_union.mpr (Or.inl hm)
        | true => exact mem_union.mpr (Or.inr hm)
    · rw [z.decomp i.val, sum_cycle_mul (window r), Nat.add_comm]



/-- Synchronized partition into exactly 32 times the actual number of
    discrepancies. The prefix representation depends only on the first turn. -/
theorem cuts_of_word {a j s : ℕ} (w : Word a) (hj : 0 < j) (hja : j < a)
    (hd : w.distance j ≤ s) :
    ∃ (n : ℕ) (c : Cuts a w.b n) (U : Finset ℕ),
      0 < n ∧ n ≤ 32*s ∧ (∀ r, c.x r 0 = c.x r (32*a)) ∧ U.card + 2 ≤ 2*s ∧
      ∀ i r, ∃ k x : ℕ, k ≤ 31 ∧ (x = 0 ∨ x ∈ U) ∧ c.u i r = k*w.b + x := by
  have hp := w.distance_pos j hj hja
  obtain ⟨q, hq⟩ := card_pos.mp hp
  obtain ⟨hq, hneq⟩ := mem_filter.mp hq
  have hqa := mem_range.mp hq
  let c := w.cutPath hj hja q hqa hneq
  obtain ⟨U, hcard, hprefix⟩ := (w.marks q hqa hneq).prefixes hd c.e
    (b := w.b) (w.fee_window j (q+1))
  refine ⟨32*w.distance j, c, U, Nat.mul_pos (by decide) hp, Nat.mul_le_mul_left 32 hd,
    ?_, hcard, hprefix⟩
  intro r
  change w.X (Word.startAt j (q+1) r + 0) = w.X (Word.startAt j (q+1) r + 32*a)
  rw [Nat.add_zero, w.repeated]

end End92
