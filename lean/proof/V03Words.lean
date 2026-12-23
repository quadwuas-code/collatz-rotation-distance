import Mathlib.Data.Sym.Card
import Mathlib.Data.Finset.Sym
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Ring.Int.Defs

namespace End92.ShiftCount

open Finset

/-- A bounded-length signed expansion of an integer over a finite dictionary. -/
def Word (T : Finset ℤ) (k : ℕ) (x : ℤ) : Prop :=
  ∃ M : Multiset ℤ, (∀ y ∈ M, y ∈ T) ∧ M.card ≤ k ∧ M.sum = x

namespace Word

variable {T : Finset ℤ} {k l : ℕ} {x y : ℤ}

theorem mono (h : Word T k x) (hk : k ≤ l) : Word T l x := by
  obtain ⟨M, hM, hlen, hsum⟩ := h
  exact ⟨M, hM, hlen.trans hk, hsum⟩

theorem add (hx : Word T k x) (hy : Word T l y) : Word T (k + l) (x + y) := by
  obtain ⟨M, hM, hlen, hsum⟩ := hx
  obtain ⟨N, hN, hlen', hsum'⟩ := hy
  refine ⟨M+N, fun z hz => ?_, ?_, ?_⟩
  · exact (Multiset.mem_add.mp hz).elim (hM z) (hN z)
  · rw [Multiset.card_add]
    exact Nat.add_le_add hlen hlen'
  · rw [Multiset.sum_add, hsum, hsum']

theorem copies (k : ℕ) (hx : x ∈ T) : Word T k ((k : ℤ) * x) := by
  refine ⟨Multiset.replicate k x, fun z hz => ?_, ?_, ?_⟩
  · rwa [(Multiset.mem_replicate.mp hz).2]
  · simp
  · simp [Multiset.sum_replicate]

theorem one (hx : x ∈ T) : Word T 1 x := by
  simpa using copies 1 hx

theorem zero (T : Finset ℤ) (k : ℕ) : Word T k 0 :=
  ⟨0, by simp, by simp, by simp⟩

/-- Fill the unused positions with zeros to obtain a multiset of exactly k letters. -/
theorem padded (hT : 0 ∈ T) (h : Word T k x) :
    ∃ w ∈ T.sym k, w.val.sum = x := by
  obtain ⟨M, hM, hlen, hsum⟩ := h
  let N := M + Multiset.replicate (k - M.card) (0 : ℤ)
  have hN : N.card = k := by simp [N, Nat.add_sub_of_le hlen]
  refine ⟨⟨N, hN⟩, mem_sym_iff.mpr ?_, ?_⟩
  · intro y hy
    change y ∈ N at hy
    rcases Multiset.mem_add.mp hy with hy|hy
    · exact hM y hy
    · rwa [(Multiset.mem_replicate.mp hy).2]
  · change N.sum = x
    simp [N, Multiset.sum_add, Multiset.sum_replicate, hsum]

end Word

theorem card_sym (T : Finset ℤ) (k : ℕ) :
    (T.sym k).card = (T.card + k - 1).choose k := by
  let emb : T ↪ ℤ := ⟨Subtype.val, Subtype.val_injective⟩
  have h : T.attach.map emb = T := by
    rw [map_eq_image]
    exact attach_image_val
  calc
    (T.sym k).card = ((T.attach.map emb).sym k).card := by rw [h]
    _ = (T.card + k - 1).choose k := by
      rw [sym_map, card_map, attach_eq_univ, sym_univ, card_univ,
        Sym.card_sym_eq_choose, Fintype.card_coe]

/-- Count via a surjective image. Equal sums never require unique expansions. -/
theorem word_count {T : Finset ℤ} {S : Finset ℕ} {k d : ℕ}
    (hzero : 0 ∈ T) (hcard : T.card ≤ d+1)
    (hs : ∀ x ∈ S, Word T k x) : S.card ≤ (k+d).choose d := by
  have hsub : S ⊆ (T.sym k).image (fun w => w.val.sum.toNat) := by
    intro x hx
    obtain ⟨w, hw, hsum⟩ := (hs x hx).padded hzero
    exact mem_image.mpr ⟨w, hw, congrArg Int.toNat hsum⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_sym, ← Nat.choose_symm_add]
  exact Nat.choose_le_choose k (by omega)

end End92.ShiftCount
