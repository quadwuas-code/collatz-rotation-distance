import Generators92
import V03Words
import V03Growth

open Finset

namespace End92

/-- All sums of at most k generators. -/
def layer (G : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => layer G k ∪ ((layer G k ×ˢ G).image fun z => z.1 + z.2)

namespace ShiftCount

variable {a s n : ℕ} (P : Paths a s n)

def atoms : Finset ℕ := insert a (insert P.b P.prefixSet)

def letters : Finset ℤ :=
  insert 0 (((atoms P).image fun x : ℕ => (x:ℤ)) ∪ ((atoms P).image fun x : ℕ => -(x:ℤ)))

theorem letters_card : (letters P).card ≤ 2*g s + 1 := by
  have hc : (atoms P).card ≤ g s := by
    refine (card_insert_le _ _).trans ?_
    have h := card_insert_le P.b P.prefixSet
    have := P.prefix_card
    unfold g
    omega
  unfold letters
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  exact (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans (by omega))

theorem letters_zero : (0:ℤ) ∈ letters P := mem_insert_self _ _

theorem letter_pos {x : ℕ} (hx : x ∈ atoms P) : (x:ℤ) ∈ letters P :=
  mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hx))

theorem letter_prefix {x : ℕ} (hx : x = 0 ∨ x ∈ P.prefixSet) :
    (x:ℤ) ∈ letters P ∧ -(x:ℤ) ∈ letters P := by
  rcases hx with rfl | hx
  · simp [letters]
  have hm : x ∈ atoms P := mem_insert_of_mem (mem_insert_of_mem hx)
  exact ⟨letter_pos P hm, mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hm))⟩

/-- Reuse the first-turn prefixes on every tour. The cast to integers is
justified by the bound on the spent halving count. -/
theorem gen_word {y : ℕ} (hy : y ∈ generators P) : Word (letters P) 66 y := by
  have hb : (P.b:ℤ) ∈ letters P := letter_pos P (mem_insert_of_mem (mem_insert_self _ _))
  rcases mem_insert.mp hy with rfl|hy
  · exact (Word.one (letter_pos P (mem_insert_self _ _))).mono (by decide)
  rcases mem_union.mp hy with hy|hy
  · obtain ⟨⟨i,r⟩, _, rfl⟩ := mem_image.mp hy
    change Word _ _ ((↑(2*(32*P.b) - P.u i r) : ℤ))
    obtain ⟨c,x,hc,hx,hu⟩ := P.pref i r
    have heq : (↑(2*(32*P.b) - P.u i r):ℤ) = ((64-c:ℕ):ℤ)*P.b + -(x:ℤ) := by
      rw [Nat.cast_sub (by have := P.umax i r; omega), hu, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [heq]
    exact ((Word.copies (64-c) hb).add (Word.one (letter_prefix P hx).2)).mono (by omega)
  · obtain ⟨⟨i,j,r⟩, _, rfl⟩ := mem_image.mp hy
    change Word _ _ ((↑(32*P.b-P.u i r+P.u j r) : ℤ))
    obtain ⟨c,x,hc,hx,hu⟩ := P.pref i r
    obtain ⟨d,z,hd,hz,hv⟩ := P.pref j r
    have heq : (↑(32*P.b-P.u i r+P.u j r):ℤ) =
        ((32-c+d:ℕ):ℤ)*P.b + -(x:ℤ) + z := by
      rw [Nat.cast_add, Nat.cast_sub (P.umax i r), hu, hv,
        Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [heq]
    exact (((Word.copies (32-c+d) hb).add (Word.one (letter_prefix P hx).2)).add
      (Word.one (letter_prefix P hz).1)).mono (by omega)

theorem gen_max {x : ℕ} (hx : x ∈ generators P) : x ≤ 128*a := by
  have hb := P.bn
  rcases mem_insert.mp hx with rfl|hx
  · omega
  rcases mem_union.mp hx with hx|hx
  · obtain ⟨⟨i,r⟩, _, rfl⟩ := mem_image.mp hx
    change 2*(32*P.b) - P.u i r ≤ _
    omega
  · obtain ⟨⟨i,j,r⟩, _, rfl⟩ := mem_image.mp hx
    change 32*P.b-P.u i r+P.u j r ≤ _
    have := P.umax j r
    omega

theorem layer_word (k : ℕ) : ∀ x ∈ layer (generators P) k,
    Word (letters P) (66*k) x ∧ x ≤ 128*k*a := by
  induction k with
  | zero =>
    intro x hx
    simp only [layer, mem_singleton] at hx
    subst x
    exact ⟨by simpa using Word.zero (letters P) 0, Nat.zero_le _⟩
  | succ k ih =>
    intro x hx
    rw [layer] at hx
    rw [show 128*(k+1)*a = 128*k*a + 128*a by ring]
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hw, hu⟩ := ih x hx
      exact ⟨hw.mono (by omega), by omega⟩
    obtain ⟨⟨u,v⟩, hm, rfl⟩ := mem_image.mp hx
    obtain ⟨hu, hv⟩ := mem_product.mp hm
    obtain ⟨hw, hu'⟩ := ih u hu
    change Word _ _ (↑(u+v):ℤ) ∧ u+v ≤ _
    rw [Nat.cast_add, Nat.mul_succ]
    exact ⟨hw.add (gen_word P hv), Nat.add_le_add hu' (gen_max P hv)⟩

theorem layer_add (G : Finset ℕ) (k : ℕ) (x : ℕ) (hx : x ∈ layer G k)
    (y : ℕ) (hy : y ∈ G) : x + y ∈ layer G (k+1) := by
  rw [layer]
  exact mem_union_right _ (mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩)

end ShiftCount

open ShiftCount

/-- The growth input for the selection of representatives. -/
theorem Paths.layer_data {a s n : ℕ} (P : Paths a s n) (hs : 1 ≤ s) :
    Monotone (layer (generators P)) ∧
    0 ∈ layer (generators P) 1 ∧ a ∈ layer (generators P) 1 ∧
    (∀ k, ∀ x ∈ layer (generators P) k, ∀ y ∈ generators P,
      x+y ∈ layer (generators P) (k+1)) ∧
    (layer (generators P) (p s)).card ≤ W s ∧
    (∀ x ∈ layer (generators P) (p s), x ≤ 128*p s*a) ∧
    W s * 99^(p s-1) < 100^(p s-1) := by
  have hmono : Monotone (layer (generators P)) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [layer]
    exact subset_union_left
  have hz : 0 ∈ layer (generators P) 0 := by simp [layer]
  refine ⟨hmono, hmono (Nat.zero_le 1) hz, ?_, layer_add _,
    ?_, fun x hx => (layer_word P _ x hx).2, layer_growth hs⟩
  · simpa only [zero_add] using layer_add _ 0 0 hz a (gen_a P)
  · exact (word_count (letters_zero P) (letters_card P)
      (fun x hx => (layer_word P (p s) x hx).1)).trans (choose_budget hs)

end End92
