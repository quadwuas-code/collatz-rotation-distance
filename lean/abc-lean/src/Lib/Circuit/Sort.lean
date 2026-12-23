import Lib.Circuit.Local
import Lib.Circuit.FirstOrder
import Lib.Circuit.Shellsort

/-!
# Sorting on a ring of processors

In step 1 (Seed) processors must check that the half-edges spread among them pair up: their multiset
must equal the multiset of their partners. This file shows how to compare two
multisets spread among processors (`exists_isLocal_sum_eq`), used in
`New.Seed.Diagonalization.Listing`. There are `2 ^ k` processors (*nodes*), each with a *table* of
`b` *lines* that hold one *entry* each. In rounds they read bit strings (*words*) from nodes at
fixed distances (`IsLocal`) and run circuits whose size is measured by levels of `σ`
(`HasCircuitOfLevel`).

The line `i` at the node `j` is the *place* `j + 2 ^ k * i` of one long row (`Shellsort.row`). The
entries `δ` places after those of the node `j` all stand at the node `j + δ`, so a pass of Pratt's
sorting network (`Lib.Circuit.Shellsort`) reads two other tables. If `b ≤ 2 ^ k`, the nodes sort
both multisets in at most `4 k ^ 2` passes, one for each round, and the sorted rows can be compared
node by node. A node reads three words in a pass, its own included, and one for the comparison, so
at most `12 k ^ 2 + 1` in all.
-/

open Finset Shellsort
open Fintype (card)
open scoped Fin.CommRing Fin.IntCast

namespace Circuit

variable {α V : Type} {ℓ k b s : ℕ} {σ : GrowthScale}

/-- Reading a fixed line of a table costs nothing: it copies bits, or gives the constant `⊥` before
the first line and `⊤` after the last (`Shellsort.extend`). -/
@[fun_prop] theorem HasCircuitOfLevel.extend [HasCode V] [LinearOrder V] [BoundedOrder V] (i : ℤ) :
    HasCircuitOfLevel ℓ σ s fun y : Fin b → V => extend y i := by
  unfold Shellsort.extend
  split_ifs <;> fun_prop

/-- Two arrays of optional values have the same entries, `none` included, if and only if they have
the same values (`items`). So empty lines may be sorted like any other entry. -/
theorem map_univ_eq_iff {J : Type} [Fintype J] {x y : J → Option V} :
    univ.val.map x = univ.val.map y ↔ items x = items y := by
  refine ⟨fun eq => ?_, fun eq => ?_⟩
  · simpa [items, Multiset.filterMap_map] using congr(($eq).filterMap id)
  -- Adding a blank for each value gives the values and a blank for each place.
  have split (x : J → Option V) : univ.val.map x + (items x).map (fun _ => none) =
      (items x).map some + univ.val.map fun _ : J => none := by
    simp only [map_univ_eq_items, items_eq_sum, Multiset.map_finsetSum, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by cases x j <;> simp [add_comm]
  exact add_right_cancel ((split x).trans (by rw [eq, split]))

/-- **Comparing two distributed multisets.** Let circuits of level `s` at each node `j` list two
multisets `m c (j, x j)`, `c` a bit, in at most `σ s` places (`IsListed`). Let `b ≤ 2 ^ k`, let
`k`, `b` and the length of
the code of an element be at most `σ s`, and let a word hold two tables with `b` lines, each with an
element or empty. Then each node reads at most `12 k ^ 2 + 1` words and finds a verdict `T x j`. If
all multisets have at most `b` elements, then all verdicts are true if and only if the sums of the
two families of multisets are equal. The level `s + 300` is a crude bound. -/
theorem exists_isLocal_sum_eq [HasCode α] [HasCode V] {m : Bool → Node k × α → Multiset V}
    (listed : ∀ c, IsListed ℓ σ s (σ s) (m c)) (hk : k ≤ σ s) (few : b ≤ σ s)
    (short : size V ≤ σ s) (lines : b ≤ 2 ^ k) {w} (fits : 2 * (b * (1 + size V)) ≤ w) :
    ∃ T : _ → _ → Prop, IsLocal ℓ σ (s + 300) w (12 * k ^ 2 + 1) T ∧
      ∀ x, (∀ c j, (m c (j, x j)).card ≤ b) →
        ((∀ j, T x j) ↔ ∑ j, m true (j, x j) = ∑ j, m false (j, x j)) := by
  -- A node packs its multisets into the tables `g c`, some of whose lines may stay empty. The nodes
  -- sort both families of tables by the order of the codewords, with the passes `l`.
  choose g writes lists using fun c => (listed c).pack few short
  let := codeOrder (Option V)
  let := Fintype.toBoundedOrder (Option V)
  have places : b * 2 ^ k ≤ 2 ^ (2 * k) := by grw [lines, two_mul, pow_add]
  obtain ⟨l, length, sorts⟩ := exists_passes_eq_iff (V := Option V) places
  let after (l : List ℕ) (x : Node k → α) (j c) := l.foldr pass (fun i => g c (i, x i)) j
  -- In a pass at the distance `h` the node `j` reads the tables `y d` at the distances `-h`, `0`,
  -- `h`. They hold the places `± h` further on in the row: `read d δ` is the entry `δ` places after
  -- the line `i` of `j`, if `y d` are the tables of the node `j + δ` (`row_add`).
  let Tables := Bool → Fin b → Option V
  let step (h : ℕ) := fun (((j, _), y) : (Node k × α) × (Fin 3 → Tables)) c i =>
    let read (d) (δ : ℤ) :=
      extend (y d c) (Fin.val i + δ / (2 ^ k : ℕ) + if j + δ < j then 1 else 0)
    max (read 0 (-h)) (min (y 1 c i) (read 2 h))
  have reads (h l) : after (h :: l) =
      fun x j => step h ((j, x j), fun d => after l x (j + ![-↑h, 0, ↑h] d)) := by
    simp only [after, funext_iff, List.foldr_cons, Shellsort.pass, sub_eq_add_neg, row_add]
    simp [step]
  -- A step has a small circuit, as a first order formula in maps with small circuits: to read an
  -- entry, it compares `j + δ` with `j` and reads one of two fixed lines.
  have entry : size (Option V) ≤ σ (s + 1) := by level
  have steps (h) : HasCircuitOfLevel ℓ σ (s + 300) (step h) := by
    simp only [step, max_def_lt, min_def_lt, add_ite, apply_ite (extend _)]
    first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) entry]
  -- So each pass is a round.
  replace fits : size Tables ≤ w := by simpa [Tables]
  have sorting (l) : IsLocal ℓ σ (s + 300) w (3 * l.length) (after l) := by
    induction l with
    | nil => exact .start (.mono (.pi writes (σ.two_le _)) (by omega))
    | cons h l ih => exact reads h l ▸ ih.round fits _ (steps h)
  -- At the end a node compares its two tables.
  have compares : HasCircuitOfLevel ℓ σ (s + 300)
      fun ((_, y) : (Node k × α) × (Fin 1 → Tables)) => y 0 true = y 0 false := by
    first_order
  refine ⟨_, ((sorting l).round fits 0 compares).mono (by lia), fun x small => ?_⟩
  -- The sorted tables agree at all nodes if and only if they have the same entries.
  let table (c j) := g c (j, x j)
  calc _ ↔ entries (table true) = entries (table false) := by
        simp [← sorts, after, table, funext_iff]
    _ ↔ items ↿(table true) = items ↿(table false) := map_univ_eq_iff
    _ ↔ _ := by
        simp only [← fun c j => lists c _ (small c j), items_eq_sum, Fintype.sum_prod_type]
        rfl

end Circuit
