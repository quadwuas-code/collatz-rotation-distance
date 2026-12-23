import Mathlib

/-!
# Pratt's sorting network

This file proves that Pratt's version of Shellsort sorts. It compares entries at fixed distances
only, all at once, so processors on a ring can check each pass; `Lib.Circuit.Sort` uses this to test
that two multisets are equal, for step 1 (Seed). There are `J` *tables* `y j`, each with `b` *lines*
that hold elements of a linear order. They are read as one long row (`row`), in which the line `i`
of the table `j` has the *place* `j + J * i`; a plain tuple is the case of one line. The row is *in
order at the distance* `g` if no entry exceeds the one `g` places after it (`Ordered`). A *pass* at
the distance `h` compares each entry with its two neighbours at this distance (`pass`).

If `b * J ≤ 2 ^ t`, then a fixed sequence of at most `t ^ 2` passes gives two rows the same result
if and only if they have the same entries (`exists_passes_eq_iff`). The proof shows that it sorts
every row. It takes the distances `2 ^ a * 3 ^ e`, for decreasing `e` and, for each `e`, decreasing
`a`: a pass at `h` destroys no order, and on a row in order at `2 * h` and `3 * h` it swaps disjoint
pairs and makes order at `h`. For example, `(1, 0, 3, 2)` is in order at `2` and `3`, and a pass at
`1` swaps the first two and the last two entries.

Reference: Pratt, Shellsort and Sorting Networks, thesis, Stanford, 1972, chs. 3-4.
-/

open Finset
open scoped Fin.CommRing Fin.IntCast

namespace Shellsort

variable {V : Type} [LinearOrder V] [BoundedOrder V] {J : ℕ} [NeZero J] {b g h n t : ℕ}
  {y : Fin J → Fin b → V}

/-! ### Tables as one row -/

/-- The table `z`, continued by the least element before its first line and by the greatest after
its last, so that its ends need no separate treatment. -/
def extend (z : Fin b → V) (i : ℤ) : V :=
  if i < 0 then ⊥ else if lt : i.toNat < b then z ⟨_, lt⟩ else ⊤

variable (y) in
/-- The tables `y`, interleaved to one row: the entry at the place `u` stands in the table `u`
modulo `J`, in the line `⌊u / J⌋`. With four tables of two lines the places are:
```
table   0 1 2 3
line 0  0 1 2 3
line 1  4 5 6 7
```
The row is `⊥` at all places before these, and `⊤` after them. -/
def row (u : ℤ) : V := extend (y u) (u / J)

/-- The entries `δ` places after those of the table `j` all stand in the table `j + δ`. They stand
`⌊δ / J⌋` lines further down, plus one if there is a carry from adding `j` to the remainder of `δ`,
that is, if the sum modulo `J` is less than `j`. -/
theorem row_add (j : Fin J) (i δ : ℤ) : row y (j.1 + J * i + δ) =
    extend (y (j + δ)) (i + δ / J + if j + δ < j then 1 else 0) := by
  -- As `j < J`, adding `j` to `δ` raises the quotient only by the carry from the remainder of `δ`.
  have quotient : (j.1 + δ) / J = δ / J + if (J : ℤ) ≤ j.1 + δ % J then 1 else 0 := by
    simp [Int.add_ediv_of_pos, NeZero.pos J, ← Int.natCast_ediv, ← Int.natCast_emod,
      Nat.div_eq_of_lt, Nat.mod_eq_of_lt]
  -- There is a carry if and only if the sum modulo `J` wraps around.
  have carry : (J : ℤ) ≤ j.1 + δ % J ↔ j + δ < j := by
    grind [Fin.val_intCast, Fin.val_add_eq_ite]
  simp [row, add_right_comm _ _ δ, Int.add_mul_ediv_left, NeZero.ne, quotient, carry]
  ring_nf

@[simp] theorem row_place (j : Fin J) (i : Fin b) : row y (j.1 + J * i.1) = y j i := by
  simpa [extend, not_lt_of_ge] using row_add (y := y) j i.1 0

theorem row_of_neg {u : ℤ} (neg : u < 0) : row y u = ⊥ := by
  have : u / J < 0 := Int.ediv_neg_of_neg_of_pos neg (mod_cast NeZero.pos J)
  grind [row, extend]

theorem row_of_le {u : ℤ} (le : b * J ≤ u) : row y u = ⊤ := by
  have : b ≤ u / J := Int.le_ediv_of_mul_le (mod_cast NeZero.pos J) le
  grind [row, extend]

/-- The multiset of the entries of all tables. -/
abbrev entries (y : Fin J → Fin b → V) : Multiset V := univ.val.map ↿y

/-- The entries of the row at the places below `b * J` are those of all tables. -/
theorem map_row : univ.val.map (fun u : Fin (b * J) => row y u.1) = entries y := by
  rw [← Multiset.map_univ_val_equiv ((Equiv.prodComm ..).trans finProdFinEquiv), Multiset.map_map]
  exact Multiset.map_congr rfl fun (j, i) _ => row_place j i

/-! ### Passes -/

variable (g y) in
/-- The row of `y` is in order at the distance `g` (`g`-ordered in the sense of Knuth). -/
def Ordered : Prop := ∀ u, row y u ≤ row y (u + g)

/-- Order at the distance `g`, for two places that are `g` apart. -/
theorem Ordered.le (ordered : Ordered g y) {u v : ℤ} (apart : u + g = v) : row y u ≤ row y v :=
  apart ▸ ordered u

/-- A row is in order at all distances from its length on. -/
theorem ordered_of_le (le : b * J ≤ g) : Ordered g y := fun u => by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg]
  · simp [row_of_le (show b * J ≤ u + g by lia)]

/-- Let the rows of `x` and `y` be sorted, that is, let no entry exceed the next one. If the two
families of tables have the same multiset of entries, they are equal. -/
theorem Ordered.eq_of_entries_eq {x} (hx : Ordered 1 x) (hy : Ordered 1 y)
    (eq : entries x = entries y) : x = y := by
  let list (z : Fin J → Fin b → V) := List.ofFn fun u : Fin (b * J) => row z u.1
  have sorted {z} (hz : Ordered 1 z) : (list z).SortedLE := Monotone.sortedLE_ofFn fun u v le =>
    monotone_int_of_le_succ hz (Int.ofNat_le.2 le)
  have perm : (list x).Perm (list y) := by
    simp only [list, ← Multiset.coe_eq_coe, ← Fin.univ_val_map, map_row, eq]
  have rows : list x = list y := perm.eq_of_sortedLE (sorted hx) (sorted hy)
  ext j i
  simpa using congrFun (List.ofFn_inj.1 rows) (finProdFinEquiv (i, j))

/-- Two steps of length `g` make one of length `2 * g`. -/
theorem Ordered.two_mul (ordered : Ordered g y) : Ordered (2 * g) y := fun u =>
  (ordered u).trans (ordered.le (by lia))

variable (h y) in
/-- The entry at the place `u` after a pass at the distance `h`. If `y` is in order at the distance
`2 * h`, it is the median of the entries at `u - h`, `u` and `u + h`, and the pass permutes the
entries (`entries_pass`). Otherwise it need not: at `h = 1` it takes `(2, 1, 0)` to `(1, 2, 1)`. -/
def pass (j : Fin J) (i : Fin b) : V :=
  let u : ℤ := j.1 + J * i.1
  max (row y (u - h)) (min (y j i) (row y (u + h)))

/-- The formula for a pass also holds at the places outside the tables. -/
theorem row_pass (u : ℤ) :
    row (pass h y) u = max (row y (u - h)) (min (row y u) (row y (u + h))) := by
  obtain neg | nonneg := lt_or_ge u 0
  · simp [row_of_neg neg, row_of_neg (show u - h < 0 by omega)]
  obtain le | lt := le_or_gt (b * J : ℤ) u
  · simp [row_of_le le, row_of_le (show b * J ≤ u + h by omega)]
  obtain ⟨⟨i, j⟩, eq⟩ := finProdFinEquiv.surjective (⟨u.toNat, by lia⟩ : Fin (b * J))
  obtain rfl : j.1 + J * i.1 = u := by grind [finProdFinEquiv]
  simp [pass]

/-- A row that is in order at the distance `g` is still so after a pass at any distance `h`,
because `max` and `min` are monotone. -/
theorem Ordered.pass (ordered : Ordered g y) : Ordered g (pass h y) := fun u => by
  simp only [row_pass, add_sub_right_comm, add_right_comm u g]
  gcongr <;> apply ordered

theorem Ordered.foldr_pass (ordered : Ordered g y) (l : List ℕ) :
    Ordered g (l.foldr Shellsort.pass y) :=
  l.rec ordered fun _ _ => .pass

/-- **Pratt's lemma.** A row that is in order at the distances `2 * h` and `3 * h` is in order at
the distance `h` after one pass at this distance. -/
theorem ordered_pass_self (two : Ordered (2 * h) y) (three : Ordered (3 * h) y) :
    Ordered h (pass h y) := fun u => by
  have third : row y (u - h) ≤ row y (u + h) := two.le (by lia)
  have fourth : row y (u - h) ≤ row y (u + h + h) := three.le (by lia)
  rw [row_pass, row_pass, add_sub_cancel_right, max_comm]
  exact max_le_max (min_le_left ..) (le_min third fourth)

/-- On a row that is in order at the distance `2 * h`, a pass at the distance `h` keeps the
multiset of the entries. -/
theorem entries_pass (two : Ordered (2 * h) y) : entries (pass h y) = entries y := by
  -- Two entries at the distance `h` that are out of order are partners, and the pass swaps them. No
  -- entry has two partners, as those on its two sides are in order.
  let x := row y
  have apart (u) : x (u - h) ≤ x (u + h) := two.le (by lia)
  let partner (u : ℤ) := if x u < x (u - h) then u - h else if x (u + h) < x u then u + h else u
  have back (u) : partner (partner u) = u := by grind [apart (u - h), apart (u + h), apart u]
  have takes (u) : row (pass h y) u = x (partner u) := by
    have := apart u
    simp only [row_pass, partner]
    split_ifs <;> order
  -- The pass changes no entry outside the tables, so only places inside have partners.
  let inside := univ.image fun u : Fin (b * J) => (u.1 : ℤ)
  have moved (u) (ne : partner u ≠ u) : u ∈ inside := by
    have : 0 ≤ u ∧ u < b * J := by grind [takes u, row_of_neg, row_of_le]
    exact mem_image.2 ⟨⟨u.toNat, by lia⟩, by simpa using this.1⟩
  have total (z : Fin J → Fin b → V) : entries z = ∑ u ∈ inside, {row z u} := by
    rw [sum_image (by simp [Set.InjOn, Fin.ext_iff]), ← map_row]
    exact (Multiset.bind_singleton ..).symm
  simpa only [total, takes] using! (Function.Involutive.toPerm _ back).sum_comp _ ({x ·}) moved

/-- If a row of at most `2 ^ n * h` places is in order at the distance `3 * h`, then the passes at
`2 ^ (n - 1) * h, …, 2 * h, h` put it in order at the distance `h` and permute its entries. -/
theorem ordered_foldr_iterate (far : b * J ≤ 2 ^ n * h) (three : Ordered (3 * h) y) :
    let z := (List.iterate (2 * ·) h n).foldr pass y
    Ordered h z ∧ entries z = entries y := by
  induction n generalizing h with
  | zero => exact ⟨ordered_of_le (by simpa using far), rfl⟩
  | succ n ih =>
    -- The passes before the last make order at `2 * h`, and keep the order at `3 * h`.
    obtain ⟨two, same⟩ := ih (h := 2 * h) (by rwa [← mul_assoc])
      (by simpa only [mul_left_comm] using three.two_mul)
    exact ⟨ordered_pass_self two (three.foldr_pass _), (entries_pass two).trans same⟩

/-- Some sequence of at most `n ^ 2` passes puts every row of at most `2 ^ n * h` places in order at
the distance `h`, and permutes its entries. -/
theorem exists_passes_ordered (far : b * J ≤ 2 ^ n * h) :
    ∃ l : List ℕ, l.length ≤ n ^ 2 ∧ ∀ y : Fin J → Fin b → V,
      Ordered h (l.foldr pass y) ∧ entries (l.foldr pass y) = entries y := by
  induction n generalizing h with
  | zero => exact ⟨[], le_rfl, fun y => ⟨ordered_of_le (by simpa using far), rfl⟩⟩
  | succ n ih =>
    -- Make order at `3 * h` first.
    obtain ⟨l, length, sorts⟩ := ih (h := 3 * h) (far.trans (by nlinarith [pow_succ 2 n]))
    refine ⟨.iterate (2 * ·) h (n + 1) ++ l, by grind [List.length_iterate], fun y => ?_⟩
    obtain ⟨three, same⟩ := sorts y
    rw [List.foldr_append, ← same]
    exact ordered_foldr_iterate far three

/-- **Pratt's network.** For `b * J ≤ 2 ^ t` there is a sequence of at most `t ^ 2` passes that
takes two families of tables to the same family if and only if they have the same entries; the proof
shows that it sorts every row. The list `l` gives the distances, the last pass first. -/
theorem exists_passes_eq_iff (hN : b * J ≤ 2 ^ t) : ∃ l : List ℕ, l.length ≤ t ^ 2 ∧
    ∀ x y : Fin J → Fin b → V,
      l.foldr pass x = l.foldr pass y ↔ entries x = entries y := by
  obtain ⟨l, length, sorts⟩ := exists_passes_ordered (V := V) (hN.trans_eq (mul_one _).symm)
  refine ⟨l, length, fun x y => ?_⟩
  rw [← (sorts x).2, ← (sorts y).2]
  exact ⟨congrArg entries, (sorts x).1.eq_of_entries_eq (sorts y).1⟩

end Shellsort
