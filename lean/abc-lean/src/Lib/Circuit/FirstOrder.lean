import Lib.Circuit.Arithmetic

/-!
# Circuits for quantifiers and counting over multisets

The processors in the diagonal argument of step 1 (Seed) test sets of vertices and half-edges: that
every member has some property, or that one multiset has at most as many elements as another. This
file gives circuits for such tests. A circuit *of level* `s` has at most `σ s` gates of `ℓ + 8` bits
(`HasCircuitOfLevel`); as `σ s ^ 2 ≤ σ (s + 1)`, one more level absorbs a product of two sizes.

Circuits hold a multiset as the entries (`items`) of an array, some of whose places may stay empty.
Sums, multiples, images and filters of such multisets are again the entries of explicit arrays, and
a quantifier over the entries runs over the places; the tactic `first_order` applies these equations
(`Lib.Circuit.Code`) along an expression such as `∀ a ∈ m x, a ∈ m' x`. What remains are circuits
for finite sums (`finsetSum`) and for comparing cardinalities (`card_le_card`). They are
used in `New.Seed.Diagonalization`.

Reference: Barrington, Immerman, Straubing, On uniformity within NC¹, JCSS 41, 1990.
-/

open Finset
open Fintype (card)

namespace Circuit

variable {α β γ J K : Type} [HasCode α] [HasCode β] [HasCode γ] [Fintype J] [Fintype K]
  {ℓ : ℕ} {σ : GrowthScale} {s Q : ℕ}

variable (ℓ σ s Q) in
/-- The multiset `m x` is *listed at level* `s` *in* `Q` *places*: a circuit of level `s` writes its
elements into an array with at most `Q` places, some of which may stay empty. For example,
`(some a, none, some a)` lists `{a, a}` in three places (`items` is the multiset of the entries).
Other circuits can then run through the elements. -/
@[fun_prop] def IsListed (m : γ → Multiset α) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (g : γ → J → Option α),
    card J ≤ Q ∧ HasCircuitOfLevel ℓ σ s g ∧ m = fun x => items (g x)

/-- A multiset that is listed in `Q` places has at most `Q` elements. -/
theorem IsListed.card_le {m : γ → Multiset α} (listed : IsListed ℓ σ s Q m) (x) :
    (m x).card ≤ Q := by
  obtain ⟨_, _, g, places, -, rfl⟩ := listed
  exact (card_items_le (g x)).trans places

namespace HasCircuitOfLevel

omit [Fintype J] [Fintype K] in
/-- Two arrays side by side: a place belongs to one of them. -/
@[fun_prop] theorem sumElim {f : γ → J → α} {g : γ → K → α}
    (hf : ∀ j, HasCircuitOfLevel ℓ σ s (f · j)) (hg : ∀ k, HasCircuitOfLevel ℓ σ s (g · k))
    (p : J ⊕ K) : HasCircuitOfLevel ℓ σ s fun x => Sum.elim (f x) (g x) p :=
  p.rec hf hg

variable {g : γ → J → Option α}

@[fun_prop] theorem isListed (easy : HasCircuitOfLevel ℓ σ s g) (places : card J ≤ Q) :
    IsListed ℓ σ s Q fun x => items (g x) := ⟨J, _, g, places, easy, rfl⟩

/-- If addition has a circuit of level `s`, then a circuit of level `s + 10` adds up at most `σ s`
values (`∑ j`). -/
@[fun_prop] theorem finsetSum [AddCommMonoid α] (few : card J ≤ σ s)
    (add : HasCircuitOfLevel ℓ σ s fun z : α × α => z.1 + z.2) :
    HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => ∑ j, r j := by
  -- Run through the indices, and add the values to a running sum.
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun r : J → α => univ.toList.foldr (r · + ·) 0 :=
    foldr (fun j => by first_order [add]) _ _ (by rw [length_toList]; level)
  exact loop.congr fun r => by rw [← sum_map_toList, List.sum_eq_foldr, List.foldr_map]

open scoped Fin.CommRing in
/-- **Comparing cardinalities.** If two arrays with at most `σ s` places have circuits of level `s`,
then a circuit of level `s + 70` decides whether the first has at most as many entries as the
second. -/
@[fun_prop] theorem card_le_card {g' : γ → K → Option β} (easy : HasCircuitOfLevel ℓ σ s g)
    (few : card J ≤ σ s) (easy' : HasCircuitOfLevel ℓ σ s g') (few' : card K ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ (items (g' x)).card := by
  -- Count by adding ones modulo a power of two that exceeds the numbers of places (`finsetSum`),
  -- and compare the two results (`lt`).
  have count {δ : Type} {m : Multiset δ} (le : m.card ≤ σ s) :
      m.card = (m.map fun _ => (1 : Fin (2 ^ σ s))).sum := by
    simp [Fin.val_natCast, Nat.mod_eq_of_lt (le.trans_lt Nat.lt_two_pow_self)]
  suffices HasCircuitOfLevel ℓ σ (s + 70) fun x =>
      ¬((items (g' x)).map fun _ => (1 : Fin (2 ^ σ s))).sum <
        ((items (g x)).map fun _ => 1).sum by
    simpa only [count ((card_items_le _).trans few), count ((card_items_le _).trans few'),
      ← not_lt, ← Fin.lt_def]
  -- A sum over the entries is a sum over the places, to which the empty ones add zero.
  first_order [easy, easy']

/-- A given number `n ≤ σ s` is the number of entries of a constant array, so it may stand for the
second array in `card_le_card`. -/
@[fun_prop] theorem card_le (easy : HasCircuitOfLevel ℓ σ s g) (few : card J ≤ σ s) {n : ℕ}
    (small : n ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 70) fun x => (items (g x)).card ≤ n := by
  simpa [← map_univ_eq_items] using
    easy.card_le_card few (const fun _ : Fin n => Option.some true) (by simpa)

end HasCircuitOfLevel

/-- **Packing.** Let a multiset be listed at level `s` in `σ s` places, and let its elements have
codes of at most `σ s` bits. Then a circuit of level `s + 30` writes it into an array with `b ≤ σ s`
places, whenever it has at most `b` elements. -/
theorem IsListed.pack {m : γ → Multiset α} {b : ℕ} (listed : IsListed ℓ σ s (σ s) m)
    (lines : b ≤ σ s) (short : size α ≤ σ s) :
    ∃ p : γ → Fin b → Option α, HasCircuitOfLevel ℓ σ (s + 30) p ∧
      ∀ x, (m x).card ≤ b → items (p x) = m x := by
  -- Run through the old places. Put each entry in front, and move the earlier ones by one place.
  obtain ⟨J, _, g, few, easy, rfl⟩ := listed
  let step (x j) (y : Fin b → Option α) (i : Fin b) : Option α :=
    (g x j).elim (y i) fun a => if i.1 = 0 then some a else y ⟨i - 1, by omega⟩
  have value (x) (js : List J) :
      js.foldr (step x) (places b []) = places b (js.filterMap (g x)) := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      ext1 i
      cases entry : g x j <;> simp [step, ih, entry, List.getElem?_cons]
  refine ⟨_, .foldr (f := step) (fun j => by first_order [easy]) (places b []) univ.toList
    (by rw [length_toList]; level), fun x fits => ?_⟩
  have entries : items (g x) = univ.toList.filterMap (g x) := by
    rw [items, ← coe_toList, Multiset.filterMap_coe]
  simp only [value, entries] at fits ⊢
  exact items_places fits

end Circuit

