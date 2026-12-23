import Mathlib

/-!
# Circuits: short lists

The folder `Lib.Circuit` supplies the computing for step 1 of the proof (Seed), which ends in a
diagonal argument: a ring of Boolean circuits evaluates a weighted count of graphs that describes
it. Data are written as bit strings (`Code`), on which circuits compute (`Basic`). A computation
is checked by constraints on pairs of variables (`Compile`, the main theorem), which can then be
drawn in the plane. `Logic`, `Arithmetic` and `FirstOrder` build circuits for given tests; `Local`,
`Shellsort`, `Sort` and `NextFit` spread tests over a ring of processors. Read the files in this
order; `Cost` is a tactic only.

This file defines a list padded to a fixed length (`places`), and by it counts the lists of bounded
length (`ShortList`), such as the half-edges at a vertex of degree at most four.
-/

open Finset

namespace Circuit

section ShortList
open Fintype (card)
variable {α β : Type} {Q : ℕ}

/-- Lists of at most `Q` values; the bound on the length gives them a binary code
(`Lib.Circuit.Code`). If `Q` is left out it is four: such lists hold the half-edges, with their
data, at a vertex of degree at most four. -/
abbrev ShortList (α : Type) (Q := 4) := {l : List α // l.length ≤ Q}

variable (Q) in
/-- The first `Q` entries of a list, padded with `none` if the list is shorter: `places 4 [a, b]` is
the array `(some a, some b, none, none)`. -/
abbrev places (l : List α) (i : Fin Q) : Option α := l[i.1]?

/-- A list of length at most `Q` is determined by its padding to `Q` places. -/
theorem places_injective : (fun l : ShortList α Q => places Q l.1).Injective :=
  fun l l' eq => Subtype.ext <|
    List.ext_getElem?' fun i hi => congrFun eq ⟨i, hi.trans_le (max_le l.2 l'.2)⟩

noncomputable instance [Fintype α] : Fintype (ShortList α Q) := .ofInjective _ places_injective

/-- There are at most `(card α + 1) ^ Q` lists of at most `Q` values in `α`. -/
theorem card_subtype_length_le [Fintype α] : card (ShortList α Q) ≤ (card α + 1) ^ Q := by
  simpa using Fintype.card_le_of_injective _ (places_injective (α := α))

theorem ShortList.length_le (x : ShortList α Q) : x.1.length ≤ Q := x.2

/-- The image of a short list under a map. -/
def ShortList.map (f : α → β) (l : ShortList α) : ShortList β := ⟨l.1.map f, by simpa using l.2⟩

end ShortList

end Circuit
