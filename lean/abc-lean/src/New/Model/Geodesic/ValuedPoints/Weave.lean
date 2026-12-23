import Mathlib

/-!
# Weaving paths through words

This file proves a counting inequality on tuples of points, the combinatorial part of the proof of
Liouville's inequality for geodesic functionals (step 2); no tensor or functional occurs in it.
`B` is a finite set of segments, each a pair of ends `p b`, `q b` in a set `P`. A *word* is a tuple
`A → P` with `A` finite; its entries are *letters*. A *move* along `b` changes one letter from `p b`
to `q b`. `ρ` is a function of two words with the triangle inequality, in an ordered monoid `M`.

Main result (`card_nsmul_sum_le_sum_jumps_add_moves`, *weaving*): there is a finite family of paths
of moves, one for each arrangement `ω` (below) and segment `b`, whose moves, each counted `#B`
times, group into full sets: one move along every segment, at one position of one word. So `#B`
times the total `ρ`-length of the paths is at most the total of these full sets, up to the *jumps*
that join given words to the ends of the paths.

Idea: colour the positions by `B` and order them together with one *mark* for each colour
(`Arrangement`, with a worked case). The path for `b` takes the mark `b` through the order and moves
each position of the colour `b` it passes. Exchanging a position with each mark in turn
(`Arrangement.exchange`) regroups the moves. `Segments` takes for `ρ` the wire (`2 × 2` identity
matrix) between two words.
-/

open Finset Equiv
open Function hiding swap
open Sum (inl inr)
open Fintype (card)

namespace Weave

variable {A B P : Type} {M : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [AddCommMonoid M]

variable (A B) in
/-- A colouring of the positions `A` of a word by the segments `B`, with a linear order of the
positions and of one extra symbol, the mark, for each segment. It fixes a word (`word`) and a path
of moves for each segment `b`: take the mark `b` from the start of the order to its end. For
segments from `x` to `x'` and from `y` to `y'`, marks `X`, `Y` and positions `1`, `2`, `3`:

    order 1 X 2 3 Y, colours x y x, path of X:   x  y' x  →  x' y' x  →  x' y' x'
    order 1 Y 2 X 3, colours x y y, path of Y:   x' y  y  →  x' y' y  →  x' y' y'

The two last moves are at the position `3`, beside the same letters `x' y'`, one along each
segment. Both orders come from `1 3 2 X Y` by exchanging `3` with a mark (`exchange`). -/
structure Arrangement where
  /-- The segment assigned to a position; in `word` the letter there is one of its two ends. -/
  colour : A → B
  /-- The place in the order of the position `inl a` or the mark `inr b`. -/
  rank : A ⊕ B ≃ Fin (card (A ⊕ B))

namespace Arrangement

instance : Fintype (Arrangement A B) := .ofEquiv _ (proxy_equiv% Arrangement A B)

instance [Nonempty B] : Nonempty (Arrangement A B) := ⟨Classical.arbitrary _, Fintype.equivFin _⟩

variable (ω : Arrangement A B) (p q : B → P)

/-- The arrangement got from `ω` by giving the position `a` the colour `b` and swapping the places
of `a` and the mark `b` in the order. On its path for `b` the move at `a` is made beside the letters
of the word of `ω`, whatever `b` is. -/
def exchange (a : A) (b : B) : Arrangement A B :=
  ⟨update ω.colour a b, (swap (inl a) (inr b)).trans ω.rank⟩

/-- The word of an arrangement, for segments from `p b` to `q b`: the letter at a position of the
colour `b` is `q b` if the position comes before the mark `b`, and else `p b`. -/
def word (a : A) : P :=
  if ω.rank (inl a) < ω.rank (inr (ω.colour a)) then q (ω.colour a) else p (ω.colour a)

/-- The word of `ω` with the letter `x` put at all positions of the colour `b`. For `x = p b` it is
the first word of the path for the segment `b`, and for `x = q b` the last. -/
def pathEnd (b : B) (x : P) (a : A) : P := if ω.colour a = b then x else ω.word p q a

/-- The sum of `f (ω.exchange a b) a` over all arrangements `ω`, positions `a` and colours `b` is
`#B` times the sum of `f ω a` over all `ω` and `a`: for each `a`, every arrangement is
`ω.exchange a b` for exactly `#B` pairs `(ω, b)`. -/
theorem card_nsmul_sum_eq_sum_exchange (f : Arrangement A B → A → M) :
    card B • ∑ ω, ∑ a, f ω a = ∑ ω : Arrangement A B, ∑ a, ∑ b, f (ω.exchange a b) a := by
  -- Record the old colour of the position. Then the exchange can be undone: the new colour names
  -- the mark, which changes places again, and the old colour is restored.
  let Φ : Arrangement A B × A × B → Arrangement A B × A × B :=
    fun (ω, a, b) => (ω.exchange a b, a, ω.colour a)
  have undo : LeftInverse (fun (ω, a, old) =>
      (⟨update ω.colour a old, (ω.exchange a (ω.colour a)).rank⟩, a, ω.colour a)) Φ :=
    fun _ => by simp [Φ, exchange, ← Equiv.trans_assoc]
  simpa [Fintype.sum_prod_type, smul_sum] using
    (undo.injective.bijective_of_finite.sum_comp fun z => f z.1 z.2.1).symm

/-- All colours occur equally often: over all arrangements and positions, the mean of `f` at the
colour of the position is the mean of `f` on `B` (with denominators cleared). -/
theorem card_nsmul_sum_colour (f : B → M) :
    card B • ∑ ω : Arrangement A B, ∑ a, f (ω.colour a) =
      ∑ _ω : Arrangement A B, ∑ _a : A, ∑ b, f b := by
  simp [card_nsmul_sum_eq_sum_exchange, exchange]

/-- **Weaving.** Let `ρ` obey the triangle inequality on words. For each arrangement `ω` and segment
`b` take two *jumps*, from a word `β b` to the first word of the path for `b` and from its last word
to a word `γ b` (`pathEnd`). Then `#B` times the sum of the `ρ (β b) (γ b)` over all `ω`, `b`
is at most `#B` times the sum of `ρ` over the jumps, plus the sum of `ρ` over
the following *moves*, each taken once: for each `ω`, position `a` and segment `b`, from the word
of `ω` with `p b` at `a` to the word of `ω` with `q b` at `a`. -/
theorem card_nsmul_sum_le_sum_jumps_add_moves [Preorder M] [IsOrderedAddMonoid M]
    {ρ : (A → P) → (A → P) → M} (triangle : ∀ u v w, ρ u w ≤ ρ u v + ρ v w)
    (β γ : B → A → P) :
    card B • ∑ _ω : Arrangement A B, ∑ b, ρ (β b) (γ b) ≤
      card B • ∑ ω : Arrangement A B, ∑ b,
          (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) +
        ∑ ω : Arrangement A B, ∑ a, ∑ b,
          ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
  -- Let `line ω b t` be the word when the mark `b` has passed the first `t` places, and `move ω a`
  -- the step in which the mark of the colour of `a` passes `a`.
  let line (ω : Arrangement A B) (b) (t : ℕ) (a) :=
    ω.pathEnd p q b (if ω.rank (inl a) < t then q b else p b) a
  let move (ω a) :=
    ρ (line ω (ω.colour a) (ω.rank (inl a))) (line ω (ω.colour a) (ω.rank (inl a) + 1))
  have step (ω b) (t : ℕ) : ρ (β b) (line ω b (t + 1)) ≤
      ρ (β b) (line ω b t) + ∑ a with ω.colour a = b ∧ ω.rank (inl a) = t, move ω a := by
    by_cases! passed : ∃ a, ω.colour a = b ∧ ω.rank (inl a) = t
    · -- The mark passes a position of its colour.
      obtain ⟨a, rfl, rfl⟩ := passed
      grw [sum_eq_single_of_mem a (by simp) (by simp +contextual [Fin.val_inj]), ← triangle]
    · -- The word does not change.
      have fixed : line ω b (t + 1) = line ω b t :=
        funext fun a => by simp +contextual [line, pathEnd, le_iff_lt_or_eq, passed]
      rw [fixed, sum_eq_zero (by grind), add_zero]
  have path (ω b) (t : ℕ) : ρ (β b) (line ω b t) ≤ ρ (β b) (ω.pathEnd p q b (p b)) +
      ∑ a with ω.colour a = b ∧ ω.rank (inl a) < t, move ω a := by
    induction t with
    | zero => simp [line]
    | succ t ih =>
      grw [step, ih, add_assoc, ← sum_union (by grind [disjoint_filter]), ← filter_or]
      simp [← and_or_left, ← le_iff_lt_or_eq]
  -- So the paths of one arrangement move each position once.
  have paths (ω) : ∑ b, ρ (β b) (γ b) ≤ ∑ b,
      (ρ (β b) (ω.pathEnd p q b (p b)) + ρ (ω.pathEnd p q b (q b)) (γ b)) + ∑ a, move ω a := by
    rw [← sum_fiberwise univ ω.colour, ← sum_add_distrib]
    gcongr with b
    grw [triangle _ (line ω b (card (A ⊕ B))), path, add_right_comm]
    simp [line, -Fintype.card_sum]
  -- After an exchange of `a` and `b`, the mark `b` passes `a` at its own old place, so the other
  -- positions show the old word.
  have exchanged (ω : Arrangement A B) (a b) : move (ω.exchange a b) a =
      ρ (update (ω.word p q) a (p b)) (update (ω.word p q) a (q b)) := by
    refine congrArg₂ ρ ?before ?after
    all_goals
      refine eq_update_iff.2 ⟨by simp [line, pathEnd, exchange], fun a' ne => ?_⟩
      by_cases ω.colour a' = b <;>
        simp [line, pathEnd, exchange, word, swap_apply_def, le_iff_lt_or_eq, Fin.val_inj, *]
  grw [sum_le_sum fun ω _ => paths ω, sum_add_distrib, nsmul_add,
    card_nsmul_sum_eq_sum_exchange move]
  simp only [exchanged, le_rfl]

end Arrangement

end Weave
