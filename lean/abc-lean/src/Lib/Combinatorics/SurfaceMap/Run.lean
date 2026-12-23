import Lib.Combinatorics.SurfaceMap.Basic

/-!
# Nested chords in a word of darts

This file treats words whose letters are *darts* (half-edges of a map, each with a *partner*) and
numbers on the darts that show how such a word cancels; `Lib.Combinatorics.SurfaceMap.Tour` applies
this to the walk round a spanning tree. Read a word from the left and keep a stack, as for brackets:
a dart either opens a *chord*, and its partner goes on the stack, or it is the top of the stack,
closes its chord and is removed. A *state* is a short record of the stack: the name of the present
face between the chords, and the time since it was first entered. A certificate claims for each
chord the states before and after its earlier dart. The word is a *run* (`IsRun`) if the claims fit
together, and they describe the stack in each face (`IsStack`). A run may also skip a part of the
word that is checked elsewhere (`HasEntry`).
-/

open Classical

namespace PlaneNet

variable {E : Type}

/-! ### States and runs

A word whose letters are darts (half-edges) is read from the left. An edge with both darts in the
word is a *chord*: its earlier dart *opens* it and leads to a new face, its later dart *closes* it.
A face is named by the time (the number of darts passed) at which it was first entered. A *state* is
the pair of the present face and its age, the time since then. A certificate `ν` gives a dart that
opens a chord the state before it, and its partner the state after it. For example, with `x'` the
partner of `x`, the states along `a b b' c c' a'` are `(0, 0)`, `(1, 0)`, `(2, 0)`, `(1, 2)`,
`(4, 0)`, `(1, 4)`, `(0, 6)`. So `c` has the state `(1, 2)`, `c'` has `(4, 0)` and `a'` has
`(1, 0)`. -/

/-- The time of a state (face, age): the time at which the face was first entered plus its age. -/
abbrev time (q : ℕ × ℕ) : ℕ := q.1 + q.2

variable (ν : Dart E → ℕ × ℕ)

/-- The states `ν` claim that `d` is the later dart of a chord: its state is the new face that
begins right after its partner. -/
abbrev IsClosing (d : Dart E) : Prop := ν d = (time (ν d.flip) + 1, 0)

/-- `IsRun ν q l r`: the word `l` is a *run*, that is, reading it dart by dart leads from the state
`q` (the present face and its age) to the state `r`, in accordance with the states that the
certificate `ν` gives to the darts and their partners. -/
inductive IsRun : ℕ × ℕ → List (Dart E) → ℕ × ℕ → Prop
  /-- The empty word leaves the state as it is. -/
  | nil {q} : IsRun q [] q
  /-- Jump from the state of the dart to the later state of its partner. This is an opening bracket,
  or it leaves out a part of the word that is checked elsewhere. -/
  | jumps {d l r} : time (ν d) < time (ν d.flip) → IsRun (ν d.flip) l r → IsRun (ν d) (d :: l) r
  /-- A closing bracket is met in the face of its state, which began right after its partner, `n`
  letters ago. It leads back to the face of the partner, which has aged by these letters and the two
  brackets. -/
  | closes {d l r n} : IsClosing ν d → IsRun (ν d.flip + (0, n + 2)) l r →
      IsRun ((ν d).1, n) (d :: l) r

/-- `IsStack ν f s`: the list `s` is the *stack* in the face `f`, that is, it holds the later darts
of the chords that are open, the innermost first. They close one after the other and lead from the
face `f` to the face `0`. For example, after `a b b' c` in the word `a b b' c c' a'` the stack is
`c' a'`, in the face `4` that `c`, the fourth dart, has opened. -/
def IsStack : ℕ → List (Dart E) → Prop
  | f, [] => f = 0
  | f, d :: s => IsClosing ν d ∧ (ν d).1 = f ∧ IsStack (ν d.flip).1 s

/-- The test at a vertex besides the root, for states (face, age of the face) on the darts. The walk
round the tree enters the vertex at a dart `d` of its cyclic list `m = x d y`, the *entry*. Reading
the other darts in cyclic order from `d`, that is `y x`, is a run from the state of the partner of
`d` to a state `p`. The state of `d` is `p`, older by two, one for each dart of the edge. The face
of `p` was first entered no later than the start of this run: the chords opened in it are closed. -/
def HasEntry (m : List (Dart E)) : Prop := ∃ x d y p, m = x ++ d :: y ∧
  IsRun ν (ν d.flip) (y ++ x) p ∧ ν d = p + (0, 2) ∧ p.1 ≤ time (ν d.flip)

/-- The states `ν` and `μ` agree on both darts of each edge that occurs in `D`. -/
def AgreeOn (D : Multiset (Dart E)) (ν μ : Dart E → ℕ × ℕ) : Prop :=
  ∀ a ∈ D, ∀ b, ν (a.1, b) = μ (a.1, b)

variable {ν} {q r r' : ℕ × ℕ} {ν' : Dart E → ℕ × ℕ} {l w s t : List (Dart E)} {d : Dart E} {f : ℕ}

/-- The empty word is a run between equal states only. -/
@[simp] theorem isRun_nil : IsRun ν q [] r ↔ q = r := by grind [cases IsRun, intro IsRun]

/-- Renaming the darts by a function that takes partners to partners keeps runs. -/
theorem isRun_map {E' : Type} {f : Dart E' → Dart E} (comm : f.Semiconj Dart.flip Dart.flip) {l} :
    IsRun ν q (l.map f) r ↔ IsRun (ν ∘ f) q l r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun, comm _]

/-- A run reads only the states on the edges of its darts. -/
theorem isRun_congr (same : AgreeOn w ν' ν) : IsRun ν' q w r ↔ IsRun ν q w r := by
  replace same (d) (mem : d ∈ w) : ν' d = ν d ∧ ν' d.flip = ν d.flip := ⟨same d mem _, same d mem _⟩
  induction w generalizing q <;> grind [cases IsRun, intro IsRun]

/-- States `μ` on the edges of `D` can be extended to a further edge by any states `p` and `r`. -/
theorem exists_agreeOn_cons_iff {D} (absent : ∀ a ∈ D, a.1 ≠ d.1) (μ p r) : ∃ μ',
    ∀ ν, AgreeOn (d ::ₘ d.flip ::ₘ D) ν μ' ↔ ν d = p ∧ ν d.flip = r ∧ AgreeOn D ν μ := by
  refine ⟨fun a => if a.1 = d.1 then if a.2 = d.2 then p else r else μ a, fun ν => ?_⟩
  simp +contextual [AgreeOn, Dart.flip, absent, Bool.forall_bool' d.2, and_assoc, -Prod.forall,
    -Bool.forall_bool]

/-- A concatenation of two lists is a run if and only if the first list is a run to some
intermediate state and the second is a run from that state. -/
theorem isRun_append : IsRun ν q (l ++ w) r ↔ ∃ p, IsRun ν q l p ∧ IsRun ν p w r := by
  induction l generalizing q <;> grind [cases IsRun, intro IsRun]

/-- A last dart that closes a chord is met in the face of its state, and leads back to the face of
its partner. -/
theorem isRun_concat_of_isClosing (closes : IsClosing ν d) : IsRun ν q (w ++ [d]) r ↔
    ∃ p, IsRun ν q w p ∧ (ν d).1 = p.1 ∧ r = ν d.flip + (0, p.2 + 2) := by
  rw [isRun_append]
  grind [cases IsRun, intro IsRun]

/-- If the last dart of a run closes no chord, it jumps. -/
theorem IsRun.of_concat (h : IsRun ν q (w ++ [d]) r) (jumps : ¬IsClosing ν d) :
    IsRun ν q w (ν d) ∧ time (ν d) < time (ν d.flip) ∧ r = ν d.flip := by
  grind [isRun_append.1 h, cases IsRun]

namespace IsRun
variable (h : IsRun ν q w r)
include h

/-- Time does not decrease along a run. -/
theorem le : time q ≤ time r := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]

/-- The states on the edges of a run are no later than its end. -/
theorem time_le (mem : d ∈ w) : time (ν d) ≤ time r ∧ time (ν d.flip) ≤ time r := by
  induction h <;> grind [→ IsRun.le, Prod.fst_add, Prod.snd_add]

/-- A dart of a run closes a chord, or it is met during the run and jumps forwards. -/
theorem isClosing_or_lt (mem : d ∈ w) :
    IsClosing ν d ∨ time q ≤ time (ν d) ∧ time (ν d) < time (ν d.flip) := by
  induction h <;> grind [Prod.fst_add, Prod.snd_add]

/-- A run is determined by its first state: each run from `q` that begins with `w` passes `r`. -/
theorem append_iff : IsRun ν q (w ++ l) r' ↔ IsRun ν r l r' := by
  induction h <;> grind [cases IsRun, intro IsRun]

end IsRun

/-- A list that passes the test `HasEntry` has a dart, its entry, that closes no chord. The time of
its state is at least that of each dart of the list, and larger than that of each partner. -/
theorem HasEntry.exists_latest (h : HasEntry ν l) : ∃ d ∈ l, ¬IsClosing ν d ∧
    ∀ a ∈ l, time (ν a) ≤ time (ν d) ∧ time (ν a.flip) < time (ν d) := by
  obtain ⟨x, d, y, p, rfl, run, exit, -⟩ := h
  -- The entry has a positive age, and it is later than the end `p` of the run along `y x`.
  refine ⟨d, by simp, by simp [exit, Prod.ext_iff], fun a mem => ?_⟩
  have late : time p < time (ν d) := by simp [exit, time]
  obtain rfl | inside : a = d ∨ a ∈ y ++ x := by grind
  · exact ⟨le_rfl, run.le.trans_lt late⟩
  · obtain ⟨own, partner⟩ := run.time_le inside
    lia

/-! ### Stacks -/

/-- Two partners cannot both close a chord, as each would come later than the other. -/
theorem IsClosing.not_flip (h : IsClosing ν d) : ¬IsClosing ν d.flip := by grind [d.flip_flip]

namespace IsStack
variable (h : IsStack ν f s)
include h

/-- The darts on a stack close chords, in faces that are no later than the present one. -/
theorem isClosing_and_le : ∀ d ∈ s, IsClosing ν d ∧ (ν d).1 ≤ f := by
  induction s generalizing f <;> grind [IsStack]

/-- A dart that does not close a chord is not on a stack. -/
theorem notMem (opens : ¬IsClosing ν d) : d ∉ s := fun mem => opens (h.isClosing_and_le d mem).1

/-- Two stacks in the same face are equal if darts with the same face are equal: both begin with a
dart of this face, which leads to the next. -/
theorem eq_of_face_injective (h' : IsStack ν f t)
    (same : ∀ a ∈ s, ∀ b ∈ t, (ν a).1 = (ν b).1 → a = b) : s = t := by
  induction s generalizing f t <;> cases t <;> grind [IsStack]

end IsStack

/-- Open `n` chords one after the other from the state `(0, 0)`, in the order `i = n - 1, …, 0`: the
earlier dart of the chord `i` has the state (face, age) `(n - 1 - i, 0)`. Then the list of their
later darts `a i` is the stack in the face `n`. -/
theorem isStack_ofFn {n : ℕ} {a : Fin n → Dart E}
    (states : ∀ i, IsClosing ν (a i) ∧ ν (a i).flip = (n - i.succ, 0)) : IsStack ν n (.ofFn a) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨closing, partner⟩ := states 0
    have rest : IsStack ν n (.ofFn fun i => a i.succ) := ih fun i => by simpa using states i.succ
    rw [List.ofFn_succ]
    exact ⟨closing, by simp [show ν (a 0) = _ from closing, partner], by simpa [partner] using rest⟩

end PlaneNet
