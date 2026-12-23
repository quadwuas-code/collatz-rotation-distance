import Lib.Circuit.Logic

/-!
# Local computations on a ring of processors

The diagonal argument of step 1 (Seed) runs one circuit at many processors that exchange few
messages; one circuit could not read the exponentially long table that describes the whole. When
plane graphs that draw the copies are glued along the messages, each message adds at most one
handle, so few messages keep the genus small (`New.Seed.Diagonalization.NodeSurface`).

There are `2 ^ k` processors (*nodes*), numbered modulo `2 ^ k`, each with its own data. They work
in rounds: each node holds a value, a *word* of at most `w` bits, and computes a new one from the
words at some fixed distances (`IsLocal`). So they can add up their words (`IsLocal.sum`). A
circuit *of level* `s` has at most `σ s` gates of `ℓ + 8` bits (`HasCircuitOfLevel`), and `size W`
is the number of bits of a value in `W`. Main result (`IsLocal.exists_channels`): one circuit at
each node serves for all rounds, if each word that it reads has its own channel. Used in
`Lib.Circuit.Sort` and `New.Seed.Diagonalization`.

Reference: Leighton, Introduction to Parallel Algorithms and Architectures, 1992, Chapter 3.
-/

open Finset
open Fintype (card)

namespace Circuit

/-- The processors (*nodes*) of a ring of length `2 ^ k`, numbered modulo `2 ^ k`. -/
abbrev Node (k : ℕ) := Fin (2 ^ k)

variable {α β M : Type} [HasCode α] [HasCode β] [HasCode M] {ℓ : ℕ} {σ : GrowthScale}
  {k s w P : ℕ}

variable (ℓ σ s w) in
/-- `IsLocal ℓ σ s w P F` says that the map `F` is *local*: when the nodes hold the data `x`, the
node `j` finds the value `F x j` by circuits of level `s`, in rounds in which it reads at most `P`
words in all, each of at most `w` bits. For example, the test `x j = x (j + 1)` takes one word: a
node starts with its data and reads the word at the distance `1`. -/
inductive IsLocal : ℕ → ∀ {β : Type} [HasCode β], ((Node k → α) → Node k → β) → Prop
  /-- A node computes its first value from its number and data. -/
  | start {P : ℕ} {β : Type} [HasCode β] {f : _ → β} (easy : HasCircuitOfLevel ℓ σ s f) :
      IsLocal P fun x j => f (j, x j)
  /-- If the values fit into words, a node computes a new value from its number, its data and the
  old values at `n` fixed distances `δ d`. It finds its own old value at the distance `0`. -/
  | round {P n : ℕ} {W β : Type} [HasCode W] [HasCode β] {F : _ → _ → W} {step : _ → β}
      (before : IsLocal P F) (short : size W ≤ w) (δ : Fin n → Node k)
      (easy : HasCircuitOfLevel ℓ σ s step) :
      IsLocal (P + n) fun x j => step ((j, x j), fun d => F x (j + δ d))

variable {F : (Node k → α) → Node k → β}

/-- More words may be allowed. -/
theorem IsLocal.mono (hF : IsLocal ℓ σ s w P F) {Q} (le : P ≤ Q) : IsLocal ℓ σ s w Q F := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' le
  induction hF with
  | start easy => exact .start easy
  | round _ short δ easy ih => exact add_assoc d .. ▸ (ih le_add_self).round short δ easy

open scoped Fin.CommRing in
/-- **Sums.** Let each node have found a pair of values that fits into a word. In `k` more rounds,
with two words each, it finds the sum of the second values of all nodes and keeps its first, if
addition has a small circuit. -/
theorem IsLocal.sum [AddCommMonoid M] {G : (Node k → α) → Node k → M}
    (before : IsLocal ℓ σ (s + 10) w P fun x j => (F x j, G x j)) (short : size (β × M) ≤ w)
    (add : HasCircuitOfLevel ℓ σ s fun z : M × M => z.1 + z.2) :
    IsLocal ℓ σ (s + 10) w (P + 2 * k) fun x j => (F x j, ∑ i, G x i) := by
  -- In a round a node adds the second value of a later node to its own.
  let step := fun ((_, y) : (Node k × α) × (Fin 2 → β × M)) => ((y 0).1, (y 0).2 + (y 1).2)
  have adds : HasCircuitOfLevel ℓ σ (s + 10) step := by first_order [add]
  -- After the distances `1, 2, …, 2 ^ (n - 1)` it has the sum over the next `2 ^ n` nodes.
  have sums (n) : IsLocal ℓ σ (s + 10) w (P + 2 * n)
      fun x j => (F x j, ∑ i ∈ range (2 ^ n), G x (j + i)) := by
    induction n with
    | zero => simpa using before
    | succ n ih =>
      simpa [step, pow_succ, mul_two, sum_range_add, add_assoc] using!
        ih.round short ![0, 2 ^ n] adds
  have all (x j) : ∑ i ∈ range (2 ^ k), G x (j + i) = ∑ i, G x i := by
    simpa [sum_range] using Equiv.sum_comp (.addLeft j) (G x)
  simpa only [all] using sums k

variable (ℓ σ s w P F) in
/-- A way to compute `F` with one circuit at each node, on `P` *channels* that each carry one word
to every node. A node holds a state, from which small circuits find its data, words and result. The
data admit exactly one family of states that agrees on all channels, and its results are the values
of `F`. -/
structure ChannelProtocol where
  /-- What a node holds. -/
  State : Type
  [code : HasCode State]
  /-- On the channel `c` the node `j` receives a word from the node `j + δ c`. -/
  δ : Fin P → Node k
  /-- The number and data of a node. -/
  own : State → Node k × α
  /-- The word that a node sends (`false`) or receives (`true`) on a channel. -/
  word : Fin P → Bool → State → Bits w
  /-- The result of a node. -/
  out : State → β
  /-- The states of the nodes for given data. -/
  run : (Node k → α) → Node k → State
  size_le : size State ≤ size (Node k × α) + P * w
  owns : HasCircuitOfLevel ℓ σ s own
  /-- The result is a step of level `s` applied to `own` and the received values; constant room
  (here `10`) suffices. -/
  outs : HasCircuitOfLevel ℓ σ (s + 10) out
  /-- A word pads a result or a received value, which takes another constant of room. -/
  words (c b) : HasCircuitOfLevel ℓ σ (s + 20) (word c b)
  /-- Exactly one family of states has the data `x` and agrees on all channels. -/
  unique (x t) : ((∀ j, own (t j) = (j, x j)) ∧
    ∀ j c, word c true (t j) = word c false (t (j + δ c))) ↔ t = run x
  out_run (x j) : out (run x j) = F x j

attribute [instance] ChannelProtocol.code

/-- **All rounds at once.** A local map that reads `P` words runs on `P` channels. -/
theorem IsLocal.exists_channels (hF : IsLocal ℓ σ s w P F) :
    Nonempty (ChannelProtocol ℓ σ s w P F) := by
  induction hF with
  | @start _ _ _ f easy =>
    -- All channels are idle, and the state is the pair of number and data.
    exact ⟨{
      State := Node k × α, δ := 0, own := id, word := default, out := f, run x j := (j, x j)
      size_le := by simp
      owns := .id
      outs := easy.mono (by omega)
      words _ _ := .const _
      unique := by simp [funext_iff]
      out_run _ _ := rfl }⟩
  | @round _ n W _ _ _ _ step _ short δ' easy ih =>
    -- On the new channels a node sends its old result. It adds the values `y` that it receives to
    -- its state.
    obtain ⟨C⟩ := ih
    let new (d : Fin n) : Bool → C.State × (Fin n → W) → Bits w
      | false => fun (t, _) => paddedCode w (C.out t)
      | true => fun (_, y) => paddedCode w (y d)
    let run (x j) := (C.run x j, fun d => C.out (C.run x (j + δ' d)))
    let word := Fin.append (fun c b (t, _) => C.word c b t) new
    refine ⟨{
      State := C.State × (Fin n → W), δ := Fin.append C.δ δ', own := fun (t, _) => C.own t
      out := fun (t, y) => step (C.own t, y), word, run
      size_le := by grw [size_prod, C.size_le, size_pi, short, Fintype.card_fin, add_mul, add_assoc]
      owns := C.owns.comp_fst
      outs := by first_order [easy, C.owns]
      words := ?words
      unique x t := ?unique
      out_run x j := by simp [run, C.out_run, ((C.unique x _).2 rfl).1 j] }⟩
    case words =>
      simp only [word, Fin.forall_fin_add, Fin.append_left, Fin.append_right]
      exact ⟨fun c b => (C.words c b).comp_fst, fun d b => by cases b <;> first_order [C.outs]⟩
    -- The old channels fix the old states `t`, and then the new channels fix `y`.
    obtain ⟨t, y, rfl⟩ : ∃ t' y, t = Function.prod t' y := ⟨_, _, rfl⟩
    calc _ ↔ ((∀ j, C.own (t j) = (j, x j)) ∧
              ∀ j c, C.word c true (t j) = C.word c false (t (j + C.δ c))) ∧
            ∀ j d, paddedCode w (y j d) = paddedCode w (C.out (t (j + δ' d))) := by
          simp [word, new, Fin.forall_fin_add, forall_and, and_assoc]
      _ ↔ t = C.run x ∧ ∀ j d, y j d = C.out (t (j + δ' d)) := by
          simp only [C.unique, (paddedCode_injective short).eq_iff]
      _ ↔ Function.prod t y = run x := by simp +contextual [run, funext_iff, forall_and]

end Circuit
