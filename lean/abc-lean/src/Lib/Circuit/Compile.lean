import Lib.Circuit.Basic

/-!
# Checking a computation by constraints on pairs

This file has the main theorem on circuits for step 1 (Seed), the core of Tseitin's encoding. Let
the inputs of a circuit have a code defined by conditions on pairs of bits (`HasCode`). Take
variables that hold bits of the input, computed bits, and the string that each gate reads. Give each
variable a value, such that any two values occur together for some input. Going through the circuit,
we see that all values then occur for one input (`isCheckedOnPairs_of_computes`). So the inputs that
a circuit accepts correspond to the solutions of a small system of constraints on pairs of
variables, and `New.Seed.Uncrossing.Grid` draws their number as a planar grid.

Reference: Tseitin, On the complexity of derivation in propositional calculus, 1968; for variables
that stand for gates, Dechter, Pearl, Tree clustering for constraint networks, 1989 (dual graph);
for constraints on pairs, Montanari, Networks of constraints, Information Sciences 7, 1974.
-/

namespace Circuit

variable {α : Type} [HasCode α] {n : ℕ}

/-- **A computation is checked on pairs.** Let the code of the inputs be checked on pairs
(`HasCode`), and let the *variables* `var ν` be functions of the input whose bits the gates `G`
compute. Let every input bit be a bit of some variable, and let every gate whose bits are computed
be a variable. Then values of the variables, any two of which occur together for some input, all
occur for one input. -/
theorem isCheckedOnPairs_of_computes {V : Type} {G : Finset (α → Bits n)} {var : V → α → Bits n}
    (computed : ∀ ν i, Computes G fun y => var ν y i)
    (inputs : ∀ q, ∃ ν i, ∀ y, var ν y i = code y q)
    (gates : ∀ w ∈ G, (∀ i, Computes G fun y => w y i) → ∃ ν, var ν = w) :
    IsCheckedOnPairs var := by
  -- The values of the input bits form the code of an input `y`, as any two of them fit.
  intro η pairs
  choose holder place holder_eq using inputs
  obtain ⟨y, code_y⟩ : ∃ y : α, ∀ q, η (holder q) (place q) = code y q :=
    isCheckedOnPairs_code _ fun q q' => (pairs (holder q) (holder q')).imp (by grind)
  -- The values obey every dependence of a bit of one variable on another variable, since the two
  -- values occur together for some input.
  have follows {ν i} (μ) (F : Bits n → Bool) (holds : ∀ z, var ν z i = F (var μ z)) :
      η ν i = F (η μ) := by grind [pairs ν μ]
  -- Along the circuit, each computed bit `u` has its value at `y` in every variable that holds it.
  have right {u} (hu : Computes G u) {ν i} (holds : ∀ z, var ν z i = u z) : η ν i = u y := by
    induction hu generalizing ν i with
    | const b => exact follows ν (fun _ => b) holds
    | input q => rw [follows (holder q) (· (place q)) (by grind), code_y]
    | gate mem reads F ih =>
      obtain ⟨gate, rfl⟩ := gates _ mem reads
      have string : η gate = var gate y := funext fun j => ih j fun _ => rfl
      rw [follows gate F holds, string]
  exact ⟨y, fun ν => funext fun i => right (computed ν i) fun _ => rfl⟩

end Circuit
