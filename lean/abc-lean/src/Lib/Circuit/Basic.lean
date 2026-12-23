import Lib.Circuit.Code
import Lib.Growth.Scale

/-!
# Boolean circuits

This file defines the circuits of step 1 (Seed). Data are written as bit strings (`HasCode`). A
*gate* is a look-up table: it reads a string of `ℓ + 8` bits, each an input bit, a constant or an
output of an earlier gate, and puts out any functions of this string (`Computes`). The `8` bits
suffice for the connectives, and a large `ℓ` serves to look up a row of a table. The *size* of a
circuit is the number of its gates (`HasCircuitOfSize`); sizes add up under composition and pairing.

Levels take the place of "polynomial size". A map has a circuit *of level* `s` (`HasCircuitOfLevel`;
it is *easy*) if at most `σ s` gates compute the bits of its value from those of its argument. Here
`σ` is an increasing sequence with `(σ s) ^ 2 ≤ σ (s + 1)` (`GrowthScale`), so adding or multiplying
two numbers of gates costs one level. In step 1, `σ s = B ^ τ s` for a fixed scale `τ` and a
large base `B`; a fixed level then means a size polynomial in `B`.

Copying bits costs no level (`copy`), and a map on at most `ℓ + 8` bits has a circuit of every level
(`table`). Composites, pairs, families of `σ s` maps and loops of `σ s` rounds cost one level each
(`comp`, `prodMk`, `pi`, `foldr`). `Lib.Circuit.Logic` builds on these rules, and
`Lib.Circuit.Compile` turns a circuit into a system of constraints.

Reference: Arora, Barak, Computational Complexity, 2009, §6.1.
-/

open Finset Classical
open Fintype (card)

namespace Circuit

variable {α β γ J : Type} [HasCode α] [HasCode β] [HasCode γ] {ℓ n : ℕ}

/-! ### Gates -/

/-- The gates `G` compute the bit `u x` from the code of the input `x`. A gate is recorded as the
map `w` that sends `x` to the string of `n` bits that the gate reads. No wiring is recorded: the
induction supplies it, and excludes cycles, since a gate can be used only once its bits are
computed. All functions of the string count as outputs of one gate; this is harmless, as
`Lib.Circuit.Compile` spends one variable on the string and none on the outputs.

For example, on inputs `x = (a, b, c)` of three bits the gates `x ↦ (a, b)` and `x ↦ (a ∧ b, c)`
compute `(a ∧ b) ∨ c`. The first puts out `a ∧ b`, and the second the disjunction of its two
bits. -/
inductive Computes (G : Finset (α → Bits n)) : (α → Bool) → Prop
  /-- Constants are given. -/
  | const (b : Bool) : Computes G fun _ => b
  /-- The bits of the input are given. -/
  | input (p : BitIndex α) : Computes G fun x => code x p
  /-- A gate whose bits are computed puts out every function `F` of them. -/
  | gate {w : α → Bits n} (mem : w ∈ G) (reads : ∀ i, Computes G fun x => w x i)
      (F : Bits n → Bool) : Computes G fun x => F (w x)

/-- **Substitution.** Let the gates `F` read the code of `g x` in place of their own input. If these
gates lie in `K`, and `K` computes the bits of `g x`, then `K` computes all that `F` does. -/
theorem Computes.comp {F : Finset (β → Bits n)} {K : Finset (α → Bits n)} {g : α → β} {u}
    (hu : Computes F u) (inputs : ∀ p, Computes K fun x => code (g x) p)
    (gates : ∀ w ∈ F, w ∘ g ∈ K) : Computes K fun x => u (g x) := by
  induction hu with
  | const b => exact .const b
  | input p => exact inputs p
  | gate mem _ Φ ih => exact .gate (gates _ mem) ih Φ

theorem Computes.mono {G H : Finset (α → Bits n)} {u : α → Bool} (hu : Computes G u)
    (sub : G ⊆ H) : Computes H u :=
  hu.comp (g := id) .input sub

/-- Each bit of a padded codeword is an input bit or a constant. -/
theorem Computes.paddedCode {G : Finset (α → Bits n)} {m} (i) :
    Computes G fun x => paddedCode m x i := by
  unfold Circuit.paddedCode
  split_ifs
  · exact .input _
  · exact .const false

/-! ### The size of a circuit -/

variable (n) in
/-- The map `g` has a circuit of size `m`: at most `m` gates, which read `n` bits each, compute all
bits of the code of `g x`. -/
def HasCircuitOfSize (m : ℕ) (g : α → β) : Prop :=
  ∃ G : Finset (α → Bits n), #G ≤ m ∧ ∀ p, Computes G fun x => code (g x) p

namespace HasCircuitOfSize

variable {k m : ℕ}

theorem mono {g : α → β} (h : HasCircuitOfSize n k g) (le : k ≤ m) : HasCircuitOfSize n m g :=
  h.imp fun _ => .imp_left le.trans'

/-- **Sizes add up under composition.** The gates of `f` read the output of the gates of `g` in
place of their own input. -/
theorem comp {f : β → γ} {g : α → β} (hf : HasCircuitOfSize n k f) (hg : HasCircuitOfSize n m g) :
    HasCircuitOfSize n (k + m) fun x => f (g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  refine ⟨F.image (· ∘ g) ∪ G, by grw [card_union_le, card_image_le, F_le, G_le], fun p => ?_⟩
  exact (hF p).comp (fun q => (hG q).mono subset_union_right)
    fun _ mem => mem_union_left _ (mem_image_of_mem _ mem)

/-- Sizes add up under pairing. -/
theorem prodMk {f : γ → α} {g : γ → β} (hf : HasCircuitOfSize n k f) (hg : HasCircuitOfSize n m g) :
    HasCircuitOfSize n (k + m) fun x => (f x, g x) := by
  obtain ⟨F, F_le, hF⟩ := hf
  obtain ⟨G, G_le, hG⟩ := hg
  refine ⟨F ∪ G, by grw [card_union_le, F_le, G_le], ?_⟩
  rintro (p | p)
  · exact (hF p).mono subset_union_left
  · exact (hG p).mono subset_union_right

end HasCircuitOfSize

/-! ### Maps with a circuit of a given level -/

variable [Fintype J] {σ : GrowthScale} {s : ℕ}

variable (ℓ σ s) in
/-- The map `g` has a circuit *of level* `s`: a circuit of size `σ s` whose gates read `ℓ + 8` bits
each. The `8` bits suffice for the connectives of `Lib.Circuit.Logic`, whatever `ℓ` is; a large `ℓ`
lets a gate look up a row of a table with `2 ^ ℓ` rows. If the `σ s` are powers of a parameter, a
fixed level means polynomial size. -/
@[fun_prop] def HasCircuitOfLevel (g : α → β) : Prop := HasCircuitOfSize (ℓ + 8) (σ s) g

namespace HasCircuitOfLevel

/-- A circuit of level `s` is one of every higher level. -/
theorem mono {g : α → β} (h : HasCircuitOfLevel ℓ σ s g) ⦃t⦄ (le : s ≤ t) :
    HasCircuitOfLevel ℓ σ t g :=
  HasCircuitOfSize.mono h (σ.mono le)

theorem congr {f g : α → β} (h : HasCircuitOfLevel ℓ σ s g)
    (e : ∀ x, f x = g x) : HasCircuitOfLevel ℓ σ s f := by rwa [funext e]

@[fun_prop] theorem id : HasCircuitOfLevel ℓ σ s fun x : α => x := ⟨∅, by simp, .input⟩

@[fun_prop] theorem const (b : β) : HasCircuitOfLevel ℓ σ s fun _ : α => b :=
  ⟨∅, by simp, fun _ => .const _⟩

/-- Filling up a codeword with zeros has a circuit of every level; the proof uses no gate. -/
@[fun_prop] theorem paddedCode : HasCircuitOfLevel ℓ σ s (paddedCode n : α → _) :=
  ⟨∅, by simp, fun p => .paddedCode p.1⟩

/-- The composite of two maps with circuits of level `s` has a circuit of level `s + 1`. -/
@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => f (g x) :=
  (HasCircuitOfSize.comp hf hg).mono (σ.add_le le_rfl le_rfl)

/-- A circuit may ignore a part of its input at no cost. -/
theorem comp_fst {f : α → γ} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun z : α × β => f z.1 :=
  HasCircuitOfSize.comp (m := 0) h ⟨∅, le_rfl, fun p => .input (α := α × β) (Sum.inl p)⟩

/-- The pair of two maps with circuits of level `s` has a circuit of level `s + 1`. -/
@[fun_prop] theorem prodMk {f : γ → α} {g : γ → β} (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) : HasCircuitOfLevel ℓ σ (s + 1) fun x => (f x, g x) :=
  (HasCircuitOfSize.prodMk hf hg).mono (σ.add_le le_rfl le_rfl)

/-- If `f` has a circuit of level `s` and each bit `p` of the code of `g x` is the bit `r p` of the
code of `f x`, then `g` has a circuit of level `s`. -/
theorem copy {f : γ → α} {g : γ → β} (h : HasCircuitOfLevel ℓ σ s f) (r : BitIndex β → BitIndex α)
    (hr : ∀ x p, code (f x) (r p) = code (g x) p := by exact fun _ _ => rfl) :
    HasCircuitOfLevel ℓ σ s g := by
  obtain ⟨G, few, computes⟩ := h
  exact ⟨G, few, fun p => by simpa only [hr] using computes (r p)⟩

@[fun_prop] theorem fst {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).1 := h.copy .inl

@[fun_prop] theorem snd {f : γ → α × β} (h : HasCircuitOfLevel ℓ σ s f) :
    HasCircuitOfLevel ℓ σ s fun x => (f x).2 := h.copy .inr

@[fun_prop] theorem apply (j : J) : HasCircuitOfLevel ℓ σ s fun x : J → α => x j := id.copy (j, ·)

/-- A family of at most `σ s` maps, each with a circuit of level `s`, has a circuit of level
`s + 1`. -/
@[fun_prop] theorem pi {f : γ → J → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun x => f x j)
    (few : card J ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) fun x j => f x j := by
  choose G G_le hG using h
  refine ⟨univ.biUnion G, ?_, fun (j, p) => (hG j p).mono (subset_biUnion_of_mem G (mem_univ j))⟩
  exact (card_biUnion_le_card_mul _ _ _ fun j _ => G_le j).trans (σ.mul_le few le_rfl)

/-- If the code of `g x` has at most `σ s` bits, each with a circuit of level `s`, then `g` has a
circuit of level `s + 1`. -/
theorem of_bits {g : α → β} (h : ∀ p, HasCircuitOfLevel ℓ σ s fun x => code (g x) p)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) g :=
  (pi h (by simpa)).copy (·, ())

omit [Fintype J] in
/-- **Loops.** Let a value, at first the constant `a`, be updated once for each of at most `σ s`
indices `j`, from its old value and the input `x`, by circuits of level `s`. Then the last value has
a circuit of level `s + 1`. -/
theorem foldr {f : γ → J → α → α} (h : ∀ j, HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 j z.2)
    (a : α) (l : List J) (short : l.length ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 1) fun x => l.foldr (f x) a := by
  have steps (l : List J) :
      HasCircuitOfSize (ℓ + 8) (l.length * σ s) fun x => l.foldr (f x) a := by
    induction l with
    | nil => exact ⟨∅, by simp, fun p => .const (code a p)⟩
    | cons j l ih =>
      -- The gates of the step `j` read the input, which takes no gate, and the old value.
      have input : HasCircuitOfSize (ℓ + 8) 0 fun x : γ => x := ⟨∅, le_rfl, .input⟩
      exact (HasCircuitOfSize.comp (h j) (input.prodMk ih)).mono (by simp [add_mul, add_comm])
  exact (steps l).mono (σ.mul_le short le_rfl)

/-- **Tables.** Every map on codes of at most `ℓ + 8` bits has a circuit of every level. The proof
uses one gate, which reads the padded codeword. -/
theorem table (g : α → β) (few : size α ≤ ℓ + 8 := by simp; try omega) :
    HasCircuitOfLevel ℓ σ s g := by
  obtain ⟨F, rfl⟩ := (paddedCode_injective few).surjective_comp_right g
  exact ⟨{Circuit.paddedCode _}, σ.one_le s,
    fun p => .gate (mem_singleton_self _) .paddedCode fun w => code (F w) p⟩

end HasCircuitOfLevel

end Circuit
