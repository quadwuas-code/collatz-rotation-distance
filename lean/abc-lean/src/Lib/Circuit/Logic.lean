import Lib.Circuit.Basic

/-!
# Circuits for connectives, quantifiers and case distinctions

The tests that the processors run in the diagonal argument of step 1 (Seed) are written as logical
formulas; this file gives the rules that turn such a formula into a circuit. Values are written as
bit strings (`HasCode`), of length `size α` for the type `α`. A map `f` has a circuit of *level* `s`
(`HasCircuitOfLevel ℓ σ s f`) if at most `σ s` gates of `ℓ + 8` bits each compute it, where `σ` is
a `GrowthScale`, a sequence of bounds with `σ s ^ 2 ≤ σ (s + 1)`.

The level rises by a constant under connectives, quantifiers over at most `σ s` indices (`any`), and
tests of equality (`eq`) and case distinctions (`ite`, `optionElim`) with values of at most `σ s`
bits; operations on multisets are rewritten as operations on arrays. Only the constancy of the
increments `+ 10`, `+ 15`, … matters. The output is built bit by bit, and a quantifier is a loop
over its range. The tactic `first_order` applies the rules along a formula, as in `optionElim`; it
and its rewriting lemmas come first and may be skipped.
-/

open Finset
open Fintype (card)

namespace Circuit

/-! ### The tactics

The lemmas here give the normal forms for `first_order`: `→`, `∨` and `∀` are written with `¬`, `∧`
and `∃`, a quantifier over the entries of an array runs over its places, and functions on optional
values and disjoint unions are written with `Option.elim`. -/

theorem exists_mem_iff_elim {α : Type} {o : Option α} {p} : (∃ a ∈ o, p a) ↔ o.elim False p := by
  cases o <;> simp

theorem exists_entry_iff {α J : Type} {x : J → Option α} {p : α → Prop} :
    (∃ a, (∃ j, x j = some a) ∧ p a) ↔ ∃ j, ∃ a ∈ x j, p a := by aesop

section
variable {α β δ : Type} [HasCode β] (f : α → δ) (g : β → δ)

theorem optionMap_eq_elim (o : Option α) : o.map f = o.elim none (some ∘ f) := by cases o <;> rfl

theorem sumElim_eq_elim : Sum.elim f g =
    fun e => e.getLeft?.elim (g (e.getRight?.getD (Classical.arbitrary β))) f :=
  funext (Sum.rec (fun _ => rfl) fun _ => rfl)

end

/-- Proves the side conditions of the closure rules: that one level is at most another, or that the
length of a code or the cardinality of a type is at most `σ s`. Sums and products are bounded term
by term, at one level each; numerals and exponents are bounded by `σ.dim s ≥ s + 2`, the bound for
exponents of the scale. -/
macro "level" : tactic => `(tactic| repeat' first
  | with_reducible first
    | (apply GrowthScale.le_size_of_level_le
       first | assumption | exact le_rfl
       first | decide | omega)
    | apply GrowthScale.add_le | apply GrowthScale.mul_le | apply And.intro
    | refine GrowthScale.pow_le_size_succ_of_le_dim ?_
        (GrowthScale.le_dim_of_le_add_two (by first | decide | omega))
  | rw [size_prod] | rw [size_pi] | rw [size_option] | rw [size_sum] | rw [size_shortList]
  | rw [size_fin_two_pow]
  | simp only [size_bool, size_prop, card_bitIndex, card_univ, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_prod, Fintype.card_sum]
  | with_reducible first
    | exact GrowthScale.le_size_of_le_dim
        (GrowthScale.le_dim_of_le_add_two (by first | decide | omega)) le_rfl
    | decide | omega)

/-- Proves a goal `HasCircuitOfLevel ℓ σ s f` by writing derived operations in terms of basic ones
and applying the closure rules along the expression for `f`. Circuits given in brackets may be used
at their own level and at all higher ones. The universe in `not_exists_not` restricts it to
quantifiers over types, so that implications keep their own rule. -/
macro (name := firstOrder) "first_order" : tactic => `(tactic| (
  try simp +zetaDelta only [← not_and_not_right, or_iff_not_and_not, ← not_exists_not.{1}, ne_eq,
    not_not, ← List.head?_eq_none_iff, List.head?_eq_getElem?, exists_mem_iff_elim,
    optionMap_eq_elim, sumElim_eq_elim, Sum.map, Prod.map_def,
    Function.comp_def, id_eq, Multiset.count_eq_card_filter_eq, singleton_eq_items,
    map_univ_eq_items, ShortList.coe_eq_items, sum_items, map_items, filter_items,
    items_add_items, nsmul_items, optionElim_items, bind_items, mem_items, exists_entry_iff]
  fun_prop (disch := level)))

@[inherit_doc firstOrder]
macro "first_order" " [" hs:term,* "]" : tactic => `(tactic| (
  $[have := ($hs).mono]*
  first_order))

variable {α β γ J : Type} [HasCode α] [HasCode β] [HasCode γ] [Fintype J] {ℓ s : ℕ}
  {σ : GrowthScale}

namespace HasCircuitOfLevel

/-! ### Connectives and quantifiers -/

/-- Negation is one gate. -/
@[fun_prop] theorem not : HasCircuitOfLevel ℓ σ s Not := table _

/-- Conjunction is one gate. -/
@[fun_prop] theorem and : HasCircuitOfLevel ℓ σ s fun z : Prop × Prop => z.1 ∧ z.2 := table _

/-- A circuit of level `s + 10` decides whether one of at most `σ s` conditions holds (`∃ j`). With
`not` this gives `∀ j`. -/
@[fun_prop] theorem any (few : card J ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 10) fun r : J → Prop => ∃ j, r j := by
  have loop : HasCircuitOfLevel ℓ σ (s + 10) fun r : J → Prop =>
      univ.toList.foldr (r · ∨ ·) False :=
    foldr (fun j => by first_order) _ _ (by rw [length_toList]; level)
  have value (r : J → Prop) (l : List J) : l.foldr (r · ∨ ·) False ↔ ∃ j ∈ l, r j := by
    induction l <;> simp [*]
  simpa [value] using loop

/-! ### Equations and cases -/

/-- Each bit of the code of a value costs no more than the value. -/
@[fun_prop] theorem bit {f : γ → α} (hf : HasCircuitOfLevel ℓ σ s f) (i) :
    HasCircuitOfLevel ℓ σ s fun x => code (f x) i := hf.copy fun _ => i

/-- Equality of two values of at most `σ s` bits is decided by a circuit of level `s + 15`: all
bits agree. -/
@[fun_prop] theorem eq (short : size α ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 15) fun z : α × α => z.1 = z.2 := by
  -- One gate compares two bits.
  have same : HasCircuitOfLevel ℓ σ s fun z : Bool × Bool => z.1 = z.2 := table _
  simp only [← code_injective.eq_iff (α := α), funext_iff]
  first_order [same]

/-- If a condition and two values of at most `σ s` bits have circuits of level `s`, then the value
selected by the condition has a circuit of level `s + 4`. -/
@[fun_prop] theorem ite {p : γ → Prop} {_ : DecidablePred p} {f g : γ → α}
    (hp : HasCircuitOfLevel ℓ σ s p) (hf : HasCircuitOfLevel ℓ σ s f)
    (hg : HasCircuitOfLevel ℓ σ s g) (short : size α ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 4) fun x => if p x then f x else g x := by
  classical
  refine of_bits (fun i => ?_) (by level)
  have reads := (hp.mono s.le_succ).prodMk ((hf.bit i).prodMk (hg.bit i))
  exact ((table fun (a, b, c) => if a then b else c).comp reads).congr fun x => by
    split_ifs with h <;> simp [h]

/-! ### Optional values, disjoint unions and short lists

The maps into `Option α` and `α ⊕ β` add constant bits to a codeword, and the maps out of them copy
some of its bits. So each costs at most two levels. -/

@[fun_prop] theorem some : HasCircuitOfLevel ℓ σ (s + 1) (some : α → Option α) :=
  (const true).prodMk id

@[fun_prop] theorem isSome : HasCircuitOfLevel ℓ σ s (Option.isSome : Option α → Bool) :=
  id.copy Sum.inl

@[fun_prop] theorem getD :
    HasCircuitOfLevel ℓ σ s fun o : Option α => o.getD (Classical.arbitrary α) := id.copy Sum.inr

/-- A case distinction on an optional value `o x`, with the result `d x` if it is absent and `f x a`
if it is `a`, costs 20 levels, if the results have at most `σ s` bits. -/
@[fun_prop] theorem optionElim {o : γ → Option α} {d : γ → β} {f : γ → α → β}
    (ho : HasCircuitOfLevel ℓ σ s o) (hd : HasCircuitOfLevel ℓ σ s d)
    (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2) (short : size β ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 20) fun x => (o x).elim (d x) (f x) := by
  have cases : HasCircuitOfLevel ℓ σ (s + 20) fun x =>
      if (o x).isSome then f x ((o x).getD (Classical.arbitrary α)) else d x := by
    first_order [ho, hd, hf]
  exact cases.congr fun x => by cases o x <;> rfl

@[fun_prop] theorem inl : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inl : α → α ⊕ β) :=
  some.prodMk (const none)

@[fun_prop] theorem inr : HasCircuitOfLevel ℓ σ (s + 2) (Sum.inr : β → α ⊕ β) :=
  (const none).prodMk some

@[fun_prop] theorem getLeft? : HasCircuitOfLevel ℓ σ s (Sum.getLeft? : α ⊕ β → _) := id.copy Sum.inl

@[fun_prop] theorem getRight? : HasCircuitOfLevel ℓ σ s (Sum.getRight? : α ⊕ β → _) :=
  id.copy Sum.inr

/-- The entry at one of the `Q` positions of a short list costs no more than the list. -/
@[fun_prop] theorem getElem? {Q i : ℕ} {l : γ → ShortList α Q} (hl : HasCircuitOfLevel ℓ σ s l)
    (low : i < Q) : HasCircuitOfLevel ℓ σ s fun x => (l x).1[i]? := hl.copy (⟨i, low⟩, ·)

variable {l : γ → ShortList α}

/-- Applying a map `f x` to each entry of a list `l x` of at most four values costs 25 levels, if
the images have at most `σ s` bits. -/
@[fun_prop] theorem shortList_map {f : γ → α → β} (hl : HasCircuitOfLevel ℓ σ s l)
    (hf : HasCircuitOfLevel ℓ σ s fun z : γ × α => f z.1 z.2)
    (short : size β ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 25) fun x => (l x).map (f x) := by
  change HasCircuitOfLevel ℓ σ _ fun x (i : Fin 4) => ((l x).1.map (f x))[i.1]?
  simp only [List.getElem?_map]
  first_order [hl, hf]

end HasCircuitOfLevel

end Circuit
