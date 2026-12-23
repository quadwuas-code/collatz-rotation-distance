import Mathlib

/-!
# Balanced maps: maps with fibres of equal size

A balanced map takes the uniform distribution to the uniform distribution; `Independent` defines
uniform random variables by this notion. The steps Gaussian model and Digits (3 and 5) attach to
variables filtrations that are equivariant under permutations of the sample space. So they need two
variables with the same law to differ by a permutation, and bijections replace measures.

A map `f : α → β` is balanced (`Discrete.IsBalanced`) if, for some bijection of `α` with a product
`β × γ`, it is the first projection. For finite sets this says that all fibres have the same size.
Examples are bijections, projections of a product onto some coordinates, and surjective group
homomorphisms such as `ZMod 6 → ZMod 3`. No map from three points to two is balanced.

Main results, for a finite nonempty source: two balanced maps `α → β` differ by a permutation of `α`
(`IsBalanced.exists_perm`), and if `f` and `g ∘ f` are balanced, so is `g` (`IsBalanced.of_comp`).
-/

open Function

namespace Discrete

variable {α β γ δ : Type} {f f' : α → β}

/-- A map `f : α → β` is balanced if it is the first coordinate of a bijection of `α` with a product
`β × γ`. For finite sets this says that all fibres of `f` have the same size, so that `f` takes the
uniform distribution to the uniform distribution. -/
def IsBalanced (f : α → β) : Prop := ∃ (γ : Type) (r : α → γ), Bijective fun a => (f a, r a)

theorem isBalanced_fst : IsBalanced (Prod.fst : α × β → α) := ⟨_, Prod.snd, bijective_id⟩

theorem isBalanced_snd : IsBalanced (Prod.snd : α × β → β) := ⟨_, Prod.fst, Prod.swap_bijective⟩

namespace IsBalanced

theorem of_bijective (hf : Bijective f) : IsBalanced f :=
  ⟨Unit, fun _ => (), (Equiv.prodPUnit β).symm.bijective.comp hf⟩

/-- A composite of balanced maps is balanced. -/
theorem comp {g : β → γ} : IsBalanced g → IsBalanced f → IsBalanced (g ∘ f) :=
  fun ⟨_, _, hg⟩
    ⟨_, _, hf⟩ => ⟨_, _, (Equiv.prodAssoc ..).bijective.comp ((hg.prodMap bijective_id).comp hf)⟩

/-- The product of two balanced maps is balanced. -/
theorem prodMap {g : γ → δ} : IsBalanced f → IsBalanced g → IsBalanced (Prod.map f g) :=
  fun ⟨_, _, hf⟩ ⟨_, _, hg⟩ => ⟨_, _, (Equiv.prodProdProdComm ..).bijective.comp (hf.prodMap hg)⟩

/-- The product of a family of balanced maps is balanced. -/
theorem piMap {σ : Type} {α β : σ → Type} {f : ∀ i, α i → β i} (hf : ∀ i, IsBalanced (f i)) :
    IsBalanced (Pi.map f) := by
  choose γ r bijective using hf
  exact ⟨_, _, (Equiv.arrowProdEquivProdArrow ..).bijective.comp (.piMap bijective)⟩

/-- A balanced map with a nonempty source is surjective. The map from the empty set to any set is
balanced too, as all its fibres are empty. -/
theorem surjective [Nonempty α] : IsBalanced f → Surjective f := fun ⟨_, r, hf⟩ =>
  have := Nonempty.map r ‹_›
  Prod.fst_surjective.comp hf.2

/-- A map whose fibres are all in bijection with one set is balanced. -/
theorem of_fibre_equiv (e : ∀ b, {a // f a = b} ≃ γ) : IsBalanced f :=
  ⟨_, _, ((Equiv.sigmaFiberEquiv f).symm.trans (.sigmaEquivProdOfEquiv e)).bijective⟩

/-- A surjective homomorphism of groups is balanced: its fibres are the cosets of the kernel. -/
theorem of_surjective_addMonoidHom [AddGroup α] [AddGroup β] (f : α →+ β) (hf : Surjective f) :
    IsBalanced f :=
  of_fibre_equiv (f.fiberEquivKerOfSurjective hf)

/-! ### The main results, by counting fibres -/

variable [Finite α] [Nonempty α]

/-- Under a balanced map `α → β`, with `α` finite and nonempty, the preimage of a set of `n` points
has `n |α| / |β|` points. -/
theorem card_preimage (hf : IsBalanced f) (p : β → Prop) :
    Nat.card {a // p (f a)} = Nat.card {b // p b} * (Nat.card α / Nat.card β) := by
  have := Finite.of_surjective f hf.surjective
  have := Nonempty.map f ‹_›
  obtain ⟨γ, r, bijective⟩ := hf
  let e := Equiv.ofBijective _ bijective
  have part : {a // p (f a)} ≃ {b // p b} × γ :=
    (e.subtypeEquiv fun _ => .rfl).trans Equiv.prodSubtypeFstEquivSubtypeProd
  simp [Nat.card_congr part, Nat.card_congr e, Nat.card_pos]

/-- **Balanced maps differ by a permutation.** For two balanced maps `f`, `f'` from a finite
nonempty set to the same set there is a permutation `e` of the source with `f ∘ e = f'`. -/
theorem exists_perm (hf : IsBalanced f) (hf' : IsBalanced f') : ∃ e : Equiv.Perm α, f ∘ e = f' :=
  have same (b) : Nat.card {a // f' a = b} = Nat.card {a // f a = b} :=
    (hf'.card_preimage (· = b)).trans (hf.card_preimage (· = b)).symm
  ⟨_, funext (Equiv.ofFiberEquiv_map fun b => (Finite.card_eq.1 (same b)).some)⟩

/-- **Cancellation of a balanced map.** If `g ∘ f` and `f` are balanced and the source of `f` is
finite and nonempty, then `g` is balanced. -/
theorem of_comp {g : β → γ} (h : IsBalanced (g ∘ f)) (hf : IsBalanced f) : IsBalanced g := by
  -- Count a fibre of `g ∘ f` in two ways.
  have := Finite.of_surjective f hf.surjective
  let k := Nat.card α / Nat.card β
  have ne : k ≠ 0 := fun zero => by simpa [k, zero, Nat.card_pos.ne'] using hf.card_preimage ⊤
  have fibre (c) : Nat.card {b // g b = c} * k = Nat.card α / Nat.card γ := by
    simpa [k, ← hf.card_preimage] using h.card_preimage (· = c)
  exact of_fibre_equiv fun c => Finite.equivFinOfCardEq (Nat.eq_div_of_mul_eq_left ne (fibre c))

end IsBalanced

/-! ### Further examples -/

theorem isBalanced_id : IsBalanced (id : α → α) := .of_bijective bijective_id

/-- The projection of a product onto a family of distinct coordinates is balanced. -/
theorem isBalanced_restrict {σ τ : Type} {α : σ → Type} {i : τ → σ} (hi : Injective i) :
    IsBalanced fun (a : ∀ s, α s) t => a (i t) := by
  classical
  exact (IsBalanced.of_bijective
    (Equiv.piCongrLeft (fun s : Set.range i => α s) (.ofInjective i hi)).symm.bijective).comp
    ⟨_, _, (Equiv.piEquivPiSubtypeProd (· ∈ Set.range i) α).bijective⟩

/-- The projection of a product onto one coordinate is balanced. -/
theorem isBalanced_eval {σ : Type} {α : σ → Type} (s : σ) : IsBalanced fun a : ∀ s, α s => a s := by
  classical exact ⟨_, _, (Equiv.piSplitAt s α).bijective⟩

/-- The shear `(a, b) ↦ (a + κ b, b)` is a bijection. -/
theorem bijective_shear [AddGroup α] (κ : β → α) : Bijective fun q : α × β => (q.1 + κ q.2, q.2) :=
  (Equiv.prodCongrLeft fun b => .addRight (κ b)).bijective

end Discrete
