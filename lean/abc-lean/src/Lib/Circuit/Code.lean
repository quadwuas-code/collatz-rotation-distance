import Lib.Circuit.Defs

/-!
# Binary codes of finite data

This file fixes how finite data are written as bit strings, so that the circuits of step 1 (Seed)
can read and write them (`Lib.Circuit.Basic`). A *code* on a type `α` (`HasCode`, the main object)
writes each value as a string of `size α` bits, its *codeword*. Being a codeword must be a
conjunction of conditions on two bits each (`IsCheckedOnPairs`). So constraints on pairs of
variables, the form to which `Lib.Circuit.Compile` reduces all circuits, can say that guessed bits
spell a value.

A bit has length `1` and a number below `2 ^ n` length `n`. Lengths add for pairs, a function
`J → α` has `card J * size α` bits, and an optional value has one bit more than the value. Optional
values, disjoint unions and lists of bounded length (`ShortList`) are coded as subsets of such
types (`HasCode.comap`). A codeword may be filled up with zeros to a given length (`paddedCode`),
and the order `codeOrder` of the codewords serves to sort any coded data. The file begins with
arrays `J → Option α`, whose places may be empty; such an array stands for the multiset of its
entries (`items`), which is how circuits handle multisets.

Reference: Jeavons, Cohen, Cooper, Constraints, consistency and closure, Artificial Intelligence
101, 1998 (decomposable relations).
-/

open Finset
open Fintype (card)

theorem Multiset.map_finsetSum {α β J : Type} (f : α → β) (m : J → Multiset α) (s : Finset J) :
    (∑ j ∈ s, m j).map f = ∑ j ∈ s, (m j).map f :=
  map_sum (mapAddMonoidHom f) ..

namespace Circuit

variable {α β J K : Type} [Fintype J] [Fintype K] {n Q : ℕ}

/-! ### Arrays and lists -/

section Items
variable (x : J → Option α)

/-- The multiset of the entries of an array `x` whose places `j` may be empty (`x j = none`), with
multiplicities: the array `(some a, none, some a)` has the items `{a, a}`. -/
def items : Multiset α := univ.1.filterMap x

@[simp] theorem mem_items {a} : a ∈ items x ↔ ∃ j, x j = some a := by
  simp [items]

/-- The sum of `f` over the entries of an array is the sum over all places, an empty place
contributing `0`. -/
theorem sum_map_items {M : Type} [AddCommMonoid M] (f : α → M) :
    ((items x).map f).sum = ∑ j, (x j).elim 0 f := by
  rw [items, Multiset.filterMap_eq_bind, Multiset.map_bind, Multiset.sum_bind]
  refine sum_congr rfl fun j _ => ?_
  cases x j <;> simp

/-- The multiset of entries is the sum of the singletons at the nonempty places. -/
theorem items_eq_sum : items x = ∑ j, (x j).elim 0 ({·}) := by
  rw [← sum_map_items, Multiset.sum_map_singleton]

/-- An array has at most as many entries as places. -/
theorem card_items_le : (items x).card ≤ card J := by
  grw [items, ← coe_toList, Multiset.filterMap_coe, Multiset.coe_card, List.length_filterMap_le]
  simp

/-! Each operation on multisets below is an operation on arrays. The tactic `first_order` rewrites
with these equations, so that circuits meet no multisets but those of the form `items x`. -/

theorem singleton_eq_items (a : α) : {a} = items fun _ : Fin 1 => some a := by
  simp [items_eq_sum]

theorem map_univ_eq_items (f : J → α) : univ.1.map f = items fun j => some (f j) :=
  (congrFun (Multiset.filterMap_eq_map f) _).symm

/-- For the sum of the entries, add over the places. -/
theorem sum_items [AddCommMonoid α] : (items x).sum = ∑ j, (x j).elim 0 id := by
  rw [← sum_map_items, Multiset.map_id]

theorem map_items (f : α → β) : (items x).map f = items fun j => (x j).map f :=
  Multiset.map_filterMap ..

/-- A filter empties the places whose entries fail the test. -/
theorem filter_items (r : α → Prop) {_ : DecidablePred r} :
    (items x).filter r = items fun j => (x j).elim none fun a => if r a then some a else none := by
  rw [items, items, Multiset.filter_filterMap]
  congr with j : 1
  cases x j <;> simp [Option.filter]

/-- For a sum, put two arrays side by side. -/
theorem items_add_items (y : K → Option α) : items x + items y = items (Sum.elim x y) := by
  simp [items_eq_sum]

/-- For a multiple, repeat the array. -/
theorem nsmul_items (n : ℕ) : n • items x = items fun p : Fin n × J => x p.2 := by
  simp [items_eq_sum, Fintype.sum_prod_type]

/-- For a case distinction, put two arrays side by side and empty the one that does not apply. -/
theorem optionElim_items (o : Option β) (y : β → K → Option α) :
    o.elim (items x) (items <| y ·) =
      items (Sum.elim (fun j => o.elim (x j) fun _ => none) fun k => o.elim none (y · k)) := by
  cases o <;> simp [items_eq_sum]

/-- For a sum over the entries, replace each entry `a` by the array `f a`, and each empty place by
an empty array. -/
theorem bind_items (f : α → K → Option β) :
    (items x).bind (items <| f ·) = items fun p : J × K => (x p.1).elim none (f · p.2) := by
  rw [Multiset.bind, Multiset.join, sum_map_items, items_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  cases h : x j <;> simp [h, items_eq_sum]

end Items

/-- The entries of a list of length at most `Q`, padded to `Q` places, are the elements of the
list. -/
theorem items_places {l : List α} (le : l.length ≤ Q) : items (places Q l) = l := by
  induction l generalizing Q with
  | nil => simp [items_eq_sum]
  | cons a l ih =>
    obtain ⟨Q, rfl⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt le)
    rw [← Multiset.cons_coe, ← ih (Nat.le_of_succ_le_succ le)]
    simp [items_eq_sum, Fin.sum_univ_succ, places]

theorem ShortList.coe_eq_items (l : ShortList α Q) : l.1 = items fun i : Fin Q => l.1[i.1]? :=
  (items_places l.length_le).symm

/-- That a short list increases is a condition on pairs of places. -/
theorem ShortList.pairwise_iff (l : ShortList α Q) {r : α → α → Prop} :
    l.1.Pairwise r ↔ ∀ p q : Fin Q, p < q → ∀ u ∈ l.1[p.1]?, ∀ v ∈ l.1[q.1]?, r u v := by
  simp +contextual [List.pairwise_iff_getElem, Fin.forall_iff, List.getElem?_eq_some_iff]
  grind [l.length_le]

/-- An array whose empty places come last is a padded list. -/
theorem exists_places_eq {y : Fin Q → Option α}
    (last : ∀ p q, q ≤ p → (y p).isSome → (y q).isSome) :
    ∃ l : ShortList α Q, places Q l.1 = y := by
  -- If `n` places are filled, these are the first `n`. List their entries.
  let n := #{j | (y j).isSome}
  have filled {j : Fin Q} : j < n ↔ (y j).isSome := Fin.lt_card_filter_univ_iff_apply_of_imp _ last
  have le : n ≤ Q := by simpa using card_le_univ {j | (y j).isSome}
  refine ⟨⟨.ofFn fun i => (y (i.castLE le)).get (filled.1 i.2), by simpa⟩, funext fun j => ?_⟩
  simp +contextual [List.getElem?_ofFn, filled]

/-! ### Codes -/

/-- Let each *variable* `var u` be a function of a state `y`. The variables are *checked on pairs*
if values `η u`, any two of which occur together in some state, all occur in one state. In other
words, the families of values that occur are the solutions of constraints on pairs of variables. -/
def IsCheckedOnPairs {ι Y D : Type} (var : ι → Y → D) : Prop :=
  ∀ η : ι → D, (∀ u v, ∃ y, η u = var u y ∧ η v = var v y) →
    ∃ y, ∀ u, η u = var u y

/-- A binary code on a nonempty type `α`: an injective map to the bit strings indexed by a fixed
finite type, whose image, the set of *codewords*, is defined by conditions on pairs of bits. The
numbers below `7` in binary are not an example: any two bits of `111` occur together in one of
`110`, `101`, `011`, but `111` is no codeword. So numbers are coded only below a power of two. -/
class HasCode (α : Type) where
  /-- The positions of the bits. -/
  BitIndex : Type
  [fintypeBitIndex : Fintype BitIndex]
  [nonempty : Nonempty α]
  /-- The bits of a value. -/
  code : α → BitIndex → Bool
  code_injective : code.Injective
  /-- A string is a codeword if any two of its bits occur together in a codeword. -/
  isCheckedOnPairs_code : IsCheckedOnPairs fun p a => code a p

attribute [instance_reducible, instance] HasCode.fintypeBitIndex
attribute [instance low] HasCode.nonempty
export HasCode (BitIndex code code_injective isCheckedOnPairs_code)

/-- The number of bits in the code of a value of `α`. -/
def size (α : Type) [HasCode α] : ℕ := card (BitIndex α)

/-- The code on `α` that writes `a` as the codeword of `f a`. The hypothesis `onto` says that the
image of `f` is itself cut out by conditions on two bits: it contains each `b` whose codeword
agrees, at any two positions, with that of some element of the image. See `Option α` below. -/
abbrev HasCode.comap [HasCode β] [Nonempty α] (f : α → β) (injective : f.Injective)
    (onto : ∀ b, (∀ p q, ∃ a, code b p = code (f a) p ∧ code b q = code (f a) q) → ∃ a, f a = b) :
    HasCode α where
  BitIndex := BitIndex β
  code := code ∘ f
  code_injective := code_injective.comp injective
  isCheckedOnPairs_code u pairs := by
    obtain ⟨b, hb⟩ := isCheckedOnPairs_code u fun p q => (pairs p q).imp' f fun _ => id
    obtain ⟨a, rfl⟩ := onto b (by simpa [hb] using pairs)
    exact ⟨a, hb⟩

instance : HasCode Bool where
  BitIndex := Unit
  code w _ := w
  code_injective _ _ eq := congrFun eq ()
  isCheckedOnPairs_code u _ := ⟨u (), fun _ => rfl⟩

noncomputable instance : HasCode Prop :=
  .comap _ Equiv.propEquivBool.injective fun b _ => Equiv.surjective _ b

variable [HasCode α] [HasCode β]

instance : HasCode (α × β) where
  BitIndex := BitIndex α ⊕ BitIndex β
  code x := Sum.elim (code x.1) (code x.2)
  code_injective := by simp [Function.Injective, Sum.elim_eq_iff, code_injective.eq_iff]
  isCheckedOnPairs_code u pairs := by
    obtain ⟨a, ha⟩ : ∃ a, ∀ p, u (.inl p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inl p) (.inl q)).imp' Prod.fst fun _ => id
    obtain ⟨b, hb⟩ : ∃ b, ∀ p, u (.inr p) = code b p :=
      isCheckedOnPairs_code _ fun p q => (pairs (.inr p) (.inr q)).imp' Prod.snd fun _ => id
    exact ⟨(a, b), Sum.rec ha hb⟩

instance : HasCode (J → α) where
  BitIndex := J × BitIndex α
  code x p := code (x p.1) p.2
  code_injective _ _ eq := funext fun j => code_injective (funext (congrFun eq ⟨j, ·⟩))
  isCheckedOnPairs_code u pairs := by
    have part (j) : ∃ a, ∀ p, u (j, p) = code a p :=
      isCheckedOnPairs_code _ fun p q => (pairs (j, p) (j, q)).elim fun x bits => ⟨x j, bits⟩
    choose x hx using part
    exact ⟨x, fun p => hx p.1 p.2⟩

@[simp] theorem card_bitIndex : card (BitIndex α) = size α := rfl
@[simp] theorem size_bool : size Bool = 1 := rfl
@[simp] theorem size_prop : size Prop = 1 := rfl
@[simp] theorem size_prod : size (α × β) = size α + size β := Fintype.card_sum
@[simp] theorem size_pi : size (J → α) = card J * size α := Fintype.card_prod ..

/-- Data with a code are finite. -/
noncomputable instance (priority := low) : Fintype α :=
  @Fintype.ofFinite α (.of_injective code code_injective)

/-- An optional value is coded by a bit that says whether it is present, then by the value or a
fixed value `c`. The conditions on two bits are those of `α` and: if the first bit is `0`, then
the bit at `p` is that of `c`. For `Option Bool` the codewords are `0c`, `10` and `11`. -/
noncomputable instance : HasCode (Option α) :=
  .comap (fun o => (o.isSome, o.getD (Classical.arbitrary α)))
    (by rintro (_ | _) (_ | _) <;> simp) <| by
    rintro ⟨_ | _, a⟩ pairs
    · -- Together with the first bit `0`, each bit occurs in the code of `none` only.
      refine ⟨none, Prod.ext rfl (code_injective (funext fun p => ?_))⟩
      obtain ⟨_ | _, ⟨⟩, bit⟩ := pairs (.inl ()) (.inr p)
      exact bit.symm
    · exact ⟨a, rfl⟩

/-- An element of a disjoint union is coded as two optional values, exactly one of them present. -/
noncomputable instance : HasCode (α ⊕ β) :=
  .comap (fun x => (x.getLeft?, x.getRight?)) (by rintro (_ | _) (_ | _) <;> simp) <| by
    -- Look at the two bits that say which values are present.
    rintro ⟨a, b⟩ pairs
    obtain ⟨e, left : a.isSome = e.getLeft?.isSome, right : b.isSome = e.getRight?.isSome⟩ :=
      pairs (.inl (.inl ())) (.inr (.inl ()))
    cases a <;> cases b <;> cases e <;> simp_all

/-- A number below a power of two is coded by its binary digits. -/
instance : HasCode (Fin (2 ^ n)) where
  BitIndex := Fin n
  code a i := a.1.testBit i
  code_injective a b eq := by
    simpa [Nat.ofBits_testBit, Nat.mod_eq_of_lt, Fin.val_inj] using congrArg Nat.ofBits eq
  isCheckedOnPairs_code u _ := ⟨Fin.ofBits u, by simp⟩

instance {α : Type} : Nonempty (ShortList α Q) := ⟨[], by simp⟩

/-- A list of at most `Q` values is coded as `Q` optional values, its entries coming first. -/
noncomputable instance : HasCode (ShortList α Q) :=
  .comap _ places_injective fun y pairs => exists_places_eq fun i j _ => by
    -- The empty places of `y` come last, as any two places are filled or empty as in some such
    -- list.
    obtain ⟨l, hi, hj⟩ : ∃ l : ShortList α Q,
        (y i).isSome = l.1[i.1]?.isSome ∧ (y j).isSome = l.1[j.1]?.isSome :=
      pairs (i, .inl ()) (j, .inl ())
    simp only [hi, hj, isSome_getElem?]
    omega

/-- Strings of `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

variable (n) in
/-- The codeword of `a` as a string of `n` bits: its bits in a fixed order, followed by zeros. It is
meant for `size α ≤ n`; a longer codeword is cut off. -/
noncomputable def paddedCode (a : α) : Bits n := fun i =>
  if h : i < size α then code a ((Fintype.equivFinOfCardEq card_bitIndex).symm ⟨i, h⟩) else false

/-- A value is determined by its padded codeword, if there is room for all bits. -/
theorem paddedCode_injective (fits : size α ≤ n) : (paddedCode n : α → _).Injective :=
  fun a b eq => code_injective <| funext fun p => by
    simpa [paddedCode] using congrFun eq ((Fintype.equivFinOfCardEq card_bitIndex p).castLE fits)

variable (α) in
/-- The order of the codewords, read as binary numbers. It gives every coded type an order that
circuits can decide, for sorting (`Lib.Circuit.Sort`). -/
noncomputable abbrev codeOrder : LinearOrder α :=
  .lift' (fun a => Fin.ofBits (paddedCode (size α) a)) fun _ _ eq =>
    paddedCode_injective le_rfl (funext fun i => by simpa using congr(($eq).1.testBit i))

/-- The codewords are strictly and totally ordered. -/
instance (priority := low) : IsStrictTotalOrder α (codeOrder α).lt :=
  letI := codeOrder α
  inferInstance

@[simp] theorem size_option : size (Option α) = 1 + size α := size_prod (α := Bool)
@[simp] theorem size_sum : size (α ⊕ β) = size (Option α) + size (Option β) := size_prod
@[simp] theorem size_fin_two_pow : size (Fin (2 ^ n)) = n := Fintype.card_fin n

@[simp] theorem size_shortList : size (ShortList α Q) = Q * size (Option α) :=
  size_pi.trans (by rw [Fintype.card_fin])

attribute [irreducible] size

end Circuit
