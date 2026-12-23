import New.Seed.Diagonalization.Defs
import Lib.Circuit.FirstOrder
import Lib.Circuit.Sort
import Lib.Circuit.NextFit

/-!
# Listing configurations in sorted blocks

This file is the common part of the two evaluations in the diagonal argument of step 1 (`Evaluator`,
`PatchEvaluation`): a weighted count of graphs is a local value (`IsLocalValue`), computed by
`2 ^ k` nodes that guess, exchange a few words and run small circuits. The glossary of the folder is
in `Diagonalization.Defs`. A node has `ρ = σ 40` input bits, a word has `a ρ` bits, gates have
`ℓ + 8` bits, and weights are terms in `c + 1` variables.

A possible vertex (*site*) shows at most `a` short letters (darts with data), but may itself be as
long as a word, like a whole patch in `PatchEvaluation`. The sites have a partial order, and only
chains count (`OrderedVertexModel`). The nodes guess the increasing list of the sites of a
configuration, cut by next fit into blocks with at most `2 a` letters (`Lib.Circuit.NextFit`); so
they guess each set with at most `2 ^ k a` letters once. A node tests its block with the first site
of the next one. A word has room for this one site, or for the `O(a)` letters of a block in a
distributed sort, which pairs them up. Main result
(`OrderedVertexModel.IsEasy.exists_isLocalValue`): if small circuits compute the model and the sizes
obey the inequalities `HasEvaluatorSizes`, then one local value gives the value modulo one, plus
`1/4`, of each periodic model whose configurations are those of the model (`Imitates`).
-/

open Finset Circuit Classical

namespace PlaneNet

variable {k ρ n c a ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ} {α S E D : Type}

variable (k c α S E D) in
/-- A vertex model whose sites lie in a partially ordered set `S`; only sites that are comparable
may occur together. In `PatchEvaluation` the order is linear, and in `Evaluator` it excludes two
different guesses for one row of a table. Edges have names in `E` and data in `D`, the `2 ^ k` nodes
have data in `α`, and weights are terms in `c + 1` variables. -/
structure OrderedVertexModel where
  /-- The strict order. -/
  Precedes : S → S → Prop
  [isStrictOrder : IsStrictOrder S Precedes]
  /-- The letters that an element shows. -/
  letters : S → Multiset (Dart E × D)
  /-- The share of a node in the boundary condition, given its number and data; for example, the
  letters on its legs. -/
  boundary : Node k × α → Multiset (Dart E × D)
  /-- The exponents of the term of a site, as residues. -/
  exponent : S → TermCode k c

attribute [instance] OrderedVertexModel.isStrictOrder

variable (k n a σ cap) in
/-- The inequalities on the sizes under which `2 ^ k` nodes can list and test the configurations of
an ordered model (`OrderedVertexModel`) made from a surface (`PeriodicVertexModel.IsSurface`). Edges
of the surface carry `n + 1` bits, weights are terms in `c + 1` variables that count if their
exponents are at most `cap`, a node has `σ 40` input bits and sorts `O(a)` letters, and a word has
`a * σ 40` bits. The bounds `σ 0 ≤ σ 1 ≤ ⋯` (`GrowthScale`) grow so fast that the product of two
numbers up to `σ s` is at most `σ (s + 1)`. The levels `40` and `70` come from `IsLocalValue` and
`exists_isSurface_of_isLocalValue`; the others are crude. -/
structure HasEvaluatorSizes [HasCode (Fin (σ 40))] : Prop where
  /-- The length `k` of the number of a node, and `n` and `c`, are at most the first bound `σ 0`. -/
  short : k ≤ σ 0 ∧ n ≤ σ 0 ∧ c ≤ σ 0
  /-- The numbers of the input bits have a short code. -/
  leg : size (Fin (σ 40)) ≤ σ 0
  /-- The mean number `a` of letters at a node lies above `σ 40`, so that it also bounds the
  boundary letters of a node, and is at most `σ 60`. -/
  items : a ∈ Set.Ioc (σ 40) (σ 60)
  /-- The cap on the power of `1/2` allows `σ 70` for each node. -/
  halves : cap 0 ≤ 2 ^ k * σ 70
  /-- The number of nodes is at least `σ 70`, which bounds all the sizes above; the distributed sort
  needs tables with at most `2 ^ k` places. -/
  nodes : σ 70 ≤ 2 ^ k

/-- A boundary condition on the legs of all nodes is the sum of those at the single nodes. -/
theorem portLetters_prod {N Λ : Type} [Fintype N] [Fintype Λ] (port : N × Λ → Dart E)
    (δ : N × Λ → D) : portLetters port δ = ∑ j, portLetters (port ⟨j, ·⟩) (δ ⟨j, ·⟩) := by
  simpa only [portLetters, ← Multiset.bind_singleton] using! Fintype.sum_prod_type _

namespace OrderedVertexModel
variable (𝓘 : OrderedVertexModel k c α S E D)

/-- The number of letters that an element shows. It is the weight by which lists are cut into
blocks.
-/
abbrev degree (u : S) : ℕ := (𝓘.letters u).card

/-- The *sites* of the model are the elements that show a letter. The others are blank. -/
abbrev IsSite (u : S) : Prop := 0 < 𝓘.degree u

/-- The letters of the family `m` pair up with the boundary condition that the nodes give for their
data `x`. -/
abbrev IsPaired (x : Node k → α) (m : Multiset S) : Prop :=
  PairsUp (m.bind 𝓘.letters) (∑ j, 𝓘.boundary (j, x j))

/-- The set `M` is a configuration for the data `x` of the nodes. -/
@[mk_iff] structure IsConfiguration (x : Node k → α) (M : Finset S) : Prop where
  /-- Any two members are comparable. -/
  chain : IsChain 𝓘.Precedes (SetLike.coe M)
  /-- All members are sites. -/
  valid : ∀ u ∈ M, 𝓘.IsSite u
  /-- The letters pair up. -/
  paired : 𝓘.IsPaired x M.1

variable [HasCode α]

variable (a cap) in
/-- The model *imitates* the periodic model `𝒬` at the data `x`: their configurations correspond,
with the same sums of exponents, and those that count for the caps `cap` (their weight is not zero)
have at most `2 ^ k a` letters. -/
def Imitates (𝒬 : PeriodicVertexModel k ρ n c) (x : Node k → α) : Prop :=
  ∃ lift, Set.BijOn lift {K | 𝒬.IsConfiguration x K} {M | 𝓘.IsConfiguration x M} ∧
    ∀ K, 𝒬.IsConfiguration x K → ∑ u ∈ lift K, 𝓘.exponent u = ∑ s ∈ K, (𝒬 s.2).2 ∧
      (𝒬.weight cap K ≠ 0 → ∑ u ∈ lift K, 𝓘.degree u ≤ 2 ^ k * a)

variable {𝓘} [HasCode S]

/-- **The value of a periodic model as a sum over blocks.** Let a model whose sites have at most `a`
letters imitate the periodic model `𝒬` (`Imitates`). Then the value of `𝒬` modulo one is a sum
over the families of blocks that are cut by next fit (`IsCut`), where a site weighs as much as its
number of letters, and whose letters pair up with the boundary (`IsPaired`). The weight of a
family is read from the sum of its exponents, with the caps `cap` (`TermCode.read`). -/
theorem Imitates.valueModOne_eq {𝒬 : PeriodicVertexModel k ρ n c} {x} (h : 𝓘.Imitates a cap 𝒬 x)
    (light : ∀ u, 𝓘.degree u ≤ a) :
    𝒬.valueModOne cap x = ∑ ω : Node k → ShortList S (2 * a) with
      IsCut 𝓘.Precedes 𝓘.degree (2 * a) (.ofFn (ω ·)) ∧ 𝓘.IsPaired x (∑ j, (ω j).1),
      TermCode.read cap (∑ j, ((Multiset.ofList (ω j).1).map 𝓘.exponent).sum) := by
  obtain ⟨lift, bij, lifts⟩ := h
  let f (m : Multiset S) := if 𝓘.IsPaired x m then TermCode.read cap (m.map 𝓘.exponent).sum else 0
  -- A chain of sites that counts is some `lift K`, where `K` counts too. So it has few letters.
  have small (M : Finset S) (chain : IsChain 𝓘.Precedes (SetLike.coe M))
      (valid : ∀ u ∈ M, 𝓘.IsSite u) (counts : f M.1 ≠ 0) :
      ∑ u ∈ M, 𝓘.degree u ≤ 2 ^ k * a := by
    obtain ⟨paired, ne⟩ := ite_ne_right_iff.1 counts
    obtain ⟨K, hK, rfl⟩ := bij.surjOn ⟨chain, valid, paired⟩
    obtain ⟨exponents, few⟩ := lifts K hK
    exact few (by rwa [PeriodicVertexModel.weight, ← exponents])
  calc 𝒬.valueModOne cap x
    _ = ∑ M with 𝓘.IsConfiguration x M, TermCode.read cap (∑ u ∈ M, 𝓘.exponent u) :=
        bij.sum_filter_eq fun K hK => by rw [(lifts K hK).1]
    _ = ∑ M : Finset S with IsChain 𝓘.Precedes (SetLike.coe M) ∧ ∀ u ∈ M, 𝓘.IsSite u, f M.1 := by
        simp only [f, ← sum_filter, filter_filter, isConfiguration_iff, and_assoc]
        rfl
    _ = _ := by
        rw [← sum_isCut light f small]
        simp only [f, ← sum_filter, filter_filter, Multiset.map_finsetSum, Multiset.sum_sum]

variable [HasCode E] [HasCode D]

variable (a ℓ σ 𝓘) in
/-- Small circuits compute all parts of the model, and letters are short and few. So a word of
`a * σ 40` bits holds a site, or twice the letters of a block and of the boundary. A multiset is
*listed* (`IsListed ℓ σ s Q`) if a circuit of level `s` writes it into an array with at most `Q`
places. The levels of the circuits are crude. -/
structure IsEasy : Prop where
  /-- A small circuit compares two sites. -/
  precedes : HasCircuitOfLevel ℓ σ 300 fun z : S × S => 𝓘.Precedes z.1 z.2
  /-- A small circuit lists the letters of an element in `a` places. So it also tells the sites. -/
  letters : IsListed ℓ σ 600 a 𝓘.letters
  /-- A small circuit lists the boundary letters of a node in `a` places. -/
  boundary : IsListed ℓ σ 300 a 𝓘.boundary
  /-- A small circuit computes the exponents. -/
  exponent : HasCircuitOfLevel ℓ σ 170 𝓘.exponent
  /-- A letter is short. -/
  size_letter_le : size (Dart E × D) ≤ σ 36
  /-- A site is at most as long as about `a` letters. -/
  size_site_le : size S ≤ a * σ 39

/-- A small circuit finds the other dart of an edge. -/
@[fun_prop] theorem _root_.PlaneNet.hasCircuitOfLevel_flip {t} :
    HasCircuitOfLevel ℓ σ (t + 2) (Dart.flip : Dart E → _) :=
  .prodMk (.fst .id) (.comp (.table (!·)) (.snd .id))

/-- Let small circuits compute the model (`IsEasy`), and let `a ≤ σ 60`. Given a list `l` of at most
`2 a` elements and the first element of the next list, a circuit of the crude level `950` tests that
`l` is a block of the cut by next fit (`IsBlock`): its members are sites that increase up to `next`,
it has at most `2 a` letters, and `next` would not fit in. -/
theorem IsEasy.hasCircuitOfLevel_isBlock (easy : 𝓘.IsEasy a ℓ σ) (few : a ≤ σ 60) :
    HasCircuitOfLevel ℓ σ 950 fun ((l, next) : ShortList S (2 * a) × Option S) =>
      IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l next := by
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  have count (l : List S) : (l.map 𝓘.degree).sum = (Multiset.bind l 𝓘.letters).card :=
    (Multiset.card_bind (.ofList l) _).symm
  -- The test compares the sites at any two places, the number of the letters of each member with
  -- `0`, and those of `l` and of `l` with `next` with `2 a`. This is a first-order formula over
  -- short lists.
  simp only [isBlock_iff, ShortList.pairwise_iff, count, degree, ← Multiset.card_add,
    ← not_le (α := ℕ), ← Multiset.mem_coe]
  obtain ⟨_, _, _, places, table, eq⟩ := easy.letters
  grw [few] at places
  simp only [eq]
  first_order [table, easy.precedes]

variable [HasCode (Fin (σ 40))] (easy : 𝓘.IsEasy a ℓ σ) (sizes : HasEvaluatorSizes k n a σ cap)
include easy sizes

/-- **Pairing up is a local test.** Let small circuits compute the model (`IsEasy`), let the sizes
obey `HasEvaluatorSizes`, and let each node hold data and a block. Each node reads `12 k ^ 2 + 1`
words, for a distributed sort, and finds a verdict `T`. If all blocks have at most `2 a` letters,
then all verdicts are true if and only if the letters (darts with data) of all blocks pair up with
the boundary condition that the nodes give (`IsPaired`). Words have `a * σ 40` bits as in `IsEasy`,
and the other levels are crude. -/
theorem IsEasy.exists_isLocal_isPaired :
    ∃ T : (Node k → α × ShortList S (2 * a)) → Node k → Prop,
      IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1) T ∧
      ∀ x ω, (∀ j, ((ω j).1.map 𝓘.degree).sum ≤ 2 * a) →
        ((∀ j, T (Function.prod x ω) j) ↔ 𝓘.IsPaired x (∑ j, (ω j).1)) := by
  obtain ⟨hk : k ≤ σ 0, -⟩ := sizes.short
  have a_le : a ≤ σ 60 := sizes.items.2
  have letter : size (Dart E × D) ≤ σ 36 := easy.size_letter_le
  -- The letters `own` pair up with the boundary letters `given` if `own` with the flips of `given`
  -- is the same multiset as `given` with the flips of `own`. A node lists its share of both sides.
  let Ω := ShortList S (2 * a)
  let own := fun ((_, _, l) : Node k × α × Ω) => (Multiset.ofList l.1).bind 𝓘.letters
  let given := fun ((j, x, _) : Node k × α × Ω) => 𝓘.boundary (j, x)
  let side : Bool → _
    | true => fun z => own z + (given z).map flipLetter
    | false => fun z => given z + (own z).map flipLetter
  have listed (c) : IsListed ℓ σ 700 (σ 700) (side c) := by
    obtain ⟨_, _, _, places, letters, letters_eq⟩ := easy.letters
    obtain ⟨_, _, _, places', boundary, boundary_eq⟩ := easy.boundary
    grw [a_le] at places places'
    simp only [side, own, given, letters_eq, boundary_eq]
    cases c <;> first_order [letters, boundary]
  -- The nodes compare the two sides by sorting them in tables with `3 a` lines.
  have tables :=
    calc 2 * (3 * a * (1 + size (Dart E × D))) = a * (6 * (1 + size (Dart E × D))) := by ring
      _ ≤ a * σ 40 := Nat.mul_le_mul_left _ (by level)
  obtain ⟨T, sorts, sides⟩ := exists_isLocal_sum_eq listed (by level) (by level) (by level)
    (sizes.nodes.trans' (by level)) tables
  refine ⟨T, sorts, fun x ω fits => (sides _ fun c j => ?small).trans ?paired⟩
  case small =>
    have boundary := easy.boundary.card_le (j, x j)
    have block : (own (j, x j, ω j)).card ≤ 2 * a := by simpa [own] using! fits j
    cases c <;> grind [Multiset.card_add, Multiset.card_map, Function.prod]
  -- The equation adds up over the nodes.
  have blockwise : (∑ j, Multiset.ofList (ω j).1).bind 𝓘.letters = ∑ j, own (j, x j, ω j) :=
    Multiset.bind_assoc
  simp only [IsPaired, PairsUp, blockwise, excess_eq_iff, Multiset.map_finsetSum, ← sum_add_distrib]
  rfl

/-- **Evaluation by listing.** Let small circuits compute all parts of the model `𝓘` (`IsEasy`), and
let the sizes obey the inequalities `HasEvaluatorSizes`. Then there is a local value `Φ` with words
of `a * σ 40` bits (`IsLocalValue`): a sum of powers of `-1/2` over guesses of the nodes, each of
which guesses a block of the increasing list of the sites of a configuration. If at the data `x` the
configurations of `𝓘` correspond to those of a periodic model `𝒬` and those that count have few
letters (`Imitates`), then `Φ x` is the value of `𝒬` modulo one (`valueModOne`) plus `1/4`. The
shift is for the diagonal argument. -/
theorem IsEasy.exists_isLocalValue :
    ∃ Φ, IsLocalValue ℓ σ (a * σ 40) Φ ∧ ∀ (𝒬 : PeriodicVertexModel k (σ 40) n c) x,
      𝓘.Imitates a cap 𝒬 x → Φ x = 𝒬.valueModOne cap x + (1 / 4 : ℝ) := by
  -- A node guesses a block in `Ω` of the sorted list of the sites. The levels below are crude:
  -- `isLocalValue_read_add_quarter` allows `1000`, and each circuit lies some levels above its
  -- parts.
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  obtain ⟨le_a : σ 40 < a, a_le : a ≤ σ 60⟩ := sizes.items
  have short : size S ≤ σ 61 := easy.size_site_le.trans (by level)
  let Ω := ShortList S (2 * a)
  have room : σ 40 ≤ a * σ 40 := Nat.le_mul_of_pos_left _ (by omega)
  -- The nodes test that the letters pair up. Each adds the first site of its block to its verdict.
  obtain ⟨T, pairs, paired⟩ := easy.exists_isLocal_isPaired sizes
  have shows : HasCircuitOfLevel ℓ σ 1000
      fun (((_, _, l), same) : (Node k × α × Ω) × (Fin 1 → Prop)) => (same 0, l.1.head?) := by
    first_order
  let W := Prop × Option S
  have fits : size W ≤ a * σ 40 :=
    calc _ ≤ a * (2 + σ 39) := by grind [size_prod, size_option, size_prop, easy.size_site_le]
      _ ≤ _ := Nat.mul_le_mul_left _ (by level)
  -- Then a node reads the first site of the next block, tests its own and adds its exponents. The
  -- last node has no next block.
  let total (l : Ω) := ((Multiset.ofList l.1).map 𝓘.exponent).sum
  let Passes (l : Ω) := IsBlock 𝓘.Precedes 𝓘.degree (2 * a) l
  have block : HasCircuitOfLevel ℓ σ 950 fun (l, next) => Passes l next :=
    easy.hasCircuitOfLevel_isBlock a_le
  have tests : HasCircuitOfLevel ℓ σ 1000
      fun (((j, _, l), y) : (Node k × α × Ω) × (Fin 2 → W)) =>
        (Passes l (if j + 1 = 0 then none else (y 1).2) ∧ (y 0).1, total l) := by
    clear_value Passes
    first_order [block, easy.exponent]
  have test : IsLocal ℓ σ 1000 (a * σ 40) (12 * k ^ 2 + 1 + 1 + 2) fun z j =>
      (Passes (z j).2 (if j + 1 = 0 then none else (z (j + 1)).2.1.head?) ∧ T z j,
        total (z j).2) := by
    simpa using! (pairs.round (room.trans' (by level)) 0 shows).round fits ![0, 1] tests
  -- So the weighted sum over the accepted guesses, plus `1/4`, is a local value. The empty block
  -- has the exponent `0`, so it can carry the quarter.
  have empty : total ⟨[], by simp⟩ = 0 := rfl
  have words : 12 * k ^ 2 + 1 + 1 + 2 + 2 * k + 1 ≤ σ 40 := by level
  refine ⟨_, isLocalValue_read_add_quarter hk
    (by level) test words (room.trans' (by level)) empty hc
    sizes.halves sizes.nodes, fun 𝒬 x imitates => ?_⟩
  -- The accepted guesses are the cuts in the sum for the value of `𝒬`, as a cut is tested block by
  -- block.
  rw [imitates.valueModOne_eq easy.letters.card_le]
  congr! 4 with ω
  rw [isCut_iff fun u => (easy.letters.card_le u).trans (by omega)]
  exact forall_and.trans (and_congr_right fun passes => paired x ω fun j => (passes j).fits)

end OrderedVertexModel

end PlaneNet
