import New.Seed.Diagonalization.Listing

/-!
# One evaluator for all surfaces

The diagonal argument of step 1 (`NoVertexReduction`) needs one function `Φ` that takes the
description of a vertex model and returns its partition function plus `1/4` modulo one. This file
finds it among the local values of `Listing`. The glossary of the folder is in
`Diagonalization.Defs`.

There are `2 ^ k` nodes. A periodic vertex model `α` is a table of kinds of vertices (*tiles*), each
placed at every node. Here the table has `2 ^ k` rows, so the node `τ` can hold the row `α τ` as its
data; thus a node serves both as the number `τ` of a row and as a place `j` for a tile. A *record*
is a pair `r = (τ, row)`. In the universal model (`universal`) the site `(r, some j)` is the tile of
`r` at the node `j`, and the site `(r, none)`, the *head* of `r`, lies on an extra leg named `r`.
The node `τ` puts this leg into the boundary condition, and only if its data are `row`. So each
configuration has the heads of exactly the `2 ^ k` records of `α`, used or not. The sites are
ordered so that different records with the same number are incomparable. Hence the other sites of a
configuration use only these records, and form a configuration of `α` (`bijOn_universalSites`). For
two nodes and the rows `α 0 = A`, `α 1` blank, the tile `A` at the node `1` alone becomes
`((0, A), some 1)`, `((0, A), none)` and `((1, blank), none)`.

Main result (`exists_isLocalValue_add_quarter`): under the inequalities `HasEvaluatorSizes` on the
number of nodes and the caps, one local value `Φ` serves for all surfaces `α` with the given caps,
`σ 40` legs at each node and few sites: `Φ α` is the value of `α` at its own description, plus
`1/4`. That is, the legs of the node `τ` spell its record `(τ, α τ)` (`inputBits`).
-/

open Finset Function Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {k ρ c a v ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ}

variable (k ρ c) in
/-- A *record*: the number `τ` of a row, which is also the node that holds the row, with its
content (`TileRow`). The content is a list of letters, empty if the row is blank, and the code of
the entry of the tile. The letters have data of `k + 1` bits, as a table with `2 ^ n` rows has data
of `n + 1` bits and here `n = k`. The input of the evaluator is a table with one record for each
node. -/
abbrev TileRecord := Node k × TileRow k ρ k c

/-- Under `HasEvaluatorSizes`, a record with `σ 40` legs has a code of at most `σ 19` bits. -/
theorem HasEvaluatorSizes.size_tileRecord_le [HasCode (Fin (σ 40))]
    (sizes : HasEvaluatorSizes k k a σ cap) : size (TileRecord k (σ 40) c) ≤ σ 19 := by
  obtain ⟨⟨hk, -, hc⟩, leg, -⟩ := sizes
  level

/-- Each record `r` names an extra leg (open edge), which ties a record guessed for a site to the
input of the nodes. This is the letter of that leg that lies at a site, with the datum zero. -/
abbrev recordLetter (r : TileRecord k ρ c) :
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := ((.inr r, false), fun _ => false)

/-- A letter (a dart with its datum) of the periodic model, seen among the edges with the extra ones
added. -/
abbrev tileLetter : PeriodicLetter k ρ k →
    Dart (PeriodicEdge k ρ ⊕ TileRecord k ρ c) × Bits (k + 1) := .map (.map .inl id) id

/-- Order the records `(τ, row)` by their numbers only, and pairs of a record and an index
lexicographically. A set is a chain if and only if it uses at most one record for each number. -/
theorem isChain_lex_iff {N R I : Type} [LinearOrder N] {_ : LinearOrder I}
    {M : Set ((N × R) × I)} : IsChain (Prod.Lex ((· < ·) on Prod.fst) (· < ·)) M ↔
      ∀ u ∈ M, ∀ v ∈ M, u.1.1 = v.1.1 → u.1 = v.1 := by
  -- Different numbers are comparable, and so are different indices.
  simp only [IsChain, Set.Pairwise, Prod.lex_def]
  grind

/-! ### The universal model -/

variable [HasCode (Fin ρ)]

/-- The *universal* model: one ordered model (`OrderedVertexModel`) whose configurations correspond
to those of any periodic vertex model, once the table of that model is given as the data of the
nodes. Each site guesses the row that it uses, and an extra open edge (leg) compares this guess with
the table.

For a record `r` (a row with its number) the site `(r, some j)` is the tile of `r`, translated to
the node `j`, with its letters and its weight. The *head* `(r, none)` has weight one and lies on the
extra leg named `r` (`recordLetter`). The boundary condition at the node with the number and data
`r` has this leg, and the bits of the codeword of `r` on the legs of the node. Sites are ordered by
the numbers of their records and, within one record, by their places; different records with the
same number are not comparable. So only records of the table can occur. A configuration keeps its
weight and gets `2 ^ k` more sites, the heads. -/
noncomputable def universal : OrderedVertexModel k c (TileRow k ρ k c)
    (TileRecord k ρ c × Option (Node k)) (PeriodicEdge k ρ ⊕ TileRecord k ρ c) (Bits (k + 1)) where
  Precedes := Prod.Lex ((· < ·) on Prod.fst) (codeOrder _).lt
  isStrictOrder := {} -- as a lexicographic product of strict orders
  letters := fun ((τ, row), place) =>
    place.elim {recordLetter (τ, row)} fun j => .map tileLetter (row.lettersAt j).val
  -- The leg `i` of the node `τ` carries the bit `i` of the codeword of its record.
  boundary := fun (τ, row) =>
    (portLetters (fun i => (.inl (τ, i), false)) fun i _ => paddedCode ρ (τ, row) i).map tileLetter
      + {recordLetter (τ, row)}
  exponent := fun ((_, _, entry), place) => place.elim 0 fun _ => entry

/-- Let each node have `σ 40` legs, and let the sizes obey the inequalities `HasEvaluatorSizes`.
Then circuits of bounded level compare the sites of the universal model and compute their letters
and weights and the boundary condition (`IsEasy`). -/
theorem isEasy_universal [HasCode (Fin (σ 40))] (sizes : HasEvaluatorSizes k k a σ cap) :
    (universal (k := k) (ρ := σ 40) (c := c)).IsEasy a ℓ σ := by
  -- Each part is a short expression in a record, so the closure rules for circuits (`first_order`)
  -- apply. They need these bounds on the lengths of the codes and on the number of legs.
  have record_le : size (TileRecord k (σ 40) c) ≤ σ 19 := sizes.size_tileRecord_le
  obtain ⟨hk : k ≤ σ 0, -, hc : c ≤ σ 0⟩ := sizes.short
  have leg_le : size (Fin (σ 40)) ≤ σ 0 := sizes.leg
  have lt_a : σ 40 < a := sizes.items.1
  have room : 5 ≤ a := lt_a.le.trans' (by level)
  have index : size (Option (Node k)) ≤ σ 1 := by level
  unfold universal TileRow.lettersAt portLetters
  exact
    { precedes := by
        simp only [Prod.lex_def, onFun]
        first_order [HasCircuitOfLevel.codeOrder_lt (ℓ := ℓ) index]
      letters := by first_order
      boundary := by first_order
      exponent := by first_order
      size_letter_le := by level
      size_site_le := le_mul_of_one_le_of_le (by omega) (by level) }

variable {α : PeriodicVertexModel k ρ k c}

/-- Let each node `τ` hold the row `α τ` of the table `α`. If the letters of a family `m` of sites
of the universal model pair up with the boundary, then `m` contains the site `((τ, α τ), none)`,
the *head* of this row. For the boundary has one end of the extra edge named `(τ, α τ)` and lacks
the other, and only the head lies on this edge. -/
theorem head_mem {m} (paired : universal.IsPaired α m) (τ) : ((τ, α τ), none) ∈ m := by
  let given := ∑ j, universal.boundary (j, α j)
  have present : recordLetter (τ, α τ) ∈ given := by simp [given, universal, Multiset.mem_sum]
  have absent : flipLetter (recordLetter (τ, α τ)) ∉ given := by
    simp [given, universal, Dart.flip, Multiset.mem_sum]
  have shown : recordLetter (τ, α τ) ∈ m.bind universal.letters :=
    (mem_or_mem_of_excess_eq flipLetter_flipLetter paired.symm present).resolve_left absent
  simpa [universal, Option.exists] using shown

variable (α) in
/-- The sites of the universal model that can occur when the input is the table `α`: the head
`(r, none)` for the record `r` of each node, and the site `(r, some j)` for each site of `α`, the
tile in the record `r` placed at the node `j`. -/
@[simps] def universalSite : Node k ⊕ α.Site ↪ TileRecord k ρ c × Option (Node k) where
  toFun := Sum.elim (fun τ => ((τ, α τ), none)) fun ⟨j, τ⟩ => ((τ, α τ), j)
  inj' := by rintro (_ | _) (_ | _) <;> simp +contextual [Subtype.ext_iff, Sigma.ext_iff]

/-- The set of sites that imitates the set `K` of sites of `α` in the universal model: their copies,
together with the heads of all records of the table. -/
def universalSites (K : Finset α.Site) := (univ.disjSum K).map (universalSite α)

/-- The letters of the sites `universalSites K` pair up with the boundary that the nodes give if and
only if `K` is a configuration of the table `α` for the data `α`. The legs named by records do not
matter, as each record of the table has its letter once at its head and once in the boundary. -/
theorem isPaired_universalSites_iff {K} :
    universal.IsPaired α (universalSites K).1 ↔ α.IsConfiguration α K := by
  -- The heads show the letters of the records, and the other sites the letters of `K`.
  let records := ∑ j, ({recordLetter (j, α j)} : Multiset _)
  let own : Multiset (PeriodicLetter k ρ k) := α.vertexModel.lettersOf K.1
  let legs : Multiset (PeriodicLetter k ρ k) := legLetters (constantString ∘ inputBits α)
  have inner : (universalSites K).1.bind universal.letters = records + own.map tileLetter := by
    rw [Multiset.map_bind]
    exact (sum_map ..).trans (sum_disjSum ..)
  -- The boundary has the letters on the legs and those of the records.
  have boundary : ∑ j, universal.boundary (j, α j) = legs.map tileLetter + records := by
    rw [show legs = _ from portLetters_prod .., Multiset.map_finsetSum]
    exact sum_add_distrib
  -- So the records cancel, and the embedding `tileLetter` keeps the rest.
  have injective : (tileLetter (k := k) (ρ := ρ) (c := c)).Injective :=
    (Sum.inl_injective.prodMap Function.injective_id).prodMap Function.injective_id
  rw [OrderedVertexModel.IsPaired, PairsUp, inner, boundary, add_comm records, map_add, map_add,
    add_left_inj]
  exact excess_map_eq_iff (m := own) (o := legs) (fun _ => rfl) injective

/-- Let the node `j` hold the row `α j` of the table `α` as its data. Copying the sites and adding
the heads `((j, α j), none)` (`universalSites`) is a bijection from the configurations of the
periodic model `α` onto those of the universal model. -/
theorem bijOn_universalSites :
    Set.BijOn (universalSites (α := α)) {K | α.IsConfiguration α K}
      {M | universal.IsConfiguration α M} := by
  -- The heads and the copies form a chain of sites, as they use records of `α` only.
  let e := universalSite α
  have chain : IsChain universal.Precedes (.range e) :=
    isChain_lex_iff.2 (by simp +contextual [e, Set.forall_mem_range, -Set.mem_range])
  -- A head has a letter, and a placed tile has one if its row is not blank.
  have placed {r : TileRecord k ρ c} {j} : universal.IsSite (r, some j) ↔ r.2.1.val ≠ [] := by
    simp [universal, OrderedVertexModel.degree, ShortList.map, List.length_pos_iff]
  have valid : ∀ t, universal.IsSite (e t) := Sum.rec (fun _ => one_pos) fun s => placed.2 s.2.2
  refine ⟨fun K hK => ?maps, fun K _ K' _ eq => (disjSum_inj.1 (map_injective e eq)).2,
    fun M hM => ?onto⟩
  case maps =>
    exact
      { chain := chain.mono (coe_map_subset_range ..)
        valid := forall_mem_map.2 fun t _ => valid t
        paired := isPaired_universalSites_iff.2 hK }
  -- A member of a configuration has the record of the head with its number, and a tile if it is
  -- placed. So it lies in this chain.
  have inside : M ⊆ univ.map e := by
    rintro ⟨⟨τ, row⟩, i⟩ mem
    obtain ⟨⟩ : (τ, α τ) = (τ, row) :=
      isChain_lex_iff.1 hM.chain _ (head_mem hM.paired τ) _ mem rfl
    obtain _ | j := i
    · exact mem_map_of_mem e (mem_univ (.inl τ))
    · exact mem_map_of_mem e (mem_univ (.inr ⟨j, τ, placed.1 (hM.valid _ mem)⟩))
  -- It holds all heads, so the rest of it is a configuration of `α`.
  obtain ⟨L, -, rfl⟩ := subset_map_iff.1 inside
  have heads : L.toLeft = univ := eq_univ_of_forall fun τ =>
    mem_toLeft.2 ((mem_map' e).1 (head_mem hM.paired τ))
  rw [← L.toLeft_disjSum_toRight, heads] at hM ⊢
  exact ⟨_, isPaired_universalSites_iff.1 hM.paired, rfl⟩

/-- Let the table `α` be a surface with `v` sites for each node and the caps `cap` (`IsSurface`),
and let the node `j` hold the row `α j`. Then the universal model imitates `α` (`Imitates`), if `a`
leaves room for four letters of each site and one for the head of each row. -/
theorem universal_imitates (surface : α.IsSurface cap v) (fits : v * 4 < a) :
    universal.Imitates a cap α α := by
  refine ⟨_, bijOn_universalSites, fun K _ => ⟨?exponents, fun counts => ?few⟩⟩
  case exponents => simp [universalSites, universal]
  -- A head has one letter, and a placed tile has at most four.
  calc ∑ u ∈ universalSites K, universal.degree u
    _ = 2 ^ k + ∑ s ∈ K, (α s.2).1.val.length := by
        simp [universalSites, universal, OrderedVertexModel.degree, ShortList.map]
    _ ≤ 2 ^ k + #K * 4 := by gcongr; exact sum_le_card_nsmul K _ 4 fun _ _ => ShortList.length_le _
    _ ≤ 2 ^ k * a := by grw [surface.capped K counts, ← Nat.add_one_le_of_lt fits]; lia

/-- **Universal evaluation.** Let `k`, `a`, `c` and the caps obey the inequalities
`HasEvaluatorSizes`. One local value `Φ` with words of `a * σ 40` bits (`IsLocalValue`)
evaluates all surfaces (`PeriodicVertexModel.IsSurface`) with `2 ^ k` rows, the caps `cap`, and
`σ 40` legs and `v` sites for each node: at the input `α`, with the row `α j` at the node `j`, it is
the value of `α` at the same input plus `1/4`, modulo one. The shift gives the contradiction in
`not_reducesVertices_twice`. By `fits` the nodes have room for the letters of `2 ^ k v` sites and
`2 ^ k` heads. -/
theorem exists_isLocalValue_add_quarter [HasCode (Fin (σ 40))]
    (sizes : HasEvaluatorSizes k k a σ cap) (fits : v * 4 < a) :
    ∃ Φ, IsLocalValue ℓ σ (a * σ 40) Φ ∧ ∀ α : PeriodicVertexModel k (σ 40) k c, α.IsSurface cap v →
      Φ α = α.valueModOne cap α + (1 / 4 : ℝ) := by
  obtain ⟨Φ, isLocal, value⟩ := (isEasy_universal (ℓ := ℓ) sizes).exists_isLocalValue sizes
  exact ⟨Φ, isLocal, fun α surface => value α α (universal_imitates surface fits)⟩

end PlaneNet
