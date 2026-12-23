import New.Seed.VertexModels.Defs
import New.Seed.PlaneGraphs.Substitution

/-!
# Gluing discs along wires

This file joins copies of a vertex model on plane graphs to one on a surface of bounded genus. In
the diagonal argument of step 1 (Seed) each copy is the computation of one processor, the joining
edges carry the bits of messages, and small genus lets the glued graphs be cut into small pieces
again (`Diagonalization.NodeSurface`, which bounds the genus by `exists_ribbons`).

Put a copy of the model `𝒟`, with the legs (open edges) `0, …, e` and inner edges named in `I`, at
each *node* `j` of a finite abelian group `J`. The leg `i` carries the bit `ε i` of the node
(`NodeBit`): one of `ρ` own bits, which stay legs, or a bit of a word that the node sends or
receives on one of `ρ` channels. On the channel `c` the node `j` receives from `j + δ c`, and each
bit of the word is a joining edge, here called a *wire* (an edge, not the tensor `wire`). A wire or
inner edge is named by a node and a number in `N`. Bits are written as data by `bit : Bool ↪ D`,
while inner edges carry longer data. With two nodes, `ρ = 1`, `δ = 1` and words of one bit, the
value is `∑ y₀ y₁, Z (x₀, y₀, y₁) * Z (x₁, y₁, y₀)`, where `Z` is the partition function of `𝒟` at
the own, sent and received bit.

Let `𝒟` form discs (`FormsDiscs`): each nonempty family of sites in which the inner edges pair up
and the leg `0` occurs at most once is a plane graph with all legs on the rim in their order. Let
the leg `0` carry an own bit. Main
results: the glued graphs have at most the genus of the graph of nodes and wires
(`VertexModel.formsMaps_glued`), and, if all sites have bits on their legs, the partition
function is the sum, over the bits at all nodes that agree along the wires, of the product of those
of the copies (`VertexModel.partitionFunction_glued`).
-/

open Finset Classical

namespace PlaneNet

variable {J N I : Type} [AddCommGroup J] {ρ w e γ : ℕ}

/-- The bits on the legs of the copy at a node: `ρ` bits of its own, and for each of `ρ` channels
the bits of a word of `w` bits that it sends (`false`) and of one that it receives (`true`). -/
abbrev NodeBit (ρ w : ℕ) := Fin ρ ⊕ (Fin ρ × Fin w) × Bool

variable {δ : Fin ρ → J} {ε : Fin (e + 1) ≃ NodeBit ρ w} {number : Fin ρ × Fin w ⊕ I ↪ N}

variable (δ) in
/-- The graph of nodes and wires, given by the dart at the node `j` for each of its bits. An own bit
`r` is the leg `(j, r)`. The bit `a = (c, l)` of a word on the channel `c` is a wire, named by the
sender and the number `wire a`, with the end `false` at the sender and the end `true` at the
receiver; the node `j` receives from `j + δ c`. For two nodes, one channel with `δ c = 1` and words
of two bits, two wires run from the node `0` to `1` and two back. -/
def nodeDart (wire : Fin ρ × Fin w → N) (j : J) : NodeBit ρ w → Dart (J × Fin ρ ⊕ J × N)
  | .inl r => (.inl (j, r), false)
  | .inr (a, b) => (.inr (j + if b then δ a.1 else 0, wire a), b)

variable (δ) in
/-- The bits `u j` at the nodes `j` extend the bits `x` on the legs and agree along the wires. -/
structure AgreesOnWires (x : J × Fin ρ → Bool) (u : J → NodeBit ρ w → Bool) : Prop where
  /-- The own bits are given by `x`. -/
  own (j r) : u j (.inl r) = x (j, r)
  /-- A node receives what another sends. -/
  received (j a) : u j (.inr (a, true)) = u (j + δ a.1) (.inr (a, false))

variable (δ ε number) in
/-- Rename the edges of the copy at the node `j` so that two joined legs become one edge. Each node
has a graph with the legs `Fin (e + 1)` and inner edges named in `I`, and `number` gives different
numbers to the wires that a node sends and to its inner edges. The inner edge `a` gets the name
`(j, number (inr a))`. The inner end `(inl i, false)` of a leg goes to the dart for the bit `ε i`
(`nodeDart`), and the outer end goes to the other dart of that edge. The map `graft` of
`PlaneGraphs.Substitution` lays a graph with legs into a larger one in this way. -/
def glue (j : J) : Dart (Fin (e + 1) ⊕ I) → Dart (J × Fin ρ ⊕ J × N) :=
  graft (nodeDart δ (number ∘ .inl) j ∘ ε) fun a => .inr (j, number (.inr a))

/-- Gluing takes the partner of a dart (the other dart of its edge) to the partner of the image. -/
theorem semiconj_glue (j) : (glue δ ε number j).Semiconj Dart.flip Dart.flip :=
  semiconj_graft _ _

/-- If two darts have the same image under gluing, then they are the same dart at the same node, or
both lie on legs, one at its vertex and the other at the free end, and the first leg is on a
wire. -/
theorem eq_or_wire_of_glue_eq {j j' d d'} (same : glue δ ε number j d = glue δ ε number j' d') :
    j = j' ∧ d = d' ∨ ∃ i i' b, d = (.inl i, b) ∧ d' = (.inl i', !b) ∧ (ε i).isRight := by
  -- A leg does not get the name of an inner edge.
  have apart (j i b j' a) : (glue δ ε number j (.inl i, b)).1 ≠ .inr (j', number (.inr a)) := by
    cases h : ε i <;> simp [glue, nodeDart, h]
  obtain ⟨⟨i | a, b⟩, i' | a', b'⟩ := d, d'
  case inl.inr => exact absurd congr($same.1) (apart _ _ _ _ _)
  case inr.inl => exact absurd congr($same.1).symm (apart _ _ _ _ _)
  case inr.inr => simp_all [glue, graft]
  -- Two legs, with the bits `ε i` and `ε i'`.
  let dart := nodeDart δ (number ∘ .inl)
  obtain rfl | rfl := Bool.eq_or_eq_not b' b
  · -- The same ends: the bits have the same dart, which tells the node and the bit.
    have eq : dart j (ε i) = dart j' (ε i') := by simpa [glue, graft, Prod.ext_iff] using same
    have tells (c c') : dart j c = dart j' c' → j = j' ∧ c = c' := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> grind [nodeDart, number.injective.eq_iff]
    exact .inl (by simpa using tells _ _ eq)
  · -- Opposite ends: the darts of the bits are partners. No bit has the free end of a leg.
    have eq : dart j (ε i) = (dart j' (ε i')).flip := by
      cases b <;> simpa [glue, graft, Prod.ext_iff, Dart.flip] using same
    have wire (c c') : dart j c = (dart j' c').flip → c.isRight := by
      obtain ⟨_ | _, _ | _⟩ := c, c' <;> simp [dart, nodeDart, Dart.flip]
    exact .inr ⟨i, i', b, rfl, rfl, wire _ _ eq⟩

variable [Fintype J]

namespace VertexModel

variable {D R : Type} [CommRing R] {bit : Bool ↪ D} {𝒟 : VertexModel (Fin (e + 1) ⊕ I) D}

variable (bit) in
/-- All data that the site `s` has on the inner darts of legs are bits, written by `bit : Bool ↪ D`.
If all sites have this property, the wires of the glued model carry bits. -/
def HasLegDataIn (s : 𝒟.Site) : Prop :=
  ∀ i a, ((.inl i, false), a) ∈ 𝒟.lettersAt s → a ∈ Set.range bit

variable (δ ε number 𝒟) in
/-- The vertex model with a copy of `𝒟` at each node `j : J`, in which legs of the copies are joined
along wires. A site is a node with a site of `𝒟`, and its darts are the images under `glue`. It is
the analogue of a tensor network with the partition function of `𝒟` as the tensor at each node
(`partitionFunction_glued`). -/
noncomputable abbrev glued : VertexModel (J × Fin ρ ⊕ J × N) D where
  Site := Σ _ : J, 𝒟.Site
  lettersAt s := (𝒟.lettersAt s.2).map (.map (glue δ ε number s.1) id)

/-- The list of darts at a glued site is the image under `glue` of that at the site of `𝒟`. -/
theorem darts_glued (s) : (glued δ ε number 𝒟).darts s =
    (𝒟.darts s.2).map (glue δ ε number s.1) := by
  simp [darts]

variable {φ : J → Multiset 𝒟.Site}

/-- The darts of glued sites are the images of the pairs of a node and a dart of a site there. -/
theorem dartsOf_glued : dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts) =
    (univ.1.sigma fun j => dartsOf ((φ j).map 𝒟.darts)).map fun p => glue δ ε number p.1 p.2 := by
  simp [Multiset.sigma, Multiset.bind_map, Multiset.bind_assoc, Multiset.map_bind, darts_glued,
    Function.comp_def]

/-- If the sites `φ j` at each node `j` form a disc, then no dart occurs twice after gluing. -/
theorem nodup_dartsOf_glued (disc : ∀ j, IsDisc ((φ j).map 𝒟.darts)) :
    (dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)).Nodup := by
  -- The pairs of a node and a dart there are different. Of two pairs that are identified one is the
  -- outer end of a leg, and these do not occur.
  have outer (j i) : (.inl i, true) ∉ dartsOf ((φ j).map 𝒟.darts) :=
    (disc j).flip_notMem (List.mem_ofFn.2 ⟨i, rfl⟩)
  rw [dartsOf_glued]
  refine (univ.nodup.sigma fun j => (disc j).nodup).map_on fun ⟨j, d⟩ hd ⟨j', d'⟩ hd' same => ?_
  obtain ⟨rfl, rfl⟩ | ⟨i, i', b, rfl, rfl, -⟩ := eq_or_wire_of_glue_eq same
  · rfl
  · -- One of `b` and `!b` is true.
    cases b <;> grind [Multiset.mem_sigma]

/-- **A disc at each node.** Put the sites `φ j` at the node `j`, and let these be a configuration
of the glued model. Let the sites of `𝒟` form discs, and let the leg `0` of each node be a leg of
the glued graph, not an end of a wire (`input`). Then the sites at each node form a disc. By `input`
the leg `0` occurs exactly once at each node, which is enough for `FormsDiscs`; on a wire the darts
only have to pair up. -/
theorem IsConfiguration.isDisc_at_node {x}
    (hφ : (glued δ ε number 𝒟).IsConfiguration x (univ.1.sigma φ))
    (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts) (j) :
    IsDisc ((φ j).map 𝒟.darts) := by
  obtain ⟨r, input⟩ : ∃ r, ε 0 = .inl r := Sum.isLeft_iff.1 input
  -- A dart that is not on a wire occurs at the node as often as its image occurs at all.
  let here := dartsOf ((φ j).map 𝒟.darts)
  let all := dartsOf ((univ.1.sigma φ).map (glued δ ε number 𝒟).darts)
  have count (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      here.count d = all.count (glue δ ε number j d) := by
    -- The image comes from the pair `⟨j, d⟩` only.
    have only (p : Σ _, _) : glue δ ε number j d = glue δ ε number p.1 p.2 ↔ ⟨j, d⟩ = p := by
      grind [eq_or_wire_of_glue_eq]
    simp only [all, dartsOf_glued, Multiset.count_map, only]
    simp [here, ← Multiset.count_eq_card_filter_eq, Multiset.count_sigma]
  -- So it has the excess of its image.
  have same (d : Dart _) (hd : ∀ i, d.1 = .inl i → i = 0) :
      excess Dart.flip here d = excess Dart.flip all (glue δ ε number j d) := by
    rw [excess_flip, excess_flip, count d hd, count d.flip hd, semiconj_glue]
  -- An inner edge stays an inner edge, and the leg `0` becomes the leg `(j, r)`. So the inner darts
  -- pair up and the leg `0` is counted once (`ClosesInside`).
  refine discs _ (closesInside_of_eq_one
    (fun a b => (same _ (by simp)).trans ?_) ((same _ (by simp)).trans ?_))
  · exact hφ.excess_inr_and_inl.1 _ b
  · simpa [glue, graft, input, nodeDart] using hφ.excess_inr_and_inl.2 (j, r)

variable {x : J × Fin ρ → Bool}

/-- A configuration is a set of sites whose darts pair up with equal data, but for the legs. Let
the bits `u` extend `x` and agree along the wires, and let `φ j` be a configuration of `𝒟` with the
bits `u j` on its legs. Then the union of the `φ j` is a configuration of the glued model with
the bits `x` on its legs. -/
theorem isConfiguration_glued {u} (agrees : AgreesOnWires δ x u)
    (hφ : ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j)) :
    (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ) := by
  -- The sites at each node pair up with the letters on its legs.
  let letter (j c) := (nodeDart δ (number ∘ .inl) j c, bit (u j c))
  have node (j) : PairsUp ((glued δ ε number 𝒟).lettersOf ((φ j).map (⟨j, ·⟩)))
      (univ.1.map fun i => letter j (ε i)) := by
    let f : _ × D → _ := Prod.map (glue δ ε number j) id
    have comm : f.Semiconj flipLetter flipLetter := fun c => Prod.ext (semiconj_glue j c.1) rfl
    have ends : (legLetters (bit ∘ u j ∘ ε)).map f = univ.1.map fun i => letter j (ε i) := by
      simp [portLetters, letter, f, glue, graft, Prod.map, -Fin.univ_val_map]
    exact excess_bind_map_eq f comm (fun _ => rfl) ends (hφ j)
  -- The letters at the two ends of a wire cancel.
  have wire (a) : ∑ j, excess flipLetter {letter j (.inr (a, true))} =
      ∑ j, -excess flipLetter {letter j (.inr (a, false))} :=
    Fintype.sum_equiv (.addRight (δ a.1)) _ _ fun j => by
      simp [← excess_map_self flipLetter_flipLetter, letter, nodeDart, agrees.received, Dart.flip]
  refine (pairsUp_bind node univ).trans ?_
  simp only [portLetters, ← Multiset.bind_singleton]
  calc excess flipLetter (∑ j, ∑ i, {letter j (ε i)})
    _ = ∑ c, ∑ j, excess flipLetter {letter j c} := by
        simp only [map_sum, ← ε.sum_comp, sum_comm (γ := J)]
    _ = ∑ r, ∑ j, excess flipLetter {letter j (.inl r)} := by
        simp [Fintype.sum_prod_type (α₂ := Bool), wire]
    _ = excess flipLetter (∑ l, {((.inl l, false), bit (x l))}) := by
        simp [Fintype.sum_prod_type_right, letter, nodeDart, agrees.own]

variable (input : (ε 0).isLeft) (discs : FormsDiscs 𝒟.darts)
include input discs

/-- **The genus after gluing.** Let the sites of `𝒟` form discs (`discs`), and let the leg `0` of
each node carry an own bit, so that it is on no wire (`input`). Take the graph of nodes and wires
(`nodeDart`), with the legs `0, …, e` of a node round it in this order. Let it have genus at most
`γ`, with one rim that meets the own bits `(j, r)` in the cyclic order of the list `legs`. Then each
glued site has a dart, and every configuration, repeats allowed, is a map of genus at most `γ`
(`FormsMaps`). -/
theorem formsMaps_glued {legs : List _}
    (genus : GenusLE (univ.1.map fun j => .ofFn (nodeDart δ (number ∘ .inl) j ∘ ε))
      (legs.map (.inl ·, false)) γ) :
    (glued δ ε number 𝒟).FormsMaps γ := by
  refine ⟨fun s => by simpa [darts_glued] using discs.ne_nil s.2, fun {x m} hm => ?_⟩
  -- Sort the family by nodes. The members `φ j` at a node form a disc, so no dart is repeated.
  obtain ⟨φ, rfl⟩ : ∃ φ, m = univ.1.sigma φ := by
    refine ⟨fun j => ∑ s, m.count ⟨j, s⟩ • {s}, Multiset.ext.2 fun ⟨j, s⟩ => ?_⟩
    simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton]
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hm.isDisc_at_node input discs j
  refine ⟨legs.map (.inl ·, false),
    GenusLE.isMapOfGenus ?_ (nodup_dartsOf_glued disc) (by simp [Dart.flip])⟩
  -- The glued list of the legs of a node is the rim of its disc.
  rw [Multiset.sigma, Multiset.map_bind]
  refine genus.bind fun j => ?_
  simpa [Function.comp_def, darts_glued, glue] using
    (disc j).genusLE.map (semiconj_glue (δ := δ) (ε := ε) (number := number) j)

variable (legData : ∀ s : 𝒟.Site, HasLegDataIn bit s)
include legData

/-- A configuration of the glued model comes from configurations at the nodes. Let the leg `0` of
each node not be on a wire, and let the sites of `𝒟` form discs and have bits on their legs. If the
union of sets `φ j` of sites is a configuration with the bits `x`, then each `φ j` is a
configuration of `𝒟` with bits `u j` on its legs, which extend `x` and agree along the wires. -/
theorem exists_agreesOnWires
    (hφ : (glued δ ε number 𝒟).IsConfiguration (bit ∘ x) (univ.1.sigma φ)) :
    ∃ u, AgreesOnWires δ x u ∧ ∀ j, 𝒟.IsConfiguration (bit ∘ u j ∘ ε) (φ j) := by
  -- The sites at a node form a disc.
  have disc (j) : IsDisc ((φ j).map 𝒟.darts) := hφ.isDisc_at_node input discs j
  -- No dart is repeated, so the data are values of a function `η` of the edge, and each disc is a
  -- configuration.
  have := Nonempty.intro ((0 : J), (ε 0).getLeft input)
  obtain ⟨η, inside, outside⟩ := hφ.exists_edge_data (nodup_dartsOf_glued disc)
  let datum (j a) := η (glue δ ε number j (a, false)).1
  have data (j) : 𝒟.HasEdgeData (.inl ·, false) (datum j ∘ .inl) (φ j) := by
    refine ⟨datum j, fun s hs c hc => ?_, fun _ => rfl⟩
    calc c.2 = η (glue δ ε number j c.1).1 :=
          inside ⟨j, s⟩ (by simpa [Multiset.mem_sigma]) _ (List.mem_map_of_mem hc)
      _ = _ := congrArg η (by simp only [glue, fst_graft])
  have paired (j) : 𝒟.IsConfiguration (datum j ∘ .inl) (φ j) :=
    ((data j).hasBoundary (disc j).toIsCombinatorialMap).excess_eq flipLetter_flipLetter
  -- Some site shows the datum of a leg, so it is a bit.
  have bits (j c) : η (nodeDart δ (number ∘ .inl) j c).1 ∈ Set.range bit := by
    obtain ⟨i, rfl⟩ := ε.surjective c
    obtain ⟨s, -, shown⟩ := (paired j).exists_mem_lettersAt_leg i
    exact legData s i _ shown
  choose u hu using bits
  -- These bits depend on the edge only.
  have agrees : AgreesOnWires δ x u :=
    { own j r := bit.injective ((hu ..).trans (outside _))
      received j a := bit.injective (by simp [hu, nodeDart]) }
  have legs (j) : bit ∘ u j ∘ ε = datum j ∘ .inl := funext fun i => hu j (ε i)
  exact ⟨u, agrees, fun j => legs j ▸ paired j⟩

/-- **The partition function after gluing.** Let the leg `0` of each node not be on a wire, and let
the sites of `𝒟` form discs and have bits on their legs. Give each glued site the entry `t` of its
site in `𝒟`. The partition function at `x` is the sum, over the bits `u` that extend `x` and agree
along the wires, of the product over the nodes `j` of the partition function of `𝒟` at `u j`. -/
theorem partitionFunction_glued (t : 𝒟.Site → R) :
    (glued δ ε number 𝒟).partitionFunction (t ·.2) (bit ∘ x) =
      ∑ u with AgreesOnWires δ x u, ∏ j, 𝒟.partitionFunction t (bit ∘ u j ∘ ε) := by
  -- Multiply out, and send bits `u` and configurations `φ j` to the union of these.
  simp only [partitionFunction, prod_univ_sum, sum_sigma']
  refine .symm (sum_bij (fun p _ => univ.sigma p.2) ?maps ?injective ?onto ?terms) <;>
    simp only [mem_sigma, Fintype.mem_piFinset, mem_filter_univ, Sigma.forall, and_imp]
  case terms => simp [prod_sigma]
  case maps => exact fun u φ => isConfiguration_glued
  case onto =>
    -- A configuration is the union of its parts at the nodes.
    intro K hK
    obtain ⟨φ, rfl⟩ : ∃ φ, univ.sigma φ = K := ⟨_, sigma_preimage_mk_of_subset K (subset_univ _)⟩
    obtain ⟨u, hu⟩ := exists_agreesOnWires input discs legData hK
    exact ⟨⟨u, φ⟩, hu, rfl⟩
  -- The union determines the configurations, and these determine the data on their legs.
  rintro u φ - hφ u' φ' - hφ' same
  obtain rfl : φ = φ' := funext fun j => Finset.ext fun s => by simpa using congr(⟨j, s⟩ ∈ $same)
  refine congrArg (Sigma.mk · φ) (funext fun j => funext (ε.surjective.forall.2 fun i => ?_))
  obtain ⟨s, hs, shown⟩ := (hφ j).exists_mem_lettersAt_leg i
  exact bit.injective (discs.formsMaps.eq_of_mem_lettersAt_leg (hφ' j) hs shown)

end VertexModel

end PlaneNet
