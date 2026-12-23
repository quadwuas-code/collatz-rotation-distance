import New.Seed.VertexModels.Grouping
import New.Seed.VertexModels.Labels
import New.Seed.VertexReduction.Defs
import Lib.Combinatorics.SurfaceMap.Division

/-!
# Dividing a vertex model into patches

This file is the first part of a reduction step in step 1 (Seed): the graphs of a vertex model
(`VertexModel`) are cut into connected pieces of bounded size with few edges between them, as in
planar separator theorems, and each piece is contracted to one vertex. Edges are open (*legs*,
`inl i` with `i` in `Λ`) or inner (`inr a` with `a` in `A`), with data in `D`. A *dart* (half-edge)
is a pair of an edge and a bit that names the end, so `d.1.isRight` says that `d` is inner, and
`d.flip` is its partner. A *map* is a graph given by the cyclic list of darts at each vertex.

`Lib.Combinatorics.SurfaceMap.Division` merges vertices into named clusters, here in `192 g` stages
for the *gain* `G = 2 ^ g` (this `g` is not the factor in `ReducesVertices`). At an even stage a
cluster takes the largest name, at an odd stage the least, among its own and those of the neighbours
that keep their name and share many edges with it for its size. The last clusters are the *patches*,
and the darts that leave a patch, legs included, are its *ports*. A patch has at most `massBound g`
darts, and a plane graph with `n` vertices of degree at most four has at most `8 n / 2 ^ g` ports
besides its legs. To count each graph once, the division must be unique and locally checkable. So
each vertex gets a *label*, the names of its clusters at all stages; on a path with the names
`0, 1, 2` the labels begin `(0, 0, 0)`, `(1, 2, 0)`, `(2, 2, 0)`.

The names, in `N`, are given with the sites. They have to tell the darts of a site, so that the
vertices of a graph have different names, and they may tell more, such as the entry of the site.

Main results: only the true labelling can pass the local test
(`labelling_eq_labelledBy_clusterLabel`), and its patches do (`exists_patch`); configurations
correspond to sets of patches whose ports match (`VertexModel.exists_bijOn_patches`, also for
`Diagonalization.PatchEvaluation`); and the value of a disc model (`DiscModel`) can be computed
patch by patch, with a new exponent that counts ports (`DiscModel.exists_patchValue_eq`).
-/

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {Λ A D N V : Type} [Fintype V] {g : ℕ}

/-! ### Contracting maps in a disc

This lemma serves `formsDiscs_ports`, near the end. The legs are `0, …, e`, and the
*boundary list* of a map holds its darts without a partner. -/

section
variable {C : Type} {e : ℕ}

/-- **Contraction keeps discs.** Let all graphs glued from the lists `M h` be discs (`FormsDiscs`).
For each `c` let the lists `M h` for `h` in `site c` form a nonempty map that may be replaced by one
vertex with its boundary list `o c` (`ContractsTo`; for two vertices with the lists `x a y` and
`a' z`, where `a, a'` are the darts of an edge, the list is `x z y`). Then all graphs glued from the
lists `o c` are discs too. -/
theorem FormsDiscs.contract {H : Type} {M : H → List (Dart (Fin (e + 1) ⊕ A))} (h : FormsDiscs M)
    {site : C → Multiset H} (ne : ∀ c, site c ≠ 0) {o}
    (contracts : ∀ c, ContractsTo ((site c).map M) (o c)) : FormsDiscs o := by
  intro S closes
  -- Each part has the excess of its boundary list. So the members of all parts of a family form a
  -- disc, which contracts to the family.
  have same : excess Dart.flip (dartsOf ((S.bind site).map M)) =
      excess Dart.flip (dartsOf (S.map o)) := by
    rw [Multiset.map_bind, dartsOf, Multiset.bind_assoc, dartsOf, Multiset.bind_map]
    exact excess_bind_congr fun c => (contracts c).excess_eq Dart.flip_flip
  have empty {S : Multiset C} : S.bind site = 0 ↔ S = 0 := by
    induction S using Multiset.induction <;> simp [ne]
  have disc := h (S.bind site) <| by
    simpa only [closesInside_iff, InnerDartsPairUp, same, Ne, Multiset.map_eq_zero, empty]
      using closes
  rw [Multiset.map_bind] at disc
  exact disc.contract fun c => (contracts c).replaces

end

/-! ### Labelled vertices and patches

A vertex is a list of darts. A *labelled vertex* has labels on itself and its darts, a *site* has
data on its darts, and a *labelled site* has both: `vertex` drops its data and `site` its labels. In
the text a patch is a last cluster of a graph. Two conditions recognise one from its labelled
vertices alone:

* `IsPatch`, *the test for patches*: there is a member, and the labels obey the rules of merging,
  among them one last name;
* `VertexModel.Patch`: besides, it is small, contracts to one vertex and can be built from sites of
  a given model.

The *true* labels of a graph are those that record its clusters (`clusterLabel`). -/

variable (g) in
/-- A bound for the number of darts (half-edges) of a patch, a piece of a divided map. The mass of a
cluster is `4` for each vertex plus `2 ^ g` for each dart that leads to another cluster. It is at
most `4 (2 ^ g + 1)` for one vertex, and grows by a factor of at most `49` in each of the `192 g`
stages of merging (`clusterMass_le`). -/
def massBound : ℕ := 4 * (2 ^ g + 1) * 49 ^ (192 * g)

variable (N g) in
/-- The label of a vertex: for each of the stages `0, …, 192 g` of merging vertices into clusters,
the name of the cluster that contains it. At stage `0` this is the name of the vertex. Two stages
shrink the number of edges between clusters by the factor `95 / 96`, up to an additive term
(`card_cut_add_two_le`), and `(96 / 95) ^ 96 ≥ 2`, so `192` stages halve it. -/
abbrev VertexLabel := ClusterLabel N (192 * g)

variable (N g) in
/-- The label of an edge: the labels of the two vertices at its ends. For a dart `d` of the edge,
the entry `d.2` belongs to the vertex of `d` and the entry `d.flip.2` to the other one. -/
abbrev EndLabels := Bool → VertexLabel N g

variable (Λ A N g) in
/-- A vertex of a divided map: its label and its darts, at most four, each with the labels at the
two ends of its edge. From these a vertex knows the clusters of its neighbours. -/
abbrev LabelledVertex := VertexLabel N g × ShortList (Dart (Λ ⊕ A) × EndLabels N g)

/-- The list of darts of a labelled vertex, with the labels of the edges dropped. -/
abbrev LabelledVertex.darts (v : LabelledVertex Λ A N g) := v.2.val.map Prod.fst

/-- The labels that the inner edges at `v` record for their ends at `v` and for their other ends. In
a labelled map these are the labels of `v` and of its neighbours (`isPatch_labelledBy_iff`). -/
def LabelledVertex.dartLabels (v : LabelledVertex Λ A N g) :=
  ((Multiset.ofList v.2.val).filter (·.1.1.isRight)).map fun (d, c) => (c d.2, c d.flip.2)

variable [LinearOrder N]

/-- According to the labels the family `ν` is one cluster of the last stage of merging (a *patch*).
The test reads only the labels; inside a map with the true labels the sets of vertices that pass it
are exactly the patches. -/
@[mk_iff] structure IsPatch (ν : Multiset (LabelledVertex Λ A N g)) : Prop where
  /-- There is a member. -/
  card_pos : 0 < ν.card
  /-- Each inner edge at a member records the label of the member for its end there. -/
  valid : ∀ v ∈ ν, ∀ q ∈ v.dartLabels, q.1 = v.1
  /-- The names follow the rules of the clustering, with the labels of the neighbours read off the
  edges: a neighbour with the same name at some stage is a member, the members with one name at a
  stage have the next name that the joining rule `IsNextName` gives their cluster, and all members
  have the same last name. -/
  obeys : ObeysClusterRules (2 ^ g) (ν.map Prod.fst) (ν.bind (·.dartLabels))

variable {γ : ℕ}

/-- Let the map `M` (a list of darts at each vertex) repeat no dart, and let its darts without a
partner be the inner ends of the legs. Then a dart at `v` has a partner if and only if its edge is
not a leg. -/
theorem mem_innerDarts_iff [Fintype Λ] [Nonempty V] {M : V → List (Dart (Λ ⊕ A))}
    (map : HasBoundary Dart.flip (dartsOf (univ.1.map M)) (univ.1.map (.inl ·, false))) {v d} :
    d ∈ innerDarts M ∧ vertexOf M d = v ↔ d ∈ M v ∧ d.1.isRight := by
  -- The darts without a partner are the inner ends of the legs, so the outer ends do not occur.
  have unpaired (d) : (∃ u, d ∈ M u) ∧ (¬∃ u, d.flip ∈ M u) ↔ d.1.isLeft ∧ d.2 = false := by
    have legs := map.mem_out d
    obtain ⟨_ | _, _ | _⟩ := d <;> simpa using legs.symm
  have partner (hd : d ∈ M v) : (∃ u, d.flip ∈ M u) ↔ d.1.isRight := by
    grind [unpaired d, unpaired d.flip, d.flip_flip, Dart.flip]
  grind [mem_innerDarts, vertexOf_eq map.nodup]

/-! ### Patches of a vertex model -/

namespace VertexModel

open LabelledSite Matrix

variable [Fintype N] {𝒮 : VertexModel (Λ ⊕ A) D} {x : Λ → D}

variable (𝒮 N g) in
/-- The vertex model `𝒮` with cluster labels added (`VertexModel.labelled`): a site is a site of `𝒮`
of degree at most four with names for the stages `1, …, 192 g` and end labels on its edges. -/
noncomputable abbrev clusterLabelled := 𝒮.labelled (EndLabels N g) (Fin (192 * g) → N)

variable (name : 𝒮.Site → N)

/-- The labelled vertex of a labelled site `u` keeps its darts and labels and drops the data. Its
own label starts with the name that `name` gives to the underlying site. -/
def LabelledSite.vertex (u : (𝒮.clusterLabelled N g).Site) : LabelledVertex Λ A N g :=
  (vecCons (name u.site) u.siteLabel, u.letters.map (.map id Prod.snd))

omit [LinearOrder N] in
/-- In a labelling a site sees, on each dart of an inner edge, the labels that the edge has for this
end and for the other. -/
theorem dartLabels_vertex_labelling [Nonempty N] {K : Finset 𝒮.Site} (deg y w v) :
    (vertex (g := g) name (labelling (K := K) deg y w v)).dartLabels =
      ((Multiset.ofList (𝒮.darts v)).filter (·.1.isRight)).map fun d =>
        (label w d.1 d.2, label w d.1 d.flip.2) := by
  simp [LabelledVertex.dartLabels, vertex, labelling, ShortList.map, darts, List.filter_map,
    Function.comp_def]

omit [LinearOrder N] in
/-- A labelled site has the darts of its labelled vertex. -/
theorem LabelledSite.darts_vertex (u : (𝒮.clusterLabelled N g).Site) :
    (vertex name u).darts = darts _ u := by
  simp [darts, LabelledVertex.darts, vertex, ShortList.map]

variable (g) in
/-- The small sets of labelled vertices that may be pieces of a graph of `𝒮` and be contracted. -/
@[ext] structure Patch where
  /-- The members. -/
  vertices : Finset (LabelledVertex Λ A N g)
  /-- Their labels say that they form one cluster after the last stage of merging. -/
  isPatch : IsPatch vertices.1
  /-- There are at most `massBound g / 4` members. -/
  four_mul_card_le : 4 * #vertices ≤ massBound g
  /-- They form a map that one vertex may replace, as every connected map does. -/
  contracts : ∃ o, ContractsTo (vertices.1.map (·.darts)) o
  /-- The members are the vertices of labelled sites. -/
  filled : ∃ S : Multiset _, S.map (vertex name) = vertices.1

variable {name}

noncomputable instance [Fintype Λ] [Fintype A] : Fintype (Patch g name) :=
  .ofInjective (·.vertices) fun _ _ => Patch.ext

namespace Patch
variable (P : Patch g name)

/-- The darts of a patch whose partners are not in it, listed in an order in which one vertex with
this list may replace the patch (`Patch.contractsTo`). -/
noncomputable def ports : List (Dart (Λ ⊕ A)) := P.contracts.choose

/-- A patch contracts to the list of its ports. -/
theorem contractsTo : ContractsTo (P.vertices.1.map (·.darts)) P.ports := P.contracts.choose_spec

/-- A patch has at most `massBound g` vertices. -/
theorem card_le : #P.vertices ≤ massBound g := by grind [P.four_mul_card_le]

/-- A patch has at most `massBound g` ports. -/
theorem length_le : P.ports.length ≤ massBound g := by
  grw [← Multiset.coe_card, P.contractsTo.le, card_dartsOf_le (by simp)]
  exact P.four_mul_card_le

end Patch

/-- The configurations of a patch `P` with the data `δ` on its ports: the sets of labelled sites,
one at each vertex of `P`, such that each edge has one datum, given by `δ` on the ports. -/
abbrev PatchConfiguration (P : Patch g name) (δ) := {S : Finset (𝒮.clusterLabelled N g).Site //
  S.1.map (vertex name) = P.vertices.1 ∧ HasEdgeData _ P.ports.get δ S.1}

noncomputable instance (P : Patch g name) (δ) : Fintype (PatchConfiguration P δ) := inferInstance

/-- In a configuration of a patch no letter (dart with its datum and labels) occurs twice, and the
letters without a partner are those on the ports. -/
theorem PatchConfiguration.hasBoundary {P : Patch g name} {δ} (S : PatchConfiguration P δ) :
    HasBoundary flipLetter (lettersOf _ S.val.1) (portLetters P.ports.get δ) := by
  -- The sites have the darts of the patch, a map with the ports as its boundary list.
  obtain ⟨S, fills, data⟩ := S
  refine data.hasBoundary ?_
  simpa only [← fills, Multiset.map_map, Function.comp_def, darts_vertex, List.ofFn_get] using!
    P.contractsTo.toIsCombinatorialMap

variable (name) in
/-- A stock of pieces into which the graphs of `𝒮` are cut. A piece, or *part*, is a set `part q` of
labelled sites whose labels claim that it is one last cluster, and `shown q` holds the letters on
the half-edges that leave it. A *letter* is a dart with its datum and labels, and its flip is the
partner with the same. In the plain case the parts are the configurations of patches
(`PatchConfiguration`); more are allowed, as `Diagonalization.PatchEvaluation` does not test
connectedness. -/
structure IsPatchFamily {T : Type} (part : T → Finset (𝒮.clusterLabelled N g).Site)
    (shown : T → Multiset (Dart (Λ ⊕ A) × D × EndLabels N g)) : Prop where
  /-- The parts are different. -/
  injective : part.Injective
  /-- Each part passes the test for patches. -/
  isPatch (q) : IsPatch ((part q).1.map (vertex name))
  /-- A part has no letter twice, and it shows the letters whose flips it lacks. -/
  hasBoundary (q) : HasBoundary flipLetter (lettersOf _ (part q).1) (shown q)
  /-- Each configuration of a patch is a part. -/
  mem_range (P : Patch g name) (δ) (S : PatchConfiguration P δ) : S.1 ∈ Set.range part

section
variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown) (q : T)
include parts

/-- The letters of a part pair up, but for those that it shows. -/
theorem IsPatchFamily.pairsUp : PairsUp (lettersOf _ (part q).1) (shown q) :=
  (parts.hasBoundary q).excess_eq flipLetter_flipLetter

/-- A part has a member, as it passes the test for patches. -/
theorem IsPatchFamily.nonempty : (part q).Nonempty :=
  card_pos.1 ((parts.isPatch q).card_pos.trans_eq (Multiset.card_map ..))

/-- Let the sites form maps, and let the letters that the parts in `L` show pair up but for those on
the legs. Then each of these parts shows a letter. -/
theorem IsPatchFamily.card_pos [Fintype Λ] (maps : 𝒮.FormsMaps γ) {L : Finset T} {y}
    (paired : PairsUp (L.1.bind shown) (legLetters y)) (hq : q ∈ L) : 0 < (shown q).card := by
  -- Otherwise it is a closed component of the union of all, so it is empty.
  refine Multiset.card_pos.2 fun portless => (parts.nonempty q).ne_empty (val_eq_zero.1 ?_)
  have union : IsConfiguration _ y (L.1.bind (part · |>.1)) :=
    (pairsUp_bind parts.pairsUp L).trans paired
  exact maps.labelled.eq_zero_of_pairsUp_zero union (Multiset.le_bind _ hq)
    (by simpa only [portless] using parts.pairsUp q)

end

variable (g name) in
/-- The plain stock of pieces (`IsPatchFamily`). A site `r` of `𝒯` is a patch with data on its
ports, the half-edges that leave it. The pieces are the ways to choose labelled sites at the
vertices of the patch that fit these data (`PatchConfiguration`), and a piece shows the ports with
the data. -/
theorem isPatchFamily_patchConfiguration [Fintype Λ] [Fintype A] [Fintype D] :
    let 𝒯 := ofShapes (D × EndLabels N g) fun P : Patch g name => P.ports
    IsPatchFamily name (fun q : Σ r : 𝒯.Site, PatchConfiguration r.1 r.2 => q.2.val)
      (𝒯.lettersAt ·.1) where
  injective := by
    -- The sites tell the patch, which consists of their vertices.
    rintro ⟨⟨P, δ⟩, S, hS⟩ ⟨⟨P', δ'⟩, S', vertices, η, inside, outside⟩ (rfl : S = S')
    obtain rfl : P = P' := Patch.ext (val_injective (hS.1.symm.trans vertices))
    -- They tell the data too, as the letter on a port lies at one of them.
    obtain rfl : δ = δ' := funext fun i => by
      obtain ⟨u, hu, mem⟩ : ∃ u ∈ S, (P.ports.get i, δ i) ∈ u.letters.1 :=
        Multiset.mem_bind.1 <| Multiset.mem_of_le (PatchConfiguration.hasBoundary ⟨S, hS⟩).le
          (Multiset.mem_map_of_mem _ (mem_univ_val i))
      exact (inside u hu _ mem).trans (outside i)
    rfl
  isPatch := fun ⟨⟨P, _⟩, _, vertices, _⟩ => (congrArg IsPatch vertices).mpr P.isPatch
  hasBoundary q := by simpa only [portLetters, Fin.univ_val_map] using! q.2.hasBoundary
  mem_range P δ S := ⟨⟨⟨P, δ⟩, S⟩, rfl⟩

/-! ### The true labels of one graph

Let the sites form maps of genus at most `γ` (`maps`). Take a configuration `K` (`hK`) whose sites
have the lists of darts `M` and different names (`names`). Let `τ d` be the site at
which the dart `d` lies, and merge the sites into clusters. Then `lab v` is the label that records
the clusters of `v`, `c v` is the name of its last cluster, and `ι v` is the site `v` with these
*true* labels. -/

section Graph
variable [Fintype Λ] [Nonempty N] {K : Finset 𝒮.Site} [Nonempty K]
  (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)

local notation "M" => fun v : K => darts 𝒮 v
local notation "τ" => vertexOf M
local notation "lab" => clusterLabel (2 ^ g) (192 * g) M fun v => name v
local notation "c" => cluster (2 ^ g) M (fun v => name v) (192 * g)

/-- The labelling of the sites `K` in which the site `v` has the label `ℓ v`, and each edge records
the labels of its two ends. -/
noncomputable def labelledBy (ℓ : K → VertexLabel N g) : K ↪ (𝒮.clusterLabelled N g).Site :=
  labelling deg (vecTail ∘ ℓ) fun a b => ℓ (τ (.inr a, b))

local notation "ι" => labelledBy deg lab

variable (g name) in
/-- The sites of `K` that lie in one cluster with `v` after the last stage of merging (`cluster`),
each with the labels that record the clusters of it and of its neighbours. These sets are the
patches. -/
noncomputable abbrev lastCluster (v : K) : Finset (𝒮.clusterLabelled N g).Site :=
  (univ.filter (c · = c v)).map ι

variable (maps : 𝒮.FormsMaps γ) (hK : 𝒮.IsConfiguration x K.1)
include maps hK

omit [Nonempty K] in
/-- A configuration has no dart twice, and its darts without a partner are the inner ends of the
legs. -/
theorem FormsMaps.hasBoundary :
    HasBoundary Dart.flip (dartsOf (univ.1.map M)) (univ.1.map (.inl ·, false)) :=
  K.1.attach_map_val' 𝒮.darts ▸ .of_excess_eq Dart.flip_flip (maps.nodup_dartsOf hK)
    hK.excess_dartsOf (by simp [Dart.flip])

/-- Let each label `ℓ v` have the name of `v` at stage `0`, and let each edge record the labels of
its ends. The test `IsPatch` reads the labels of the neighbours off the edges, and
`ObeysClusterRulesOn` reads them at the neighbours in the map. For a set of sites with a member `v`
the two agree. -/
theorem isPatch_labelledBy_iff {ℓ : K → VertexLabel N g} (start : ∀ v, ℓ v 0 = name v)
    {S : Finset K} {v} (hv : v ∈ S) : IsPatch (S.1.map (vertex name ∘ labelledBy deg ℓ)) ↔
      ObeysClusterRulesOn (2 ^ g) M ℓ S := by
  -- The vertex at `v` has the label `ℓ v`. The darts at `v` that have a partner are those not on a
  -- leg, and on each of them the vertex sees the labels at both ends.
  have map := maps.hasBoundary hK
  let m := vertex name ∘ labelledBy deg ℓ
  let inner (v) := {d ∈ innerDarts M | τ d = v}.1
  have own (v) : (m v).1 = ℓ v := (congrArg (vecCons · _) (start v).symm).trans (cons_head_tail _)
  have distinct (v) : (Multiset.ofList (M v)).Nodup :=
    (Multiset.nodup_bind.1 map.nodup).1 _ (Multiset.mem_map_of_mem _ (mem_univ v))
  have darts (v) : inner v = (Multiset.ofList (M v)).filter (·.1.isRight) :=
    ((nodup _).ext ((distinct v).filter _)).2 fun d => by
      simp [mem_innerDarts_iff map]
  have ends (v) : (m v).dartLabels = (inner v).map fun d => (ℓ (τ d), ℓ (τ d.flip)) := by
    rw [darts]
    refine (dartLabels_vertex_labelling name deg _ _ v).trans (Multiset.map_congr rfl ?_)
    rintro ⟨_ | a, b⟩ hd
    · simp at hd
    · rfl
  -- So there is a member, the edges record the labels of the members, and the rules read the labels
  -- of the members and of the darts at `S`.
  have nonempty : 0 < (S.1.map m).card := by simpa [card_pos] using ⟨v, hv⟩
  have valid : ∀ u ∈ S.1.map m, ∀ q ∈ u.dartLabels, q.1 = u.1 := by
    simp only [Multiset.forall_mem_map_iff, ends, own]
    exact fun v _ d hd => congrArg ℓ (mem_filter.1 hd).2
  have labels : (S.1.map m).map Prod.fst = S.1.map ℓ := by
    simp only [Multiset.map_map, ← own, Function.comp]
  have sorted : S.1.bind inner = {d ∈ innerDarts M | τ d ∈ S}.1 :=
    congrArg val (disjiUnion_filter_eq (innerDarts M) S τ)
  have seen : (S.1.map m).bind (·.dartLabels) = dartLabels M ℓ S := by
    simp only [Multiset.bind_map, ends, ← Multiset.map_bind, sorted, dartLabels]
    congr!
  rw [isPatch_iff, and_iff_right nonempty, and_iff_right valid, labels, seen]

variable (names : Function.Injective fun v : K => name v)
include names

/-- Give the sites the labels that record their clusters at all stages of merging. Then a set `S` of
these labelled sites with the site `v` passes the test `IsPatch` if and only if it is the cluster of
`v` after the last stage. -/
theorem isPatch_iff_eq_cluster {S v} (sub : S ⊆ univ.map ι) (hv : ι v ∈ S) :
    IsPatch (S.1.map (vertex name)) ↔ S = lastCluster g name deg v := by
  -- Read the test in the map, where the rules recognise the last clusters.
  obtain ⟨S, -, rfl⟩ := subset_map_iff.1 sub
  have own : v ∈ S := by simpa using hv
  rw [map_inj, map_val, Multiset.map_map, isPatch_labelledBy_iff deg maps hK (fun _ => rfl) own,
    obeysClusterRules_clusterLabel_iff (maps.hasBoundary hK).nodup names own]
  simp [Finset.ext_iff]

variable (g) in
/-- Give the sites the labels that record their clusters. Then the labelled vertices of the last
cluster of a site `v` form a `Patch`: there are at most `massBound g / 4`, one vertex may replace
them (`ContractsTo`), and they pass the test `IsPatch`. -/
theorem exists_patch (v : K) :
    ∃ P : Patch g name, (lastCluster g name deg v).1.map (vertex name) = P.vertices.1 := by
  -- Let `P` be the last cluster of `v` with its labels.
  let m := vertex name ∘ ι
  have injective : m.Injective := fun u u' eq => names congr(($eq).1 0)
  let P := (univ.filter (c · = c v)).map ⟨m, injective⟩
  -- The members have the darts of the cluster, which contracts.
  have contracts : ∃ o, ContractsTo (P.1.map (·.darts)) o := by
    simpa [P, m, darts_vertex, darts_labelled] using!
      (hasConnectedClusters_cluster names).exists_contractsTo (maps.hasBoundary hK).nodup (c v)
  have vertices : (lastCluster g name deg v).1.map (vertex name) = P.1 := Multiset.map_map ..
  have patch : IsPatch P.1 := vertices ▸ (isPatch_iff_eq_cluster deg maps hK names
    (map_subset_map.2 (subset_univ _)) (v := v) (by simp)).2 rfl
  -- They are few, as each counts `4` in the mass of the cluster.
  have small := calc 4 * #P
    _ ≤ clusterMass (2 ^ g) M c (c v) := le_add_right (by rw [card_map])
    _ ≤ massBound g := clusterMass_le names (by simp [VertexModel.darts, deg]) ..
  exact ⟨⟨P, patch, small, contracts, _, vertices⟩, vertices⟩

/-! Now take a family of parts. -/

variable {T : Type} {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
  (parts : IsPatchFamily name part shown)
include parts

/-- **The local test singles out the true labels.** Give the sites and edges of the graph any labels
`y` and `w`. If each labelled site lies in a part (`IsPatchFamily`) made of these labelled sites,
then the labels are the true ones, which record the clusters: the labelling is `ι`. -/
theorem labelling_eq_labelledBy_clusterLabel {y w}
    (covered : IsCoveredBy part (univ.map (labelling deg y w))) : labelling deg y w = ι := by
  -- Each site `v` lies in a set `S` that passes the test, the set of the sites of a part.
  have map := maps.hasBoundary hK
  have cover (v) : ∃ S : Finset K, v ∈ S ∧ IsPatch (S.1.map (vertex name ∘ labelling deg y w)) := by
    obtain ⟨q, sub, mem⟩ := covered _ (mem_map_of_mem _ (mem_univ v))
    obtain ⟨S, -, eq : part q = S.map (labelling deg y w)⟩ := subset_map_iff.1 sub
    exact ⟨S, by simpa [eq] using mem, by simpa [eq] using parts.isPatch q⟩
  -- Each dart records the label `ℓ v` of its site `v`, so each edge records those of its ends.
  let ℓ (v : K) : VertexLabel N g := vecCons (name v) (y v)
  have records (v a b) (dart : (.inr a, b) ∈ M v) : w a b = ℓ v := by
    obtain ⟨S, mem, passes⟩ := cover v
    have valid : ∀ p ∈ (vertex name (labelling deg y w v)).dartLabels, p.1 = ℓ v :=
      passes.valid _ (Multiset.mem_map_of_mem _ mem)
    rw [dartLabels_vertex_labelling, Multiset.forall_mem_map_iff] at valid
    exact valid (.inr a, b) (Multiset.mem_filter.2 ⟨dart, rfl⟩)
  have ends : labelling deg y w = labelledBy deg ℓ := labelling_congr deg y fun v a b dart => by
    obtain ⟨near, far⟩ := mem_innerDarts.1 ((mem_innerDarts_iff map).2 ⟨dart, rfl⟩).1
    ext1 b'
    obtain rfl | rfl := Bool.eq_or_eq_not b' b
    exacts [records _ _ _ near, records _ _ _ far]
  rw [ends] at cover ⊢
  -- The sets `S` obey the rules in the map, so the labels `ℓ` are the true ones.
  have labels : ℓ = lab := eq_clusterLabel map.nodup names (fun _ => rfl) fun v => by
    obtain ⟨S, mem, passes⟩ := cover v
    exact ⟨S, mem, (isPatch_labelledBy_iff deg maps hK (fun _ => rfl) mem).1 passes⟩
  rw [labels]

/-- Give the sites the labels that record their clusters. Then each labelled site lies in exactly
one part (`IsPatchFamily`) inside the graph. -/
theorem isPartitionedBy_clusterLabel [Nonempty Λ] : IsPartitionedBy part (univ.map ι) := by
  -- The last cluster `S` of a site is a configuration of a patch for the data on its ports.
  refine forall_mem_map.2 fun v _ => ?_
  obtain ⟨P, vertices⟩ := exists_patch g deg maps hK names v
  have paired : IsConfiguration _ (labelledLegs x) (univ.map ι).1 := hK.map_labelling deg ..
  obtain ⟨η, inside, -⟩ := paired.exists_edge_data (maps.labelled.nodup_dartsOf paired)
  let S := lastCluster g name deg v
  have fits : HasEdgeData _ P.ports.get (fun i => η (P.ports.get i).1) S.1 :=
    ⟨η, fun u hu => inside u (map_subset_map.2 (subset_univ _) hu), fun _ => rfl⟩
  obtain ⟨q, eq⟩ : S ∈ Set.range part := parts.mem_range P _ ⟨S, vertices, fits⟩
  -- So it is a part. Each part with `v` inside the graph passes the test, so it is this cluster.
  refine ⟨q, by simp [eq, S], fun q' ⟨sub, mem⟩ => parts.injective ?_⟩
  rw [eq, (isPatch_iff_eq_cluster deg maps hK names sub mem).1 (parts.isPatch q')]

/-- **Ports lie on legs or between clusters.** Give the sites the labels that record their
clusters. Take a part inside this graph, and a port `z` of it: a half-edge, with its datum and
labels, whose other half is not in the part. Then `z` lies on a leg (an open edge of the graph), or
its edge joins two different last clusters. -/
theorem mem_legs_or_cluster_ne {q z} (sub : part q ⊆ univ.map ι) (hz : z ∈ shown q) :
    (∃ i, (.inl i, false) = z.1) ∨ z.1 ∈ innerDarts M ∧ c (τ z.1) ≠ c (τ z.1.flip) := by
  -- The letter `z` lies at a vertex `v` of the part, and its flip does not lie in the part.
  obtain ⟨⟨_, hv, near⟩, alone⟩ : (∃ u ∈ part q, z ∈ u.letters.1) ∧
      ∀ u ∈ part q, flipLetter z ∉ u.letters.1 := by
    simpa [(parts.hasBoundary q).mem_out] using hz
  obtain ⟨v, -, rfl⟩ := mem_map.1 (sub hv)
  -- In the whole graph the letters pair up. So `z` is on a leg, or its flip lies at a vertex `u`.
  have paired : IsConfiguration _ (labelledLegs x) (univ.map ι).1 := hK.map_labelling deg ..
  obtain ⟨u, far⟩ | leg :
      (∃ u, flipLetter z ∈ (ι u).letters.1) ∨ z ∈ legLetters (labelledLegs x) := by
    simpa [-Subtype.exists, -univ_eq_attach] using mem_or_mem_of_excess_eq flipLetter_flipLetter
      paired (Multiset.mem_bind.2 ⟨ι v, sub hv, near⟩)
  case inr => exact .inl ((Multiset.mem_map.1 leg).imp fun _ h => congrArg Prod.fst h.2)
  have here : z.1 ∈ 𝒮.darts v := darts_labelled (ι v) ▸ List.mem_map_of_mem near
  have there : z.1.flip ∈ 𝒮.darts u := darts_labelled (ι u) ▸ List.mem_map_of_mem far
  -- The part is the last cluster of `v` and lacks `u`.
  have whole : part q = lastCluster g name deg v :=
    (isPatch_iff_eq_cluster deg maps hK names sub hv).1 (parts.isPatch q)
  have apart : c v ≠ c u := fun same => alone (ι u) (by simp [whole, same]) far
  have once := (maps.hasBoundary hK).nodup
  rw [mem_innerDarts, vertexOf_eq once here, vertexOf_eq once there]
  exact .inr ⟨⟨here, there⟩, apart⟩

/-- **Ports are few.** Give the sites the labels that record their clusters for the gain `2 ^ g`.
Let `shown q` hold the ports of the part `q`, its half-edges whose other halves are not in it. For
the parts inside the graph these number at most `card Λ + (8 #K + γ massBound g) / 2 ^ g` in all;
the first term counts the open edges of the graph, and the second bounds the half-edges between
clusters (`card_cut_le`). -/
theorem mul_sum_card_ports_le [Nonempty Λ] [Fintype T] : 2 ^ g * ∑ q with part q ⊆ univ.map ι,
    (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  -- These letters are among the letters of the graph, so their darts are different.
  let L : Finset T := {q | part q ⊆ univ.map ι}
  have among : L.1.bind shown ≤ lettersOf _ (univ.map ι).1 := by
    rw [← bind_filter_subset (isPartitionedBy_clusterLabel deg maps hK names parts), lettersOf,
      Multiset.bind_assoc]
    exact sum_le_sum fun q _ => (parts.hasBoundary q).le
  let darts := (L.1.bind shown).map Prod.fst
  have distinct : darts.Nodup := Multiset.nodup_of_le (Multiset.map_le_map among) <| by
    rw [map_fst_lettersOf]
    exact maps.labelled.nodup_dartsOf (hK.map_labelling deg ..)
  -- They lie on legs or between clusters.
  let legs : Multiset (Dart (Λ ⊕ A)) := univ.1.map (.inl ·, false)
  let cut := {d ∈ innerDarts M | c (τ d) ≠ c (τ d.flip)}
  have le : darts ≤ legs + cut.1 := by
    refine (Multiset.le_iff_subset distinct).2 (Multiset.forall_mem_map_iff.2 fun z hz => ?_)
    obtain ⟨q, hq, port⟩ := Multiset.mem_bind.1 hz
    simpa [legs, cut] using mem_legs_or_cluster_ne deg maps hK names parts (mem_filter.1 hq).2 port
  have few : 2 ^ g * #cut ≤ 8 * #K + γ * massBound g := by
    obtain ⟨out, hγ⟩ := maps.isMap hK
    rw [← K.1.attach_map_val' 𝒮.darts] at hγ
    rw [← Fintype.card_coe K]
    exact card_cut_le names (by simp [VertexModel.darts, deg]) hγ rfl
  calc _ = 2 ^ g * darts.card := by simp [darts, L]
    _ ≤ 2 ^ g * (legs + cut.1).card := by grw [le]
    _ = 2 ^ g * (card Λ + #cut) := by simp [legs]
    _ ≤ _ := by linear_combination few

end Graph

/-! ### Graphs as sets of patches -/

/-- **Graphs as sets of patches.** Each graph of `𝒮` is cut in one way into small pieces, with few
edges between them. Let the graphs have the open edges `Λ`, genus at most `γ` and degrees at most
four, and let the name in `N` of a site tell its darts (`named`). Take a stock of pieces `part q`
for the division with the gain `2 ^ g`, where `shown q` holds the half-edges, with their data and
labels, that leave the piece (`IsPatchFamily`). Then the configurations `K` of `𝒮` correspond to the
sets `L` of pieces whose half-edges `shown q` match, but for those on the open edges (`PairsUp`).
The pieces for `K` consist of the sites of `K`, so a sum of values `τ s` over `K` may be taken piece
by piece. At most `card Λ + (8 #K + γ massBound g) / 2 ^ g` half-edges leave them in all. -/
theorem exists_bijOn_patches [Fintype Λ] [Nonempty Λ] [Nonempty N]
    (maps : 𝒮.FormsMaps γ) (deg : ∀ s, (𝒮.lettersAt s).length ≤ 4)
    (named : 𝒮.darts.FactorsThrough name) (x) {T : Type}
    {part : T → Finset (𝒮.clusterLabelled N g).Site} {shown}
    (parts : IsPatchFamily name part shown) {R : Type} [AddCommMonoid R] (τ : 𝒮.Site → R) :
    let 𝒦 := {K : Finset _ | 𝒮.IsConfiguration x K.1}
    ∃ patches, Set.BijOn patches 𝒦
        {L : Finset T | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} ∧
      ∀ K ∈ 𝒦, ∑ q ∈ patches K, ∑ u ∈ part q, τ u.site = ∑ s ∈ K, τ s ∧
        2 ^ g * ∑ q ∈ patches K, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
  intro 𝒦
  have := Fintype.ofInjective part parts.injective
  -- A configuration `K` has one labelling that is covered by parts. These parts do not meet, and
  -- they have few ports.
  have divided (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : ∃ (y : K → _) (w : _),
      let J := univ.map (labelling deg y w)
      (∀ y' w', IsCoveredBy part (univ.map (labelling deg y' w')) →
        labelling deg y' w' = labelling deg y w) ∧ IsPartitionedBy part J ∧
      2 ^ g * ∑ q with part q ⊆ J, (shown q).card ≤ 8 * #K + 2 ^ g * card Λ + γ * massBound g := by
    -- It is not empty, and its sites have different names, as they have different darts.
    have : Nonempty K :=
      (hK.exists_mem_lettersAt_leg (Classical.arbitrary Λ)).elim fun s h => ⟨s, h.1⟩
    have names : Function.Injective fun v : K => name v := fun u v same => by
      obtain ⟨d, mem⟩ := List.exists_mem_of_ne_nil _ (maps.ne_nil u)
      exact eq_of_nodup_dartsOf (maps.hasBoundary hK).nodup u v d mem (by rwa [← named same])
    -- Take the true labels.
    exact ⟨_, _, fun _ _ => labelling_eq_labelledBy_clusterLabel deg maps hK names parts,
      isPartitionedBy_clusterLabel deg maps hK names parts,
      mul_sum_card_ports_le deg maps hK names parts⟩
  -- Add these labels, and group the labelled sites into parts. Both steps are bijections.
  choose! y w unique once few using divided
  let lift (K) := univ.map (labelling deg (y K) (w K))
  let 𝒥 := {J : Finset _ | IsConfiguration _ (labelledLegs x) J.1 ∧ IsCoveredBy part J}
  have labelled : Set.BijOn lift 𝒦 𝒥 :=
    maps.bijOn_labelling deg (fun K hK u hu => (once K hK u hu).exists) unique
  have grouped : Set.BijOn (fun J => univ.filter (part · ⊆ J)) 𝒥
      {L | PairsUp (L.1.bind shown) (legLetters (labelledLegs x))} :=
    maps.labelled.bijOn_parts parts.pairsUp parts.nonempty (labelled.forall.2 once)
  refine ⟨fun K => {q | part q ⊆ lift K}, grouped.comp labelled, fun K hK => ⟨?_, few K hK⟩⟩
  -- The parts inside `lift K` make up `lift K`, which lies over `K`.
  rw [sum_eq_multiset_sum K, ← map_site_labelling deg (y K) (w K), ← bind_filter_subset (once K hK)]
  simp [Multiset.map_bind, Multiset.sum_bind, lift]

variable {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D} {name : 𝒮.Site → N}

/-- If the lists of darts of `𝒮` form discs, so do the lists of ports of its patches. -/
theorem formsDiscs_ports (discs : FormsDiscs 𝒮.darts) :
    FormsDiscs fun P : Patch g name => P.ports := by
  -- Patches contract, and their vertices have the darts of sites.
  choose S fills using Patch.filled (g := g) (name := name)
  let sites (P) : Multiset 𝒮.Site := (S P).map site
  have nonempty (P) : 0 < (sites P).card := by simpa [sites, ← fills] using P.isPatch.card_pos
  have same (P) : (sites P).map 𝒮.darts = P.vertices.1.map (·.darts) := by
    simp [sites, ← fills, darts_vertex, darts_labelled]
  exact discs.contract (fun P => Multiset.card_pos.1 (nonempty P)) fun P => same P ▸ P.contractsTo

end VertexModel

/-! ### The patches of a disc model -/

open Weight VertexModel LabelledSite

variable {e t c : ℕ} (𝒟 : DiscModel e t c)

/-- The names of the vertices of a disc model: what a patch must know of a site, namely its darts
and the exponents of its entry. -/
abbrev DiscModel.VertexName :=
  ShortList (Dart (Fin (e + 1) ⊕ 𝒟.Name)) × Icc (-(2 ^ t : ℕ) : Exponent (c + 2)) (2 ^ t : ℕ)

/-- The rule for merging clusters reads an order of their names. Here any order serves. -/
noncomputable instance : LinearOrder 𝒟.VertexName := WellOrderingRel.isWellOrder.linearOrder

/-- The name of a site: its darts and the exponents of its entry. -/
def DiscModel.vertexName (s : 𝒟.vertexModel.Site) : 𝒟.VertexName :=
  (⟨𝒟.vertexModel.darts s, by simp [darts, 𝒟.length_le]⟩,
    ⟨_, Exponent.mem_Icc.2 (𝒟.abs_le s)⟩)

variable (g) (h : ℕ)

/-- The value of `𝒟` at the bits `x` on the legs, computed patch by patch, for the division with the
gain `2 ^ g`. Contract each patch to a vertex, so that a site is a patch `P` with data `δ`: a datum,
and the labels of the two end vertices, on each of its `ℓ` ports. The label of a vertex starts with
its name, which tells the exponents of the entry of a site there. So all configurations of the patch
have the same product of entries, the term whose exponents are the sum of these. The entry of
`(P, δ)` is the number of configurations with the data `δ`, times this term, times the power `h ℓ`
of a new variable, to which each port adds `h` (`portTerm`). For two vertices of degree two joined
by an edge, the number counts the pairs of sites that agree on the datum of this edge and have the
data `δ` on the other two. -/
noncomputable abbrev DiscModel.patchValue (x : Bits (e + 1)) : Weight (c + 3) :=
  (ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g)
      fun P : Patch g 𝒟.vertexName => P.ports).partitionFunction
    (fun ⟨P, δ⟩ => (card (PatchConfiguration P δ) : ℤ) •
      portTerm (h * P.ports.length) (∑ v ∈ P.vertices, (v.1 0).2))
    (labelledLegs (constantString ∘ x))

/-- **Division into patches.** The value of a disc model computed patch by patch is its value with
the exponent `h * cut K` in front of the term of each configuration `K`, for some `cut` with
`cut K ≤ 8 #K / 2 ^ g + e + 1`. In the proof it is the number of ports in the division of `K`. -/
theorem DiscModel.exists_patchValue_eq (x : Bits (e + 1)) : ∃ cut : Finset 𝒟.vertexModel.Site → ℕ,
    (∀ K ∈ 𝒟.configurations x, 2 ^ g * cut K ≤ 8 * #K + 2 ^ g * (e + 1)) ∧
      𝒟.patchValue g h x =
        ∑ K ∈ 𝒟.configurations x, portTerm (h * cut K) (∑ s ∈ K, 𝒟.exponent s) := by
  -- A site of `𝒯` is a patch with data on its ports, and a site of `𝒬` adds a configuration of it.
  let name := 𝒟.vertexName
  let 𝒯 := ofShapes (Bits (t ^ 4 + 1) × EndLabels 𝒟.VertexName g) fun P : Patch g name => P.ports
  let 𝒬 : VertexModel _ _ :=
    { Site := Σ r : 𝒯.Site, PatchConfiguration r.1 r.2, lettersAt q := 𝒯.lettersAt q.1 }
  let ports (r : 𝒯.Site) := r.1.ports.length
  let data : _ → Bits (t ^ 4 + 1) := constantString ∘ x
  -- The name of a site tells its darts. So the configurations `K` correspond to those of `𝒬`. The
  -- patches of `K` have the exponents of `K` in all, and few ports.
  have named : 𝒟.vertexModel.darts.FactorsThrough name := fun _ _ same => congr($same.1)
  obtain ⟨patches, bij, facts⟩ := exists_bijOn_patches 𝒟.formsDiscs.formsMaps 𝒟.length_le named
    data (isPatchFamily_patchConfiguration g name) 𝒟.exponent
  choose exponents few using fun K (hK : K ∈ 𝒟.configurations x) => facts K (mem_filter.1 hK).2
  refine ⟨fun K => ∑ q ∈ patches K, ports q.1, by simpa [ports] using few, ?_⟩
  -- The exponents of a site can be read from the name of its vertex. So the entry at `r` is the sum
  -- of the entries of the sites of `𝒬` over it.
  let entry (q : 𝒬.Site) := portTerm (h * ports q.1) (∑ u ∈ q.2.val, 𝒟.exponent u.site)
  have entry_eq (r s) : entry ⟨r, s⟩ = portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    rw [sum_eq_multiset_sum r.1.vertices, ← s.prop.1, Multiset.map_map]
    rfl
  have fibre (r) : ∑ q with q.1 = r, entry q = (card (PatchConfiguration r.1 r.2) : ℤ) •
      portTerm (h * ports r) (∑ v ∈ r.1.vertices, (v.1 0).2) := by
    simp [𝒬, sum_filter, Fintype.sum_sigma (ι := 𝒯.Site), entry_eq]
  -- Multiply out these sums, and collect the factors of the patches of `K`.
  have maps : 𝒯.FormsMaps 0 := (formsDiscs_ports 𝒟.formsDiscs).ofShapes.formsMaps
  calc _ = 𝒬.partitionFunction entry (labelledLegs data) := .symm <|
        maps.partitionFunction_eq_of_sum_fibre Sigma.fst Function.injective_id (fun _ => rfl)
          (legs := fun _ => rfl) (letters := by simp [𝒬]) fun _ _ r _ => fibre r
    _ = ∑ K ∈ 𝒟.configurations x, ∏ q ∈ patches K, entry q :=
        .symm (bij.sum_filter_eq fun _ _ => rfl)
    _ = _ := sum_congr rfl fun K hK => by rw [prod_portTerm, ← mul_sum, exponents K hK]

end PlaneNet
