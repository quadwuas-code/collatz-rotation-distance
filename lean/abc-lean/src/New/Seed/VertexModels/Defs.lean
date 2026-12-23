import New.Seed.PlaneGraphs.Discs

/-!
# Vertex models and their partition functions

This is the first file of the folder `VertexModels`, which sets up the sums that step 1 (Seed)
shrinks. If every functional gives four points the distances of a tree, bounded pieces of plane
graphs can be redrawn as sums of smaller ones (`Uncrossing`). The result is a sum over different
graphs, and the redrawing must be repeated. So the objects are sums over graphs with data on the
edges, in which the graph is chosen along with the data. Read `Defs`, then the changes that keep the
sum, `Grouping` and `Labels`, then `Gluing` (copies joined to a surface). The folder has tools only;
`VertexReduction` and `Diagonalization` use them.

Edges have names in `E` and carry data in `D`. A vertex model `𝒮` has a finite set of possible
vertices, the *sites*, and its partition function is the sum, over the sets of sites that fit
together, of the product of given entries. Example: take `E = Λ ⊕ A` with the open edges
`Λ = {0, 1}` and one inner edge `a`, and the graphs
```
  ──0── u ──a── v ──1──        ──0── w ──1──
```
With all data on the edges, `u`, `v`, `w` give sites with the entries of matrices `A`, `B`, `C`, and
the partition function is `A B + C`. Main results: if the sites *form maps* (`FormsMaps`), a family
that fits together repeats no site (`FormsMaps.nodup`), and its data come from a function on edges
(`HasEdgeData`, `IsConfiguration.exists_edge_data`).

## Glossary of the folder

* *dart* (`Dart E = E × Bool`): a half-edge; *letter*: a dart with a datum.
* *site*: a possible vertex, a list of letters (`VertexModel.lettersAt`). The sites of the
  sample space in `New.Model` are unrelated.
* *leg*: an open edge, named `inl i` among the names `Λ ⊕ A`. Its inner end `(inl i, false)` lies at
  a vertex, its outer end `(inl i, true)` at none. Above, `u` has the darts `(inl 0, false)` and
  `(inr a, false)`, and `v` has `(inr a, true)` and `(inl 1, false)`.
* *port*: a dart `port i` of a given family that serves as boundary (`portLetters`), such as the two
  darts of `u` alone. In `VertexReduction` the ports are the darts that leave a piece of a graph.
* *flipped letter*: the other dart of the edge with the same datum (`flipLetter`).
* letters *pair up* with a multiset `o` of letters, the *boundary condition* (`PairsUp`): once pairs
  of a letter and its flip are cancelled, they are those of `o`.
* *configuration* (`IsConfiguration`): a family of sites whose letters pair up with given data on
  the legs.
* *table*, *value*: a function that gives each site an entry, and the partition function
  (`partitionFunction`).
* *map*: a graph with a cyclic order of the darts at each vertex (a rotation system). The sites
  *form maps* of genus at most `γ` (`FormsMaps`) if each has a dart, and every configuration,
  repeats allowed, has no dart twice and genus at most `γ`. The sites `u`, `v`, `w` form maps.
  With two more sites, the two darts of a new edge with one datum, they do not: this closed pair
  may be added twice.
* *part*, *shape* (`Grouping`): a set of sites that one site replaces; a list of darts without data.
* *label* (`Labels`): extra data on sites and edges that pass a test at each site.
* *node*, *wire* (`Gluing`): the place of a copy of a model; an edge that joins two copies (not the
  identity matrix `TensorClass.wire`).
-/

open Finset
open Fintype (card)

namespace PlaneNet

/-! ### Letters that pair up -/

section Paired
variable {E D : Type}

/-- The flipped letter: the other dart of the same edge, with the same datum. A letter and its flip
are the two halves of an edge with its datum. -/
abbrev flipLetter : Dart E × D → Dart E × D := Prod.map Dart.flip id

/-- Flipping a letter twice gives it back. -/
theorem flipLetter_flipLetter :
    (flipLetter : Dart E × D → _).Involutive := fun l => Prod.ext l.1.flip_flip rfl

end Paired

/-- **Pairing up passes to images.** Let `f` take partners to partners. Let each piece `s` have an
image `π s` that shows the images under `f` of what `s` shows. If the family `m` has the excess of
the boundary `o`, then its image has the excess of the image of `o`. -/
theorem excess_bind_map_eq {α β S T : Type} {σ : α → α} {τ : β → β} {shown : S → Multiset α}
    {shown' : T → Multiset β} {π : S → T} {m : Multiset S} {o : Multiset α} {o'} (f : α → β)
    (comm : f.Semiconj σ τ) (pieces : ∀ s, shown' (π s) = (shown s).map f) (boundary : o.map f = o')
    (h : excess σ (m.bind shown) = excess σ o) :
    excess τ ((m.map π).bind shown') = excess τ o' := by
  simpa only [Multiset.bind_map, pieces, Multiset.map_bind, boundary] using excess_map_eq comm h

/-! ### Finite sums -/

/-- A sum over the elements with a property may be carried along a bijection. -/
theorem _root_.Set.BijOn.sum_filter_eq {S T M : Type} [Fintype S] [Fintype T] [AddCommMonoid M]
    {p : S → Prop} {q : T → Prop} {_ : DecidablePred p} {_ : DecidablePred q} {i : S → T}
    {f : S → M} {g : T → M} (bij : Set.BijOn i {s | p s} {t | q t})
    (eq : ∀ s, p s → f s = g (i s)) : ∑ s with p s, f s = ∑ t with q t, g t := by
  simpa only [← finsum_mem_coe_finset, coe_filter_univ] using finsum_mem_eq_of_bijOn i bij eq

/-! ### Vertex models and their values -/

/-- A vertex model with edge names `E` and data `D`: a finite set of possible vertices, each given
by its half-edges with a datum on each. In contrast to the models of statistical mechanics, a
configuration chooses its graph along with the data. For example, take legs `0`, `1` and an inner
edge `a`, and sites with all data on the edges `0, a`, on `a, 1` and on `0, 1`, with the entries of
matrices `A`, `B` and `C`. A configuration has two vertices or one, and the value is `A B + C`. A
tensor network on a fixed connected graph with a leg is the case where the sites are the vertices
with all choices of data on their darts (`ofShapes`). -/
structure VertexModel (E D : Type) where
  /-- The possible vertices. -/
  Site : Type
  [fintypeSite : Fintype Site]
  /-- The darts at a site in their cyclic order, each with a datum. -/
  lettersAt : Site → List (Dart E × D)

attribute [instance] VertexModel.fintypeSite

section
variable {E D Λ A : Type} [Fintype Λ]

/-- The multiset of the darts `port i`, each with the datum `δ i`. It serves as a boundary
condition. -/
def portLetters (port : Λ → Dart E) (δ : Λ → D) : Multiset (Dart E × D) :=
  univ.1.map fun i => (port i, δ i)

/-- The boundary condition that puts the datum `x i` on the leg `i : Λ`, where edges are legs or
have names in `A`. The dart `(inl i, false)` is the inner end of the leg. -/
abbrev legLetters (x : Λ → D) : Multiset (Dart (Λ ⊕ A) × D) := portLetters (.inl ·, false) x

/-- The letters `l` pair up with the boundary `o`: once pairs of a letter and its flip are
cancelled, `l` and `o` are the same. In numbers: for each letter `c`, the count of `c` less the
count of its flip (`excess`) is the same in `l` as in `o`. For example, let `a`, `a'` be the darts
of an edge. The letters of the sites `[(0, x), (a, η)]` and `[(a', η), (1, y)]` pair up with
`o = {(0, x), (1, y)}`; with different data on `a` and `a'` they do not. The excess takes the place
of a matching of darts since it is additive, so the condition passes to unions and to families of
sites with repeats. Such families arise when labels are dropped or parts are merged, and
`FormsMaps.nodup` then shows that nothing is repeated. -/
abbrev PairsUp (l o : Multiset (Dart E × D)) : Prop := excess flipLetter l = excess flipLetter o

end

namespace VertexModel

variable {E D R : Type} [CommRing R] (𝒮 : VertexModel E D)

/-- All letters at the sites of the family `m`, counted with multiplicity. -/
abbrev lettersOf (m : Multiset 𝒮.Site) : Multiset (Dart E × D) := m.bind (𝒮.lettersAt ·)

/-- The list of darts at a site: its letters without the data. -/
def darts (s : 𝒮.Site) : List (Dart E) := (𝒮.lettersAt s).map Prod.fst

/-- The data at the sites `m` and the data `δ` on the ports are the values of one function `η` of
the edge, as in a tensor network. -/
def HasEdgeData {Λ : Type} (port : Λ → Dart E) (δ : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  ∃ η : E → D, (∀ s ∈ m, ∀ c ∈ 𝒮.lettersAt s, c.2 = η c.1.1) ∧ ∀ i, η (port i).1 = δ i

variable {𝒮} {m : Multiset 𝒮.Site}

/-- Without the data, the letters of a multiset of sites are its darts. -/
theorem map_fst_lettersOf : (𝒮.lettersOf m).map Prod.fst = dartsOf (m.map 𝒮.darts) := by
  simp [darts, Multiset.map_bind, Multiset.bind_map]

/-- If the letters of each family `φ q` pair up with `o q`, the same holds for the unions. -/
theorem pairsUp_bind {T : Type} {φ : T → Multiset 𝒮.Site} {o}
    (h : ∀ q, PairsUp (𝒮.lettersOf (φ q)) (o q)) (L : Finset T) :
    PairsUp (𝒮.lettersOf (L.1.bind φ)) (L.1.bind o) := by
  rw [lettersOf, Multiset.bind_assoc]
  exact excess_bind_congr h

/-- Let the sites form a map whose unmatched darts are the ports, and let each edge have one datum.
Then no letter (half-edge with datum) occurs twice, and the letters on the ports are those whose
flip does not occur. -/
theorem HasEdgeData.hasBoundary {q} {port : Fin q → Dart E} {δ}
    (data : 𝒮.HasEdgeData port δ m) (map : IsCombinatorialMap (m.map 𝒮.darts) (.ofFn port)) :
    HasBoundary flipLetter (𝒮.lettersOf m) (portLetters port δ) := by
  -- This holds for the darts, and `f` takes them injectively to the letters.
  obtain ⟨η, inside, outside⟩ := data
  let f (d : Dart E) := (d, η d.1)
  have injective : f.Injective := fun _ _ => congrArg Prod.fst
  have restores (c) (hc : c ∈ 𝒮.lettersOf m) : f c.1 = c := by
    obtain ⟨s, hs, mem⟩ := Multiset.mem_bind.1 hc
    simp [f, ← inside s hs c mem]
  have letters : 𝒮.lettersOf m = (dartsOf (m.map 𝒮.darts)).map f := by
    simp [← map_fst_lettersOf, Multiset.map_congr rfl restores]
  have ports : portLetters port δ = .map f (List.ofFn port) := by
    simp [portLetters, f, Function.comp_def, outside]
  rw [letters, ports]
  exact map.map (fun _ => rfl) injective

variable {Λ A : Type} [Fintype Λ] (𝒮 : VertexModel (Λ ⊕ A) D)

/-- The family `m` of sites is a *configuration* with the datum `x i` on the leg `i`: its letters
pair up, but for the inner end of each leg `i` with the datum `x i`. The definition allows repeats,
and closed components away from the legs; if the sites form maps there are none (`FormsMaps.nodup`,
`FormsMaps.eq_zero_of_pairsUp_zero`). -/
def IsConfiguration (x : Λ → D) (m : Multiset 𝒮.Site) : Prop :=
  PairsUp (𝒮.lettersOf m) (legLetters x)

open Classical in
/-- The partition function (value) for the table `t`, which gives each site an entry: the sum, over
the sets of sites that are configurations with the data `x` on the legs, of the product of their
entries. -/
noncomputable def partitionFunction (t : 𝒮.Site → R) (x : Λ → D) : R :=
  ∑ K : Finset 𝒮.Site with 𝒮.IsConfiguration x K.1, ∏ s ∈ K, t s

/-- Every configuration is a graph on a surface of genus at most `γ`. With one leg `0`, a site with
the darts `[0, a, b, a', b']` and one datum on each edge forms maps of genus at most `1`, but not
`0`. Sites with the darts `[0]` and `[a, a']`, and one datum on `a` and `a'`, form no maps, as the
second may be taken twice. -/
structure FormsMaps (γ : ℕ) : Prop where
  /-- Every site has a dart, so a family without repeated darts repeats no site. -/
  ne_nil (s) : 𝒮.darts s ≠ []
  /-- A configuration, repeats allowed, is a map of genus at most `γ`, for some order of the legs.
  -/
  isMap {x m} : 𝒮.IsConfiguration x m → ∃ out, IsMapOfGenus (m.map 𝒮.darts) out γ

variable {𝒮} {x : Λ → D} {m : Multiset 𝒮.Site} (hm : 𝒮.IsConfiguration x m)
include hm

/-- The darts of a configuration pair up, but for the inner end of each leg. -/
theorem IsConfiguration.excess_dartsOf : excess Dart.flip (dartsOf (m.map 𝒮.darts)) =
    excess Dart.flip (univ.1.map (.inl ·, false)) :=
  excess_bind_map_eq Prod.fst (fun _ => rfl) (fun _ => rfl) (Multiset.map_map ..) hm

open Classical in
/-- In a configuration the two darts of an inner edge occur equally often, and the inner end of a
leg once more than the outer end. -/
theorem IsConfiguration.excess_inr_and_inl :
    (∀ a b, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inr a, b) = 0) ∧
      ∀ l, excess Dart.flip (dartsOf (m.map 𝒮.darts)) (.inl l, false) = 1 := by
  rw [hm.excess_dartsOf]
  simp [excess_flip, Dart.flip, Multiset.count_map, Multiset.filter_eq]

/-- In a configuration with the data `x` on the legs, some site has the inner dart of the leg `i`
with the datum `x i`. -/
theorem IsConfiguration.exists_mem_lettersAt_leg (i) :
    ∃ s ∈ m, ((.inl i, false), x i) ∈ 𝒮.lettersAt s := by
  simpa [portLetters, Dart.flip] using
    mem_or_mem_of_excess_eq flipLetter_flipLetter hm.symm (a := ((.inl i, false), x i))

/-- **One datum for each edge.** If a configuration has no dart twice, the data at its sites and the
data `x` on the legs are the values of one function `η` of the edge (`HasEdgeData`). There must be
a leg: its datum shows that `D` is nonempty, so that `η` has a value on the unused edges. -/
theorem IsConfiguration.exists_edge_data [Nonempty Λ] (once : (dartsOf (m.map 𝒮.darts)).Nodup) :
    𝒮.HasEdgeData (.inl ·, false) x m := by
  -- The datum of each letter occurs on the first dart of its edge: the flip of a letter on a second
  -- dart lies at a site too, as no second dart is on the boundary.
  have := ‹Nonempty Λ›.map x
  let all := 𝒮.lettersOf m
  have first : ∀ c ∈ all, ((c.1.1, false), c.2) ∈ all
    | ((_, false), _), mem => mem
    | ((_, true), _), mem => (mem_or_mem_of_excess_eq flipLetter_flipLetter hm mem).resolve_right
        (by simp [portLetters])
  -- Let the edge `e` carry the datum of the only letter on its first dart.
  choose! η hη using fun e (h : ∃ a, ((e, false), a) ∈ all) => h
  have once : (all.map Prod.fst).Nodup := map_fst_lettersOf ▸ once
  have data (c) (mem : c ∈ all) : c.2 = η c.1.1 := by
    simpa using Multiset.inj_on_of_nodup_map once _ (first c mem) _ (hη _ ⟨_, first c mem⟩)
  exact ⟨η, fun s hs c mem => data c (Multiset.mem_bind.2 ⟨s, hs, mem⟩),
    fun i => (data _ (Multiset.mem_bind.2 (hm.exists_mem_lettersAt_leg i))).symm⟩

/-! ### Vertex models whose sites form maps -/

namespace FormsMaps
variable {γ : ℕ} (maps : 𝒮.FormsMaps γ)
include maps

/-- If the sites form maps, a configuration has no dart twice. -/
theorem nodup_dartsOf : (dartsOf (m.map 𝒮.darts)).Nodup :=
  (maps.isMap hm).elim fun _ map => map.nodup

/-- If the sites form maps, a configuration has no site twice. -/
theorem nodup : m.Nodup :=
  nodup_of_nodup_dartsOf maps.ne_nil (maps.nodup_dartsOf hm)

/-- If the sites form maps, a configuration `m` has no closed component: a part `m'` of it whose
letters pair up with empty boundary is empty. -/
theorem eq_zero_of_pairsUp_zero {m'} (le : m' ≤ m) (closed : PairsUp (𝒮.lettersOf m') 0) :
    m' = 0 := by
  -- The sum `m' + m` is a configuration too, so it repeats no site.
  have double : 𝒮.IsConfiguration x (m' + m) := by
    rw [IsConfiguration, PairsUp, lettersOf, Multiset.add_bind, map_add, closed, hm, map_zero,
      zero_add]
  obtain ⟨-, -, apart : Disjoint m' m⟩ := Multiset.nodup_add.1 (maps.nodup double)
  exact apart.eq_bot_of_le le

/-- If the sites form maps, a site of a configuration with the data `x` on the legs can only have
the datum `x i` on the leg `i`. -/
theorem eq_of_mem_lettersAt_leg {s i a} (hs : s ∈ m) (mem : ((.inl i, false), a) ∈ 𝒮.lettersAt s) :
    a = x i := by
  have := Nonempty.intro i
  obtain ⟨η, inside, outside⟩ := hm.exists_edge_data (maps.nodup_dartsOf hm)
  exact (inside s hs _ mem).trans (outside i)

end FormsMaps

end VertexModel

section
variable {A D : Type} {e : ℕ} {𝒮 : VertexModel (Fin (e + 1) ⊕ A) D}

/-- A configuration satisfies the counting condition for discs, which counts the leg `0` only. -/
theorem VertexModel.IsConfiguration.closesInside {x m} (hm : 𝒮.IsConfiguration x m) :
    ClosesInside (m.map 𝒮.darts) :=
  closesInside_of_eq_one hm.excess_inr_and_inl.1 (hm.excess_inr_and_inl.2 0)

/-- Sites whose lists of darts form discs form maps of genus zero. -/
theorem FormsDiscs.formsMaps (discs : FormsDiscs 𝒮.darts) : 𝒮.FormsMaps 0 where
  ne_nil := discs.ne_nil
  isMap hm := ⟨_, discs _ hm.closesInside⟩

end

end PlaneNet
