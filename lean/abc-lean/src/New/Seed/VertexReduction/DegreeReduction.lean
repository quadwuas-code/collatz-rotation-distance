import New.Seed.VertexModels.Grouping
import New.Seed.Uncrossing.PlanarContraction

/-!
# Reduction to degree four

This file replaces the vertices of high degree in a vertex model on plane graphs by plane graphs of
degree at most four, without changing the partition function. In a reduction step of step 1 (Seed)
the patches have been contracted to single vertices, and their tensors written as sums of planar
contractions; this file returns to degree four, so that the next step can start.

Entries lie in a commutative ring `R` and data on edges in a finite set `D`. The vertices to be
replaced are *shapes*, lists `M h` of darts (half-edges) whose gluings are discs (`FormsDiscs`);
`ofShapes` is the model whose sites are shapes with any data on their darts. The tensor at `h` is a
sum over `ν` of contractions (`PlaneGraph.signature`) on plane graphs `Γ c`, `c = (h, ν)`, of degree
at most four. Each `Γ c` replaces its own copy of the shape `h` (`substitute`): it keeps the *old*
darts of `M h` as its legs, and its inner edges get new names.
For example, `[d₀, d₁, d₂, d₃, d₄]` becomes `[d₀, d₁, d₂, a]` and `[a', d₃, d₄]`, where `a, a'` are
the darts of a new edge. Main result: `FormsDiscs.partitionFunction_substitute`, for
`PatchReplacement`. Idea: a configuration of the new model consists of whole graphs `Γ c`, as these
are connected, with one datum on each edge (`isPartitionedBy_graphSites`); group the sites of
each (`VertexModels.Grouping`).
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

open VertexModel

variable {R A D H : Type} [CommRing R] [Fintype D] {q e : ℕ}

/-- Take the model with a single shape, the list `legDarts Empty (q + 1)` of all `q + 1` legs with
no inner edges. Its partition function at `x` is the entry of the site with the data `x`. With this
shape `FormsDiscs.partitionFunction_substitute` turns a sum of planar contractions into a vertex
model. Only `Diagonalization.NodeSurface` uses this. -/
theorem partitionFunction_legDarts (t : _ → R) (x) :
    (ofShapes D fun _ : Unit => legDarts Empty (q + 1)).partitionFunction t x =
      t ⟨(), x ∘ .cast List.length_ofFn⟩ := by
  -- A site has one letter on the inner end of each leg. The site `r` has the data `x`.
  let 𝒯 := ofShapes D fun _ : Unit => legDarts Empty (q + 1)
  let r : 𝒯.Site := ⟨(), x ∘ .cast List.length_ofFn⟩
  have letters : 𝒯.lettersOf {r} = legLetters x := by
    rw [lettersOf, Multiset.singleton_bind, legLetters, portLetters, Fin.univ_val_map]
    refine congrArg _ (List.ext_getElem ?_ ?_) <;> simp [𝒯, r, legDarts, -List.ofFn_succ]
  -- The data of a site in a configuration are those on the legs, so `{r}` is the only one.
  have only (K : Finset _) : 𝒯.IsConfiguration x K.1 ↔ K = {r} := by
    refine ⟨fun hK => ?_, fun eq => by simp [eq, IsConfiguration, letters]⟩
    have same : ∀ s ∈ K, s = r := fun ⟨_, δ⟩ hs => congrArg (Sigma.mk ()) <| funext fun i =>
      formsDiscs_legDarts.ofShapes.formsMaps.eq_of_mem_lettersAt_leg hK hs
        (List.mem_ofFn.2 ⟨i, Prod.ext (List.get_ofFn ..) rfl⟩)
    obtain ⟨s, hs, -⟩ := hK.exists_mem_lettersAt_leg 0
    exact eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨s, hs⟩, same⟩
  show 𝒯.partitionFunction t x = t r
  simp [partitionFunction, only, filter_eq']

/-! ### The sites of one graph

The summands at the shape `h` are numbered by `ν : T h`, and each pair `c = (h, ν)` has a plane
graph `Γ c`. A vertex of the new model is a pair `p = ⟨c, v⟩` with `v` a vertex of `Γ c`, and
`substitute Γ p` is its list of darts: the leg `i` of `Γ c` is renamed to the dart `i` of `M h`
(`oldDart`), and the inner edge `a` to `⟨c, a⟩`. -/

variable [Fintype H] {M : H → List (Dart (Fin (e + 1) ⊕ A))} {T : H → Type} [∀ h, Fintype (T h)]
  {Γ : ∀ c : Sigma T, PlaneGraph (M c.1).length}

/- The vertex model of degree at most four that arises when copies of the lists `M h` are replaced
by the graphs `Γ (h, ν)`: a site is a vertex of some `Γ c` with any data on its darts. -/
local notation "𝒮" => ofShapes D (PlaneNet.substitute Γ)

section
variable {c : Sigma T} (y : Fin (M c.1).length ⊕ (Γ c).Edge → D)

/-- Put the datum `y a` on each edge `a` of `Γ c`, legs included. The site at the vertex `v` is the
pair `⟨c, v⟩` with the data of the edges at `v`, in the order of its darts. -/
def graphSite : (Γ c).Vertex ↪ Σ p, Fin (substitute Γ p).length → D where
  toFun v := ⟨⟨c, v⟩, fun i => y (((Γ c).darts v).get (i.cast (List.length_map _))).1⟩
  inj' _ _ eq := by simpa using congr($eq.1)

/-- The letters of the site at `v` are the placed darts at `v` with the data of their edges. -/
theorem lettersAt_graphSite (v) :
    (𝒮).lettersAt (graphSite y v) = ((Γ c).darts v).map fun d => (placeDart Γ c d, y d.1) :=
  List.ext_getElem (by simp [graphSite, DFunLike.coe]) (by simp [graphSite, DFunLike.coe])

/-- The data of the site at `v` are those that `y` gives to the edges at `v`. -/
theorem ofFn_graphSite (v) : .ofFn (graphSite y v).2 = ((Γ c).darts v).map (y ·.1) := by
  simpa [Function.comp_def] using congr($(lettersAt_graphSite y v).map Prod.snd)

end

variable (D Γ) in
/-- The vertex model in which each graph `Γ (h, ν)` is contracted to one vertex. A site is such a
graph with data on all its edges: the list `M h` with data on its darts (a site of `ofShapes D M`),
the number `ν`, and data on the inner edges. Its letters are the darts of `M h` with their data. The
proof of `FormsDiscs.partitionFunction_substitute` passes through this model: its sites stand for
sets of sites of degree at most four (`graphSites`), and forgetting `ν` and the inner data leads to
`ofShapes D M`. -/
noncomputable abbrev wholeGraphs : VertexModel (Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) D where
  Site := Σ r : (ofShapes D M).Site, Σ ν, (Γ ⟨r.1, ν⟩).Edge → D
  lettersAt q := ((ofShapes D M).lettersAt q.1).map (.map oldDart id)

/-- The sites of degree at most four at all vertices of a graph `Γ (h, ν)` with the data `δ` on its
legs and `η` on its inner edges. These sets are the *parts* that `wholeGraphs` contracts. -/
noncomputable abbrev graphSites : (wholeGraphs D Γ).Site → Finset (𝒮).Site :=
  fun ⟨⟨_, δ⟩, _, η⟩ => univ.map (graphSite (Sum.elim δ η))

/-- At the vertices of a graph with data on its edges, the two darts of each inner edge carry the
same datum. So they cancel, and the darts of the legs with their data remain (`PairsUp`). -/
theorem pairsUp_graphSites (q) :
    PairsUp ((𝒮).lettersOf (graphSites q).1) ((wholeGraphs D Γ).lettersAt q) := by
  -- The darts of `Γ c` close with its legs. Place them and add the data `y`.
  obtain ⟨⟨h, δ⟩, ν, η⟩ := q
  let c : Sigma T := ⟨h, ν⟩
  let y := Sum.elim δ η
  let letter (d) := (placeDart Γ c d, y d.1)
  have flip_letter : Function.Semiconj letter Dart.flip flipLetter :=
    fun d => Prod.ext (semiconj_graft _ _ d) rfl
  have legs : (legDarts (Γ c).Edge (M c.1).length).map letter =
      (wholeGraphs D Γ).lettersAt ⟨⟨h, δ⟩, ν, η⟩ := by
    simp [legDarts, letter, y, c, graft, Function.comp_def, Prod.map, renameEdges, oldDart]
  have sites (v) : (𝒮).lettersAt (graphSite y v) = ((Γ c).darts v).map letter :=
    lettersAt_graphSite y v
  have closes : excess Dart.flip (dartsOf (univ.1.map (Γ c).darts)) =
      excess Dart.flip (.ofList (legDarts ..)) := (Γ c).planar.excess_eq
  rw [dartsOf, Multiset.bind_map] at closes
  exact excess_bind_map_eq letter flip_letter (congrArg _ <| sites ·) (congrArg _ legs) closes

/-- Let every configuration be a graph without repeated darts (`FormsMaps`), so that a
configuration `K` for the data `x` on the legs has one datum on each edge. Then each site of
`K` lies in just one whole graph with data on its edges (`graphSites`) that `K` contains. -/
theorem isPartitionedBy_graphSites {x} (maps : (𝒮).FormsMaps 0) (K : Finset _)
    (hK : (𝒮).IsConfiguration x K.1) : IsPartitionedBy graphSites K := by
  rintro ⟨⟨c, v⟩, l⟩ hs
  -- The data in `K` are the values of a function `η` of the edge.
  obtain ⟨η, hη, -⟩ := hK.exists_edge_data (maps.nodup_dartsOf hK)
  let y (a) := η (placeDart Γ c (a, false)).1
  have data {w l} (hs : ⟨⟨c, w⟩, l⟩ ∈ K) : graphSite y w = ⟨⟨c, w⟩, l⟩ :=
    congrArg (Sigma.mk _) <| funext fun i => by
      have shown := hη _ hs _ (List.mem_ofFn.2 ⟨i, rfl⟩)
      simpa [y] using! shown.symm
  -- The vertices of the sites in `K` make up whole graphs. With `v`, all vertices of `Γ c` occur.
  obtain ⟨k, eq⟩ : ∃ k, K.1.map (·.1) = copies Γ k := exists_eq_copies <| by
    simpa only [Multiset.map_map, funext darts_ofShapes] using! hK.closesInside
  have whole (w) : graphSite y w ∈ K := by
    have occurs : ⟨c, w⟩ ∈ K.1.map (·.1) := by
      simpa [eq] using Multiset.mem_map_of_mem (·.1) hs
    obtain ⟨⟨p, l⟩, mem, rfl : p = ⟨c, w⟩⟩ := Multiset.mem_map.1 occurs
    exact data mem ▸ mem
  -- So `Γ c` with the data `y`, split into those on legs and on inner edges, is a part inside `K`.
  refine ⟨⟨⟨_, y ∘ .inl⟩, _, y ∘ .inr⟩, by simpa [subset_iff, whole] using ⟨v, data hs⟩, ?_⟩
  -- Another part with the given site has the same graph `Γ c`, with data `δ` on the legs and `ζ`
  -- inside. It suffices that these together, `y'`, are `y`.
  rintro ⟨⟨h, δ⟩, ν, ζ⟩ ⟨inside, mem⟩
  obtain ⟨_, -, ⟨⟩⟩ := mem_map.1 mem
  let c : Sigma T := ⟨h, ν⟩
  let y' := Sum.elim δ ζ
  suffices same : y' = y by simp [← same, y']
  -- The datum of an edge `a` is shown by the site of `K` at a vertex `w` on it, so it is that of
  -- `η`.
  ext a
  obtain ⟨w, hw⟩ := (Γ c).exists_mem a
  have shown : (placeDart Γ c (a, false), y' a) ∈ (𝒮).lettersAt (graphSite y' w) :=
    lettersAt_graphSite y' w ▸ List.mem_map_of_mem hw
  show y' a = η (placeDart Γ c (a, false)).1
  exact hη _ (inside (mem_map_of_mem _ (mem_univ w))) _ shown

/-! ### Reduction to degree four -/

/-- **Reduction to degree four.** Let all graphs glued from the shapes `M h` be discs
(`FormsDiscs`). Let `T h` number the summands of the tensor at `h`, so that `Sigma T` is the set of
pairs `c = (h, ν)`. Let the summand `c` be the contraction of the tensors `table c v` at the
vertices `v` of the plane graph `Γ c`. A site `r` of the old model is a shape `h` with data `δ`, and
its entry is the sum over `ν` of these contractions at `δ`. A site `s` of the new model is a vertex
`v` of some `Γ c` with data `δ` and has the entry `table c v δ`. The two models have the same
partition function for all data `x` on the legs. The new sites have degree at most four by the
definition of `PlaneGraph`, and they form discs by `FormsDiscs.substitute`. -/
theorem FormsDiscs.partitionFunction_substitute (discs : FormsDiscs M)
    (table : ∀ c, (Γ c).Vertex → List D → R) (x) :
    (𝒮).partitionFunction (fun s => table s.1.1 s.1.2 (.ofFn s.2)) x =
      (ofShapes D M).partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x := by
  -- Group the sites of the new model into whole graphs, the sites of `𝒬`.
  let 𝒯 := ofShapes D M
  let 𝒬 := wholeGraphs D Γ
  let entry (s : (𝒮).Site) := table s.1.1 s.1.2 (.ofFn s.2)
  have maps : (𝒮).FormsMaps 0 :=
    ((discs.comp Sigma.fst fun _ => rfl).substitute Γ).ofShapes.formsMaps
  let product (q : 𝒬.Site) := ∏ s ∈ graphSites q, entry s
  -- The whole graphs over a site `⟨h, δ⟩` of `𝒯` add up to its tensor.
  have sum_eq (h δ) := calc ∑ q with q.1 = ⟨h, δ⟩, product q
    _ = ∑ ν, ∑ η, product ⟨⟨h, δ⟩, ν, η⟩ := by
      rw [sum_filter, Fintype.sum_sigma, Fintype.sum_eq_single ⟨h, δ⟩] <;>
        simp +contextual [Fintype.sum_sigma]
    _ = ∑ ν, (Γ ⟨h, ν⟩).signature (table _) δ := by
      simp only [product, prod_map, entry, ofFn_graphSite]
      rfl
  calc (𝒮).partitionFunction entry x
    _ = 𝒬.partitionFunction product x :=
      maps.partitionFunction_eq_of_isPartitionedBy pairsUp_graphSites
        (fun _ => univ_nonempty.map) (isPartitionedBy_graphSites maps) entry
    _ = 𝒯.partitionFunction (fun r => ∑ ν, (Γ ⟨r.1, ν⟩).signature (table _) r.2) x :=
      -- By definition `q` has the letters of `q.1`, with the darts renamed by `oldDart`, which
      -- respects flips and legs.
      discs.ofShapes.formsMaps.partitionFunction_eq_of_sum_fibre Sigma.fst (f := .map oldDart id)
        (injective_oldDart.prodMap Function.injective_id) (comm := fun _ => rfl)
        (legs := fun _ => rfl) (letters := fun _ => rfl) (entries := fun _ _ r _ => sum_eq r.1 r.2)

end PlaneNet
