import New.Seed.PlaneGraphs.Substitution

/-!
# Planar contractions

This is the first file of the folder `Uncrossing`, the part of step 1 (Seed) that uses the
assumption to be refuted: every functional, a rank-like size of tensors (`Tensor.Functional`),
gives four points the distances of a tree. Take a bounded piece of a plane graph with tensors at
its vertices and far fewer *legs* (open edges) than vertices. The folder redraws it, modulo a power
of two and up to small errors, with no more vertices than legs. `VertexReduction` does this to all
pieces of a large graph, which so loses a fixed share of its vertices, and `Diagonalization` shows
that such shrinking cannot always be possible. To redraw a piece, write it as a count on a
multigraph (a *network*) and put the vertices of this multigraph in a row, those
with the legs first. Its edges then cross in general; the assumption removes the crossings, and
without crossings few vertices suffice. Read this file and `Grid` (sums on plane graphs), `Network`
(counts on multigraphs with crossings), `NonCrossing` (no crossings), `ThinCycles` (the assumption
removes one crossing) and `PatchLemma`, which has the main theorem `eventually_isSumOfPlanarCounts`.

Fix a finite set `D` of data and a set `𝓥` of integers, the allowed entries, and regard an
integer function `F` of `q` data as a tensor with `q` indices. This file defines when `F` is the
contraction of tensors on a plane graph (`IsPlanarContraction`; the graphs are the `PlaneGraph`s of
`PlaneGraphs.Substitution`), and gives the two rules that build such graphs: a single vertex
(`IsPlanarContraction.single`) and one more vertex on neighbouring legs
(`IsPlanarContraction.step`). In the theory of holographic algorithms such a graph with tables is a
*planar gate*, its legs are the dangling edges and `F` is its *signature* (Valiant 2004; Cai, Chen,
Complexity Dichotomies for Counting Problems, 2017, ch. 1); here the degrees are at most four and
the entries are restricted.

## Glossary of the folder

Three kinds of object occur: a network is the input of the patch lemma, planar counts are its
output, and the object that shrinks is a *disc model* (`DiscModel`, in `VertexReduction.Defs`), a
sum over many plane graphs.

* *datum*: an element of the finite set `D`, the content of an edge.
* *dart*: a half-edge (`Dart`); *leg*: an open edge, which carries an index of `F`; *table*: the
  tensor at a vertex.
* *planar contraction* (`IsPlanarContraction`): the sum, over data on the inner edges of one
  plane graph, of the product of the entries at the vertices.
* *planar count* (`IsPlanarCount`, in `Grid`): a planar contraction with entries `0` and `1`.
* *strand*, *grid* (`Grid`): a path that carries one datum; strands any two of which cross at a
  vertex.
* *party*, *chord* (`Network`), *bundle* (`PatchLemma`): a vertex and an edge, which carries one
  bit, of a multigraph that need not be planar; many parallel chords.
* *network* (`IsNetwork`, in `Network`): the number of ways to put bits on the chords that pass a
  test at each party, as a function of one input for each party.
* *thin cycle* (`thinCycles n`, in `ThinCycles`): a multigraph on the sides of a square with equally
  many chords on opposite sides and at most `n` on two adjacent sides together.
* *sum of planar counts* (`IsSumOfPlanarCounts`, in `PatchLemma`): modulo a power of two, a short
  sum of powers of `-2` times planar counts; a *main term* has no more vertices than legs, and an
  *error term* has the coefficient `1` or `-2`.
-/

open Finset Classical

namespace PlaneNet

variable {D : Type} [Fintype D] {𝓥 : Set ℤ} {n q i j j' k : ℕ} {F G : List D → ℤ}

/-- The *signature* of `Γ`, a connected plane graph with `q` legs (`PlaneGraph`): the contraction of
the tables `T v` at its vertices. Given the data `x` on the legs, sum over all data `η` on the inner
edges the product of the entries at the vertices. `Γ.darts v` lists the darts at `v` in cyclic
order. A dart is an edge, either a leg `inl i` or an inner edge `inr a`, with a choice of an end,
and `(·.1.elim x η)` reads the datum `x i` or `η a` on this edge. For two vertices `u`, `v` on the
legs `0`, `1` and one inner edge between them the signature is the matrix product
`∑ η, T u [x 0, η] * T v [η, x 1]`. -/
noncomputable def PlaneGraph.signature {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → R) (x : Fin q → D) : R :=
  ∑ η : Γ.Edge → D, ∏ v, T v ((Γ.darts v).map (·.1.elim x η))

/-- Multiplying the table at each vertex `v` by `c v` multiplies the contraction by their
product. -/
theorem PlaneGraph.signature_smul {R : Type} [CommRing R] (Γ : PlaneGraph q)
    (T : Γ.Vertex → List D → ℤ) (c : Γ.Vertex → R) (x) :
    Γ.signature (fun v l => T v l • c v) x = Γ.signature T x • ∏ v, c v := by
  simp [signature, prod_smul, sum_smul, -zsmul_eq_mul]

variable (𝓥 n q) in
/-- `IsPlanarContraction 𝓥 n q F` says that the function `F` of `q` data is the contraction
(`PlaneGraph.signature`) of tables with integer entries in `𝓥` on a connected plane graph with `q`
legs (open edges), in their order on the rim, and at most `n` vertices of degree at most four. For
example, a product of two matrices is a planar contraction with two vertices and two legs. With
`𝓥 = .univ` all entries are allowed. In `VertexReduction` such graphs take the place of larger
pieces. -/
def IsPlanarContraction (F : (Fin q → D) → ℤ) : Prop :=
  ∃ (Γ : PlaneGraph q) (T : Γ.Vertex → List D → ℤ),
    Fintype.card Γ.Vertex ≤ n ∧ (∀ v l, T v l ∈ 𝓥) ∧ F = Γ.signature T

/-! ### Building planar contractions

The rules insert and delete data, so they are stated for functions `F` of lists. The tensor with
`q` indices that such a function gives is `F ∘ .ofFn`. -/

namespace PlaneGraph
variable {I : Type}

/-- The renaming of the darts of a graph with `i + j + k` legs and the inner edges `I` when a vertex
with `j'` new legs is joined to its `j` middle legs (`addVertex`). The middle legs become inner
edges `inr (inl a)`. The first `i` and the last `k` legs stay the first and last legs, now of
`i + j' + k`, and the inner edge `a` is called `inr (inr a)`. -/
abbrev joinDart : Dart (Fin (i + j + k) ⊕ I) → Dart (Fin (i + j' + k) ⊕ Fin j ⊕ I) :=
  graft (Fin.append
    (Fin.append (.inl <| .castAdd k <| .castAdd j' ·, false) (.inr <| .inl ·, false))
    (.inl <| .natAdd _ ·, false)) (.inr <| .inr ·)

/-- **Adding a vertex.** Join a new vertex `none` to `j ≥ 1` neighbouring legs of `Γ`, which become
inner edges, and give it `j'` new legs in their place. Its list of darts is the ends of these inner
edges backwards, then the new legs; so the order round the vertex fits that of the legs. The first
`i` and the last `k` legs are kept, and the old vertices keep their darts, renamed by `joinDart`.
By `hj` the graph stays connected and the new vertex has degree at most four. -/
abbrev addVertex (Γ : PlaneGraph (i + j + k)) (hj : j ≠ 0 ∧ j + j' ≤ 4) :
    PlaneGraph (i + j' + k) where
  Edge := Fin j ⊕ Γ.Edge
  Vertex := Option Γ.Vertex
  darts := Option.elim'
    -- The new vertex: its ends of the new inner edges backwards, then the new legs.
    ((List.ofFn fun a : Fin j => (.inr (.inl a), true)).reverse ++
      List.ofFn fun a : Fin j' => (.inl (.castAdd k (.natAdd i a)), false))
    -- The old vertices.
    fun v => (Γ.darts v).map joinDart
  dartsOf_eq := by
    -- Both sides have the three blocks of legs and both darts of the new and of the old edges.
    rw [dartsOf_univ, Fintype.sum_option, ← univ_disjSum_univ]
    simp only [Option.elim', Γ.sum_map_graft, List.ofFn_fin_append]
    simp only [legDarts, List.ofFn_add, ← Multiset.coe_add]
    simp [Multiset.disjSum, Function.comp_def, Fin.castAdd, -univ_disjSum_univ, -Multiset.coe_add]
    abel
  connected v w := by
    -- Any new edge `a` joins the new vertex to an old one, `u`.
    let a : Fin j := ⟨0, by omega⟩
    obtain ⟨u, hu⟩ : ∃ u, (.inl (.castAdd k (.natAdd i a)), false) ∈ Γ.darts u :=
      Γ.exists_mem _
    have edge : (.inr (.inl a), false) ∈ (Γ.darts u).map (joinDart (j' := j')) :=
      List.mem_map.2 ⟨_, hu, by simp [graft]⟩
    -- So we go from `v` to `u` and on to `w`, once the old vertices are joined to each other.
    suffices old : ∀ v' w', Relation.ReflTransGen _ (some v') (some w') from .trans (b := some u)
      (v.rec (.single ⟨_, true, by simp, edge⟩) (old · u))
      (w.rec (.single ⟨_, false, edge, by simp⟩) (old u))
    refine fun v' w' => .lift some (fun _ _ ⟨c, side, hv, hw⟩ => ?_) v' w' (Γ.connected v' w')
    exact ⟨.inr c, side, List.mem_map_of_mem hv, List.mem_map_of_mem hw⟩
  planar G _ f odd := by
    -- The old boundary word is `x w y`, the new one is `x m y`, and the new vertex reads `w⁻¹ m`.
    let word {r} (d : Fin r → _) := ((List.ofFn (d ·, false)).map f).prod
    let x := word (.inl <| .castAdd k <| .castAdd j' ·)
    let m := word (.inl <| .castAdd k <| .natAdd i ·)
    let y := word (.inl <| .natAdd _ ·)
    let w := word (.inr <| .inl ·)
    have old : conjClass (x * w * y) ≤ ∏ v, conjClass ((Γ.darts v).map (f ∘ joinDart)).prod := by
      simpa [List.ofFn_fin_append, ← mul_assoc, -List.map_ofFn] using!
        Γ.planar.map (f := joinDart) (semiconj_graft _ _) odd
    calc _ = conjClass (x * w * (w⁻¹ * m) * y) := by
          simp [legDarts, List.ofFn_add, mul_assoc, -List.map_ofFn]
          rfl
      _ ≤ _ := by
          grw [conjClass_insert_le, old, mul_comm]
          simp [w, m, word, List.prod_inv_reverse, ← odd.eq, Dart.flip, Function.comp_def]
  length_le := by simp [Option.forall, Γ.length_le, hj]

end PlaneGraph

namespace IsPlanarContraction

/-- A planar contraction stays one if more vertices are allowed. -/
theorem mono {F : (Fin q → D) → ℤ} (h : IsPlanarContraction 𝓥 n q F) (le : n ≤ k) :
    IsPlanarContraction 𝓥 k q F :=
  h.imp fun _ => .imp fun _ => .imp_left (·.trans le)

/-- If all entries are allowed, a multiple of a planar contraction is one: scale one table. -/
theorem const_mul {F : (Fin q → D) → ℤ} (h : IsPlanarContraction .univ n q F) (μ : ℤ) :
    IsPlanarContraction .univ n q (μ * F ·) := by
  obtain ⟨Γ, T, few, -, rfl⟩ := h
  obtain ⟨u⟩ := Γ.nonempty
  refine ⟨Γ, fun v l => T v l • if v = u then μ else 1, few, by simp, funext fun x => ?_⟩
  rw [Γ.signature_smul]
  simp [mul_comm]

/-- **One vertex.** A tensor with at most four indices and entries in `𝓥` is a planar contraction
with a single vertex. -/
theorem single (short : q ≤ 4) (mem : ∀ l, F l ∈ 𝓥) :
    IsPlanarContraction 𝓥 1 q (F ∘ .ofFn) := by
  let Γ : PlaneGraph q :=
    { Edge := Empty, Vertex := Unit, darts _ := legDarts _ q
      dartsOf_eq := by simp
      connected _ _ := .refl
      planar := by simp [GenusLE]
      length_le := by simpa [legDarts] }
  exact ⟨Γ, fun _ => F, by simp [Γ], fun _ => mem,
    by simp [Γ, funext_iff, PlaneGraph.signature, legDarts, Function.comp_def]⟩

/-- **One more vertex.** Let `F` read the list `x ++ l ++ z`, where `x` has `i` data, `l` has `j`
and `z` has `k`. Join a new vertex with the table `T` to the `j` legs of `l` and give it `j'` new
legs with the data `m`, where `1 ≤ j` (the graph stays connected) and `j + j' ≤ 4`. Here
`j = 2` and `j' = 1`:
```
  x    m    z
  |    |    |
  |   [T]   |
  |   | |   |     the two edges below T carry l
  [    F    ]
```
The function `G (x ++ m ++ z) = ∑ l, T m l * F (x ++ l ++ z)` is a planar contraction with one more
vertex. For `j = j' = 1` this applies the matrix `T` to one index. -/
theorem step {T : List D → List D → ℤ} (h : IsPlanarContraction 𝓥 n (i + j + k) (F ∘ .ofFn))
    (hj : j ≠ 0 ∧ j + j' ≤ 4) (hT : ∀ m l, T m l ∈ 𝓥)
    (eq : ∀ x m z, x.length = i → m.length = j' → z.length = k →
      G (x ++ m ++ z) = ∑ l : Fin j → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z)) :
    IsPlanarContraction 𝓥 (n + 1) (i + j' + k) (G ∘ .ofFn) := by
  -- The new vertex `none` reads the new edges backwards and then its legs.
  obtain ⟨Γ, T₀, few, mem, value⟩ := h
  replace value (y) : F (.ofFn y) = Γ.signature T₀ y := congrFun value y
  let Γ' : PlaneGraph (i + j' + k) := Γ.addVertex hj
  let T' : Γ'.Vertex → List D → ℤ := Option.elim' (fun s => T (s.drop j) (s.take j).reverse) T₀
  refine ⟨Γ', T', by simpa [Γ'], Option.rec (fun _ => hT _ _) mem, funext fun y => ?_⟩
  obtain ⟨x, m, z, rfl⟩ : ∃ x m z, y = Fin.append (Fin.append x m) z :=
    ⟨_, _, _, by rw [Fin.append_castAdd_natAdd, Fin.append_castAdd_natAdd]⟩
  -- Put data `l` on the new edges and `η` on the old ones. The old legs show `x`, `l` and `z`.
  let letter (l : Fin j → D) (η : Γ.Edge → D) (d : Dart (_ ⊕ Fin j ⊕ Γ.Edge)) : D :=
    d.1.elim (Fin.append (Fin.append x m) z) (Sum.elim l η)
  have seen (l η) : ∀ d,
      letter l η (PlaneGraph.joinDart d) = d.1.elim (Fin.append (Fin.append x l) z) η := by
    simp [letter, Fin.forall_fin_add]
  calc G (.ofFn _) = ∑ l, T (.ofFn m) (.ofFn l) * F (.ofFn (Fin.append (Fin.append x l) z)) := by
        simp only [List.ofFn_fin_append]
        exact eq _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn
    _ = ∑ l, ∑ η, ∏ v, T' v ((Γ'.darts v).map (letter l η)) := by
        simp only [value, PlaneGraph.signature, mul_sum, Γ', T', Fintype.prod_option, Option.elim',
          List.map_map, Function.comp_def, seen]
        simp [letter, Function.comp_def, -List.ofFn_succ]
    _ = Γ'.signature T' _ := by
        -- A pair `(l, η)` puts data on all inner edges of the new graph.
        rw [← Fintype.sum_prod_type']
        exact sum_bijective _ (Equiv.sumArrowEquivProdArrow ..).symm.bijective (by simp)
          fun _ _ => rfl

end IsPlanarContraction

end PlaneNet
