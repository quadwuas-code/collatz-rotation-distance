import New.Seed.PlaneGraphs.Discs

/-!
# Plane graphs in place of vertices

This file replaces vertices of any degree by plane graphs of degree at most four, the degree that
step 1 (Seed) needs in order to cut graphs into bounded pieces. A *dart* is a half-edge, its
*partner* the other half, a vertex is the cyclic list of its darts, and a *leg* is an open edge,
with one end outside. A `PlaneGraph` is a connected plane graph with its legs on the rim in order.
For example, two vertices of degree four joined by an edge have six legs and can replace a vertex of
degree six.

Let `M c` be finitely many lists of darts, on legs `0, …, e` and inner edges `A`, that *form discs*
(`FormsDiscs`): every graph glued from them is connected and planar with the legs in order. Put a
plane graph `Γ c` in place of each list, its legs identified with the darts of the list (`graft`).
Main result (`FormsDiscs.substitute`): the lists at the vertices of all `Γ c` form discs. Idea: as
`Γ c` is connected, its vertices occur equally often in a gluing. So this consists of copies of
whole graphs, and as many copies of the lists `M c` form a disc (`FormsDiscs.isDisc_copies`). Hence
no list is copied twice, no dart repeats, and the word of the legs is a product of conjugates of
words `M c`, each a product of conjugates of the words in `Γ c`. The result is applied in
`DegreeReduction` and `PatchReplacement` of `New.Seed.VertexReduction`;
`New.Seed.Uncrossing.PlanarContraction` builds plane graphs, and `New.Seed.VertexModels.Gluing` uses
`graft`.
-/

open Finset Classical
open Fintype (card)

/-- In the multiset of pairs `⟨a, b⟩` with `a` in `s` and `b` in `t a`, multiplicities multiply. -/
theorem Multiset.count_sigma {α : Type} {β : α → Type} [DecidableEq (Sigma β)] [DecidableEq α]
    {a : α} [DecidableEq (β a)] (s : Multiset α) (t : ∀ a, Multiset (β a)) (b : β a) :
    (s.sigma t).count ⟨a, b⟩ = s.count a * (t a).count b := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a' s ih =>
    obtain rfl | ne := eq_or_ne a a'
    · simp [ih, count_map_eq_count' _ _ sigma_mk_injective, add_mul, add_comm]
    · simp [ih, ne, ne.symm]

namespace PlaneNet

variable {E I : Type} {n q : ℕ}

section
variable (port : Fin q → Dart E) (name : I → E)

/-- Lay a graph with `q` legs into a larger one, by renaming its darts: the inner end (`b = false`)
of the leg `i` becomes a given dart `port i`, its outer end (`b = true`) the partner of that dart,
and the inner edge `a` becomes `name a`. -/
def graft : Dart (Fin q ⊕ I) → Dart E
  | (.inl i, b) => (port i).map id (· ^^ b)
  | (.inr a, b) => (name a, b)

/-- The map `graft` takes partners to partners. -/
theorem semiconj_graft : (graft port name).Semiconj Dart.flip Dart.flip := by
  rintro ⟨_ | _, _⟩ <;> simp [graft, Dart.flip, Prod.map]

/-- The map `graft` sends the list of the inner ends of the legs to the list of the `port i`. -/
@[simp] theorem map_graft_legDarts : (legDarts I q).map (graft port name) = .ofFn port := by
  simp [legDarts, graft, Function.comp_def, Prod.map]

/-- On edges, `graft` sends the leg `i` to the edge of `port i` and the inner edge `a` to
`name a`. -/
@[simp] theorem fst_graft (d) : (graft port name d).1 = d.1.elim (port · |>.1) name := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

end

/-- The genus does not rise if each vertex `o c` is replaced by a planar family `P c` with `o c` on
the rim: a factor that is a product of conjugates may be replaced by these. -/
theorem GenusLE.bind {C : Type} {S : Multiset C} {o : C → List (Dart E)} {P out γ}
    (h : GenusLE (S.map o) out γ) (parts : ∀ c, GenusLE (P c) (o c) 0) :
    GenusLE (S.bind P) out γ := by
  intro G _ f odd
  grw [h odd, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind]
  gcongr ?_ * _
  exact Multiset.prod_map_le_prod_map _ _ fun c _ => by simpa using parts c odd

/-! ### Plane graphs -/

variable (q) in
/-- A connected plane graph of degree at most four with `q` legs, which lie on the boundary in their
order. It is given by the list of darts at each vertex, and it serves to replace a vertex of degree
`q` (`substitute`). It is a disc (`IsDisc`: planar, no dart twice) that is also connected and in
which every edge of the type `Edge` occurs. -/
structure PlaneGraph where
  /-- The edges other than the legs. -/
  Edge : Type
  Vertex : Type
  [fintypeEdge : Fintype Edge]
  [fintypeVertex : Fintype Vertex]
  [nonempty : Nonempty Vertex]
  /-- The darts at a vertex in cyclic order. -/
  darts : Vertex → List (Dart (Fin q ⊕ Edge))
  /-- The inner ends of the legs and both darts of the other edges occur once each. -/
  dartsOf_eq :
    dartsOf (univ.1.map darts) = .ofList (legDarts Edge q) + ∑ b, univ.1.map (.inr ·, b)
  /-- Any two vertices are joined by a path of inner edges. -/
  connected (v w) : Relation.ReflTransGen
    (fun v w => ∃ a b, (.inr a, b) ∈ darts v ∧ (.inr a, !b) ∈ darts w) v w
  /-- The graph lies in a disc with the legs on the rim in increasing order: for all values of the
  darts in a group, inverse at partners, the word of the legs is a product of conjugates of the
  words at the vertices. -/
  planar : GenusLE (univ.1.map darts) (legDarts Edge q) 0
  length_le (v) : (darts v).length ≤ 4

attribute [instance] PlaneGraph.fintypeEdge PlaneGraph.fintypeVertex PlaneGraph.nonempty

namespace PlaneGraph
variable (Γ : PlaneGraph q)

/-- Every edge has its dart `false`, for a leg the inner end, at some vertex. -/
theorem exists_mem (a) : ∃ v, (a, false) ∈ Γ.darts v := by
  have all := congr((a, false) ∈ $Γ.dartsOf_eq)
  cases a <;> simpa [legDarts] using all

/-- The graph has at most twice as many inner edges as vertices. -/
theorem card_edge_le : card Γ.Edge ≤ 2 * card Γ.Vertex := by
  have darts := calc q + 2 * card Γ.Edge
    _ = (dartsOf (univ.1.map Γ.darts)).card := by simp [Γ.dartsOf_eq, legDarts, two_mul]
    _ ≤ 4 * card Γ.Vertex := card_dartsOf_le Γ.length_le _
  lia

/-- Laid into a larger graph by `graft`, the graph has the darts `port i` and both darts of each
renamed inner edge. -/
theorem sum_map_graft (port : Fin q → Dart E) (name : Γ.Edge → E) :
    ∑ v, Multiset.ofList ((Γ.darts v).map (graft port name)) =
      .ofList (.ofFn port) + ∑ b, univ.1.map (name ·, b) := by
  -- Apply `graft` to both sides of `dartsOf_eq`.
  simpa [Multiset.map_bind, Multiset.bind_map, graft, Function.comp_def] using!
    congr(Multiset.map (graft port name) $Γ.dartsOf_eq)

end PlaneGraph

/-! ### Substitution

After substitution there are three kinds of edges: the legs and the edges `A`, which are *old*, and
the inner edges of the `Γ c`, which are *new*. If `M c = [d₀, …, d₅]` and `Γ c` has two vertices
joined by an edge `a`, the new lists may be `[d₀, d₁, d₂, a]` and `[a', d₃, d₄, d₅]`. The steps: by
the new darts a family consists of copies of whole graphs (`exists_eq_copies`), by the old ones
the same copies of the `M c` form a disc (`FormsDiscs.isDisc_copies`), and `GenusLE.bind`
carries planarity over. -/

variable {C A : Type} {e : ℕ} {M : C → List (Dart (Fin (e + 1) ⊕ A))}
  (Γ : ∀ c, PlaneGraph (M c).length)

/-- When inner edges `B` are added to those in `A`, this sends a dart on a leg or on an edge in `A`,
an *old* dart, to the same dart of the larger graph. -/
abbrev oldDart {Λ B : Type} : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B) := renameEdges .inl

/-- Different old darts stay different in the larger graph. -/
theorem injective_oldDart {Λ B : Type} : (oldDart : Dart (Λ ⊕ A) → Dart (Λ ⊕ A ⊕ B)).Injective :=
  (Function.injective_id.sumMap Sum.inl_injective).prodMap Function.injective_id

/-- The renaming of the darts of `Γ c` when `Γ c` replaces a vertex with the list of darts `M c`.
The edges of the result are the legs, the edges `A` and the inner edges of all `Γ c`. The leg `i` of
`Γ c` goes to the `i`-th dart of `M c`, and its inner edge `a` to the edge `⟨c, a⟩`. -/
abbrev placeDart (c : C) :=
  graft (E := Fin (e + 1) ⊕ A ⊕ Σ c, (Γ c).Edge) (oldDart ∘ (M c).get) (.inr <| .inr ⟨c, ·⟩)

/-- Replace each vertex `c`, given by its list of darts `M c`, by the plane graph `Γ c`. The result
has one vertex for each vertex `p` of some `Γ c`, and this is its list: the darts at `p`, renamed by
`placeDart`. -/
abbrev substitute (p : Σ c, (Γ c).Vertex) := ((Γ p.1).darts p.2).map (placeDart Γ p.1)

/-- All vertices of copies of the graphs `Γ c`, one copy for each `c` in `k`. For example, three
copies of two vertices joined by an edge have each vertex three times. -/
abbrev copies (k : Multiset C) : Multiset (Σ c, (Γ c).Vertex) := k.sigma fun _ => univ.1

variable {Γ} {m : Multiset (Σ c, (Γ c).Vertex)} {k : Multiset C}

/-- Copies of the graphs `Γ c` have the darts of the lists `M c` and both darts of each of their
inner edges. -/
theorem dartsOf_copies : dartsOf ((copies Γ k).map (substitute Γ)) =
    (dartsOf (k.map M)).map oldDart + ∑ b, (k.sigma fun _ => univ.1).map (.inr <| .inr ·, b) := by
  -- This holds for one graph. Add up.
  have graph (c) : dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) =
      .ofList ((M c).map oldDart) + ∑ b, univ.1.map fun a => (.inr (.inr ⟨c, a⟩), b) := by
    simp only [dartsOf_univ, substitute, PlaneGraph.sum_map_graft, ← List.map_ofFn, List.ofFn_get]
  calc _ = k.bind fun c => dartsOf (univ.1.map fun v => substitute Γ ⟨c, v⟩) := by
        simp [Multiset.sigma, Multiset.map_bind, Multiset.bind_assoc]
    _ = _ := by
        -- Both kinds of darts add up separately.
        simp [graph, Multiset.sigma, Multiset.map_bind, Multiset.bind_map (m := k)]

/-- Copies of the graphs `Γ c` have the same old darts as the corresponding lists `M c`. -/
theorem count_oldDart_copies (d) :
    (dartsOf ((copies Γ k).map (substitute Γ))).count (oldDart d) =
      (dartsOf (k.map M)).count d := by
  rw [dartsOf_copies, Multiset.count_add, Multiset.count_map_eq_count' _ _ injective_oldDart,
    add_eq_left, Multiset.count_eq_zero]
  obtain ⟨_ | _, _⟩ := d <;> simp [Prod.ext_iff]

variable [Fintype C]

/-- After substitution, a dart of an inner edge `a` of `Γ c` occurs in the lists of a family `m` of
vertices as often as the vertex `v` that holds it occurs in `m`. -/
theorem count_new_dartsOf {c v a b} (mem : (.inr a, b) ∈ (Γ c).darts v) :
    (dartsOf (m.map (substitute Γ))).count (.inr (.inr ⟨c, a⟩), b) = m.count ⟨c, v⟩ := by
  -- In one copy of each graph it occurs once, among the darts of the inner edges.
  let times (p) := (Multiset.ofList (substitute Γ p)).count (.inr (.inr ⟨c, a⟩), b)
  have once : ∑ p, times p = 1 := by
    rw [← Multiset.count_sum', ← dartsOf_univ, show univ.1 = copies Γ univ.1 from rfl,
      dartsOf_copies]
    cases b <;> simp [Multiset.count_map, Prod.ext_iff, Multiset.filter_eq, Multiset.count_sigma]
  -- This occurrence is the one at `v`, so only this vertex counts in `m`.
  have here : times ⟨c, v⟩ ≠ 0 :=
    Multiset.count_ne_zero.2 (List.mem_map_of_mem (f := placeDart Γ c) mem)
  have only (p) : times p ≠ 0 → ⟨c, v⟩ = p ∧ times ⟨c, v⟩ = 1 :=
    sum_le_one_iff.1 once.le _ p (mem_univ _) (mem_univ _) here
  calc _ = (m.map times).sum := by rw [dartsOf, Multiset.bind_map, Multiset.count_bind]
    _ = m.count ⟨c, v⟩ • times ⟨c, v⟩ := Multiset.sum_map_eq_nsmul_single _ (by grind)
    _ = _ := by simp [(only _ here).2]

/-- Let the darts of a finite family `m` of vertices *pair up* (`ClosesInside`): the two darts of
each inner edge occur equally often, and the inner end of the leg `0` at most once more than its
outer end. Then the family consists of copies of whole graphs. -/
theorem exists_eq_copies (closes : ClosesInside (m.map (substitute Γ))) : ∃ k, m = copies Γ k := by
  -- Any two vertices of `Γ c` occur equally often, as this holds for the ends of an edge.
  let times (c) := m.count ⟨c, Classical.arbitrary _⟩
  have same (c v) : m.count ⟨c, v⟩ = times c := by
    refine ((Γ c).connected (Classical.arbitrary _) v).rec rfl fun _ ⟨a, b, hv, hw⟩ eq => ?_
    rw [← eq, ← count_new_dartsOf hv, ← count_new_dartsOf hw]
    exact excess_flip_eq_zero.1 (closes.inner _ b)
  refine ⟨∑ c, times c • {c}, Multiset.ext.2 fun ⟨c, v⟩ => ?_⟩
  simp [Multiset.count_sigma, Multiset.count_sum', Multiset.count_singleton, same]

variable (Γ) (h : FormsDiscs M)
include h

omit [Fintype C] in
/-- A gluing of vertices of the `Γ c` comes from a gluing of the lists `M c`. Let these form discs,
and take copies of the `Γ c` whose darts pair up (`ClosesInside`). With one list `M c` for each copy
of `Γ c` we have a disc: no dart is repeated, and the legs are in order. -/
theorem FormsDiscs.isDisc_copies (closes : ClosesInside ((copies Γ k).map (substitute Γ))) :
    IsDisc (k.map M) := by
  -- The lists have the old darts of the copies, so they pair up too.
  obtain ⟨inner, once, ne⟩ := closes
  refine h k ⟨fun a b => ?_, ?_, fun empty => ne (by simp_all)⟩
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! inner (.inl a) b
  · simpa only [excess_flip, ← count_oldDart_copies (Γ := Γ)] using! once

/-- **Substitution.** Let the lists `M c` form discs: every graph glued from them is connected and
planar with the legs in order. Then so do the lists at the vertices of connected plane graphs `Γ c`
that are put in their place. -/
protected theorem FormsDiscs.substitute : FormsDiscs (substitute Γ) := by
  intro m closes
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have disc := h.isDisc_copies Γ closes
  -- No list occurs twice in that disc. So no new edge is repeated, and no dart, old or new.
  have once : k.Nodup := nodup_of_nodup_dartsOf h.ne_nil disc.nodup
  have edges : (k.sigma fun c => (univ (α := (Γ c).Edge)).1).Nodup :=
    once.sigma fun _ => univ.nodup
  have nodup : (dartsOf ((copies Γ k).map (substitute Γ))).Nodup := by
    simp [dartsOf_copies, Multiset.nodup_add, disc.nodup.map injective_oldDart,
      Multiset.nodup_map_iff_inj_on edges, Multiset.disjoint_map_map, Prod.ext_iff]
  -- The lists `M c` are planar after renaming, and each is the rim of its graph.
  have renamed :
      GenusLE (k.map (M · |>.map oldDart)) (legDarts (A ⊕ Σ c, (Γ c).Edge) (e + 1)) 0 := by
    simpa [legDarts, Function.comp_def] using disc.genusLE.map (f := oldDart) fun _ => rfl
  have rim (c) : GenusLE (univ.1.map fun v => substitute Γ ⟨c, v⟩) ((M c).map oldDart) 0 := by
    simpa only [map_graft_legDarts, ← List.map_ofFn, List.ofFn_get, Multiset.map_map] using!
      (Γ c).planar.map (f := placeDart Γ c) (semiconj_graft _ _)
  refine GenusLE.isDisc ?_ nodup
  simpa only [Multiset.sigma, Multiset.map_bind, Multiset.map_map] using! renamed.bind rim

/-- **Discs stay small.** Let the lists of darts `M c` form discs, and replace each by a plane graph
`Γ c` with at most `n` vertices (`substitute`). A family `m` of vertices of the `Γ c` whose darts
pair up (`ClosesInside`) has at most `n d` members, where `d` is the number of all darts on the legs
and on the old edges `A`. This bounds the numbers in certificates of planarity. -/
theorem FormsDiscs.card_le_of_substitute [Fintype A] (few : ∀ c, card (Γ c).Vertex ≤ n)
    (closes : ClosesInside (m.map (PlaneNet.substitute Γ))) :
    m.card ≤ n * card (Dart (Fin (e + 1) ⊕ A)) := by
  -- Each graph has at most `n` vertices and replaces a list with at least one dart.
  obtain ⟨k, rfl⟩ := exists_eq_copies closes
  have graph (c) : card (Γ c).Vertex ≤ n * (M c).length :=
    (few c).trans (Nat.le_mul_of_pos_right _ (List.length_pos_iff.2 (h.ne_nil _)))
  calc _ = (k.map fun c => card (Γ c).Vertex).sum := by simp
    _ ≤ (k.map fun c => n * (M c).length).sum := Multiset.sum_map_le_sum_map _ _ fun c _ => graph c
    _ ≤ _ := by
        -- The lists `M c` for `c` in `k` form a disc, so their darts are different.
        grw [← card_le_univ ⟨_, (h.isDisc_copies Γ closes).nodup⟩]
        simp [Multiset.sum_map_mul_left, Function.comp_def]

end PlaneNet
