import Mathlib

/-!
# Maps on surfaces as rotation systems

The folder `Lib.Combinatorics.SurfaceMap` treats graphs drawn on surfaces for step 1 of the proof
(Seed), which cuts graphs of small genus into bounded pieces and tests planarity vertex by vertex.
Planarity and genus are defined by equations in groups, without topology; such equations survive
gluing and substitution. Read `Defs`, `Basic`, `Contraction`, `EdgeBound` and `Division`, with the
main theorem `card_cut_le`: a map of small genus and degrees at most four divides into bounded
connected clusters with few edges between them. `Run` and `Tour` prepare a local certificate of
planarity.

A *dart* is an edge in `E` with one of its two ends; its *partner* is the other dart of that edge.
A *map* `k` is a multiset of lists, one for each vertex, with its darts in cyclic order; vertices
indexed as `M v` give `univ.1.map M`. Its *legs* are the darts whose partner is missing, and the
list `out` gives them in some order (`IsCombinatorialMap`). Give the darts values in a group,
inverse ones to partners, and read a list of darts as a *word*, the product of its values. A map has
genus at most `γ` if the word `out` is always a product of conjugates of the words at the vertices,
each taken once, and of `γ` commutators (`GenusLE`). The planar case `γ = 0` (`IsDisc`) is
modelled on van Kampen's lemma. No comparison with the topological notions is proved or needed.

Reference: Esperet, Lévêque, 2021, §3 (rotation systems, after Heffter, Edmonds and Ringel); Lyndon,
Schupp, Combinatorial Group Theory, 1977, V.1 (van Kampen diagrams); Culler, Using surfaces to solve
equations in free groups, 1981 (genus and products of commutators).
-/

namespace PlaneNet

variable {E V : Type}

/-- A dart, or half-edge: an edge together with one of its two ends. -/
abbrev Dart (E : Type) := E × Bool

/-- The partner of a dart: the other dart of the same edge. -/
def Dart.flip (d : Dart E) : Dart E := (d.1, !d.2)

/-- The standard boundary list of a disc with `q` legs. The edges are those of the legs, numbered
`0, …, q - 1`, and the inner edges, named by `A`. The leg `i` is the dart `(i, false)`; its partner
`(i, true)` is the outer end, which lies at no vertex. The list holds the legs in increasing
order. -/
def legDarts (A : Type) (q : ℕ) : List (Dart (Fin q ⊕ A)) := .ofFn fun i => (.inl i, false)

/-- The map on darts that applies `f` to the names of the inner edges. The edges of the legs, which
are indexed by `Λ`, and the choice of an end are unchanged. -/
abbrev renameEdges {Λ A A' : Type} (f : A → A') :
    Dart (Λ ⊕ A) → Dart (Λ ⊕ A') := Prod.map (.map id f) id

/-- The multiset of all darts in the lists of `k`, counted with multiplicity. -/
abbrev dartsOf (k : Multiset (List (Dart E))) : Multiset (Dart E) := k.bind .ofList

open Classical in
/-- Let `σ` give each element its partner. The multiset `m` has the boundary `o` if it has no
repetitions and `o` consists of its unpaired elements, those whose partner does not occur. So
`{a, σ a, b}` has the boundary `{b}`, and an element that `σ` fixes counts as paired. The elements
are darts, with or without data. -/
@[mk_iff] structure HasBoundary {α : Type} (σ : α → α) (m o : Multiset α) : Prop where
  /-- No element occurs twice. -/
  nodup : m.Nodup
  /-- The boundary consists of the elements whose partner does not occur. -/
  eq_filter : o = m.filter (σ · ∉ m)

/-- The lists in `k`, of the darts at each vertex in cyclic order, form a map (a rotation system)
with the boundary list `out`: no dart occurs twice, and `out` lists once each the legs, the darts
that occur in `k` while their partner does not. -/
abbrev IsCombinatorialMap (k : Multiset (List (Dart E))) (out : List (Dart E)) : Prop :=
  HasBoundary Dart.flip (dartsOf k) out

/-- The vertices `u` and `v` are joined by an edge: some dart at `u` has its partner at `v`. A
vertex with a loop is joined to itself. -/
def IsAdjacent (M : V → List (Dart E)) (u v : V) : Prop := ∃ d ∈ M u, d.flip ∈ M v

/-- Let the vertices be grouped in clusters, where `v` lies in the cluster `a v`. The clusters are
connected: any two vertices of a cluster are joined by a path of edges inside the cluster. -/
def HasConnectedClusters {N : Type} (M : V → List (Dart E)) (a : V → N) : Prop :=
  ∀ u v, a u = a v → Relation.ReflTransGen (fun x y => a x = a y ∧ IsAdjacent M x y) u v

section Group
open Pointwise
variable {G : Type} [Group G]

variable (G) in
/-- The normal subsets of a group: those closed under conjugation, that is, the unions of conjugacy
classes. They form a commutative monoid, ordered by inclusion, so a product of conjugacy classes
over the vertices needs no order. Here `conjClass g ≤ S` means `g ∈ S`, and `1 ≤ S` means
`1 ∈ S`. -/
def normalSubsets : Submonoid (Set G) where
  carrier := {S | ∀ a, ∀ g ∈ S, a * g * a⁻¹ ∈ S}
  one_mem' := by simp
  mul_mem' := by
    rintro S T hS hT a _ ⟨s, hs, t, ht, rfl⟩
    exact ⟨_, hS a s hs, _, hT a t ht, by group⟩

instance : CommMonoid (normalSubsets G) where
  mul_comm :=
    -- A product `s t` is `s t s⁻¹` times `s`.
    have le (S T : normalSubsets G) : S * T ≤ T * S :=
      Set.mul_subset_iff.2 fun s hs t ht => ⟨_, T.2 s t ht, s, hs, by simp⟩
    fun S T => (le S T).antisymm (le T S)

instance : IsOrderedMonoid (normalSubsets G) where
  mul_le_mul_left _ _ h _ := Set.mul_subset_mul_right h

/-- The conjugacy class of an element. -/
def conjClass (g : G) : normalSubsets G :=
  ⟨conjugatesOf g, fun a _ hh => hh.trans (isConj_iff.2 ⟨a, rfl⟩)⟩

variable (G) in
/-- The set of all commutators. -/
def commutators : normalSubsets G := ⟨commutatorSet G, by
  rintro a _ ⟨x, y, rfl⟩
  exact ⟨_, _, (conjugate_commutatorElement ..).symm⟩⟩

end Group

/-- The lists in `k` lie on a surface with at most `γ` handles and one rim, which the legs reach in
the cyclic order of `out`: for all values `f` of the darts in a group such that partners have
inverse values, the word `out` is a product of conjugates of the words at the vertices, each taken
once, and of `γ` commutators. The value of a word `l` is the product `(l.map f).prod`. For `γ = 0`
the lists are *planar*. Two vertices with the lists `x e` and `e⁻¹ y` are planar with `out = x y`.
One vertex with the list `a b a⁻¹ b⁻¹` and no legs has genus at most `1` but not `0` (the torus).
The equation is the definition: the lists need not form a map, and no comparison with the genus of
a surface is proved. -/
def GenusLE (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) : Prop :=
  ∀ ⦃G : Type⦄ [Group G] ⦃f : Dart E → G⦄, f.Semiconj Dart.flip Inv.inv →
    conjClass (out.map f).prod ≤ (k.map fun l => conjClass (l.map f).prod).prod * commutators G ^ γ

/-- A map of genus at most `γ` whose legs lie on the rim in the cyclic order of `out`. For
`out = []` the map is *closed*: the lists `x e`, `e⁻¹ y` and `y⁻¹ x⁻¹` form a triangle on the
sphere. -/
@[mk_iff] structure IsMapOfGenus (k : Multiset (List (Dart E))) (out : List (Dart E)) (γ : ℕ) :
    Prop extends toIsCombinatorialMap : IsCombinatorialMap k out where
  /-- The boundary word is a product of conjugates of the words at the vertices and of `γ`
  commutators. -/
  genusLE : GenusLE k out γ

/-- A disc: a planar map with the legs `0, …, q - 1`, which lie on the rim in this order. -/
abbrev IsDisc {A : Type} {q : ℕ} (k : Multiset (List (Dart (Fin q ⊕ A)))) : Prop :=
  IsMapOfGenus k (legDarts A q) 0

end PlaneNet

