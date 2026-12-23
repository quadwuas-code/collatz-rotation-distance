import New.Seed.VertexReduction.Patches
import New.Seed.Diagonalization.Listing

/-!
# Evaluating a surface patch by patch

This file gives the second evaluation in the diagonal argument of step 1 (`NoVertexReduction`). Main
result (`PeriodicVertexModel.isLocalValue`, at the end): for bounded parameters
(`HasEvaluatorSizes`), the value modulo one of a *fixed* surface (`IsSurface`) with
`v ≤ σ 52 * σ 45` sites for each node, plus `1/4`, is a local value with words of `σ 52 * σ 40`
bits. In the proof the nodes sort only `σ 52` letters each, on average: there are about
`8 v / 2 ^ g` of them, for a gain `2 ^ g > σ 47`. `Evaluator` treats all surfaces but sorts up to
`4 v` letters at each node; here words are shorter, so the result reduces to a smaller surface. The
glossary of the folder is in `Diagonalization.Defs`. A *letter* is a dart with a datum.

As in planar separator theorems, a graph of small genus with `n` sites falls into small *patches*
with about `8 n / 2 ^ g` *ports*, the darts whose partners are outside their patch. Labels on sites
and edges record the division (`VertexReduction.Patches`). The nodes list patches instead of sites,
and only the ports have to be paired up. A patch is given by the sorted table of its labelled sites,
which a small circuit tests (`IsPatchTable`). These tables are the sites of a new model
(`patchModel`) that imitates the surface (`patchModel_imitates`), and `Listing` evaluates it and
adds the `1/4`. The section on circuits can be skipped.
-/

open Finset Circuit Classical
open Fintype (card)

namespace PlaneNet

variable {α : Type} {g k ρ n c v ℓ : ℕ} {σ : GrowthScale} {cap : Fin (c + 1) → ℕ}

/-! ### Patches as tables -/

/-- A site of a periodic model (`PeriodicVertexModel k ρ n c`) in a divided graph, as a circuit
receives it. A site is named by the node at which it lies and the number of its tile. The code has
two parts: the names of the clusters that contain the site at the successive stages of the division
(`VertexLabel`), the first being its own name; and its letters, at most four, each with the labels
of both ends of its edge (`EndLabels`). The division has the gain `2 ^ g`. -/
abbrev CodedSite (k ρ n g : ℕ) := VertexLabel (Node k × Node n) g ×
  ShortList (Dart (PeriodicEdge k ρ) × Bits (n + 1) × EndLabels (Node k × Node n) g)

/-- The darts and labels of a coded site, without the data on its edges. The test for patches
(`IsPatch`) reads this part only. -/
def CodedSite.vertex (u : CodedSite k ρ n g) :
    LabelledVertex (Node k × Fin ρ) (Node k × Node k) (Node k × Node n) g :=
  u.map id (.map (.map id Prod.snd))

/-- A list of at most `massBound g` coded sites. This number bounds the sites of a patch, so each
patch can be listed in one. -/
abbrev PatchTable (k ρ n g : ℕ) := ShortList (CodedSite k ρ n g) (massBound g)

/-- All letters of a table of coded sites. -/
def lettersOf (F : PatchTable k ρ n g) := (Multiset.ofList F.1).bind (Multiset.ofList ·.2.val)

/-- The ports of the table `F`: its letters whose partners, at the other end of the edge, are not
letters of `F`. -/
noncomputable def portsOf (F : PatchTable k ρ n g) :=
  (lettersOf F).filter (flipLetter · ∉ lettersOf F)

/-- Circuits compare the names of clusters by their codes. -/
noncomputable local instance : LinearOrder (Node k × Node n) := codeOrder _

namespace PeriodicVertexModel
open VertexModel LabelledSite
variable [HasCode (Fin ρ)] (𝒬 : PeriodicVertexModel k ρ n c)

/-- The name of a site: its node and the number of its tile. -/
def name : 𝒬.Site ↪ Node k × Node n :=
  ⟨fun s => (s.1, s.2), fun ⟨_, _⟩ ⟨_, _⟩ => by simp +contextual [Subtype.ext_iff]⟩

variable (g) in
/-- The form in which a circuit receives a site with cluster labels for the gain `2 ^ g`: its name
followed by the names of its clusters, and its labelled letters (`CodedSite`). -/
def encode : (𝒬.vertexModel.clusterLabelled (Node k × Node n) g).Site ↪ CodedSite k ρ n g :=
  ⟨fun u => (Matrix.vecCons (𝒬.name u.site) u.siteLabel, u.letters), fun _ _ eq =>
    LabelledSite.ext (𝒬.name.injective congr($eq.1 0)) congr(Matrix.vecTail $eq.1) congr($eq.2)⟩

omit [HasCode (Fin ρ)] in
/-- A coded site `u` is the code of a labelled site of `𝒬` if and only if, for its first label
`u.1 0 = (j, τ)`, the row `τ` of the table has a half-edge, so is a tile, and the letters of `u`
without their labels are those of this tile translated to the node `j`. -/
theorem mem_range_encode {u : CodedSite k ρ n g} : u ∈ Set.range (𝒬.encode g) ↔
    (𝒬 (u.1 0).2).1.val ≠ [] ∧ (𝒬 (u.1 0).2).lettersAt (u.1 0).1 = u.2.map (.map id Prod.fst) := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.site.2.prop, Subtype.ext v.lettersAt_eq⟩
  · -- The first label names the site, and the others are its cluster labels.
    rintro ⟨used, shows⟩
    let v : (𝒬.vertexModel.clusterLabelled (Node k × Node n) g).Site :=
      { site := ⟨(u.1 0).1, (u.1 0).2, used⟩
        siteLabel := Matrix.vecTail u.1
        letters := u.2
        lettersAt_eq := congrArg Subtype.val shows }
    exact ⟨v, Prod.ext (Matrix.cons_head_tail u.1) rfl⟩

variable (g) in
/-- The table `F` may list the sites of a patch of a divided graph. A small circuit can run this
test. It does not ask for connectedness, which does no harm: if a graph is covered by tables that
pass, its labels are the true ones, and the tables that pass inside it are those of its patches
(`exists_bijOn_patches`). -/
@[mk_iff] structure IsPatchTable (F : PatchTable k ρ n g) : Prop where
  /-- The entries increase. -/
  sorted : F.1.Pairwise (codeOrder _).lt
  /-- The entries are codes of labelled sites. -/
  coded : ∀ u ∈ F.1, u ∈ Set.range (𝒬.encode g)
  /-- The labels pass the test for patches. -/
  isPatch : IsPatch ((Multiset.ofList F.1).map (·.vertex))
  /-- No letter occurs twice. -/
  nodup : (lettersOf F).Nodup

variable (g)

/-- Each table `F` that passes the test `IsPatchTable` lists the codes of a set `part F` of labelled
sites. These sets are different and pass the test for patches, the ports of `F` (`portsOf`) are the
letters of `part F` without a partner in it, and each configuration of a patch is such a set
(`IsPatchFamily`). -/
theorem exists_isPatchFamily : ∃ part : Subtype (𝒬.IsPatchTable g) → Finset _,
    (∀ F, F.1.1 = (part F).1.map (𝒬.encode g)) ∧
      IsPatchFamily (𝒮 := 𝒬.vertexModel) 𝒬.name part (portsOf ·.1) := by
  -- Tables are sorted by the order of the codewords. Their entries are different codes.
  let := codeOrder (CodedSite k ρ n g)
  have sites (F : Subtype (𝒬.IsPatchTable g)) : ∃ S : Finset _, F.1.1 = S.1.map (𝒬.encode g) := by
    have coded : ⟨F.1.1, F.2.sorted.nodup⟩ ⊆ univ.map (𝒬.encode g) :=
      fun u hu => by simpa using F.2.coded u hu
    obtain ⟨S, -, eq⟩ := subset_map_iff.1 coded
    exact ⟨S, congrArg val eq⟩
  choose part entries using sites
  -- A table that lists the codes of `S` has the vertices and the letters of `S`.
  have vertices {F : PatchTable k ρ n g} {S : Finset _} (lists : F.1 = S.1.map (𝒬.encode g)) :
      (Multiset.ofList F.1).map (·.vertex) = S.1.map (vertex 𝒬.name) := by
    rw [lists, Multiset.map_map]
    rfl
  have letters {F : PatchTable k ρ n g} {S : Finset _} (lists : F.1 = S.1.map (𝒬.encode g)) :
      lettersOf F = VertexModel.lettersOf _ S.1 := by
    rw [lettersOf, lists, Multiset.bind_map]
    rfl
  refine ⟨part, entries, fun F F' eq => ?injective, fun F => ?isPatch, fun F => ?hasBoundary,
    fun P δ S => ?mem_range⟩
  case injective =>
    have perm : F.1.1.Perm F'.1.1 := by rw [← Multiset.coe_eq_coe, entries, entries, eq]
    exact Subtype.ext (Subtype.ext (perm.eq_of_pairwise' F.2.sorted F'.2.sorted))
  case isPatch => exact vertices (entries F) ▸ F.2.isPatch
  case hasBoundary =>
    have ports : HasBoundary flipLetter (lettersOf F.1) (portsOf F.1) := ⟨F.2.nodup, by congr!⟩
    rwa [letters (entries F)] at ports
  -- A configuration `S` of a patch repeats no letter and is small, so its sorted table `F` passes.
  have nodup : (VertexModel.lettersOf _ S.val.1).Nodup := S.hasBoundary.nodup
  obtain ⟨S, fills : S.1.map (vertex 𝒬.name) = P.vertices.1, _⟩ := S
  have few : #S ≤ massBound g :=
    calc #S = #P.vertices := by simpa using congrArg Multiset.card fills
      _ ≤ massBound g := P.card_le
  let F : PatchTable k ρ n g := ⟨(S.map (𝒬.encode g)).sort (codeOrder _).le, by simpa⟩
  have lists : F.1 = S.1.map (𝒬.encode g) := sort_eq ..
  have test : 𝒬.IsPatchTable g F :=
    { sorted := (sortedLT_sort _).pairwise
      coded := by simp [F]
      isPatch := by simpa only [vertices lists, fills] using P.isPatch
      nodup := by rwa [letters lists] }
  have same : (part ⟨F, test⟩).1.map (𝒬.encode g) = S.1.map (𝒬.encode g) :=
    (entries _).symm.trans lists
  exact ⟨⟨F, test⟩, val_injective (Multiset.map_injective (𝒬.encode g).injective same)⟩

variable [HasCode α]

variable (α) in
/-- The model whose sites are the patches into which the graphs of `𝒬` are cut. A patch is given by
the sorted list `F` of its coded sites (`PatchTable`). The letters of `F` are its ports (`portsOf`),
and its exponents are the sums of those of its members. A list that fails the test `IsPatchTable`
has no letters, so it is no site. The order is linear, so every set of lists is a chain. The legs at
a node carry the bits of its number and data `y` (`inputBits`) and a fixed label. -/
noncomputable def patchModel : OrderedVertexModel k c α (PatchTable k ρ n g) (PeriodicEdge k ρ)
    (Bits (n + 1) × EndLabels (Node k × Node n) g) where
  Precedes := (codeOrder _).lt
  letters F := (portsOf F).filter fun _ => 𝒬.IsPatchTable g F
  boundary y := portLetters (fun i => (.inl (y.1, i), false))
    fun i => (fun _ => paddedCode ρ y i, Classical.arbitrary _)
  exponent F := ((Multiset.ofList F.1).map fun u => (𝒬 (u.1 0).2).2).sum

/-- Let `𝒬` be a surface (`IsSurface`): its graphs have genus at most `2 ^ k * ρ`, and those whose
weight counts for the caps `cap` have at most `2 ^ k * v` sites. Let `a` be at least
`ρ + (8 v + ρ * massBound g) / 2 ^ g` (`room`), a bound for the ports, the darts that leave a patch,
for each of the `2 ^ k` nodes; `massBound g` bounds the darts of a patch. Then the model of the
patches imitates `𝒬` at all data `x` (`Imitates`): the configurations correspond, with the same
exponents, and those that count have at most `2 ^ k * a` ports. -/
theorem patchModel_imitates {a : ℕ} (surface : 𝒬.IsSurface cap v)
    (room : 8 * v + 2 ^ g * ρ + ρ * massBound g ≤ 2 ^ g * a)
    (x : Node k → α) : (𝒬.patchModel α g).Imitates a cap 𝒬 x := by
  -- Divide a configuration into patches. The sets listed in the tables that pass the test may serve
  -- as the parts.
  let 𝓘 := 𝒬.patchModel α g
  let 𝒦 := {K | 𝒬.IsConfiguration x K}
  let Table := Subtype (𝒬.IsPatchTable g)
  let ports (F : Table) := portsOf F.1
  let bits : Node k × Fin ρ → Bits (n + 1) := constantString ∘ inputBits x
  obtain ⟨part, entries, parts⟩ := 𝒬.exists_isPatchFamily g
  -- The configurations correspond to the sets of patches whose ports pair up with each other and
  -- with the legs. The patches of `K` have the exponents `τ` of `K` in all, and few ports.
  let paired := {L : Finset Table | PairsUp (L.1.bind ports) (legLetters (labelledLegs bits))}
  let τ (s : 𝒬.Site) := (𝒬 s.2).2
  obtain ⟨patches, divides, few⟩ : ∃ patches, Set.BijOn patches 𝒦 paired ∧ ∀ K ∈ 𝒦,
      ∑ F ∈ patches K, ∑ u ∈ part F, τ u.site = ∑ s ∈ K, τ s ∧
      2 ^ g * ∑ F ∈ patches K, (ports F).card ≤
        8 * #K + 2 ^ g * card (Node k × Fin ρ) + 2 ^ k * ρ * massBound g :=
    exists_bijOn_patches surface.formsMaps (fun _ => ShortList.length_le _)
      (𝒬.name.injective.factorsThrough _) bits parts τ
  -- These sets of tables are the configurations of `𝓘`, as the order is linear, the nodes give the
  -- letters on the legs, and just the tables that pass the test show their ports.
  have legs : legLetters (labelledLegs bits) = ∑ j, 𝓘.boundary (j, x j) := portLetters_prod ..
  let table := Function.Embedding.subtype (𝒬.IsPatchTable g)
  have shown (F : Table) : 𝓘.letters (table F) = ports F := Multiset.filter_eq_self.2 fun _ _ => F.2
  have passes (F) (site : 𝓘.IsSite F) : 𝒬.IsPatchTable g F :=
    by_contra fun fails => by simp [𝓘, patchModel, OrderedVertexModel.degree, fails] at site
  have same (L) : 𝓘.IsPaired x (L.map table).1 ↔ L ∈ paired := by
    rw [OrderedVertexModel.IsPaired, map_val, Multiset.bind_map, ← legs, funext shown]
    rfl
  have tables : Set.BijOn (map table) paired {M | 𝓘.IsConfiguration x M} := by
    refine ⟨fun L hL => ?_, (map_injective _).injOn, fun M hM => ?_⟩
    · -- If the ports of `L` pair up, each member has a port, so it is a site.
      have pos (F) : F ∈ L → 0 < (ports F).card := parts.card_pos F surface.formsMaps hL
      exact
        { chain := isChain_of_trichotomous (r := (codeOrder _).lt) _
          valid := forall_mem_map.2 (by simpa only [← shown] using pos)
          paired := (same L).2 hL }
    · -- The members of a configuration are sites, so they pass the test.
      obtain ⟨L, rfl⟩ : ∃ L, map table L = M :=
        ⟨_, subtype_map_of_mem fun F hF => passes F (hM.valid F hF)⟩
      exact ⟨L, (same L).1 hM.paired, rfl⟩
  refine ⟨_ ∘ patches, tables.comp divides, fun K hK => ⟨?sums, fun counts => ?ports⟩⟩
  case sums =>
    -- A table adds up the exponents of its sites.
    calc _ = ∑ F ∈ patches K, ∑ u ∈ part F, τ u.site := by
          simp [patchModel, table, entries, -Multiset.map_coe]
          rfl
      _ = ∑ s ∈ K, τ s := (few K hK).1
  -- The count of ports, with at most `2 ^ k v` sites, fits into `room`.
  have bound : 2 ^ g * ∑ F ∈ patches K, (ports F).card ≤ 2 ^ g * (2 ^ k * a) := by
    grw [(few K hK).2, surface.capped K counts, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
    linear_combination 2 ^ k * room
  calc ∑ F ∈ (patches K).map table, (𝓘.letters F).card
    _ = ∑ F ∈ patches K, (ports F).card := by
        simp only [sum_map, shown]
        rfl
    _ ≤ 2 ^ k * a := le_of_mul_le_mul_left bound g.two_pow_pos

end PeriodicVertexModel

/-! ### Circuits for the test

Small circuits run the test, as it is a first-order formula over short lists. Here `γ` is a type of
inputs of circuits. All levels are crude. -/

section
variable {γ N : Type} [HasCode γ] [HasCode N] {t : ℕ}

/-- A small circuit tests the rules of the division, if small circuits list the labels `Λ` of the
vertices and the pairs `Q` of labels on their darts (`IsListed`), and compare names. The rules are
first-order conditions with counting. -/
@[fun_prop] theorem hasCircuitOfLevel_obeysClusterRules [LinearOrder N] {G s : ℕ}
    {Λ : γ → Multiset (ClusterLabel N s)} {Q} (hΛ : IsListed ℓ σ t (σ t) Λ)
    (hQ : IsListed ℓ σ t (σ t) Q) (less : HasCircuitOfLevel ℓ σ t fun z : N × N => z.1 < z.2)
    (hN : size N ≤ σ t) (hs : s ≤ σ t) (hG : G ≤ σ t) :
    HasCircuitOfLevel ℓ σ (t + 300) fun x => ObeysClusterRules G (Λ x) (Q x) := by
  -- Both multisets are written into small arrays, by the circuits `vertices` and `darts`.
  obtain ⟨_, _, _, _, vertices, rfl⟩ := hΛ
  obtain ⟨_, _, _, _, darts, rfl⟩ := hQ
  -- The joining rule quantifies over all names `m` that may be joined. These are names at far ends
  -- of darts, so it is enough to quantify over `Q`.
  have far (Λ Q) (s : Fin s) (x m : N) (join : MayJoin G Λ Q s x m) :
      ∃ q ∈ Q, q.2 s.castSucc = m :=
    join.1.imp fun _ hq => ⟨Multiset.mem_of_mem_filter hq.1, hq.2⟩
  have next (Λ Q) (s : Fin s) (x n : N) : IsNextName s (MayJoin G Λ Q s x) x n ↔
      (n = x ∨ MayJoin G Λ Q s x n) ∧ ¬Precedes s n x ∧
        ∀ q ∈ Q, MayJoin G Λ Q s x (q.2 s.castSucc) → ¬Precedes s n (q.2 s.castSucc) := by
    grind [isNextName_iff]
  -- Now each quantifier runs over an array or a stage `≤ s`. The atoms compare labels, names
  -- (`less`) or, in `MayJoin`, the cardinalities of two listed multisets. Each quantifier and each
  -- comparison costs a fixed number of levels, and `300` bounds their sum.
  simp only [obeysClusterRules_iff, next, MayJoin, Precedes, ← Multiset.card_nsmul,
    ← Multiset.card_add, ← not_le (α := ℕ)]
  first_order [vertices, darts, less]

/-- A circuit reads the label at a given end of an edge by a case distinction. -/
theorem apply_eq_ite {X : Type} (c : Bool → X) (b) : c b = if b then c true else c false := by
  cases b <;> rfl

end

/-- The bound for the darts of a patch is at least the gain. -/
theorem two_pow_le_massBound (g : ℕ) : 2 ^ g ≤ massBound g :=
  le_mul_of_le_of_one_le (by omega) (by bound)

set_option maxHeartbeats 400000 in
/-- Small circuits compare the sites of the model of patches (`patchModel`) and
compute their letters and weights (`OrderedVertexModel.IsEasy`). The letters of a table fit into
`σ 52` places (`mass_le`); `sizes` bounds the other parameters. Gates read `n + 8` bits, so one gate
looks up a tile among the `2 ^ n` rows. -/
theorem PeriodicVertexModel.isEasy_patchModel [HasCode (Fin (σ 40))] [HasCode α]
    (𝒬 : PeriodicVertexModel k (σ 40) n c)
    (sizes : HasEvaluatorSizes k n (σ 52) σ cap) (mass_le : massBound g * 4 ≤ σ 52) :
    (𝒬.patchModel α g).IsEasy (σ 52) n σ := by
  -- The tactic `level` bounds sums and products of bounded sizes, one level up for each operation;
  -- `first_order` builds a circuit along a formula, from the circuits listed. Both read the bounds
  -- in the context.
  obtain ⟨⟨hk : k ≤ σ 0, hn : n ≤ σ 0, hc : c ≤ σ 0⟩,
    leg : size (Fin (σ 40)) ≤ σ 0, -, -,
    nodes : σ 70 ≤ 2 ^ k⟩ := sizes
  -- A gate finds a tile from its number.
  have rows : HasCircuitOfLevel n σ 20 (𝒬 ·) := .table _ (by simp)
  -- The gain is at most the number of nodes, so there are few stages.
  have lines : massBound g ≤ σ 52 := by omega
  have gain : 2 ^ g ≤ σ 52 := (two_pow_le_massBound g).trans lines
  have g_le : g ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 <|
    calc 2 ^ g ≤ σ 52 := gain
      _ ≤ σ 70 := by level
      _ ≤ 2 ^ k := nodes
  have stages : 192 * g ≤ σ 20 :=
    calc 192 * g ≤ 12 * 16 * k := by omega
      _ ≤ σ 20 := by level
  -- So labels and coded sites are short, and a circuit can compare them.
  have name : size (Node k × Node n) ≤ σ 26 := by level
  have site : size (CodedSite k (σ 40) n g) ≤ σ 36 := by level
  have table : size (PatchTable k (σ 40) n g) ≤ σ 52 * σ 39 := by
    rw [size_shortList]
    exact Nat.mul_le_mul lines (by level)
  -- A circuit checks a line of a table against its tile.
  have vertex : HasCircuitOfLevel n σ 100 (CodedSite.vertex : CodedSite k (σ 40) n g → _) := by
    unfold CodedSite.vertex
    first_order
  have coded : HasCircuitOfLevel n σ 400 (· ∈ Set.range (𝒬.encode g)) := by
    simp only [𝒬.mem_range_encode (g := g), TileRow.lettersAt]
    first_order [rows]
  -- A repetition is found by counting.
  have nodup_iff {L : Type} (m : Multiset L) : m.Nodup ↔ ∀ e ∈ m, m.count e ≤ 1 := by
    grind [Multiset.nodup_iff_count_le_one, Multiset.count_eq_zero]
  -- The test for patches counts vertices, letters and ports, lists the labels on the inner darts,
  -- and compares names of clusters.
  have test : HasCircuitOfLevel n σ 550 fun F => 𝒬.IsPatchTable g F := by
    simp only [isPatchTable_iff, ShortList.pairwise_iff, ← Multiset.mem_coe, isPatch_iff, nodup_iff,
      ← Nat.not_le, lettersOf, LabelledVertex.dartLabels, ← Sum.isSome_getRight?_iff_isRight,
      apply_eq_ite _ (Prod.snd _)]
    first_order [coded, vertex, HasCircuitOfLevel.codeOrder_lt (ℓ := n) name,
      HasCircuitOfLevel.codeOrder_lt (ℓ := n) site]
  -- A table shows its ports only if it passes this test.
  unfold patchModel portsOf lettersOf portLetters
  exact
    { precedes := .mono (.codeOrder_lt (s := 53) (table.trans (by level))) (by omega)
      letters := by first_order [test]
      boundary := by first_order
      exponent := by first_order [rows]
      size_letter_le := by level
      size_site_le := table }

/-! ### The value of a surface -/

/-- The division of a graph into patches has a parameter `2 ^ g`, the *gain*: it divides the number
of edges between patches, and a patch has at most `massBound g` sites of degree up to four. The
gain can be taken above `σ 47`, which makes these edges few enough for
`PeriodicVertexModel.isLocalValue`, while the half-edges of a patch still number at most `σ 52`. -/
theorem exists_massBound_le : ∃ g : ℕ, σ 47 < 2 ^ g ∧ massBound g * 4 ≤ σ 52 := by
  -- Take the gain between `σ 47` and `σ 48`. The mass of a patch is polynomial in the gain.
  obtain ⟨g, lt_gain, gain_le : 2 ^ g ≤ σ 48⟩ := σ.exists_lt_two_pow_le 47
  have growth : 49 ^ (192 * g) ≤ σ 49 :=
    calc _ ≤ (2 ^ 6) ^ (192 * g) := by gcongr; omega
      _ = (2 ^ g) ^ 1152 := by rw [← pow_mul, ← pow_mul, show 6 * (192 * g) = g * 1152 by omega]
      _ ≤ _ := σ.pow_le_size_succ_of_le_dim gain_le
        (GrowthScale.le_dim_of_le_two_pow (k := 11) (by omega) (by omega))
  refine ⟨g, lt_gain, ?_⟩
  unfold massBound
  level

/-- **Evaluation of one surface.** Let `𝒬` be a surface (`IsSurface`): a translation-invariant
vertex model with at most `2 ^ n` kinds of vertices (tiles), graphs of small genus and `v` sites for
each node. Then the value of `𝒬` modulo one (`valueModOne`) plus `1/4`, as a function of the data
`x` of the nodes, is a local value (`IsLocalValue`) with words of `σ 52 * σ 40` bits. In the proof
the nodes sort only `σ 52` letters each on average, although `v` may be `σ 45` times as large. For
with a gain `G > σ 47` there are at most `8 v / G + σ 40 + σ 40 σ 52 / G ≤ σ 52` ports for each node
(sites, legs, genus). Gates have `n + 8` bits, so they find the description of a tile from its
number. The hypothesis `sizes` bounds all parameters and the caps `cap` by levels of the scale
(`HasEvaluatorSizes`). -/
theorem PeriodicVertexModel.isLocalValue [HasCode (Fin (σ 40))] [HasCode α]
    (sizes : HasEvaluatorSizes k n (σ 52) σ cap) (v_le : v ≤ σ 52 * σ 45)
    {𝒬 : PeriodicVertexModel k (σ 40) n c} (surface : 𝒬.IsSurface cap v) :
    IsLocalValue n σ (σ 52 * σ 40) fun x : Node k → α => 𝒬.valueModOne cap x + (1 / 4 : ℝ) := by
  -- Divide with a gain far above `σ 45`. The model of patches imitates `𝒬`, as few vertices give
  -- few ports.
  obtain ⟨g, gain, mass_le⟩ : ∃ g : ℕ, σ 47 < 2 ^ g ∧ massBound g * 4 ≤ σ 52 := exists_massBound_le
  have easy := 𝒬.isEasy_patchModel (α := α) sizes mass_le
  obtain ⟨Φ, isLocal, value⟩ := easy.exists_isLocalValue sizes
  -- For each node there are about `8 v / 2 ^ g` ports, besides those for legs and genus.
  have room :=
    calc 8 * v + 2 ^ g * σ 40 + σ 40 * massBound g
      _ ≤ (8 * σ 45 + 2 * σ 40) * σ 52 := by
          grw [v_le, two_pow_le_massBound g, show massBound g ≤ σ 52 by omega]
          exact le_of_eq (by ring)
      _ ≤ 2 ^ g * σ 52 := Nat.mul_le_mul_right _ (gain.le.trans' (by level))
  convert isLocal with x
  exact (value 𝒬 x (𝒬.patchModel_imitates g surface room x)).symm

end PlaneNet
