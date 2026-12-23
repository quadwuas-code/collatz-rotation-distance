import New.Seed.VertexReduction.Patches
import New.Seed.Uncrossing.Network

/-!
# The configurations of a patch are counted by a network

This file prepares the input of the patch lemma in a reduction step of step 1 (Seed). That lemma
(`Uncrossing.PatchLemma`) writes a small *network*, modulo a power of two, as a short sum of
multiples of counts on plane graphs. A
network (`IsNetwork`) is the number of ways to put bits on the edges (*chords*) of a multigraph so
that each of its vertices (*parties*) accepts its input and the bits at it.

Main result (`VertexModel.Patch.isSmallNetwork`, for `PatchReplacement`): the number of
configurations of a patch (a bounded piece of a graph, see `Patches`), as a function of the data on
its ports (the darts that leave it), is a network. A configuration is a choice of a site (darts with
data) at each vertex such that any two agree on their common edges and the ports have the given data
(`hasEdgeData_iff_pairwise`). Idea: the data are too long to send along chords, but the choices are
short. So each pair of vertices gets a party, which learns the two choices and compares their data;
a choice is passed round a ring through the parties that read it (`exists_isNetwork_of_readers`). In
this way any system of constraints on pairs of short variables is a network
(`isSmallNetwork_card_solutions`).
-/

open Finset Circuit Classical Tensor TensorClass
open Fintype (card)

namespace PlaneNet

variable {V D : Type} [Fintype V] {q n : ℕ}

section
variable [DecidableEq V] {Y : V → Type} [∀ v, Fintype (Y v)]

/-- **Short variables can be sent to their readers along few chords.** Let each variable `v` take at
most `2 ^ l` values `y v`. Let each party `u` read the variables in `reads u`, and let each variable
be read by some party. Give each party a test of its input and of the values that it reads. Then
the number of families `y` that pass all tests is a network on a multigraph in which a party has at
most `2 l` chords for each variable that it reads. -/
theorem exists_isNetwork_of_readers {U X : Type} [Fintype U] [DecidableEq U] {l : ℕ}
    (values : ∀ v, card (Y v) ≤ 2 ^ l) {reads : U → Finset V} (read : ∀ v, ∃ u, v ∈ reads u)
    {test : U → X → (∀ v, Y v) → Prop} (depends : ∀ u a, DependsOn (test u a) (reads u)) :
    ∃ m, (∀ u, degree u m ≤ #(reads u) * (l * 2)) ∧
      IsNetwork m fun x => #{y | ∀ u, test u (x u) y} := by
  -- Put the readers `c v 0, …, c v (n v)` of a variable `v` on a ring. Each has two chords.
  have listed (v) : ∃ (n : ℕ) (c : Fin (n + 1) ↪ U), ∀ u, (∃ i, c i = u) ↔ v ∈ reads u := by
    obtain ⟨n, eq⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos_iff.2 (nonempty_subtype.2 (read v)))
    let c := (Fintype.equivFinOfCardEq eq).symm
    exact ⟨n, c.asEmbedding, Set.ext_iff.1 c.asEmbedding_range⟩
  choose n c readers using listed
  let ring (v) : Multiset (Sym2 U) := ∑ i, {s(c v i, c v (i + 1))}
  have two (u v) : degree u (ring v) ≤ if v ∈ reads u then 2 else 0 := by
    simp only [ring, map_sum, degree_singleton, ← card_filter, ← readers]
    split_ifs with reader
    · -- The reader number `i` lies on the chords `i` and `i - 1`.
      obtain ⟨i, rfl⟩ := reader
      exact (card_le_card fun j => by simp [eq_sub_iff_add_eq, @eq_comm _ i]).trans
        (card_le_two (a := i) (b := i - 1))
    · simp
      grind
  -- The value of `v`, known to its readers, has `l` bits, so `l` copies of the ring carry it.
  let κ (v) : Partitions U (Y v) := .push ⊥ (c v)
  have carried (v) := calc classOf (κ v) (1 : Y v → ℤ)
    _ ≤ l • push (c v) (ghz Bool) := push_ghz_le_nsmul _ (values v)
    _ ≤ wires ℤ (l • ring v) := by grw [push_ghz_le_wires, map_nsmul]
  refine ⟨∑ v, l • ring v, fun u => ?_, ?_⟩
  · -- A party stands on the rings of the variables that it reads.
    simp only [map_sum, map_nsmul]
    grw [two]
    simp
  · -- All these rings together carry the values of all variables, each known to its readers. From
    -- these a party finds the set of the inputs that it accepts, which serves as its view.
    let accepted (u y) := {a | test u a y}
    have knows : Partitions.pi κ ≤ knowing accepted := fun u y y' same =>
      Set.ext fun a => (depends u a (by simpa [κ, ← readers] using same)).to_iff
    refine isNetwork_acceptedCount (see := accepted) ?_ fun _ a s => a ∈ s
    calc classOf (knowing accepted) 1 ≤ classOf (.pi κ) 1 := (IsSimulatedBy.of_le knows).classOf_le
      _ = ∑ v, classOf (κ v) 1 := by simp [← classOf_pi, Pi.one_def]
      _ ≤ wires ℤ (∑ v, l • ring v) := by grw [carried, map_sum]

/-- **Constraints on pairs of short variables form a network.** Let each variable `v` take at most
`2 ^ (n / 4)` values `y v`. Given `q ≥ 1` data `x i`, call `y` a solution if any two values
satisfy the relation `Agree`, and each `x i` satisfies the relation `Fits` with the value of one
variable, `owner i`. Let `q + card V ^ 2 ≤ P`. Then the number of solutions, as a function of `x`,
is a network (`IsSmallNetwork`): it counts the bits on a multigraph with `P` parties and at most `n`
chords at each that pass a test at each party, where the test of the party `i < q` also reads
`x i`. -/
theorem isSmallNetwork_card_solutions {P : ℕ} (values : ∀ v, card (Y v) ≤ 2 ^ (n / 4)) (hq : 0 < q)
    (hP : q + card V ^ 2 ≤ P) (Agree : ∀ v w, Y v → Y w → Prop) (owner : Fin q → V)
    (Fits : ∀ i, D → Y (owner i) → Prop) :
    IsSmallNetwork P n q fun x =>
      #{y : ∀ v, Y v | (∀ v w, Agree v w (y v) (y w)) ∧ ∀ i, Fits i (x i) (y (owner i))} := by
  -- The party `i < q` reads the variable `owner i`. The other `k` parties run through all pairs.
  obtain ⟨k, rfl⟩ := exists_add_of_le (le_of_add_le_left hP)
  have : Nonempty V := ⟨owner ⟨0, hq⟩⟩
  obtain ⟨pair, onto⟩ : ∃ f : Fin k → V × V, f.Surjective := Function.exists_surjective_iff.2
    ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa [sq] using hP)⟩
  let reads : Fin (q + k) → Finset V := Fin.append ({owner ·}) fun u => {(pair u).1, (pair u).2}
  have two : ∀ u, #(reads u) ≤ 2 := Fin.addCases (by simp [reads]) (by simp [reads, card_le_two])
  have read (v) : ∃ u, v ∈ reads u :=
    (onto (v, v)).elim fun u eq => ⟨.natAdd q u, by simp [reads, eq]⟩
  -- The party `i` checks its datum, and each other party compares its two values.
  let test : Fin (q + k) → Option D → (∀ v, Y v) → Prop := Fin.append
    (fun i a y => ∃ δ ∈ a, Fits i δ (y (owner i)))
    fun u _ y => Agree _ _ (y (pair u).1) (y (pair u).2)
  have depends : ∀ u a, DependsOn (test u a) (reads u) := by
    simp +contextual [Fin.forall_fin_add, test, reads, DependsOn]
  obtain ⟨m, few, network⟩ := exists_isNetwork_of_readers values read depends
  -- At the inputs given by the data `x`, these tests are the stated constraints.
  refine ⟨⟨hq, le_self_add⟩, m, fun u => by grw [few, two]; omega, _, network, funext fun x => ?_⟩
  simp only [← Prod.forall', onto.forall]
  simp [Fin.forall_fin_add, test, and_comm]

end

namespace VertexModel

/-- **One datum for each edge is a condition on pairs.** At each vertex `v` take a *site*, a list
`lettersAt (site v)` of darts (half-edges) with a datum in `D` on each. Let the dart `port i` lie at
the vertex `owner i`. Then the edges can be given data that all sites show, with `δ i` on the edge
of `port i` (`HasEdgeData`), if and only if any two sites show the same data on their common edges,
and the site at `owner i` shows `δ i` on `port i`. -/
theorem hasEdgeData_iff_pairwise [Nonempty D] {E : Type} {𝒮 : VertexModel E D}
    {site : V → 𝒮.Site} {port : Fin q → Dart E} {owner : Fin q → V} {δ : Fin q → D}
    (shows : ∀ i, port i ∈ 𝒮.darts (site (owner i))) : 𝒮.HasEdgeData port δ (univ.1.map site) ↔
      (∀ v w, ∀ c ∈ 𝒮.lettersAt (site v), ∀ c' ∈ 𝒮.lettersAt (site w),
        c.1.1 = c'.1.1 → c.2 = c'.2) ∧ ∀ i, (port i, δ i) ∈ 𝒮.lettersAt (site (owner i)) := by
  simp only [HasEdgeData, Multiset.forall_mem_map_iff, mem_univ_val, forall_const]
  constructor
  · rintro ⟨η, inside, outside⟩
    refine ⟨by grind, fun i => ?_⟩
    obtain ⟨c, mem, eq⟩ := List.mem_map.1 (shows i)
    rwa [← outside, ← eq, ← inside _ c mem]
  · -- Give each edge the datum of some letter on it. All others agree with this one.
    rintro ⟨agree, fits⟩
    choose! η shown using fun e (h : ∃ a v b, ((e, b), a) ∈ 𝒮.lettersAt (site v)) => h
    have inside (v c) (mem : c ∈ 𝒮.lettersAt (site v)) : c.2 = η c.1.1 := by
      obtain ⟨w, b, mem'⟩ := shown c.1.1 ⟨c.2, v, c.1.2, mem⟩
      exact agree v w c mem _ mem' rfl
    exact ⟨η, inside, fun i => (inside _ _ (fits i)).symm⟩

variable {Λ A N : Type} {g : ℕ} [Fintype N] [LinearOrder N] {𝒮 : VertexModel (Λ ⊕ A) D}
  {name : 𝒮.Site → N}

local notation "B" => massBound g

/-- **The configurations of a patch are counted by a network.** Let the model have at most
`2 ^ (n / 4)` sites (possible vertices). Take a patch `P` with at least one port; it has at most
`B = massBound g` vertices and ports. Given data `δ` on the ports, count the ways to choose a
labelled site at each vertex so that each edge has one datum (`PatchConfiguration`). This function
of `δ` is a network (`IsSmallNetwork`) on a multigraph of degree at most `n` with `B + B ^ 2`
parties, enough for the ports and the pairs of vertices. -/
theorem Patch.isSmallNetwork [Nonempty N] [Nonempty D] (P : Patch g name)
    (sites : card 𝒮.Site ≤ 2 ^ (n / 4)) (ports : 0 < P.ports.length) :
    IsSmallNetwork (B + B ^ 2) n P.ports.length fun δ => card (PatchConfiguration P δ) := by
  -- The choices at a vertex `v` are the labelled sites with this vertex. They have the same labels,
  -- so their sites tell them apart, and they are few.
  let Y (v : P.vertices) := {u // LabelledSite.vertex name u = v.1}
  have few (v) : card (Y v) ≤ card 𝒮.Site := by
    refine Fintype.card_le_of_injective (·.1.site) fun ⟨u, hu⟩ ⟨u', hu'⟩ same => Subtype.ext ?_
    obtain ⟨own, edges⟩ := Prod.ext_iff.1 (hu.trans hu'.symm)
    have labels : u.letters.map (·.2.2) = u'.letters.map (·.2.2) := by
      simpa [LabelledSite.vertex, ShortList.map] using! congr(($edges).1.map Prod.snd)
    exact LabelledSite.eq_of_labels_eq same (congrArg Fin.tail own) labels
  have parties : P.ports.length + Fintype.card P.vertices ^ 2 ≤ B + B ^ 2 := by
    grw [Fintype.card_coe, P.card_le, P.length_le]
  -- A port is a dart of some vertex, its owner, so of all choices there.
  have shows (i) : ∃ v, ∀ u : Y v, P.ports.get i ∈ darts _ u.1 := by
    obtain ⟨v, hv, mem⟩ : ∃ v ∈ P.vertices, P.ports.get i ∈ v.darts := by
      simpa only [Multiset.bind_map, Multiset.mem_bind, Multiset.mem_coe] using!
        ((P.contractsTo.mem_out _).1 (List.get_mem _ i)).1
    exact ⟨⟨v, hv⟩, fun u => by rwa [← LabelledSite.darts_vertex name u.1, u.2]⟩
  choose owner shows using shows
  -- A configuration is a choice `y` at each vertex with one datum on each edge. This says that any
  -- two choices agree on their common edges, and the data `δ` fit the choices at the owners.
  let Agree (v w) (u : Y v) (u' : Y w) :=
    ∀ c ∈ u.1.letters.1, ∀ c' ∈ u'.1.letters.1, c.1.1 = c'.1.1 → c.2 = c'.2
  let Fits (i δ) (u : Y (owner i)) := (P.ports.get i, δ) ∈ u.1.letters.1
  have count (δ) := calc card (PatchConfiguration P δ)
    _ = #{y : ∀ v, Y v | HasEdgeData _ P.ports.get δ (univ.1.map (y · |>.1))} := by
        rw [Fintype.card_subtype, ← filter_filter, card_filter, card_filter]
        convert! (sum_sections (LabelledSite.vertex name) _
          fun m => if HasEdgeData _ P.ports.get δ m then 1 else 0).symm
    _ = #{y : ∀ v, Y v | (∀ v w, Agree v w (y v) (y w)) ∧ ∀ i, Fits i (δ i) (y (owner i))} :=
        congrArg _ (filter_congr fun y _ => hasEdgeData_iff_pairwise fun i => shows i (y _))
  simp only [count]
  convert! isSmallNetwork_card_solutions (fun v => (few v).trans sites) ports parties Agree owner
    Fits

end VertexModel

end PlaneNet
