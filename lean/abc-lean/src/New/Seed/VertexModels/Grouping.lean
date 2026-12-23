import New.Seed.VertexModels.Defs

/-!
# Grouping of sites

This file gives the changes of a vertex model (`VertexModel`) by which step 1 (Seed) passes between
a graph and a coarser one: a piece of a graph is contracted to one vertex, as with block spins, or a
vertex is expanded to a piece. Recall that *sites* are possible vertices, lists of *letters*
(half-edges with data), and that a *configuration* is a set of sites whose letters pair up but for
given data on the legs. The files of `VertexReduction` combine these tools. Grouping and summing
over fibres assume that the sites form maps (`FormsMaps`).

* Grouping, the main result (`FormsMaps.bijOn_parts`). Take some nonempty sets of sites, the
  *parts*, each of which pairs up with a boundary condition of its own, and assume that in a
  configuration covered by parts each site lies in only one part inside it. The covered
  configurations `K`
  correspond to the sets `L` of parts whose boundary conditions pair up. If all configurations are
  covered, then `∑ K, ∏ s ∈ K, t s = ∑ L, ∏ q ∈ L, ∏ s ∈ part q, t s` for each table `t`
  (`FormsMaps.partitionFunction_eq_of_isPartitionedBy`).
* Shapes (`ofShapes`): the coarse model has a site for each list of boundary darts with data.
* Summing over fibres (`FormsMaps.partitionFunction_eq_of_sum_fibre`): a site whose entry is a sum
  splits into one copy for each summand, and letters may be renamed. A site with no summand is
  dropped (`FormsMaps.partitionFunction_eq_of_injective`). In use the entry of a coarse site is the
  sum over the parts with its boundary. In the example `A B + C` of `Defs` the parts are the sets
  `{u, v}` and `{w}`, and the coarse graph is a single vertex.
-/

open Finset Classical

namespace PlaneNet

variable {E D D' R : Type} [CommRing R]

/-- Choosing a point above each `r` in `K` is choosing a set that `π` takes bijectively to `K`. -/
theorem sum_sections {S T M : Type} [Fintype S] [DecidableEq T] [AddCommMonoid M] (π : S → T)
    (K : Finset T) (f : Multiset S → M) :
    ∑ p : ∀ r : K, {s // π s = r}, f (univ.1.map (p · |>.1)) =
      ∑ L : Finset S with L.1.map π = K.1, f L.1 := by
  -- The set is the range of the choice `p`. It lies over `K` and holds the chosen points.
  have inj (p : ∀ r : K, {s // π s = r}) : Function.Injective (p · |>.1) :=
    fun r r' eq => Subtype.ext (by grind)
  let range (p) : Finset S := univ.map ⟨_, inj p⟩
  have lies_over (p) : (range p).1.map π = K.1 := by
    simpa [range, (p _).2, -Multiset.attach_map_val] using K.1.attach_map_val
  have chosen (p r) : (p r).1 ∈ range p := mem_map_of_mem _ (mem_univ r)
  refine sum_nbij range (fun p _ => (mem_filter_univ _).2 (lies_over p))
    (fun p _ p' _ same => funext fun r => ?injective) (fun L hL => ?onto) fun _ _ => rfl
  case injective =>
    -- Both choices above `r` lie in one set over `K`, and `π` is injective on such a set.
    have injOn : Set.InjOn π (range p) := Multiset.inj_on_of_nodup_map (lies_over p ▸ K.nodup)
    exact Subtype.ext (injOn (chosen p r) (same ▸ chosen p' r) (by grind))
  case onto =>
    -- Choose a point of `L` above each `r`. These are as many as the points of `L`, so they are
    -- all.
    have image : L.1.map π = K.1 := (mem_filter.1 hL).2
    have exists_above (r : K) : ∃ s ∈ L, π s = r := Multiset.mem_map.1 (image ▸ r.2)
    choose σ mem above using exists_above
    have card_eq : #L = #K := by simpa using congr(($image).card)
    exact ⟨fun r => ⟨σ r, above r⟩, mem_univ _,
      eq_of_subset_of_card_le (forall_mem_map.2 fun r _ => mem r) (by simp [range, card_eq])⟩

section
variable {S T : Type} (part : T → Finset S) (K : Finset S)

/-- The set `K` is covered by those of the sets `part q` that lie in it. -/
abbrev IsCoveredBy : Prop := ∀ s ∈ K, ∃ q, part q ⊆ K ∧ s ∈ part q

/-- Each element of `K` belongs to exactly one of the sets `part q` that lie in `K`. -/
abbrev IsPartitionedBy : Prop := ∀ s ∈ K, ∃! q, part q ⊆ K ∧ s ∈ part q

end

/-- If each element of `K` belongs to exactly one of the sets `part q` that lie in `K`, then `K` is
the disjoint union of these sets. -/
theorem bind_filter_subset {S T : Type} [Fintype T] {part : T → Finset S} {K : Finset S}
    (once : IsPartitionedBy part K) :
    (univ.filter (part · ⊆ K)).1.bind (part · |>.1) = K.1 := by
  have apart : Set.PairwiseDisjoint (univ.filter (part · ⊆ K)) part := fun q hq q' hq' ne =>
    disjoint_left.2 fun s hs hs' => ne ((once s (by grind)).unique (by grind) (by grind))
  rw [← disjiUnion_val _ _ apart, val_inj]
  grind [ExistsUnique]

namespace VertexModel

section
variable {Λ A : Type} [Fintype Λ] {𝒮 : VertexModel (Λ ⊕ A) D} {γ : ℕ} {x : Λ → D}
  (maps : 𝒮.FormsMaps γ)
include maps

/-- **Grouping.** Let the sites of `𝒮` form maps, and let each *part* `part q` be a nonempty set
of sites that pairs up with the boundary `shown q`, a multiset of letters. Let `𝒦` be the set of the
configurations `K` with the data `x` on the legs that are covered by parts: each site lies in a part
contained in `K` (`IsCoveredBy`). Assume that this part is unique. Then sending `K` to the set of
the parts inside it is a bijection from `𝒦` onto the sets `L` of parts whose boundary conditions
pair up with each other and the legs (`PairsUp`).

For example, take a path of four sites on the edges `0, a, b, c, 1`, and as parts the first two and
the last two, with all data. Their boundaries lie on `0, b` and on `b, 1`, and they pair up if the
data on `b` agree. Uniqueness would fail if single sites were parts as well. -/
theorem FormsMaps.bijOn_parts {T : Type} [Fintype T]
    {part : T → Finset 𝒮.Site} {shown}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (shown q))
    (ne : ∀ q, (part q).Nonempty) :
    let 𝒦 := {K : Finset 𝒮.Site | 𝒮.IsConfiguration x K.1 ∧ IsCoveredBy part K}
    (∀ K ∈ 𝒦, IsPartitionedBy part K) →
      Set.BijOn (fun K => univ.filter (part · ⊆ K)) 𝒦
        {L | PairsUp (L.1.bind shown) (legLetters x)} := by
  -- The union of some parts pairs up with the union of their boundary conditions.
  have union (L : Finset T) : PairsUp (𝒮.lettersOf (L.1.bind (part · |>.1))) (L.1.bind shown) :=
    pairsUp_bind boundary L
  intro 𝒦 once
  -- The inverse map sends `L` to the union of its parts, a configuration covered by parts.
  have covered (L : Finset T) (hL : PairsUp (L.1.bind shown) (legLetters x)) :
      L.biUnion part ∈ 𝒦 := by
    have paired : 𝒮.IsConfiguration x _ := (union L).trans hL
    exact ⟨by rwa [biUnion_val, (maps.nodup paired).dedup], by grind⟩
  refine Set.InvOn.bijOn ⟨fun K hK => ?left, fun L hL => ?right⟩ (fun K hK => ?maps) covered
  case maps =>
    rw [Set.mem_ofPred, PairsUp, ← union, bind_filter_subset (once K hK)]
    exact hK.1
  case left =>
    -- A covered set is the union of the parts inside it.
    ext s
    simpa using ⟨fun ⟨q, sub, hs⟩ => sub hs, hK.2 s⟩
  case right =>
    -- A part inside the union meets a part in `L`, so it is this part.
    refine Finset.ext fun q => (mem_filter_univ q).trans ⟨fun sub => ?_, subset_biUnion_of_mem _⟩
    obtain ⟨s, hs⟩ := ne q
    obtain ⟨q', hq', hs'⟩ := mem_biUnion.1 (sub hs)
    rwa [(once _ (covered L hL) s (sub hs)).unique ⟨sub, hs⟩ ⟨subset_biUnion_of_mem _ hq', hs'⟩]

/-- **Grouping keeps the value.** Let the sites of `𝒮` form maps, and let each site `q` of a second
model `𝒬` stand for a nonempty set `part q` of sites of `𝒮` that pairs up with the letters of `q`.
Let each configuration of `𝒮` be partitioned by the parts inside it. If `q` gets the product of the
entries in its part, the two models have the same partition function. -/
theorem FormsMaps.partitionFunction_eq_of_isPartitionedBy
    {𝒬 : VertexModel (Λ ⊕ A) D} {part : 𝒬.Site → Finset 𝒮.Site}
    (boundary : ∀ q, PairsUp (𝒮.lettersOf (part q).1) (𝒬.lettersAt q))
    (ne : ∀ q, (part q).Nonempty)
    (once : ∀ K : Finset _, 𝒮.IsConfiguration x K.1 → IsPartitionedBy part K) (t : 𝒮.Site → R) :
    𝒮.partitionFunction t x = 𝒬.partitionFunction (∏ s ∈ part ·, t s) x := by
  -- All configurations are covered by parts, so they correspond to those of `𝒬`.
  have bij := maps.bijOn_parts boundary ne fun K hK => once K hK.1
  have covered (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) : IsCoveredBy part K :=
    fun s hs => (once K hK s hs).exists
  simp only [and_iff_left_of_imp (covered _)] at bij
  -- A product over `K` is taken part by part.
  refine bij.sum_filter_eq fun K hK => ?_
  rw [prod_eq_multiset_prod K, ← bind_filter_subset (once K hK), Multiset.map_bind,
    Multiset.prod_bind]
  rfl

variable {A' : Type} {𝒯 : VertexModel (Λ ⊕ A') D'} {x' : Λ → D'} (π : 𝒯.Site → 𝒮.Site)
  {f : Dart (Λ ⊕ A) × D → Dart (Λ ⊕ A') × D'}
  (injective : f.Injective) (comm : f.Semiconj flipLetter flipLetter)
  (legs : ∀ i, f ((.inl i, false), x i) = ((.inl i, false), x' i))
  (letters : ∀ u, 𝒯.lettersAt u = (𝒮.lettersAt (π u)).map f) {t : 𝒮.Site → R} {t' : 𝒯.Site → R}
include injective comm legs letters

/-- **Summing over fibres.** Let the sites of `𝒮` form maps. Let each site `u` of `𝒯` lie over a
site `π u` of `𝒮` and have its letters, renamed by `f`. Here `f` is injective, takes flips to
flips, and takes the datum `x i` on the leg `i` to `x' i` on the same leg. Let each site that occurs
in a configuration of `𝒮` have as its entry the sum of the entries over it. Then the partition
function of `𝒯` at `x'` is that of `𝒮` at `x`. So a site may be split into one copy for each
summand of its entry. -/
theorem FormsMaps.partitionFunction_eq_of_sum_fibre [DecidableEq 𝒮.Site]
    (entries : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, ∑ u with π u = s, t' u = t s) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  -- A set `L` is a configuration of `𝒯` if and only if it lies, one to one, over a configuration of
  -- `𝒮`, since a family that pairs up repeats no site.
  let 𝒦 := (univ.filter (𝒮.IsConfiguration x ·.1)).map ⟨val, val_injective⟩
  have above (L : Finset 𝒯.Site) : 𝒯.IsConfiguration x' L.1 ↔ L.1.map π ∈ 𝒦 := by
    trans 𝒮.IsConfiguration x (L.1.map π)
    · simp only [IsConfiguration, PairsUp, ← excess_map_eq_iff comm injective]
      simp [lettersOf, letters, legs, portLetters, Multiset.map_bind, Multiset.bind_map]
    · simpa [𝒦] using ⟨fun paired => ⟨⟨_, maps.nodup paired⟩, paired, rfl⟩, by grind⟩
  -- Multiplying out the entries of `K` gives the sets that lie over it.
  have expand (K : Finset _) (hK : 𝒮.IsConfiguration x K.1) :
      ∏ s ∈ K, t s = ∑ L : Finset 𝒯.Site with L.1.map π = K.1, ∏ u ∈ L, t' u := by
    have fibre (s) (hs : s ∈ K) : t s = ∑ u : {u // π u = s}, t' u :=
      (entries _ hK s hs).symm.trans (sum_subtype _ (by simp) t')
    rw [prod_congr rfl fibre, ← prod_coe_sort K, Fintype.prod_sum]
    simpa only [Multiset.map_map] using! sum_sections π K (·.map t' |>.prod)
  -- Sort the configurations of `𝒯` by the configuration over which they lie.
  simp only [partitionFunction, above, ← sum_fiberwise_eq_sum_filter, 𝒦, sum_map]
  exact sum_congr rfl fun K hK => (expand K (mem_filter.1 hK).2).symm

/-- **Dropping sites.** In the setting of `partitionFunction_eq_of_sum_fibre` let at most one site
of `𝒯` lie over each site of `𝒮`, with the same entry. The partition functions agree if each site
with none over it has the entry zero or lies in no configuration. -/
theorem FormsMaps.partitionFunction_eq_of_injective (hπ : π.Injective) (same : ∀ u, t' u = t (π u))
    (dropped : ∀ m, 𝒮.IsConfiguration x m → ∀ s ∈ m, t s ≠ 0 → s ∈ Set.range π) :
    𝒯.partitionFunction t' x' = 𝒮.partitionFunction t x := by
  refine maps.partitionFunction_eq_of_sum_fibre π injective comm legs letters fun m hm s hs => ?_
  obtain zero | ne := eq_or_ne (t s) 0
  · exact (sum_eq_zero (by simp +contextual [same, zero])).trans zero.symm
  · obtain ⟨u, rfl⟩ := dropped m hm s hs ne
    simp [sum_filter, hπ.eq_iff, same]

end

/-! ### Shapes with all data -/

variable {H : Type} [Fintype H] [Fintype D] {M : H → List (Dart E)}

variable (D M) in
/-- The vertex model of a family of *shapes*, lists of darts `M h`: a site is a shape with any datum
in `D` on each of its darts. If the shapes are the vertices of one connected graph with a leg, this
is a tensor network on it.
In use a shape is the list of darts that leave a contracted piece, and a plane graph
is later put in its place. -/
noncomputable abbrev ofShapes : VertexModel E D where
  Site := Σ h, Fin (M h).length → D
  lettersAt r := .ofFn fun i => ((M r.1).get i, r.2 i)

/-- The darts of a site are those of its shape. -/
@[simp] theorem darts_ofShapes (r) : (ofShapes D M).darts r = M r.1 :=
  List.map_ofFn.trans (List.ofFn_get _)

/-- If the shapes form discs, so do the sites of their vertex model. -/
protected theorem _root_.PlaneNet.FormsDiscs.ofShapes {A : Type} {e : ℕ}
    {M : H → List (Dart (Fin (e + 1) ⊕ A))} (discs : FormsDiscs M) :
    FormsDiscs (ofShapes D M).darts :=
  discs.comp Sigma.fst darts_ofShapes

end VertexModel

end PlaneNet
