import Lib.Combinatorics.SurfaceMap.Contraction
import Lib.Combinatorics.SurfaceMap.EdgeBound

/-!
# Dividing a map of small genus into bounded connected clusters

This file has the main theorem of the folder, used in step 1 (Seed) to cut a graph into bounded
patches (`New.Seed.VertexReduction.Patches`). Let the map `M` (a rotation system) have degrees at
most four and genus at most `γ`, let its vertices have distinct names in a finite linear order `N`,
and let `G = 2 ^ g`. The vertices divide into connected clusters (`hasConnectedClusters_cluster`) of
mass at most `B = 4 (G + 1) 49 ^ (192 g)`, and at most `(8 #V + γ B) / G` darts lead from one
cluster to another (`card_cut_le`). These darts form the *cut*. The *mass* of a cluster is `4` for
each vertex and `G` for each of its darts in the cut.

Clusters start as single vertices and merge in stages (`cluster`). A neighbour is *heavy* if `48 G`
times the number of edges to it exceeds the own mass. At an even stage go through the names
downwards: a cluster joins the heavy neighbour of largest name that has not itself moved, if this
name is larger than its own. Odd stages use the opposite order. A move takes a share of the cut
inside. Of two clusters that stay in two successive stages each had its turn to join the other, so
few edges run between such pairs (`IsMapOfGenus.mul_dartCount_le`), and two stages shrink the cut by
the factor `95 / 96`, up to an additive term (`card_cut_add_two_le`). The last part shows that a
patch can verify the division from labels (`eq_clusterLabel`).

Reference: Czygrinow, Hańćkowiak, Wawrzyniak, Fast distributed approximations in planar graphs,
2008, as told in Chang, Efficient distributed decomposition and routing algorithms in minor-free
networks, 2023, §4.1, Lemma 4.2. Two passes in opposite orders: as in a known proof of the theorem
of Chvátal, Lovász, Every directed graph has a semi-kernel, 1974.
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

variable {E V N : Type} [Fintype V] [Nonempty V] [LinearOrder N] {G k s : ℕ}

variable (s) in
/-- The order of names at the stage `s`: the given one if `s` is even, and the opposite one if `s`
is odd. A cluster can only join one whose name comes later. -/
def Precedes (x y : N) : Prop := if Even s then x < y else y < x

/-- Recursion from the last name backwards is possible at every stage. -/
theorem wellFounded_precedes [Finite N] : WellFounded fun y x : N => Precedes s x y := by
  unfold Precedes
  split_ifs
  · exact wellFounded_gt
  · exact wellFounded_lt

/-! ### The joining rule

A cluster stays if its next name is its present name; otherwise it moves. -/

section Rule
variable {Ok Ok' : N → Prop} {x n n' : N}

variable (s Ok x n) in
/-- The joining rule: the next name `n` of a cluster is the last, in the order of the stage `s`,
among its own name `x` and the names `Ok` of the clusters that it may join. -/
@[mk_iff] structure IsNextName : Prop where
  /-- The next name is one of these names. -/
  mem : n = x ∨ Ok n
  /-- None of these names comes later. -/
  last (m) : m = x ∨ Ok m → ¬Precedes s n m

/-- Only one name satisfies the joining rule, and it depends only on the names that come later. -/
theorem IsNextName.iff_eq (h : IsNextName s Ok x n)
    (later : ∀ m, Precedes s x m → (Ok' m ↔ Ok m)) : IsNextName s Ok' x n' ↔ n' = n := by
  simp only [isNextName_iff, forall_eq_or_imp] at h ⊢
  grind [Precedes]

variable (s Ok x) in
/-- Finitely many names have a last one, so the joining rule has a solution. -/
theorem exists_isNextName [Finite N] : ∃ n, IsNextName s Ok x n := by
  obtain ⟨n, mem, last⟩ := (wellFounded_precedes (s := s)).has_min {m | m = x ∨ Ok m} ⟨x, .inl rfl⟩
  exact ⟨n, mem, last⟩

end Rule

/-! ### Darts between vertices -/

/-- The darts that occur together with their partners, that is, all darts of `M` but the legs. -/
noncomputable def innerDarts (M : V → List (Dart E)) : Finset (Dart E) :=
  {d ∈ (dartsOf (univ.1.map M)).toFinset | d.flip ∈ dartsOf (univ.1.map M)}

theorem mem_innerDarts {M : V → List (Dart E)} {d} :
    d ∈ innerDarts M ↔ d ∈ M (vertexOf M d) ∧ d.flip ∈ M (vertexOf M d.flip) := by
  have occurs (d) : (∃ v, d ∈ M v) ↔ d ∈ M (vertexOf M d) := ⟨epsilon_spec, fun h => ⟨_, h⟩⟩
  simp [innerDarts, occurs]

/-! ### One stage

The vertex `v` of the map `M` lies in the cluster with the name `a v`; the letters `m`, `n` are
names of clusters, and `τ d` is the vertex of the dart `d`. The cut is the set of darts that lead to
another cluster. The mass bounds both what must stay small in a cluster, its size, and what it can
remove from the cut. -/

section Stage
open Function
variable (G s) (M : V → List (Dart E)) (a : V → N)

local notation "τ" => vertexOf M

/-- The number of darts from a cluster `m` to a cluster `n` with `R m n`. In `(· = n ∧ · ≠ n)` the
first dot is the cluster of the dart and the second that of its partner: this counts the darts that
leave `n`. -/
noncomputable def dartCount (R : N → N → Prop) [DecidableRel R] : ℕ :=
  #{d ∈ innerDarts M | R (a (τ d)) (a (τ d.flip))}

local notation "count" => dartCount M a

/-- The number of darts from the cluster `m` to the cluster `n`. For `m ≠ n` this is the number of
edges between them. -/
noncomputable abbrev edgeCount (m n : N) : ℕ := count (· = m ∧ · = n)

/-- The size of the cut: the number of darts that lead from one cluster to another. -/
noncomputable abbrev cutCount : ℕ := count (· ≠ ·)

/-- The mass of the cluster `n`: four times the number of its vertices, plus `G` times the number of
its darts that lead to another cluster. -/
noncomputable def clusterMass (n : N) : ℕ := 4 * #{v | a v = n} + G * count (· = n ∧ · ≠ n)

local notation "mass" => clusterMass G M a

/-- The cluster `n` is a heavy neighbour of `m`: the number of darts from `m` to `n` exceeds the
mass of `m` over `48 * G`. The numeral is four times the `12` in
`IsMapOfGenus.mul_dartCount_le`; see `card_cut_add_two_le`. -/
def IsHeavy (m n : N) : Prop := mass m < 48 * G * edgeCount M a m n

section
variable {G M a}

/-- Some dart leads from a cluster to each of its heavy neighbours. -/
theorem IsHeavy.exists_dart {m n} (heavy : IsHeavy G M a m n) :
    ∃ d ∈ innerDarts M, a (τ d) = m ∧ a (τ d.flip) = n :=
  filter_nonempty_iff.1 (card_ne_zero.1 (right_ne_zero_of_mul heavy.ne_zero))

/-- More than `1 / 48` of the darts that leave a cluster lead to any given heavy neighbour. -/
theorem IsHeavy.dartCount_lt {m n} (heavy : IsHeavy G M a m n) :
    count (· = m ∧ · ≠ m) < 48 * edgeCount M a m n :=
  Nat.lt_of_mul_lt_mul_left (a := G) (by grind [IsHeavy, clusterMass])

/-- The darts from the clusters in `K` can be counted cluster by cluster. -/
theorem sum_dartCount (K : Finset N) (R : N → N → Prop) [DecidableRel R] :
    ∑ m ∈ K, count (· = m ∧ R m ·) = count fun m n => m ∈ K ∧ R m n := by
  simp only [dartCount, card_filter, ite_and, sum_comm (s := K), sum_ite_eq]

/-- The total mass of the clusters in `K` is four times the number of their vertices plus `G` times
the number of their darts in the cut. -/
theorem sum_clusterMass (K : Finset N) :
    ∑ n ∈ K, mass n = 4 * #{v | a v ∈ K} + G * count fun m n => m ∈ K ∧ n ≠ m := by
  simp only [clusterMass, sum_add_distrib, ← mul_sum, sum_dartCount K fun m n => n ≠ m,
    sum_card_fiberwise_eq_card_filter]

omit [LinearOrder N] in
/-- Exchanging the two clusters does not change the count, as each dart has a partner. -/
theorem dartCount_swap (R) [DecidableRel R] : count (swap R) = count R :=
  card_bijective _ (Involutive.bijective Dart.flip_flip) fun d => by
    simp [mem_innerDarts, d.flip_flip, and_comm]

theorem edgeCount_comm (m n) : edgeCount M a m n = edgeCount M a n m := by
  simpa only [dartCount, swap, and_comm] using dartCount_swap (· = n ∧ · = m)

omit [LinearOrder N] in
/-- If all degrees are at most four, there are at most four darts for each vertex of the clusters
with a property `P`; here `R m n` implies `P m`. -/
theorem dartCount_le (deg : ∀ v, (M v).length ≤ 4) (P) [DecidablePred P] {R} [DecidableRel R]
    (near : ∀ m n, R m n → P m) : count R ≤ 4 * #{v | P (a v)} := by
  refine card_le_mul_card_image_of_maps_to (f := τ) (by grind) 4 fun v _ =>
    (card_le_card ?_).trans ((M v).toFinset_card_le.trans (deg v))
  grind [mem_innerDarts, List.mem_toFinset]

/-- **Light edges are few.** Let the map `M` have genus at most `γ`, let the clusters be
connected, and give the cluster `n` a weight `w n ≤ B`. For different clusters `m` and `n` with
the property `P`, let `r` times the number of edges between them be at most the weight of `m`. Then
`r` times the number of all darts between such clusters is at most `12 (∑ n, w n + γ B)`. -/
theorem IsMapOfGenus.mul_dartCount_le [Fintype N] {out} {γ B r : ℕ}
    (hγ : IsMapOfGenus (univ.1.map M) out γ) (connected : HasConnectedClusters M a)
    {w : N → ℕ} (hB : ∀ n, w n ≤ B) {P : N → Prop} [DecidablePred P]
    (light : ∀ m n, m ≠ n → P m → P n → r * edgeCount M a m n ≤ w m) :
    r * count (fun m n => m ≠ n ∧ P m ∧ P n) ≤ 12 * (∑ n, w n + γ * B) := by
  -- Merge the vertices of the cluster `n` into one, whose list `o n` has all their darts.
  have : Nonempty N := .map a ‹_›
  choose o darts merges using connected.exists_merged
  have parts : univ.1.map M = univ.1.bind fun n => (univ.filter (a · = n)).1.map M := by
    simp only [← Multiset.bind_singleton]
    exact (sum_fiberwise univ a _).symm
  have genus : IsMapOfGenus (univ.1.map o) out γ := .contract merges (parts ▸ hγ)
  -- A dart with a partner makes the clusters of its two ends neighbours.
  have mem {d} (hd : d ∈ M (τ d)) : d ∈ Multiset.ofList (o (a (τ d))) := by
    simpa [darts] using ⟨_, rfl, hd⟩
  have joined {d} (hd : d ∈ innerDarts M) : IsAdjacent o (a (τ d)) (a (τ d.flip)) :=
    ⟨d, (mem_innerDarts.1 hd).imp mem mem⟩
  -- For different neighbours with `P`, `r` times the number of edges is at most either weight.
  let T : Finset (N × N) := {q | (q.1 ≠ q.2 ∧ IsAdjacent o q.1 q.2) ∧ P q.1 ∧ P q.2}
  have le (q) (hq : q ∈ T) : r * edgeCount M a q.1 q.2 ≤ min (w q.1) (w q.2) := by
    obtain ⟨-, ⟨ne, -⟩, hm, hn⟩ := mem_filter.1 hq
    refine le_min (light _ _ ne hm hn) ?_
    simpa only [edgeCount_comm q.1] using light _ _ ne.symm hn hm
  calc _ = ∑ q ∈ T, r * edgeCount M a q.1 q.2 := by
        -- Sort the darts by the pair of their clusters.
        simp only [← mul_sum, dartCount, ← Prod.mk_inj, Prod.mk.eta,
          sum_card_fiberwise_eq_card_filter]
        exact congr(r * #$(filter_congr fun d hd => by simp [T, joined hd]))
    _ ≤ ∑ q ∈ T, min (w q.1) (w q.2) := sum_le_sum le
    _ ≤ _ := (sum_le_sum_of_subset (by grind)).trans (genus.sum_min_le hB)

end

variable [Fintype N]

/-- The name of a cluster after the stage `s`: the last, in the order `Precedes s`, among its own
and those of the neighbours that share many edges with it (`IsHeavy`) and keep their names. Only
names after its own matter, so this is a recursion from the last name backwards. -/
noncomputable def nextName : N → N := (wellFounded_precedes (s := s)).fix fun n next =>
  (exists_isNextName s (fun m => ∃ later, next m later = m ∧ IsHeavy G M a n m) n).choose

variable {G s M a}

local notation "next" => nextName G s M a

/-- The next name of a cluster is the last among its own and those of the heavy neighbours that
stay. Neighbours that come earlier make no difference. -/
theorem isNextName_nextName (n) :
    IsNextName s (fun m => next m = m ∧ IsHeavy G M a n m) n (next n) := by
  -- The recursion solves the rule for the neighbours that come later; `iff_eq` needs only these.
  let Later (m) := ∃ _ : Precedes s n m, next m = m ∧ IsHeavy G M a n m
  have unfolded : next n = (exists_isNextName s Later n).choose := WellFounded.fix_eq ..
  have rule : IsNextName s Later n (next n) := unfolded ▸ (exists_isNextName s Later n).choose_spec
  refine (rule.iff_eq fun m later => ?_).2 rfl
  simp only [Later, later, exists_const]

/-- A cluster that moves joins a heavy neighbour that stays. -/
theorem isHeavy_nextName {n} (moves : next n ≠ n) :
    next (next n) = next n ∧ IsHeavy G M a n (next n) :=
  (isNextName_nextName n).mem.resolve_left moves

/-- If the clusters `m` and `n` both stay and `n` comes later, then `48 * G` times the number of
darts from `m` to `n` is at most the mass of `m`. -/
theorem mul_dartCount_le_clusterMass {m n} (later : Precedes s m n) (stay : next m = m)
    (stay' : next n = n) : 48 * G * edgeCount M a m n ≤ mass m :=
  not_lt.1 fun heavy => (isNextName_nextName m).last n (.inr ⟨stay', heavy⟩) (by rwa [stay])

/-- In one stage the mass of a cluster grows by a factor of at most `49`. The numeral is `1 + 48`:
the clusters that join `n` have in total at most `48` times its mass. -/
theorem clusterMass_next_le (n : N) : clusterMass G M (next ∘ a) n ≤ 49 * mass n := by
  -- Let the clusters `K` join `n`. The partners of the darts along which they do so leave `n`.
  let K : Finset N := {m | m ≠ n ∧ next m = n}
  have joining := calc ∑ m ∈ K, mass m
    _ ≤ ∑ m ∈ K, 48 * G * edgeCount M a m n := sum_le_sum fun m hm => by
        obtain ⟨-, ne, rfl⟩ := mem_filter.1 hm
        exact (isHeavy_nextName ne.symm).2.le
    _ = 48 * G * count (· ∈ K ∧ · = n) := by rw [← mul_sum, sum_dartCount K fun _ m => m = n]
    _ ≤ 48 * G * count (swap (· = n ∧ · ≠ n)) := Nat.mul_le_mul_left _ (card_le_card (by grind))
    _ = 48 * G * count (· = n ∧ · ≠ n) := by rw [dartCount_swap]
  -- A dart that leaves the new cluster leaves its old cluster too.
  calc clusterMass G M (next ∘ a) n
      ≤ 4 * #{v | a v ∈ insert n K} + G * count fun m m' => m ∈ insert n K ∧ m' ≠ m := by
        unfold clusterMass
        gcongr 4 * ?_ + G * ?_ <;> exact card_le_card (by grind)
    _ = mass n + ∑ m ∈ K, mass m := by rw [← sum_clusterMass, sum_insert (by simp [K])]
    _ ≤ 49 * mass n := by
        grw [joining, clusterMass]
        lia

/-- A stage removes from the cut at least `1 / 48` of the darts between two different clusters of
which at least one moves. -/
theorem card_cut_next_le : 48 * cutCount M (next ∘ a) +
    count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤ 48 * cutCount M a := by
  let K : Finset N := {m | next m ≠ m}
  let Moves (m n) := m ∈ K ∧ n ≠ m
  let Joins (m n) := m ∈ K ∧ n = next m
  have cover : count (fun m n => m ≠ n ∧ (next m ≠ m ∨ next n ≠ n)) ≤
      count Moves + count (swap Moves) :=
    (card_le_card (by grind)).trans (card_union_le ..)
  -- A cluster moves only to one that stays, so an edge along which it moves is not cut afterwards.
  have stays (n) : next n ≠ n → next (next n) = next n := (isHeavy_nextName · |>.1)
  have merged : cutCount M (next ∘ a) + (count Joins + count (swap Joins)) ≤ cutCount M a := by
    simp only [dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun p _ => by grind
  have moving : count Moves ≤ 48 * count Joins := by
    rw [← sum_dartCount, ← sum_dartCount, mul_sum]
    exact sum_le_sum fun m hm => (isHeavy_nextName (mem_filter.1 hm).2).2.dartCount_lt.le
  rw [dartCount_swap Moves] at cover
  rw [dartCount_swap Joins] at merged
  linear_combination cover + 48 * merged + 2 * moving

end Stage

/-! ### Clusters of a map

Here `c s v` is the name of the cluster of the vertex `v` after `s` stages. -/

section Map
variable [Fintype N] {M : V → List (Dart E)} {name : V → N}
  (named : name.Injective) (deg : ∀ v, (M v).length ≤ 4)

variable (G M name) in
/-- The name of the cluster of a vertex after `s` stages. At stage `0` each vertex is a cluster with
its own name, and each further stage applies the joining rule (`nextName`). Take a path of three
vertices with the names `0`, `1`, `2` and `G = 1`, where all neighbours are heavy. First `2` stays,
`1` joins `2`, and `0` stays because `1` moves. Then, in the opposite order, `2` joins `0`. -/
noncomputable def cluster : ℕ → V → N
  | 0 => name
  | s + 1 => nextName G s M (cluster s) ∘ cluster s

local notation "c" => cluster G M name
local notation "τ" => vertexOf M

/-- Two vertices in one cluster are in one cluster at all later stages. -/
theorem cluster_eq_of_le {t u v} (le : s ≤ t) (same : c s u = c s v) : c t u = c t v := by
  induction t, le using Nat.le_induction with
  | base => exact same
  | succ t _ ih => exact congrArg (nextName G t M _) ih

include named

/-- **Clusters are connected.** Let the vertices have distinct names (`named`), so that the first
clusters are single vertices. Then the clusters after any number `s` of merging stages are
connected, as a cluster joins another along an edge. -/
theorem hasConnectedClusters_cluster : HasConnectedClusters M (c s) := by
  induction s with
  | zero => exact fun u v same => named same ▸ .refl
  | succ s ih =>
    let next := nextName G s M (c s)
    let Inner x y := c (s + 1) x = c (s + 1) y ∧ IsAdjacent M x y
    have : Std.Symm Inner := ⟨fun _ _ => .imp .symm .symm⟩
    have old {u v} (same : c s u = c s v) : Relation.ReflTransGen Inner u v :=
      .mono (fun _ _ => .imp_left (congrArg next)) u v (ih u v same)
    -- Each vertex is joined to the old cluster that bears its new name.
    have reach (u) : ∃ w, c s w = c (s + 1) u ∧ Relation.ReflTransGen Inner u w := by
      obtain stays | moves := eq_or_ne (next (c s u)) (c s u)
      · exact ⟨u, stays.symm, .refl⟩
      -- The cluster moves along a dart `d`. Both `d` and its partner lie inside the new cluster.
      obtain ⟨stays, heavy⟩ := isHeavy_nextName moves
      obtain ⟨d, mem, near, far⟩ := heavy.exists_dart
      have inner : c (s + 1) (τ d) = c (s + 1) (τ d.flip) := by simp [cluster, near, far, stays]
      exact ⟨τ d.flip, far, (old near.symm).tail ⟨inner, d, mem_innerDarts.1 mem⟩⟩
    intro u v same
    obtain ⟨w, hw, there⟩ := reach u
    obtain ⟨w', hw', back⟩ := reach v
    exact (there.trans (old (by rw [hw, hw', same]))).trans (symm back)

/-- **Two stages shrink the cut.** In a map of genus at most `γ`, let `cut s`
be the number of darts between different clusters of stage `s`. If `B` bounds the masses of the
clusters up to the stage `s + 1`, then `96 G cut (s + 2) ≤ 95 G cut s + 4 #V + γ B`. -/
theorem card_cut_add_two_le {out} {γ B : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ)
    (hB : ∀ t ≤ s + 1, ∀ n, clusterMass G M (c t) n ≤ B) :
    96 * (G * cutCount M (c (s + 2))) ≤
      95 * (G * cutCount M (c s)) + (4 * card V + γ * B) := by
  -- Let `kept` darts join clusters that stay in both stages. The other darts of the cut have an end
  -- that moves, and a stage removes a share of those: `48 cut (s + 2) ≤ 47 cut s + kept`. By the
  -- genus, `48 G kept ≤ 12 (8 #V + 2 G cut s + 2 γ B)`.
  let cut (t) := cutCount M (c t)
  let mass (t) := clusterMass G M (c t)
  let next (t) := nextName G t M (c t)
  let moved (t) := dartCount M (c t) fun m n => m ≠ n ∧ (next t m ≠ m ∨ next t n ≠ n)
  have shrinks (t) : 48 * cut (t + 1) + moved t ≤ 48 * cut t := card_cut_next_le
  let Stays (n) := next s n = n ∧ next (s + 1) n = n
  let kept := dartCount M (c s) fun m n => m ≠ n ∧ Stays m ∧ Stays n
  have step (v) : c (s + 1) v = next s (c s v) := rfl
  have cover : cut s ≤ moved s + moved (s + 1) + kept := by
    -- If no end of a cut edge moves at once, it is still cut, and an end moves next or both stay.
    simp only [cut, moved, kept, dartCount, card_filter, ← sum_add_distrib]
    exact sum_le_sum fun d _ => by grind only
  -- Of two clusters that stay, `n` comes after `m` at one of the stages, yet `m` does not join it.
  have light (m n) (ne : m ≠ n) (hm : Stays m) (hn : Stays n) :
      48 * G * edgeCount M (c s) m n ≤ mass s m + mass (s + 1) m := by
    obtain first | second : Precedes s m n ∨ Precedes (s + 1) m n := by
      grind [Precedes, Nat.even_add_one]
    · exact le_add_right (mul_dartCount_le_clusterMass first hm.1 hn.1)
    · have more : edgeCount M (c s) m n ≤ edgeCount M (c (s + 1)) m n :=
        card_le_card (by grind)
      grw [more]
      exact le_add_left (mul_dartCount_le_clusterMass second hm.2 hn.2)
  have sparse : 48 * G * kept ≤ 12 * (∑ n, (mass s n + mass (s + 1) n) + γ * (B + B)) :=
    hγ.mul_dartCount_le (hasConnectedClusters_cluster named)
      (fun n => add_le_add (hB s s.le_succ n) (hB _ le_rfl n)) light
  have total (t) : ∑ n, mass t n = 4 * card V + G * cut t := by
    simp [mass, cut, sum_clusterMass, dartCount, eq_comm]
  have smaller : cut (s + 1) ≤ cut s := by grind only [shrinks s]
  have masses : ∑ n, (mass s n + mass (s + 1) n) ≤ 2 * (4 * card V + G * cut s) := by
    grw [sum_add_distrib, total, total, smaller, two_mul]
  have few : 2 * (G * kept) ≤ 4 * card V + G * cut s + γ * B := by lia
  calc 96 * (G * cut (s + 2))
      ≤ 94 * (G * cut s) + 2 * (G * kept) := by
        linear_combination 2 * G * (shrinks s + shrinks (s + 1) + cover)
    _ ≤ 95 * (G * cut s) + (4 * card V + γ * B) := by linear_combination few

include deg

/-- If all degrees are at most four, every cluster of stage `s` has mass at most
`4 (G + 1) 49 ^ s`. -/
theorem clusterMass_le (s n) : clusterMass G M (c s) n ≤ 4 * (G + 1) * 49 ^ s := by
  induction s with
  | zero =>
    -- A first cluster is one vertex, so it has at most four darts.
    have single : #{v | name v = n} ≤ 1 := card_le_one.2 (by grind [named.eq_iff])
    have cut : dartCount M name (· = n ∧ · ≠ n) ≤ 4 * #{v | name v = n} :=
      dartCount_le deg (· = n) fun _ _ => And.left
    grw [cluster, clusterMass, cut, single]
    lia
  | succ s ih =>
    apply (clusterMass_next_le n).trans
    linear_combination 49 * ih

/-- **Few darts leave their last cluster.** Let a map of genus at most `γ` have degrees at most
four, and let its vertices have distinct names. Merge them in `s = 192 g` stages. Then `G = 2 ^ g`
times the number of darts between different clusters of stage `s` is at most `8 #V + γ B`, where
`B = 4 (G + 1) 49 ^ s` bounds the masses. As `(96 / 95) ^ 96 ≥ 2`, `96` pairs of stages suffice to
halve the main term, whence `192 g`. -/
theorem card_cut_le {out} {γ g : ℕ} (hγ : IsMapOfGenus (univ.1.map M) out γ) (hG : G = 2 ^ g) :
    G * cutCount M (c (192 * g)) ≤ 8 * card V + γ * (4 * (G + 1) * 49 ^ (192 * g)) := by
  -- After `i` pairs of stages, `G` times the cut exceeds `4 #V + γ B` by `x i`. This excess is at
  -- most `4 G #V` at the start, and it falls like the powers of `q = 95 / 96`.
  set B := 4 * (G + 1) * 49 ^ (192 * g)
  let cut (i) := cutCount M (c (2 * i))
  let x (i) : ℝ := G * cut i - (4 * card V + γ * B)
  let q : ℝ := 1 - 1 / (96 : ℕ)
  have nonneg : 0 ≤ q := by norm_num [q]
  have gain : q ^ (96 * g) ≤ (1 / 2) ^ g := by
    have half : q ^ 96 ≤ 1 / 2 :=
      (Real.one_sub_div_pow_le_exp_neg (by simp)).trans Real.exp_neg_one_lt_half.le
    rw [pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg nonneg _) half g
  have decay (i) (hi : i < 96 * g) : x (i + 1) ≤ q * x i := by
    have step : 96 * (G * cut (i + 1)) ≤ 95 * (G * cut i) + (4 * card V + γ * B) :=
      card_cut_add_two_le named hγ fun t ht n => by
        grw [clusterMass_le named deg, show t ≤ 192 * g by lia]
    rify at step
    linear_combination step / 96
  have start : x 0 ≤ 2 ^ g * (4 * card V) := by
    have darts : cut 0 ≤ 4 * card V := by
      simpa using dartCount_le deg (fun _ => True) (by simp)
    calc x 0 ≤ G * cut 0 := sub_le_self _ (by positivity)
      _ ≤ _ := mod_cast Nat.mul_le_mul hG.le darts
  have last : x (96 * g) ≤ 4 * card V :=
    calc _ ≤ q ^ (96 * g) * x 0 := le_geom nonneg _ decay
      _ ≤ (1 / 2) ^ g * (2 ^ g * (4 * card V)) := by grw [start, gain]
      _ = _ := by simp
  rw [show 192 * g = 2 * (96 * g) by ring]
  rify
  linear_combination last

end Map

/-! ### Labels

The division will be guessed and then verified by tests that see only some vertices and the labels
across their edges, and only the true division may pass. So label each vertex by the names of its
clusters at the stages `0, …, k`; in the example at `cluster` the vertex `1` has the label
`(1, 2, 0)`. Local rules single out these labels (`eq_clusterLabel`) and, with them, the last
clusters (`obeysClusterRules_clusterLabel_iff`), if no dart is repeated (`once`). The rules are
stated for multisets of labels, without a map, as this is all that a test sees. For `s : Fin k`,
`s.castSucc` and `s.succ` are the stages `s` and `s + 1`. -/

/-- A label of a vertex: a name in `N` for each of the stages `0, …, k`. It is meant to record the
clusters that contain the vertex (`clusterLabel`). -/
abbrev ClusterLabel (N : Type) (k : ℕ) := Fin (k + 1) → N

section
variable (G) (Λ : Multiset (ClusterLabel N k)) (Q : Multiset (ClusterLabel N k × ClusterLabel N k))

/-- The condition for a merger, in terms of labels. Let `Λ` list the labels of some vertices, among
them those of the cluster with the name `x` at the stage `s`, and let `Q` list for each of their
darts the labels at its near and far end. Some far end has the name `m` at the stages `s` and
`s + 1`, so this cluster stays; and `48 * G` times the number of darts from `x` to `m` exceeds the
mass of `x`, so it is a heavy neighbour (`IsHeavy`). -/
def MayJoin (s : Fin k) (x m : N) : Prop :=
  let F := (Q.filter (·.1 s.castSucc = x)).map Prod.snd
  (∃ q ∈ Q.filter fun q => q.2 s.succ = q.2 s.castSucc, q.2 s.castSucc = m) ∧
    4 * (Λ.filter (· s.castSucc = x)).card + G * (F.filter (· s.castSucc ≠ x)).card <
      48 * G * (F.filter (· s.castSucc = m)).card

/-- Local rules that single out the labels which record the clusters of a map (`clusterLabel`). They
concern a family of vertices, meant to be a cluster of the last stage `k`. The multiset `Λ` lists
their labels, and `Q` lists for each of their darts the labels at its near and far end. -/
@[mk_iff] structure ObeysClusterRules : Prop where
  /-- A neighbour with the same name at some stage belongs to the family. -/
  closed : ∀ q ∈ Q, ∀ s, q.2 s = q.1 s → q.2 ∈ Λ
  /-- The members take their next name by the joining rule. -/
  isNextName : ∀ x ∈ Λ, ∀ s : Fin k,
    IsNextName s (MayJoin G Λ Q s (x s.castSucc)) (x s.castSucc) (x s.succ)
  /-- All members have the same last name. -/
  last_eq : ∀ x ∈ Λ, ∀ y ∈ Λ, x (.last k) = y (.last k)

end

variable {M : V → List (Dart E)} {name : V → N} {lab : V → ClusterLabel N k} {S : Finset V}

local notation "τ" => vertexOf M

variable (M S lab) in
/-- For each dart at a vertex in `S` that is not a leg, the labels at its near and far end. -/
noncomputable def dartLabels :=
  {d ∈ innerDarts M | τ d ∈ S}.1.map fun d => (lab (τ d), lab (τ d.flip))

variable (G M S lab) in
/-- The set `S` of vertices of the map `M` passes the test for a last cluster of the merging with
the gain `G` (`ObeysClusterRules`). The test reads the labels `lab` of the members and of the two
ends of their darts. -/
abbrev ObeysClusterRulesOn : Prop := ObeysClusterRules G (S.1.map lab) (dartLabels M lab S)

variable [Fintype N]

/-- **The joining rule can be read from labels.** Let the labels `lab` give the cluster `a v` of
each vertex `v` at the stage `s` (`names`), and the true name after this stage (`nextName`) for the
clusters that come later than the cluster `n` (`later`). Let the set `S` contain the vertices of `n`
(`whole`). Then the joining rule, read from the labels on `S` and on its darts (`MayJoin`), allows
exactly one next name for `n`, the true one. -/
theorem isNextName_mayJoin_iff {s : Fin k} {a : V → N} (names : ∀ v, lab v s.castSucc = a v) {n n'}
    (whole : ∀ u, a u = n → u ∈ S)
    (later : ∀ u, Precedes s n (a u) → lab u s.succ = nextName G s M a (a u)) :
    IsNextName s (MayJoin G (S.1.map lab) (dartLabels M lab S) s n) n n' ↔
      n' = nextName G s M a n := by
  -- The set `S` shows all vertices and darts of `n`. So counting labels is counting these, and the
  -- inequality in `MayJoin` says that `m` is heavy.
  have size : ((S.1.map lab).filter (· s.castSucc = n)).card = #{v | a v = n} := by
    rw [← show S.filter (a · = n) = univ.filter (a · = n) by grind]
    simp [Multiset.filter_map, card_def, names]
  have counts (P : N → Prop) [DecidablePred P] :
      ((((dartLabels M lab S).filter (·.1 s.castSucc = n)).map Prod.snd).filter
        (P <| · s.castSucc)).card = dartCount M a (· = n ∧ P ·) := by
    simp only [dartLabels, Multiset.filter_map, Multiset.card_map, ← filter_val, ← card_def,
      Function.comp_def, names]
    exact congrArg _ (by grind)
  refine (isNextName_nextName n).iff_eq fun m after => ?_
  rw [MayJoin, size, counts (· ≠ n), counts (· = m)]
  refine and_congr_left fun heavy : IsHeavy G M a n m => ?_
  -- Each vertex `u` of `m` keeps its name in its label if and only if `m` stays.
  have keeps (u) (own : a u = m) : lab u s.succ = lab u s.castSucc ↔ nextName G s M a m = m := by
    rw [later u (by rwa [own]), names, own]
  simp only [dartLabels, Multiset.mem_filter, Multiset.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨d, -, rfl⟩, same⟩, own⟩
    exact (keeps _ ((names _).symm.trans own)).1 same
  · -- One of them is seen at the far end of a dart `d` of `n`.
    intro stays
    obtain ⟨d, inner, near, far⟩ := heavy.exists_dart
    have seen : d ∈ {d ∈ innerDarts M | τ d ∈ S} := mem_filter.2 ⟨inner, whole _ near⟩
    exact ⟨_, ⟨⟨d, seen, rfl⟩, (keeps _ far).2 stays⟩, (names _).trans far⟩

omit [Fintype N] in
/-- Let different vertices have different labels, and group the vertices in clusters by the names in
their labels at the stage `s`. If these clusters are connected, a set of vertices that obeys the
local rules (`ObeysClusterRulesOn`) is a union of them. -/
theorem ObeysClusterRulesOn.mem_of_eq (h : ObeysClusterRulesOn G M lab S)
    (once : (dartsOf (univ.1.map M)).Nodup) (different : lab.Injective) {s}
    (connected : HasConnectedClusters M (lab · s)) {v} (hv : v ∈ S) (u) (same : lab u s = lab v s) :
    u ∈ S := by
  -- Follow a path inside the cluster that starts at `v`. Across an edge from a member `u` to a
  -- vertex `w`, the set sees the label of `w`. It is that of a member.
  induction connected v u same.symm with
  | refl => exact hv
  | @tail u w _ edge ih =>
    obtain ⟨inner, d, near, far⟩ := edge
    obtain rfl : τ d = u := vertexOf_eq once near
    obtain rfl : τ d.flip = w := vertexOf_eq once far
    have seen : d ∈ {d ∈ innerDarts M | τ d ∈ S} :=
      mem_filter.2 ⟨mem_innerDarts.2 ⟨near, far⟩, ih (inner.trans same)⟩
    have member : lab (τ d.flip) ∈ S.1.map lab :=
      h.closed _ (Multiset.mem_map_of_mem _ seen) s inner.symm
    exact (Multiset.mem_map_of_injective different).1 member

local notation "c" => cluster G M name

variable (G k M name) in
/-- The label that records, for each stage, the name of the cluster of a vertex. -/
noncomputable def clusterLabel (v : V) : ClusterLabel N k := fun s => c s v

variable (once : (dartsOf (univ.1.map M)).Nodup) (named : name.Injective)
include once named

/-- **The local rules recognise the last clusters.** Label each vertex by the names of its clusters
at the stages `0, …, k`. Then a set `S` with the vertex `v` obeys the rules if and only if it is the
cluster of `v` at the stage `k`. -/
theorem obeysClusterRules_clusterLabel_iff {v} (hv : v ∈ S) :
    ObeysClusterRulesOn G M (clusterLabel G k M name) S ↔ ∀ u, u ∈ S ↔ c k u = c k v := by
  constructor
  · -- The members have one last name, and `S` is a union of last clusters.
    intro h u
    have same (hu : u ∈ S) : c k u = c k v :=
      h.last_eq _ (Multiset.mem_map_of_mem _ hu) _ (Multiset.mem_map_of_mem _ hv)
    have whole : c k u = c k v → u ∈ S :=
      h.mem_of_eq once (fun _ _ eq => named (congrFun eq 0)) (s := .last k)
        (hasConnectedClusters_cluster named) hv u
    exact ⟨same, whole⟩
  intro mem
  -- Clusters are never split, so `S` is a union of clusters at every stage.
  have earlier {w} (hw : w ∈ S) (s : Fin (k + 1)) : ∀ u, c s u = c s w → u ∈ S :=
    fun u same => (mem u).2 ((cluster_eq_of_le s.is_le same).trans ((mem w).1 hw))
  -- So a neighbour with the same name lies in `S`, and the rule, read from these labels on `S`, has
  -- the true next name as its solution.
  exact
    { closed := Multiset.forall_mem_map_iff.2 fun d hd s same =>
        Multiset.mem_map_of_mem _ (earlier (mem_filter.1 hd).2 s _ same)
      isNextName := Multiset.forall_mem_map_iff.2 fun w hw s =>
        (isNextName_mayJoin_iff (a := c s) (names := fun _ => rfl)
          (whole := earlier hw s.castSucc) (later := fun _ _ => rfl)).2 rfl
      last_eq := Multiset.forall_mem_map_iff.2 fun u hu => Multiset.forall_mem_map_iff.2
        fun w hw => ((mem u).1 hu).trans ((mem w).1 hw).symm }

/-- **Uniqueness of the labels.** Let labels give each vertex its own name at stage `0`, and let
each vertex lie in some set that obeys the local rules. Then they are the labels `clusterLabel` that
record the clusters. -/
theorem eq_clusterLabel (first : ∀ v, lab v 0 = name v)
    (h : ∀ v, ∃ S : Finset V, v ∈ S ∧ ObeysClusterRulesOn G M lab S) :
    lab = clusterLabel G k M name := by
  -- The names at a stage fix the next names, from the last name backwards.
  have different : lab.Injective := fun u v same => named (by rw [← first, same, first])
  suffices ∀ s v, lab v s = c s v from funext₂ fun v s => this s v
  intro s
  induction s using Fin.induction with
  | zero => exact first
  | succ s names =>
    have connected : HasConnectedClusters M (lab · s.castSucc) := by
      simpa only [names] using hasConnectedClusters_cluster named
    intro v
    induction v using (InvImage.wf (c s) (wellFounded_precedes (s := s))).induction with | _ v later
    -- The set `S` holds the whole cluster of `v`, so the stated names obey the rule for it.
    obtain ⟨S, hv, obeys⟩ := h v
    have whole := obeys.mem_of_eq once different connected hv
    have stated := obeys.isNextName _ (Multiset.mem_map_of_mem _ hv) s
    simp only [names] at whole stated
    exact (isNextName_mayJoin_iff names whole later).1 stated

end PlaneNet
