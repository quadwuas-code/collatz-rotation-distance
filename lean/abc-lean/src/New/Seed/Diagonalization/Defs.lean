import New.Seed.VertexReduction.Defs
import Lib.Circuit.Arithmetic
import Lib.Circuit.Cost
import Lib.Circuit.Local

/-!
# Surfaces, local values and the reading of a global exponent

This is the first file of the folder `Diagonalization`, the end of step 1 (Seed), and has its
glossary. The plan of the folder, the reason for a ring of `2 ^ k` nodes and a table of the levels
`σ s` are in `NoVertexReduction`, whose head is best read first. This file defines the two objects
of the folder, surfaces (`PeriodicVertexModel.IsSurface`) and local values (`IsLocalValue`). Then it
does the arithmetic for `Listing`, where the nodes guess a graph and must give it the right weight.

Each node `j` guesses `ω j` and computes the exponents `t (ω j)` of a term. The product
of these terms counts only if the *total* exponents lie within given caps, and then it counts as
`(-2) ^ (-q)`, where `q` is the first total. A local value, however, is a sum of products of small
powers of `-1/2`, one at each node. So the nodes add up their exponents
(`IsLocal.sum`), find `q` (`TermCode.exists_read_eq`) and share it evenly
(`exists_sum_share_eq`). For two nodes with the exponents `(4, 1)` and `(1, 2)` the total is
`(5, 3)`. With the caps `(6, 3)` it reads `-1/32`, and the shares are `2` and `3`; with the caps
`(6, 2)` it reads `0`, and the nodes take `q = 0`, as `1 = 0` modulo one. Main result
(`isLocalValue_read_add_quarter`): for short guesses and a first cap of at most `2 ^ k` times a
small number, the sum of the readings over the guesses that pass a local test, plus `1/4`, is a
local value. Guesses with the total `0` add integers only; one of them is used again with `q = 2`,
which adds `1/4`.

## Glossary

* *node*: one of `2 ^ k` processors, numbered modulo `2 ^ k`, which all run the same circuit.
* *word*: a string of bits that a node sends to the nodes at given distances.
* *level*, *small*: bounds `σ 0 ≤ σ 1 ≤ ⋯` (`GrowthScale`), in the end polynomial in `k`; a product
  of two numbers up to `σ s` is at most `σ (s + 1)`. Small means at most `σ s` for a fixed `s`. A
  small circuit has so many gates of `ℓ + 8` bits (`HasCircuitOfLevel`).
* *local map*, *local test* (`IsLocal`): computed by small circuits at the nodes, which exchange
  words in a few rounds.
* *local value* (`IsLocalValue`): `Φ x = ∑ ω, ∏ j, (-2) ^ (-a j)` modulo one, for data `x j` at the
  nodes, over the guesses `ω` that pass a local test with `x`; the exponents `a j` are small and
  local in `x` and `ω`.
* *letter*, *site*, *configuration*: a dart (half-edge) with a datum; a possible vertex, which shows
  letters; a set of sites whose letters pair up along edges.
* *term*, *caps*: `(-2) ^ (-q)` times a monomial with the first exponent `q` (`term`); natural
  numbers that bound the exponents from above. A term outside the caps counts as `0`
  (`Weight.read`).
* *code*, *reading* (`TermCode`, `TermCode.read`): the exponents of a term as residues modulo
  `2 ^ (4 k + 2)` (`Residue k`; not the bit strings of `HasCode`). Lift them to the residues of
  least absolute value; the reading is `(-2) ^ (-q)` if these are within the caps, and else `0`. For
  at most `2 ^ (2 k)` terms with exponents of absolute value at most `2 ^ k`, the reading of the sum
  of the codes is that of the product of the terms (`read_prod_eq`).
* *ordered model*, *block* (`OrderedVertexModel`): a model whose sites have a partial order, and
  whose configurations are chains; the part of the sorted list of a configuration that one node
  holds.
* *tile*, *row*, *record*: a site up to translation of the nodes; its letters with the code of its
  term (`TileRow`); the number of a row with its content.
* *periodic model*, *surface* (`PeriodicVertexModel`, `IsSurface`): a table of tiles, each placed at
  every node; such a table whose graphs have small genus and count only if they have few sites.
* *cluster*, *mass*, *label*: a set of vertices merged up to some stage; `4` for each of its
  vertices plus `G` for each dart to another cluster, at most `massBound`; the list of the
  names of the clusters of a vertex at all stages (`VertexLabel`).
* *patch*, *port*, *gain*: a cluster of the last stage; a dart on a leg or between two patches; the
  number `G`, a power of two. A graph with `n` vertices has at most `8 n / G` ports besides the
  legs, up to a term for the genus.
-/

open Finset Circuit

namespace PlaneNet

/-! ### Codes of terms

The nodes compute the reading of a product of terms from the sums of the exponents modulo
`2 ^ (4 k + 2)`. These sums are at most `2 ^ (3 k)` in absolute value, below half the modulus, so
each is the representative of least absolute value of its residue. -/

open scoped Fin.CommRing Fin.IntCast

variable {k ρ n c : ℕ} {cap : Fin (c + 1) → ℕ}

/-- Residues modulo a number far above all sums of exponents on `2 ^ k` nodes. -/
abbrev Residue (k : ℕ) := Fin (2 ^ (4 * k + 2))

/-- Codes of terms in `c + 1` variables: a residue for each exponent. -/
abbrev TermCode (k c : ℕ) := Fin (c + 1) → Residue k

variable (k) in
/-- The form in which circuits add exponent vectors: their residues modulo `2 ^ (4 k + 2)`. -/
def Exponent.code (τ : Exponent (c + 1)) : TermCode k c := fun v => τ v

variable (cap) in
/-- The reading of a code `m`: lift each residue to its representative of least absolute value
(two's complement, `BitVec.toInt`), and read the term with these exponents with the caps `cap`
(`Weight.read`). This is how the nodes evaluate a product of terms when they know only the sum of
the codes (`read_prod_eq`). -/
noncomputable def TermCode.read (m : TermCode k c) : UnitAddCircle :=
  Weight.read cap (term fun v => (BitVec.ofFin (m v)).toInt)

/-- **Reading from residues.** Take at most `2 ^ (2 k)` terms (`term`) with exponents of absolute
value at most `2 ^ k`. The reading of their product (`Weight.read`) is found from the residues of
the exponents (`Exponent.code`): it is the reading of the sum of these codes (`TermCode.read`). -/
theorem read_prod_eq {I : Type} {K : Finset I} (few : #K ≤ 2 ^ (2 * k)) {u : I → Exponent (c + 1)}
    (bounded : ∀ i v, |u i v| ≤ (2 ^ k : ℕ)) :
    Weight.read cap (∏ i ∈ K, term (u i)) = TermCode.read cap (∑ i ∈ K, (u i).code k) := by
  -- The sums `T` of the exponents are below half the modulus, so they are the least
  -- representatives of their residues.
  set T := ∑ i ∈ K, u i with hT
  have small (v) : |T v| ≤ (2 ^ (4 * k) : ℕ) := by
    grw [hT, Finset.sum_apply, abs_sum_le_sum_abs, bounded, sum_const, nsmul_eq_mul]
    norm_cast
    log_bound
  have cast (v) : (∑ i ∈ K, (u i).code k) v = T v := by simp [Exponent.code, hT]
  rw [prod_term, ← hT, TermCode.read]
  congr 2 with v
  rw [cast, BitVec.ofFin_intCast]
  exact .symm (BitVec.toInt_ofInt_eq_self (by omega) (by grind [small v]) (by grind [small v]))

/-! ### Periodic vertex models -/

/-- An edge of a periodic model: either a leg `(j, i)`, the input bit `i < ρ` of the node `j`, or an
inner edge `(j, a)`, named by a node `j` and a number `a < 2 ^ k`. The number has the type `Node k`
but is not moved by translations. -/
abbrev PeriodicEdge (k ρ : ℕ) := Node k × Fin ρ ⊕ Node k × Node k

/-- A letter of a periodic model: a dart (an end of an edge) with a string of `n + 1` bits as its
datum. -/
abbrev PeriodicLetter (k ρ n : ℕ) := Dart (PeriodicEdge k ρ) × Bits (n + 1)

/-- Translation of edges: add `j`, modulo `2 ^ k`, to the node in the name of the edge. -/
abbrev PeriodicEdge.translate {k ρ : ℕ} (j : Node k) : PeriodicEdge k ρ → PeriodicEdge k ρ :=
  Sum.map (Prod.map (· + j) id) (Prod.map (· + j) id)

/-- The description of a *tile*, a kind of vertex which may be translated to any of the `2 ^ k`
nodes. It lists at most four half-edges, named as seen from the node `0`, each with `n + 1` bits of
data. It gives its entry, a term in `c + 1` variables, by the residues of the exponents modulo
`2 ^ (4 k + 2)` (`TermCode`). This crude modulus is enough: at most `2 ^ (2 k)` exponents of
absolute value at most `2 ^ k` have a sum far below half of it (`read_prod_eq`). A node has `ρ`
legs. A row with no half-edge is called *blank* and stands for no tile. -/
abbrev TileRow (k ρ n c : ℕ) := ShortList (PeriodicLetter k ρ n) × TermCode k c

/-- A vertex model that is invariant under translation of the `2 ^ k` nodes, like a lattice model on
a ring. It is a table with `2 ^ n` rows, numbered by `Node n`, each a tile (site up to translation)
or blank, and every tile is placed at every node. For example, let `ρ = 1`, and take one tile with
the leg of the node `0`, the end `false` of the edge `(0, a)` and the end `true` of the edge
`(1, a)`, all with the same constant datum. Its translates form a cycle through all nodes with a leg
at each. In use `n = t ^ 4` for a size `t` (`DiscModel`), so rows are about as many as data. For
`n = k` the table can be the input of the nodes, a row for each. -/
abbrev PeriodicVertexModel (k ρ n c : ℕ) := Node n → TileRow k ρ n c

variable {α : Type} [HasCode α]

/-- The bits on the legs for the data `x` of the nodes: the `ρ` legs of the node `j` spell the
codeword of the pair `(j, x j)`, filled up with zeros. The number `j` is part of it, since a
periodic model cannot tell the nodes apart otherwise. -/
noncomputable def inputBits (x : Node k → α) (leg : Node k × Fin ρ) : Bool :=
  paddedCode ρ (leg.1, x leg.1) leg.2

/-- The half-edges with data of a tile, translated to the node `j`. -/
abbrev TileRow.lettersAt (r : TileRow k ρ n c) (j : Node k) : ShortList (PeriodicLetter k ρ n) :=
  r.1.map (.map (.map (PeriodicEdge.translate j) id) id)

namespace PeriodicVertexModel
variable (𝒬 : PeriodicVertexModel k ρ n c)

/-- The tiles of the table, each given by the index of its row: the rows that are not blank. -/
abbrev Tile := {τ : Node n // (𝒬 τ).1.val ≠ []}

/-- A site is a tile placed at a node. -/
abbrev Site := Σ _ : Node k, 𝒬.Tile

/-- The vertex model of a table of tiles: the letters of a site are those of its tile, translated
to its node. -/
noncomputable abbrev vertexModel : VertexModel (PeriodicEdge k ρ) (Bits (n + 1)) where
  Site := 𝒬.Site
  lettersAt s := (𝒬 s.2).lettersAt s.1

/-- The set `K` of sites is a configuration for the data `x` of the nodes: its letters pair up, with
the bits that spell `x` (`inputBits`) on the legs. -/
abbrev IsConfiguration (x : Node k → α) (K : Finset 𝒬.Site) : Prop :=
  𝒬.vertexModel.IsConfiguration (constantString ∘ inputBits x) K.1

variable (cap)

/-- The reading of the product of the entries of the sites `K`: its coefficient as a point of
`ℝ / ℤ` (not a `Weight`), or zero if one of its exponents exceeds its cap. It is
computed from the sum of the codes (`TermCode.read`), which tells the exponents if they are small
(`read_prod_eq`). -/
noncomputable abbrev weight (K : Finset 𝒬.Site) : UnitAddCircle :=
  TermCode.read cap (∑ s ∈ K, (𝒬 s.2).2)

open Classical in
/-- The value modulo one for the data `x` of the nodes: the sum of the weights of all configurations
whose legs spell `x`. -/
noncomputable def valueModOne (x : Node k → α) : UnitAddCircle :=
  ∑ K with 𝒬.IsConfiguration x K, 𝒬.weight cap K

/-- A periodic model is a *surface* if all graphs glued from its sites embed in surfaces of small
genus, and sets of many sites contribute zero under the caps `cap`. The bounds `ρ` (genus) and
`v` (number of sites) are per node, so they are multiplied by `2 ^ k`. The number `ρ` of legs of a
node serves for the genus too, as a node reads at most `ρ` words and each costs one handle. These
two conditions let the nodes compute the value modulo one: small genus lets each graph be cut into
small pieces with few edges between them, which are shared out among the nodes
(`Diagonalization.PatchEvaluation`). -/
structure IsSurface (v : ℕ) : Prop where
  /-- Every site has a dart, and every configuration, with any data on the legs, is a
  combinatorial map (a graph with cyclic orders at the vertices) of genus at most `2 ^ k * ρ`. -/
  formsMaps : 𝒬.vertexModel.FormsMaps (2 ^ k * ρ)
  /-- A set of sites that does not contribute zero modulo one has at most `2 ^ k * v` members. -/
  capped (K) : 𝒬.weight cap K ≠ 0 → #K ≤ 2 ^ k * v

end PeriodicVertexModel

/-! ### Local values -/

open Classical in
/-- A *local value* is a weighted count of accepted guesses, modelled on the class #P: modulo one,
`Φ x = ∑ ω, ∏ j, (-2) ^ (-a j)`. The node `j` has the data `x j` and guesses `ω j` in a finite set
`Ω`, coded by `size Ω` bits. From the family `z = Function.prod x ω` of the pairs `(x j, ω j)` the
node `j` finds its verdict `Accepts z j` and its exponent `a z j < 2 ^ n` by a local map, and the
sum is over the `ω` that all nodes accept. Each node reads at most `σ 40` words of `w` bits
(`IsLocal`), and the gates of their circuits read `ℓ + 8` bits (`HasCircuitOfLevel`). For example,
let data and guesses be bits, let `j` accept if `ω j = x j = x (j + 1)`, and let `a` be `1` at the
node `0` and `0` elsewhere. Then `Φ x` is `1 / 2` for constant `x` and `0` otherwise. In use `Φ` is
the value of a surface plus `1 / 4` (`PeriodicVertexModel.isLocalValue`).

Read each bound `σ s` as "polynomial in `k`", of a degree that grows with the level `s`; in general
`σ s ^ 2 ≤ σ (s + 1)` (`GrowthScale`). The main levels are tabulated in
`Diagonalization.NoVertexReduction`; here they bound
* `σ 40`: the words that a node reads. This one is tight: each adds at most one to the genus after
  gluing;
* `σ 71`: the exponents `a`; `σ 900`: the bits of a guess; `σ 1000`: the gates of a circuit. These
  leave room. -/
def IsLocalValue (ℓ : ℕ) (σ : GrowthScale) (w : ℕ) (Φ : (Node k → α) → UnitAddCircle) : Prop :=
  ∃ (Ω : Type) (_ : HasCode Ω) (n : ℕ) (Accepts : (Node k → α × Ω) → Node k → Prop)
    (a : (Node k → α × Ω) → Node k → Fin (2 ^ n)),
    size Ω ≤ σ 900 ∧ 2 ^ n ≤ σ 71 ∧
    IsLocal ℓ σ 1000 w (σ 40) (fun z j => (Accepts z j, a z j)) ∧
    ∀ x, Φ x = (∑ ω with ∀ j, Accepts (Function.prod x ω) j,
      ∏ j, ((-2) ^ (a (Function.prod x ω) j : ℕ))⁻¹ : ℝ)

/-! ### Sharing the exponent -/

variable {ℓ w : ℕ} {σ : GrowthScale} {Ω : Type} [HasCode Ω] (hk : k ≤ σ 0)
include hk

/-- Let `k ≤ σ 0`, and let a small circuit compute a number `q ω ≤ 2 ^ k σ 70`. Then `2 ^ k ≥ σ 70`
nodes `j` that know `ω` can compute shares that add up to `q ω` and lie below some power of two
`2 ^ n ≤ σ 71`. For two nodes and `q = 5` the shares are `2` and `3`. The level `71` is that of
`IsLocalValue`; the levels of the circuits are crude. -/
theorem exists_sum_share_eq (nodes : σ 70 ≤ 2 ^ k) {q : Ω → Residue k}
    (easy : HasCircuitOfLevel ℓ σ 900 q) (bounded : ∀ ω, (q ω).1 ≤ 2 ^ k * σ 70) :
    ∃ (n : ℕ) (share : Node k × Ω → Fin (2 ^ n)),
      2 ^ n ≤ σ 71 ∧ HasCircuitOfLevel ℓ σ 950 share ∧ ∀ ω, ∑ j, (share (j, ω)).1 = q ω := by
  -- The node `j` adds its number to `q`. The sum stays below the modulus.
  let number : Node k → Residue k := .castLE (by log_bound)
  have copies : HasCircuitOfLevel ℓ σ 900 number :=
    .of_testBit (fun i _ => .testBit .id i) (by level)
  let total := fun ((j, ω) : Node k × Ω) => q ω + number j
  have adds : HasCircuitOfLevel ℓ σ 949 total := by
    clear_value number
    first_order [easy, copies]
  have total_eq (j ω) : (total (j, ω)).1 = q ω + j := Fin.val_add_eq_of_add_lt <| by
    grw [bounded, Fin.val_castLE, j.2]
    log_bound
  -- It takes the high digits `(q + j) / 2 ^ k ≤ σ 70`.
  obtain ⟨n, lt, le⟩ := σ.exists_lt_two_pow_le 70
  have digits : n ≤ σ 71 := n.lt_two_pow_self.le.trans le
  have room (j ω) : (total (j, ω)).1 / 2 ^ k < 2 ^ n :=
    Nat.div_lt_of_lt_mul (by grw [total_eq, bounded, j.2, ← mul_add_one, Nat.add_one_le_of_lt lt])
  refine ⟨n, fun (j, ω) => ⟨_, room j ω⟩, le, .of_testBit (fun i _ => ?_) (by level), fun ω => ?_⟩
  · simpa only [Nat.testBit_div_two_pow] using adds.testBit (i + k)
  -- By Hermite's identity the numbers `(q + j) / 2 ^ k` for `j < 2 ^ k` add up to `q`.
  zify [total_eq]
  simpa [sum_range] using Int.sum_range_add_ediv (q ω) k.two_pow_pos

open Classical in
/-- For `k, c ≤ σ 0`, a small circuit finds the reading of a code `m` as a power `(-2) ^ (-q m)`,
where `q m` is within the first cap. A residue below half the modulus is its own least
representative, and any other stands for a negative number, which is within every cap. If all
representatives are within their caps and the first is not negative, then `q m = m 0` serves.
Otherwise the reading is zero, and `q m = 0` serves, as `1 = 0` modulo one. -/
theorem TermCode.exists_read_eq (hc : c ≤ σ 0) (cap : Fin (c + 1) → ℕ) :
    ∃ q : TermCode k c → Residue k, HasCircuitOfLevel ℓ σ 800 q ∧
      ∀ m, (q m).1 ≤ cap 0 ∧ m.read cap = (((-2) ^ (q m).1)⁻¹ : ℝ) := by
  -- The test compares the residues with constants.
  let half : Residue k := ⟨2 ^ (4 * k + 1), by grind⟩
  let top (v) : Residue k := ⟨min (cap v) half, by grind⟩
  let Within (m : TermCode k c) := ∀ v, m v < half → ¬top v < m v
  refine ⟨fun m => if Within m ∧ m 0 < half then m 0 else 0, by first_order,
    fun m => ⟨by grind, ?_⟩⟩
  -- The representatives `τ` lie within the caps exactly if the test holds.
  let τ (v) := (BitVec.ofFin (m v)).toInt
  have sign (v) : if m v < half then τ v = (m v).1 else τ v < 0 := by
    grind [BitVec.toInt_eq_toNat_cond]
  have caps : (∀ v, τ v ≤ cap v) ↔ Within m := forall_congr' fun v => by grind [sign v]
  change Weight.read cap (term τ) = _
  by_cases first : m 0 < half
  · -- The term reads as `(-2) ^ (-m 0)` within the caps, and else as `0 = 1`.
    have same : τ 0 = (m 0).1 := by grind
    by_cases within : Within m <;> simp [first, same, caps, within, AddCircle.coe_period]
  · -- The power of `-1 / 2` is negative, so the coefficient is an integer.
    have negative : 0 ≤ -τ 0 := by grind
    simp [first, Weight.coe_neg_two_zpow_eq_zero negative, AddCircle.coe_period, -zpow_neg]

open Classical in
/-- **Weights that depend on a global sum, plus a quarter.** Each of `2 ^ k` nodes has data `x j`
and guesses `ω j`. In a few rounds it finds the verdict of a test `T` and a vector `t (ω j)` of
`c + 1` residues modulo `2 ^ (4 k + 2)`. Let `r ω` be the reading of `∑ j, t (ω j)` with the caps
`cap` (`TermCode.read`). Then `x ↦ ∑ ω, r ω + 1/4`, with the sum over the `ω` that pass `T` at all
nodes, is a local value with words of `w` bits (`IsLocalValue`). Some guess `ω₀` has the vector `0`;
it carries the quarter.

We need `k, c ≤ σ 0` and guesses of at most `σ 900` bits. The test reads `P` words, and by `words`
the `2 k + 1` more that are needed here are within the `σ 40` of a local value. By `fits` a word has
room for a verdict and a vector. By `halves` and `nodes` each node takes a share up to `σ 70` of the
power of `-1/2`. -/
theorem isLocalValue_read_add_quarter (short : size Ω ≤ σ 900) {T : (Node k → α × Ω) → _ → Prop}
    {t : Ω → TermCode k c} {P} (test : IsLocal ℓ σ 1000 w P fun z j => (T z j, t (z j).2))
    (words : P + 2 * k + 1 ≤ σ 40) (fits : size (Prop × TermCode k c) ≤ w)
    {ω₀} (zero : t ω₀ = 0) (hc : c ≤ σ 0)
    (halves : cap 0 ≤ 2 ^ k * σ 70) (nodes : σ 70 ≤ 2 ^ k) :
    IsLocalValue ℓ σ w fun x => ∑ ω with ∀ j, T (Function.prod x ω) j,
      TermCode.read cap (∑ j, t (ω j)) + (1 / 4 : ℝ) := by
  -- Guesses with the total `0` read as integers. So they may be dropped, and one of them, with `ω₀`
  -- at all nodes, may be used again with the exponent `q = 2`.
  have null : TermCode.read cap (0 : TermCode k c) = 0 := by
    simp [TermCode.read, AddCircle.coe_period]
  obtain ⟨power, finds, reads⟩ := TermCode.exists_read_eq (ℓ := ℓ) hk hc cap
  let q (m : TermCode k c) : Residue k :=
    if m = 0 then ⟨2, by grind [Nat.one_le_two_pow]⟩ else power m
  have easy : HasCircuitOfLevel ℓ σ 900 q := by first_order [finds]
  have bounded (m) : (q m).1 ≤ 2 ^ k * σ 70 := by
    grind [le_mul_of_one_le_of_le k.two_pow_pos (σ.two_le 70)]
  obtain ⟨n, share, small, takes, shares : ∀ m, ∑ j, (share (j, m)).1 = q m⟩ :=
    exists_sum_share_eq hk nodes easy bounded
  -- The nodes find the total `m` of the codes, give their verdicts and take their shares of `q m`.
  let W := Prop × TermCode k c
  have total : IsLocal ℓ σ 1000 w (P + 2 * k) fun z j => (T z j, ∑ i, t (z i).2) :=
    test.sum fits (by first_order)
  -- In one more round the node `j` reads only its guess `ω` and its own word `y 0`, which holds
  -- the old verdict and `m`.
  let step := fun (((j, _, ω), y) : (Node k × α × Ω) × (Fin 1 → W)) =>
    (if (y 0).2 = 0 then ω = ω₀ else (y 0).1, share (j, (y 0).2))
  have decides : HasCircuitOfLevel ℓ σ 1000 step := by first_order [takes]
  refine ⟨Ω, _, n, _, _, short, small, (total.round fits 0 decides).mono words, fun x => ?_⟩
  -- The new weight of a guess is the old one, plus a quarter for the guess that is used again.
  let m (ω : Node k → Ω) := ∑ j, t (ω j)
  let Accepted (ω) := ∀ j, if m ω = 0 then ω j = ω₀ else T (Function.prod x ω) j
  let weight (ω) : UnitAddCircle := (((-2) ^ (q (m ω)).1)⁻¹ : ℝ)
  have weight_eq (ω) : (if Accepted ω then weight ω else 0) =
      (if ∀ j, T (Function.prod x ω) j then (m ω).read cap else 0) +
        if ω = fun _ => ω₀ then ↑(1 / 4 : ℝ) else 0 := by
    by_cases vanishes : m ω = 0
    · norm_num [Accepted, weight, q, vanishes, null, funext_iff]
    · have other : ω ≠ fun _ => ω₀ := fun eq => vanishes (by simp [m, eq, zero])
      simp [Accepted, weight, q, vanishes, reads, other]
  calc _ = ∑ ω with Accepted ω, weight ω := by
        simp only [sum_filter, weight_eq, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte, m]
    -- The shares add up to the exponent.
    _ = (∑ ω with Accepted ω, ∏ j, ((-2) ^ (share (j, m ω)).1)⁻¹ : ℝ) := by
        simp only [weight, QuotientAddGroup.mk_sum, prod_inv_distrib, prod_pow_eq_pow_sum, shares]
    -- These are the verdicts and exponents that `step` finds.
    _ = _ := by simp [Accepted, m]

end PlaneNet
