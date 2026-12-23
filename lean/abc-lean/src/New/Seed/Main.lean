import New.Seed.VertexReduction.Main
import New.Seed.Diagonalization.NoVertexReduction

/-!
# A functional that is not a tree metric

This file proves the theorem of step 1 (Seed), `hasNonTreeFunctional`. Let `𝓞 K` be the ring of
integers of a number field, with the house as norm. A tensor over `𝓞 K` has its *legs* (index
positions) at given points. A *functional* `F ≥ 0`
(`Tensor.Functional`) is, like the rank of matrices, multiplicative under Kronecker products and
monotone for asymptotic restriction `(S, x) ≼ B`. This relates a tensor with a proposed bound
`F S ≤ exp x` to a set `B` of such pairs. Roughly, linear forms of size `exp O(k)` vanish on a given
0-1 image of `Sᵏ` if they vanish on `exp o(k)` suitable images of products of `k` members of `B`
whose bounds add up to about `k x` or less. On the `m × m` identity matrix with legs at `p` and `q`
(a *wire*) `F` has the value `m ^ d p q` for a pseudometric `d`. The theorem: for some `F` on four
points `d 0 2 + d 1 3 > max (d 0 1 + d 2 3) (d 0 3 + d 1 2)`, which is impossible in a tree. The
rank across a cut of the points gives a tree with one edge. Step 2 (`New.Model.Geodesic.Main`)
magnifies a non-tree metric to a normed plane with `ν (t, 1) = 1 + t² + o(t²)`, and `t²` is the
exponent of the Gaussians of step 3. Later parts read only this theorem and the folder `Tensor`.

Suppose that no `F` does this. Then weighted counts of plane graphs can be done with fewer vertices,
and a count that evaluates such counts refutes this by Cantor's diagonal argument, as in the
hierarchy theorems of complexity theory. The number of vertices, each of degree at most four, plays
the running time, the number of bits on an edge plays the word length, and the table at a vertex is
free. The folders, in reading order:

1. `Tensor`: functionals, `≼`, and duality: if a monoid `U` of bounds implies (`≼`) some bound for
   each tensor, it implies each strict bound that holds for all functionals obeying `U`
   (`rel_of_forall_lt`).
2. `PlaneGraphs`, `VertexModels`: graphs glued from a stock of possible vertices (*sites*), with
   data on the edges and bits on the open edges (*legs* of the graph). The *value*
   (`partitionFunction`) is the sum over these graphs of the products of the entries of a table at
   their sites. From item 4 on it is a sum of products of powers of `-1/2`, read modulo one
   (`DiscModel.valueModOne`).
3. `Uncrossing`, the only use of the assumption. Take the four points as the corners of a square. By
   duality `n` wires on each diagonal lie below products of `k₀` wires on each of two opposite sides
   and `k₁` on the others, with `k₀ + k₁ ≤ n + r` for a small fraction `r` of `n` (`thinCycles`).
   Plain routing needs `2 n` and so doubles the edges at a corner, while `r` more are paid for by
   summing over their bits, so that no degree grows. As only small forms are tested, transference
   for lattices gives a congruence between counts modulo `2 ^ b`, up to an error far below `2 ^ b`.
   Division by `2 ^ b` is why values are taken modulo one. Put the vertices of a bounded graph in a
   row and remove all crossings. Then some two neighbours can always be merged, as the bits between
   them and the rest fit on one edge, and no more vertices than legs remain, except in the error
   terms (`eventually_isSumOfPlanarCounts`).
4. `VertexReduction`: a plane graph falls into bounded pieces with few edges between them
   (`card_cut_le` in `Lib.Combinatorics.SurfaceMap.Division`); redraw these. For a *disc model*
   (`DiscModel`), a stock of sites for plane graphs, one step divides the number of vertices by any
   fixed `g ≥ 2`, nearly keeps the value, and multiplies the *size* `t`, the bit length of names of
   edges, by `16`, if `t` is large and more than four vertices remain for each leg.
5. `Diagonalization` refutes this for some `g` (`exists_not_reducesVertices`). A circuit is a count
   on a grid (`isPlanarCount_of_hasCircuitOfLevel`), so a disc model. Take a circuit that evaluates
   a model given by its table of sites and adds `1/4`. Reduce it until it can evaluate the result,
   and feed it its own table: the value is near itself plus a shift, which is absurd modulo one. The
   table is too long for one circuit, so many copies (*nodes*) share it, and two reductions are
   needed; the head of `Diagonalization.NoVertexReduction` has the argument.

The namespace `PlaneNet` holds the graphs of items 2 to 5; they are not drawn in the normed plane of
step 2. Each kind has its own words for vertices and edges. A *dart* is half an edge, a *letter* a
dart with a datum, and a *leg* an open edge.

| object         | vertices                | edges, what they carry  | defined in                |
|----------------|-------------------------|-------------------------|---------------------------|
| network        | parties                 | chords: a bit           | `Uncrossing.Network`      |
| planar count   | vertices of one graph   | edges, strands: a datum | `Uncrossing.Grid`         |
| vertex model   | sites (possible ones)   | named edges: a datum    | `VertexModels.Defs`       |
| disc model     | sites of plane graphs   | a datum; legs: a bit    | `VertexReduction.Defs`    |
| graph, cut up  | patches (from clusters) | ports: darts that leave | `VertexReduction.Patches` |
| surface        | tiles, put at nodes     | a datum; legs: a bit    | `Diagonalization.Defs`    |
| ring of copies | nodes                   | words: strings of bits  | `Diagonalization.Defs`    |

From `VertexReduction` on, a *weight* is a Laurent polynomial (`VertexReduction.Weight`), not the
coefficient of a sample as in `Tensor`.
-/

namespace PlaneNet

open Tensor

variable {K : Type} [Field K] [NumberField K]

open Filter in
/-- **Vertex reduction.** Suppose that no functional over `𝓞 K` breaks the four-point condition
(`HasNonTreeFunctional`), and let `g ≥ 2`. Then `ReducesVertices (g ^ l) t (16 ^ l * t)` holds for
all large `t` and all `l`. That is, for each `V` there are caps on the further exponents of the
new model `𝒟` with this property. Take copies, with fewer than `V / 4` legs in all, of a disc model
`𝒟₀` of size `t` whose entries `(-2) ^ (-q) X₀ ^ q X₁ ^ χ` have only two exponents; each site costs
`q + χ ≥ 2 t ^ 4`, so that caps on `q` and `χ` bound the number of sites. There is a disc model
`𝒟` of size `16 ^ l * t` such that, for all bits on the legs, in `ℝ / ℤ`

`‖value of the copies of 𝒟 with V sites - value of those of 𝒟₀ with g ^ l V sites‖ ≤ 2 ^ (-V)`.

The numbers of sites are budgets: larger graphs do not count (`DiscModel.valueModOne`).
The size is the number of bits allowed for names of edges and for exponents; `DiscModel` has an
example with two legs. -/
theorem reducesVertices_of_not_hasNonTreeFunctional (h : ¬HasNonTreeFunctional K) {g : ℕ}
    (hg : 2 ≤ g) :
    ∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  -- One reduction step divides the number of sites by `g` and multiplies the size by `16`. Use
  -- induction on the number `l` of steps.
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_reducesVertices_mul h hg),
    eventually_gt_atTop 0] with t round pos l
  induction l with
  | zero =>
    rw [pow_zero, pow_zero, one_mul]
    exact fun V => ⟨0, pos, ![], fun I e 𝒟 _ => ⟨𝒟, fun x => by simp⟩⟩
  | succ l ih =>
    have wide : t ≤ 16 ^ l * t := Nat.le_mul_of_pos_left _ (by positivity)
    rw [pow_succ' 16, mul_assoc]
    exact round _ wide ih

variable (K) in
/-- **A functional that is not a tree metric** (step 1, Seed). Over the integers `𝓞 K` of a
number field there is a functional on four points `0, 1, 2, 3`, the corners of a square,
whose wire metric `d` breaks the four-point condition of trees: `d 0 2 + d 1 3` (the diagonals)
exceeds both `d 0 1 + d 2 3` and `d 0 3 + d 1 2` (the pairs of opposite sides). -/
theorem hasNonTreeFunctional : HasNonTreeFunctional K := by
  by_contra h
  obtain ⟨g, hg, not_shrinks⟩ := exists_not_reducesVertices
  exact not_shrinks (reducesVertices_of_not_hasNonTreeFunctional h hg)

end PlaneNet
