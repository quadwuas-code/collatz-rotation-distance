import New.Seed.VertexModels.Defs
import New.Seed.VertexReduction.Weight
import Lib.Circuit.Code

/-!
# Disc models and vertex reduction

This file opens the folder `VertexReduction`, one half of step 1 (Seed). If every
functional induces a tree metric, products of partition functions over plane graphs can be
approximated modulo one by such products with far fewer vertices. The statement is
`ReducesVertices`, at the end of this file, and the main theorem is `eventually_reducesVertices_mul`
in `Main`. A *reduction step* cuts the graphs into bounded pieces (`Patches`), reads each piece as a
network (`PatchNetwork`), replaces it by the patch lemma (`DegreeReduction`, `PatchReplacement`) and
drops the tiny terms (`Truncation`); read in this order, after `Weight` (the ring of entries, read
modulo one).

*Why modulo one.* An entry is `(-2) ^ (-q)` times a Laurent monomial (`term`) whose exponents keep
accounts, and a value adds in `ℝ / ℤ` the coefficients at exponents within given *caps*
(`Weight.read`). The patch lemma is a congruence `μ f ≡ u + d` modulo `2 ^ b` for each multiple of
the count `f` of a piece, with `u` on few vertices and a small error `d`. Take `μ = 2 ^ (b - q)` and
divide by `2 ^ b`: the unknown multiple of `2 ^ b` becomes an integer and the error tiny, so
`f / 2 ^ q` is near `u / 2 ^ b` modulo one. Thus `4 * 5 ≡ 3 + 1` modulo `16` gives
`5 / 4 ≡ 3 / 16 + 1 / 16`.

*Many pieces.* Congruences modulo one cannot be multiplied: `5 / 2 ≡ 3 / 2 ≡ 1 / 2`, but
`15 / 4 ≢ 1 / 4`. So each count is first expanded exactly, `f = ∑ (-2) ^ j z j`, where a *digit*
`z j` is an integer and also a sum of dyadic multiples of counts on few vertices and of tiny
errors, as the congruences
for the places `j` and `j + 1` show (`IsPlanarCount.exists_digits`). Multiply out. A choice of one
digit for each piece gives `(-2) ^ (∑ j - ∑ q)` times an integer, which may be dropped if
`∑ j ≥ ∑ q`. With `5 = 1 + 4` and `3 = 1 - 2 + 4` the places `(0, 0)` and `(0, 1)` remain, and
`15 / 4 ≡ 1 / 4 - 2 / 4`. In what remains `∑ j - ∑ q` is bounded, so a product with many errors,
and so with many vertices, is tiny. An exponent, the *credit*, keeps this account: a piece adds
`j - q` to it and a fixed price for each *port* (a half-edge that leaves the piece), and its cap is
at least the price of all ports. `Weight` has a table of the exponents.
The base is `-2` as every integer is a sum of different powers of `-2`.

*Why this is absurd.* One step divides the number of vertices by any fixed `g` and multiplies the
*size*, the bit length of names of edges, by `16`. So `l` steps with `g = 16 ^ C` multiply the size
by `z = 16 ^ l` and divide the vertices by `z ^ C`, which removes any fixed polynomial overhead. An
evaluator of models has such an overhead only, and so two evaluators can be made to evaluate each
other's reductions. The folder `Diagonalization` carries this out.

## Glossary

* *weight*, *counter*, *term*, *cap*, *reading* (`Weight`): see the head of that file.
* *disc model* (`DiscModel`): a vertex model whose configurations are connected plane graphs of
  degree at most four, with the legs (open edges) on the rim in their order. Its *sites* are the
  possible vertices, and a configuration has one site for each vertex of its graph.
* *value with `V` sites* (`DiscModel.valueModOne`): a product of values of copies modulo one, with
  caps proportional to `V`. Products of more than `V` entries do not count, nor do some others.
* *patch*, *port* (`Patches`): a connected piece of bounded size; a dart that leaves it.
* *gain* (`Patches`): a power of two `G` such that a graph with `i` vertices has at most `8 i / G`
  ports besides its legs.
-/

open Finset Circuit
open Fintype (card)
open Matrix (vecCons)

namespace PlaneNet

/-- The constant string of length `n + 1` given by one bit. The data on edges are strings, and a leg
carries a single bit in this form. -/
def constantString {n : ℕ} : Bool ↪ Bits (n + 1) := ⟨fun b _ => b, fun _ _ eq => congrFun eq 0⟩

/-- A disc model of size `t`: a vertex model whose configurations are connected plane graphs of
degree at most four, with `e + 1` legs on the rim in their order. The entries are terms (`term`)
with `c + 2` exponents (`Exponent`). The first, `q`, is the power of `-1 / 2` in the coefficient.
With the second, the *credit* `χ`, it has `q + χ ≥ 2 t ^ 4`: a site is paid for by a small
coefficient or by credit, so that caps on both bound the number of sites in a product. The size is a
bit length: names of edges and exponents have `t` bits, while data have `t ^ 4 + 1` bits, room for
many names and exponent vectors. The numerals are room: a reduction step writes old names, data and
labels into the new data, and the growth from `t` to `16 t` makes space (`PatchReplacement` has the
budget). What matters is that data are polynomial in `t` and that a step costs a constant factor in
`t`. The number `c` counts the exponents besides `q, χ`. For example,
take `t ≥ 18`, two legs, and for each bit a site that puts it on both, with `(q, χ) = (1, 2 t ^ 4)`.
The value is this term, with the coefficient `-1 / 2`, on equal bits and `0` otherwise. In use the
first disc model, before any reduction step, is a circuit drawn on a planar grid. -/
structure DiscModel (e t c : ℕ) where
  /-- The names of the inner edges, those that are not legs. -/
  Name : Type
  [fintypeName : Fintype Name]
  /-- The sites and their letters. -/
  vertexModel : VertexModel (Fin (e + 1) ⊕ Name) (Bits (t ^ 4 + 1))
  /-- The exponents of the entry of a site. -/
  exponent : vertexModel.Site → Exponent (c + 2)
  /-- Exponents have at most `t` bits. -/
  abs_le (s i) : |exponent s i| ≤ (2 ^ t : ℕ)
  /-- A site costs at least `2 t ^ 4` factors `1 / 2`, less its credit, the second exponent. -/
  cost_le (s) : 2 * t ^ 4 ≤ exponent s 0 + exponent s 1
  /-- Nonempty families of sites whose inner darts pair up, with the leg `0` at most once, are
  discs. -/
  formsDiscs : FormsDiscs vertexModel.darts
  /-- A site has degree at most four. -/
  length_le (s) : (vertexModel.lettersAt s).length ≤ 4
  /-- There are at most `2 ^ t` legs and names together. -/
  card_edge : e + 1 + card Name ≤ 2 ^ t
  /-- There are so few sites that a datum has room for the numbers of four of them. -/
  card_site : card vertexModel.Site ≤ 2 ^ (t ^ 4 / 4)

attribute [instance] DiscModel.fintypeName

namespace DiscModel

variable {c e t : ℕ} (𝒟 : DiscModel e t c)

/-- The table of entries for the partition function: a site gets the term with its exponents. -/
noncomputable abbrev table (s : 𝒟.vertexModel.Site) : Weight (c + 2) := term (𝒟.exponent s)

open Classical in
/-- The configurations with the bits `x` on the legs: the sets of sites whose letters pair up. -/
noncomputable abbrev configurations (x : Bits (e + 1)) : Finset (Finset 𝒟.vertexModel.Site) :=
  {K | 𝒟.vertexModel.IsConfiguration (constantString ∘ x) K.1}

/-- The value of a disc model, a Laurent polynomial (`Weight`): the sum, over the configurations
with the bits `x` on the legs, of the product of the entries of their sites. -/
noncomputable abbrev value (x : Bits (e + 1)) :=
  𝒟.vertexModel.partitionFunction 𝒟.table (constantString ∘ x)

/-- In a product of entries the first two exponents add up to at least `2 t ^ 4` for each factor. -/
theorem mul_card_le_sum_exponent {J : Type} (K : Finset J) (site : J → 𝒟.vertexModel.Site) :
    2 * t ^ 4 * #K ≤ (∑ j ∈ K, 𝒟.exponent (site j)) 0 + (∑ j ∈ K, 𝒟.exponent (site j)) 1 := by
  grw [Finset.sum_apply, Finset.sum_apply, ← sum_add_distrib, ← 𝒟.cost_le]
  simp [mul_comm]

open Classical in
/-- The product of the values of copies of `𝒟` has one term for each family of configurations. -/
theorem prod_value {I : ℕ} (x : Fin I → Bits (e + 1)) :
    ∏ i, 𝒟.value (x i) = ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
      term (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
  simp only [VertexModel.partitionFunction, prod_univ_sum, prod_term, sum_sigma]

variable (t) in
/-- The caps that allow `V` sites: `t ^ 4 V` for the first two exponents, and `cap` for the
others. -/
abbrev caps (V : ℕ) (cap : Fin c → ℕ) : Fin (c + 2) → ℕ :=
  vecCons (t ^ 4 * V) (vecCons (t ^ 4 * V) cap)

/-- Within the caps that allow `V` sites, a product of entries has at most `V` factors. -/
theorem card_le_of_le_caps {J : Type} {K : Finset J} {site : J → 𝒟.vertexModel.Site} {V cap}
    (ht : 0 < t) (within : ∀ i, (∑ j ∈ K, 𝒟.exponent (site j)) i ≤ caps t V cap i) :
    #K ≤ V := by
  have costs : (2 * t ^ 4 * #K : ℤ) ≤ 2 * t ^ 4 * V := by
    grw [𝒟.mul_card_le_sum_exponent K site, within 0, within 1]
    simp [two_mul, add_mul]
  exact Int.ofNat_le.1 (le_of_mul_le_mul_left costs (by positivity))

/-- The *value with `V` sites*: the product of the values of `I` copies of `𝒟`, at the bits `x i` on
their legs, read modulo one (`Weight.read`). There are `c + 2` exponents, and a monomial counts if
none exceeds its cap: `t ^ 4 V` for `q` and for `χ`, and `cap` for the `c` others. So `V` is a
budget: graphs with more than `V` vertices in all do not count (`card_le_of_le_caps`), and smaller
ones count only within the caps. As a site is numbered by `t ^ 4 / 4` bits, the cap on `q` drops
little (`Truncation`). In the example at `DiscModel`, two copies at equal bits have two sites and
the exponents `(2, 4 t ^ 4)`; the product reads `1 / 4` for `V ≥ 4` and `0` for `V ≤ 3`. -/
noncomputable def valueModOne (cap : Fin c → ℕ) (V : ℕ) {I : ℕ} (x : Fin I → Bits (e + 1)) :
    UnitAddCircle :=
  Weight.read (caps t V cap) (∏ i, 𝒟.value (x i))

end DiscModel

/-- **Vertex reduction.** Disc models of size `t₀` can be replaced, modulo one and up to a small
error, by disc models of size `t` with `g` times fewer vertices. For every `V` there are `c < t` and
caps `cap` with the following property. Let `𝒟₀` have the size `t₀`, `e + 1` legs and only the two
exponents `q, χ` (so the empty family `![]` of further caps), take `I` copies, and let `V` exceed
four times the number `I (e + 1)` of all their legs. Then some `𝒟` of size `t`, with `c` exponents
besides `q, χ`, has for all bits `x` on the legs

`‖value of 𝒟 with V sites - value of 𝒟₀ with g V sites‖ ≤ 2 ^ (-V)`,

where the norm is the distance to the nearest integer (`DiscModel.valueModOne`).

The caps come before `𝒟₀`, so that one evaluator, fixed in advance, serves all models. The copies
will be the circuits of the processors (*nodes*) in `Diagonalization`, so `V ≥ 2 ^ (t ^ 4)`,
and one `𝒟` replaces all of them. It is not computed from `𝒟₀`, only shown to exist, so an evaluator
has to be given the table of its sites. The condition on `V` leaves room for the legs, which count
as ports in each step. It also makes the error so small that a sum over all bits on the legs stays
small (`NodeSurface`). The assumption on functionals gives `ReducesVertices (g ^ l) t (16 ^ l * t)`
for every `g ≥ 2`, all large `t` and all `l` (`reducesVertices_of_not_hasNonTreeFunctional`). For
some `g` this is false (`exists_not_reducesVertices`); the head of this file says why. -/
def ReducesVertices (g t₀ t : ℕ) : Prop :=
  -- For each number `V` of sites there are caps on `c` further exponents such that
  ∀ V : ℕ, ∃ c < t, ∃ cap : Fin c → ℕ,
    -- for `I` copies of a model with `e + 1` legs, less than `V / 4` legs in all,
    ∀ (I : ℕ) {e : ℕ} (𝒟₀ : DiscModel e t₀ 0), 4 * (I * (e + 1)) < V →
      -- some model has nearly the same value at all bits `x i` on the legs of the copies `i`.
      ∃ 𝒟 : DiscModel e t c, ∀ x : Fin I → Bits (e + 1),
        ‖𝒟.valueModOne cap V x - 𝒟₀.valueModOne ![] (g * V) x‖ ≤ (2 ^ V)⁻¹

end PlaneNet
