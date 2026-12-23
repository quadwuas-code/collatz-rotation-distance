import Lib.Convex.SecondOrder
import New.Model.Geodesic.ValuedPoints.AdelicLogBounds
import New.Model.Geodesic.ValuedPoints.ExactMetric
import New.Model.Geodesic.ValuedPoints.Weave

/-!
# Adelic log bounds do not shorten finitely many segments

This file is the main step towards Liouville's inequality (step 2). `F` is a functional over a ring
of integers `𝓞 K`. `U` is the set of adelic log bounds `(S, ∑ w i u i + λ h)` made from its values
(`AdelicLogBounds`). The inclusion `U ⊆ f.logBounds` says that `f S ≤ exp x` for all `(S, x) ∈ U`.
Main result (`isLong_adelicLogBounds`): let the distances of `F` come from a norm `ν` on the plane.
For finitely many segments, from `p b` to `q b = p b + v b` for `b : B`, one such `f` gives a total
length of at least `∑ (ν (v b) - c)`, with the loss `c = 2`. `ExactMetric` turns this into exact
distances; its compactness argument needs one `f` for each finite family. It defines `IsLong`, so it
is imported here.

Suppose not. A wire (`2 × 2` identity matrix) from `p` to `q` has the value `2 ^ f.dist p q`, so a
length `x` is the log bound `x log 2`. By duality (`rel_of_forall_lt`: a bound that is strict for
all `f` under `U` is implied by `U`), `U` implies the length `∑ (ν (v b) - c)` for the
product `d` of the wires along the segments. This is no contradiction yet. In passing from `U` to
the true bounds for `F`, a linear form `φ` is allowed a factor `‖φ‖ ^ λ`, its share in the product
formula (`isAsympRestriction_massCoeff_of_adelicLogBounds`), while `F` obeys only relations that
hold with every positive exponent (`≼`). A tensor power trick on `N`-tuples of points lowers `λ` to
`λ / N`. The first section has the argument and a worked case.
-/

open Finset Filter Function Real BigOperators NumberField
open Fintype (card)
open scoped Pointwise

namespace Tensor

open TensorClass AddSubmonoid

variable {K P A : Type} [Field K] [NumberField K] [Fintype A] {𝒱 : WeightedValuedPoints K}
  {C : Set (TensorClass (𝓞 K) P × ℝ)} {s : TensorClass (𝓞 K) P} {x δ : ℝ}

/-! ### The argument

A *word* is an `N`-tuple of points of the plane `P`, its *letters*. Give a tensor on `P ^ N` the sum
of the bounds for its `N` projections (`positionwiseLogBounds`), like the `ℓ¹` metric, and form
adelic log bounds from these (`wordBounds`). These are only proposed bounds; no functional on
`P ^ N` is claimed, so it does not matter that `Convexity` excludes `ℓ¹` metrics.

*One segment*, from `x` to `x'`, of length `L`. A *move* changes one letter `x` of a word to `x'`.
It has the bound `L - c`, as in the other projections both legs lie at one point, which costs
nothing (`sum_push_update_mem_wordBounds`). So `N` moves give the bound `N (L - c)` for the wire
from `x ⋯ x` to `x' ⋯ x'`. Pass to the values of `F` now, at the price of the exponent `λ`, once and
not `N` times. Over `𝓞 K` only the order of log bounds counts, so we may divide them all by `N`, and
the exponent becomes `λ / N` (`IsAsympRestriction.scale`). Project each product to a position where
its bound is at most the mean; the wire projects to that from `x` to `x'`
(`isAsympRestriction_of_mem_wordBounds`). As `N → ∞`, the values of `F` imply the length `L - c` for
a wire of length `L` (`Functional.le_exp_of_forall_mem_wordBounds`), which is absurd.

*Two segments*, from `x` to `x'` and from `y` to `y'`. Only the total length was assumed short, so
duality gives one bound, for the product `d` of both wires, and none for a single wire. On words `d`
is a move along each segment at the same position, with the same letters elsewhere. So the path for
each segment must run through words with ends of the other, at little cost. Take points
`s`, `t` such that the way from `s` to `t` along the first segment, or through any of the four ends,
is longer than `D = dist s t` by at most `η`; likewise `s'`, `t'`, `D'`. They exist: the norm is
differentiable at some `u` near `x' - x`, so it is nearly affine around `± M u` for large `M`, and
all ends lie nearly between these points (`Seminorm.exists_nearly_straight_paths`). A *jump* `⇒` is
one wire between two words. For `N = 3`:

    s  s  s   ⇒  x  y' x  →  x' y' x  →  x' y' x'  ⇒  t  t  t
    s' s' s'  ⇒  x' y  y  →  x' y' y  →  x' y' y'  ⇒  t' t' t'

The last moves of both paths are at the third position, beside `x' y'`: one copy of `d`. `Weave`
gives equally many paths for both segments, with `N / 2` moves on average, such that all moves pair
up to copies of `d` (*weaving*). At each position a path has the length `D + η` at most, less `c`
for a move, and each jump adds `λ`. So a pair of paths has on average the bound
`N (D + D' + 2 η) - N c + 4 λ`, which is at most `N (D + D' + 2 η - 1)` for `c = 2` and
`N ≥ 4 λ`. Divide by `N` and project as before: `D + D' ≤ D + D' + 2 η - 1`, which is absurd for
small `η` (`Functional.sum_dist_le_sum_sub_one`).

### Log bounds on words

A word is a point of `P ^ A`, so `N = #A`. For sets of given bounds for tensors on `P`, `C + C'` is
the set of products of a member of `C` and one of `C'`, and `0` is the set that holds only the
scalar `1` with the bound `0`. `IsAsympRestriction δ` is the relation `≼` with the exponent `δ` in
place of zero. -/

/-- Upper bounds for the log values of tensors on a power `P ^ A`, in analogy with the `ℓ¹` product
of metrics. Project the tensor to `P` by each coordinate `a` (`TensorClass.push`), take a bound `x
a` for the projection that follows (`≼`) from the set `D a` of given bounds, and add the `x a`. A
wire from `(p, q)` to `(p', q')` gets the sum of the bounds for the wires from `p` to `p'` and from
`q` to `q'`. -/
def positionwiseLogBounds (D : A → Set (TensorClass (𝓞 K) P × ℝ)) :
    Set (TensorClass (𝓞 K) (A → P) × ℝ) :=
  {q | ∃ x : A → ℝ, (∀ a, (.push (· a) q.1, x a) ≼ D a) ∧ ∑ a, x a = q.2}

/-- Coordinatewise bounds add up under the Kronecker product. -/
theorem positionwiseLogBounds_add_subset {D D' : A → Set (TensorClass (𝓞 K) P × ℝ)} :
    positionwiseLogBounds D + positionwiseLogBounds D' ⊆ positionwiseLogBounds (D + D') := by
  rintro _ ⟨_, ⟨x, costs, eq⟩, _, ⟨x', costs', eq'⟩, rfl⟩
  exact ⟨x + x', fun a => by simpa using (costs a).add (costs' a),
    by simp [sum_add_distrib, eq, eq']⟩

variable (𝒱 P A) in
/-- The triples `(S, x, D)` of a tensor `S` on `P ^ A`, a log bound `x` and sets `D a` of given
bounds on `P`, such that the bound `x` for `S` follows from adelic log bounds made from
coordinatewise bounds under `D` (`positionwiseLogBounds`). In a product the sets are multiplied too.
For words of two letters, take a wire from `p` to `p'` whose bound comes from `C`. The wire from
`(p, q)` to `(p', q)` has `D = (C, 0)`, and its product with the wire from `(q, p)` to `(q, p')` has
`D = (C, C)`. The sets are recorded because the relation `≼` asks for one finite set of alternatives
at all exponents, while a smaller exponent needs longer words. So the set that serves a coordinate
must not grow with `A`. -/
noncomputable def wordBounds :
    AddSubmonoid (TensorClass (𝓞 K) (A → P) × ℝ × (A → Set (TensorClass (𝓞 K) P × ℝ))) where
  carrier := {(S, x, D) | (S, x) ≼ 𝒱.adelicLogBounds (positionwiseLogBounds D)}
  zero_mem' := isAsympRestriction_of_mem
    (𝒱.zero_mem_adelicLogBounds ⟨0, fun _ => isAsympRestriction_of_mem (by simp), by simp⟩)
  add_mem' := fun {_ _} hp hq => (IsAsympRestriction.add hp hq).mono <| Set.add_subset_iff.2
    fun _ hu _ hv => 𝒱.add_mem_adelicLogBounds hu hv positionwiseLogBounds_add_subset

open MeasureTheory ProbabilityTheory in
/-- **The tensor power trick** divides the error term `λ` of the product formula (`massCoeff`) by
the length `#A` of the words. Let the diagonal copy of `s` in `P ^ A` have the log bound `#A x`,
with the set `C` of given bounds in each coordinate (`wordBounds`). Then `C` approximates `(s, x)`
with any exponent `δ ≥ λ / #A`: each product is projected to a coordinate where its bound is at most
the mean. -/
theorem isAsympRestriction_of_mem_wordBounds [Nonempty A]
    (h : (.push (const A) s, card A * x, const A C) ∈ wordBounds P A 𝒱)
    (small : 𝒱.massCoeff ≤ card A * δ) : IsAsympRestriction δ {(s, x)} C := by
  -- It suffices to approximate by pairs that lie below `C`.
  suffices below : IsAsympRestriction δ {(s, x)} {r | r ≼ C} from below.trans fun _ => id
  -- Pass from the valued points to `𝓞 K`. Divide all log bounds by `#A`, and so the exponent. Sums
  -- over the positions become means.
  let t := (card A : ℝ)⁻¹
  have exponent : t * 𝒱.massCoeff ≤ δ := (inv_mul_le_iff₀ (by positivity)).2 small
  have scaled : IsAsympRestriction δ {(.push (const A) s, x)}
      (scaleLogBound (𝓞 K) _ t '' positionwiseLogBounds (const A C)) := by
    simpa [t] using (𝒱.isAsympRestriction_massCoeff_of_adelicLogBounds h).scale
      (by positivity) exponent
  -- Draw the position uniformly. The outcomes are the projections with their bounds `y a`.
  let : MeasurableSpace A := ⊤
  refine scaled.of_outcomes (uniformOn .univ) (ev := fun a => (· a)) (fun _ => rfl) ?_
  rintro _ ⟨q, ⟨y, costs, eq⟩, rfl⟩
  have mean : ∫ a, y a ∂uniformOn .univ = t * q.2 := by
    simp [integral_fintype, measureReal_def, uniformOn_univ, ← eq, mul_sum, t]
  exact ⟨y, .of_finite, mean, costs, Set.toFinite _⟩

/-- **Bounds on all long words are true bounds.** Let `C` be a finite set of bounds that `F` obeys.
For all words of `#A ≥ c` letters let the diagonal copy in `P ^ A` of some power `T • s`, `T > 0`,
have the log bound `#A T x`, with the set `T • C` in each coordinate. Then `F s ≤ exp x`. -/
theorem Functional.le_exp_of_forall_mem_wordBounds (F : Functional (𝓞 K) P) (hC : C.Finite)
    (valued : C ⊆ F.logBounds) (c : ℝ)
    (h : ∀ (A : Type) [Fintype A], c ≤ card A → ∃ T > (0 : ℕ),
      (.push (const A) (T • s), card A * (T • x), const A (T • C)) ∈ wordBounds P A 𝒱) :
    F s ≤ exp x := by
  suffices rel : (s, x) ≼ insert 0 C from
    (F.isAsympMonotone.le_exp rel (Set.insert_subset (zero_mem _) valued) :)
  -- Fix an exponent `δ`, and take words of at least `λ / δ` letters.
  refine .of_forall_pos (hC.insert 0) fun δ hδ => ?_
  obtain ⟨n, large⟩ := exists_nat_ge (max (𝒱.massCoeff / δ) c)
  let A := Fin (n + 1)
  obtain ⟨small, long⟩ : 𝒱.massCoeff ≤ card A * δ ∧ c ≤ card A := by
    simpa only [max_le_iff, div_le_iff₀ hδ] using large.trans (by simp [A])
  -- The number `T` depends on `δ`, so take the root to get back to `C`.
  obtain ⟨T, pos, power⟩ := h A long
  exact .of_nsmul_of_finite (isAsympRestriction_of_mem_wordBounds power small) pos hC

/-- Let the bound `x` for a tensor `s` on `P` follow from the adelic log bounds under `C`. For each
position `a` copy `s` to `P ^ A`, sending `p` to the word `u` with the letter `p` at `a`. The
Kronecker product (`∑`) of the copies has the bound `#A x`, with the set `C` in each coordinate. -/
theorem sum_push_update_mem_wordBounds [DecidableEq A] (cheap : (s, x) ≼ 𝒱.adelicLogBounds C) (u) :
    (∑ a, .push (update u a) s, card A * x, const A C) ∈ wordBounds P A 𝒱 := by
  -- The copy at `a` needs `C` at this position only.
  have moved (a q) (hq : q ∈ C) :
      (.push (update u a) q.1, q.2) ∈ positionwiseLogBounds (Pi.single a C) := by
    refine ⟨Pi.single a q.2, fun a' => ?_, by simp⟩
    obtain rfl | ne := eq_or_ne a' a
    · -- Here the projection is `q` itself.
      simpa [push_push, comp_def, ← Function.id_def] using isAsympRestriction_of_mem hq
    · -- Elsewhere all legs lie at one point.
      simpa [push_push, comp_def, ne] using! push_const_isAsympRestriction_scalar_one ..
  have copy (a) : (.push (update u a) s, x, Pi.single a C) ∈ wordBounds P A 𝒱 :=
    isAsympRestriction_push cheap fun _ priced => 𝒱.push_mem_adelicLogBounds priced (moved a)
  simpa [← prod_mk_sum, univ_sum_single fun _ => C] using! sum_mem fun a (_ : a ∈ univ) => copy a

/-- Let a tensor `S` on `P ^ A` have mass at most `exp h`, and let `C` give the bound `y a` to its
projection by the coordinate `a`. Then `S` has the bound `∑ y a + λ h`, where `λ` is the error term
of the product formula (`massCoeff`). -/
theorem mem_wordBounds_of_forall_mem {S : TensorClass (𝓞 K) (A → P)} {h} {y : A → ℝ}
    (mass_le : S.mass ≤ exp h) (shown : ∀ a, (.push (· a) S, y a) ∈ C) :
    (S, ∑ a, y a + 𝒱.massCoeff * h, const A C) ∈ wordBounds P A 𝒱 :=
  isAsympRestriction_of_mem (𝒱.add_massCoeff_mul_mem_adelicLogBounds
    ⟨y, (isAsympRestriction_of_mem <| shown ·), rfl⟩ mass_le)

/-! ### Weaving

Take segments from `p b` to `q b` and far points `start b`, `stop b`, for `b : B`. The way from
`start b` to `stop b` has a length of at most `ℓ b` if it passes through an end of any segment
(`through`) or along the segment `b` (`along`). -/

section Weaving

variable (F : Functional (𝓞 K) P) {B : Type} [Fintype B] {p q start stop : B → P}
  {ℓ : B → ℝ}
  (through : ∀ b, ∀ x ∈ Set.range p ∪ .range q, F.dist (start b) x + F.dist x (stop b) ≤ ℓ b)
  (along : ∀ b, F.dist (start b) (p b) + F.dist (p b) (q b) + F.dist (q b) (stop b) ≤ ℓ b)
include through along

/-- **Pairs of wires from the far points.** A wire is the `2 × 2` identity matrix with its two
factors at two points; `F` gives it the value `2 ^ d` for their distance `d`. Let `ℓ b` bound the
length of the polygonal paths from the point `start b` to `stop b` through one end of any segment,
or through both ends `p b`, `q b` of the segment `b`. Fix a segment `c` and an end `x` of some
segment. For `b ≠ c` take the wires from `start b` to `x` and from `x` to `stop b`, and for `b = c`
those from `start c` to `p c` and from `q c` to `stop c`. Their product has a value of at most
`2 ^ y`, where `y` is `∑ ℓ b` less the length of `c`. So these log bounds (product, `y log 2`), for
all `c` and `x`, lie in one finite set `C` of bounds that `F` obeys. -/
theorem Functional.exists_finite_logBounds_wires [DecidableEq B] :
    let bound (c x) := (∑ b, (wire (𝓞 K) (start b) (if c = b then p b else x) +
      wire (𝓞 K) (if c = b then q b else x) (stop b)), (∑ b, ℓ b - F.dist (p c) (q c)) * log 2)
    ∃ C ⊆ ↑F.logBounds, Set.Finite C ∧ ∀ c, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ C := by
  -- Take for `C` the set of these pairs.
  intro bound
  suffices valid : ∀ c ∈ Set.univ, ∀ x ∈ Set.range p ∪ .range q, bound c x ∈ F.logBounds from
    ⟨_, Set.image2_subset_iff.2 valid, .image2 bound Set.finite_univ (Set.toFinite _),
      fun _ _ => Set.mem_image2_of_mem trivial⟩
  intro c _ x hx
  have pair (b) : F.dist (start b) (if c = b then p b else x) +
      F.dist (if c = b then q b else x) (stop b) ≤
        ℓ b - if c = b then F.dist (p b) (q b) else 0 := by
    split_ifs
    · linarith [along b]
    · linarith [through b x hx]
  -- The value of a product of wires is `exp (log 2 * total length)`. Add up the bounds for the
  -- pairs.
  simpa [bound, ← exp_add, ← exp_sum, ← add_mul, ← sum_mul, log_pos] using
    sum_le_sum fun b (_ : b ∈ univ) => pair b

open Weave Arrangement

variable
  (cheap : (∑ b, wire (𝓞 K) (p b) (q b),
    (∑ b, F.dist (p b) (q b) - 2 * card B) * log 2) ≼ F.adelicLogBounds 𝒱)
include cheap

/-- **The bound for one arrangement.** Take segments from `p b` to `q b`, of total length `Λ`, and
let `ℓ b` bound the paths from `start b` to `stop b` through an end of any segment or along the
segment `b`. Words are points of `P ^ A`, with `N = #A` positions, and a length `d` is the log bound
`d log 2`. An `Arrangement` `ω` assigns a segment (colour) to each position, and gives a word of
ends of segments and, for each `b`, a path of words. `jumps` is the product over `b` of the wires
from the constant word `start b` to the first word of this path, and from its last word to `stop b`.
`moves` is the product of copies of the wires along all segments, one at each position of the word.
Let adelic log bounds give the wires along the segments the length `Λ - 2 #B` (`cheap`), and let
`N ≥ 2 #B λ` for the error term `λ = 𝒱.massCoeff` of the product formula. Then the product of
`moves` and the `#B`-th power of `jumps` has the length `N #B (∑ ℓ b - 1) + surplus`, by adelic log
bounds made from coordinatewise bounds (`wordBounds`). Here `surplus` is `N Λ` less `#B` times the
sum over the positions of the lengths of their colours; it cancels in the product over all `ω`
(`sum_dist_le_sum_sub_one`). One finite set `D` of bounds that `F` obeys serves all positions, `A`
and `ω`. -/
theorem Functional.exists_finite_jumps_add_moves_mem [DecidableEq B] :
    ∃ D ⊆ ↑F.logBounds, Set.Finite D ∧
    ∀ (A : Type) [Fintype A] [DecidableEq A], 2 * card B * 𝒱.massCoeff ≤ card A →
      ∀ ω : Arrangement A B,
      let jumps := ∑ b, (wire (𝓞 K) (const A (start b)) (ω.pathEnd p q b (p b)) +
        wire (𝓞 K) (ω.pathEnd p q b (q b)) (const A (stop b)))
      let moves := ∑ a, .push (update (ω.word p q) a) (∑ b, wire (𝓞 K) (p b) (q b))
      let len (b) := F.dist (p b) (q b)
      let surplus := card A * ∑ b, len b - card B * ∑ a, len (ω.colour a)
      (card B • jumps + moves, (card A * (card B * (∑ b, ℓ b - 1)) + surplus) * log 2, const A D) ∈
        wordBounds P A 𝒱 := by
  -- A position shows `#B` members of a finite set `C` for the jumps, and one of `goods` for the
  -- moves.
  obtain ⟨goods, valued, finite, enough⟩ := 𝒱.exists_finite_of_isAsympRestriction cheap
  obtain ⟨C, short, hC, shown⟩ := F.exists_finite_logBounds_wires through along
  refine ⟨card B • C + goods, add_subset (nsmul_subset short) valued, (hC.nsmul _).add finite, ?_⟩
  intro A _ _ large ω jumps moves len surplus
  set L := ∑ b, ℓ b
  -- The bound `x` for the jumps is the sum of the bounds in `C` over the positions, plus `λ` times
  -- the log mass of `2 #B` wires.
  let x := ∑ a, (L - len (ω.colour a)) * log 2 + 𝒱.massCoeff * ∑ _ : B, (log 2 + log 2)
  have jumped : (jumps, x, const A C) ∈ wordBounds P A 𝒱 := by
    refine mem_wordBounds_of_forall_mem ?mass fun a => ?projection
    case mass => exact mass_sum_le_exp fun _ => mass_add_le_exp (mass_wire_le ..) (mass_wire_le ..)
    -- The position `a` shows the pairs of wires for its colour and its letter, an end of a segment.
    have ends : ω.word p q a ∈ Set.range p ∪ .range q := by
      unfold word
      split_ifs <;> simp
    simpa [jumps, pathEnd] using shown (ω.colour a) _ ends
  -- Each of the `N` moves has the bound of `cheap`.
  let y := card A * ((∑ b, len b - 2 * card B) * log 2)
  have moved : (moves, y, const A goods) ∈ wordBounds P A 𝒱 :=
    sum_push_update_mem_wordBounds enough _
  -- In the product the bounds add up. Of the saving `2 #B N` one half pays for the mass of the
  -- jumps.
  have both : (card B • jumps + moves, card B • x + y, const A (card B • C + goods)) ∈
      wordBounds P A 𝒱 := (add_mem (nsmul_mem jumped (card B)) moved :)
  refine isAsympRestriction_mono both le_rfl ?_
  calc card B • x + y
    _ = (card B * (card A * (L - 2) + 2 * card B * 𝒱.massCoeff) + surplus) * log 2 := by
        -- Expand the sum over the positions.
        simp [x, y, surplus, ← sum_mul]
        ring
    _ ≤ (card B * (card A * (L - 2) + card A) + surplus) * log 2 := by gcongr
    _ = _ := by ring

/-- **Cheap segments force detours.** Let the segments from `p b` to `q b`, at least one, have the
total length `Λ`, so that `F` gives the product of their wires (`2 × 2` identity matrices) the value
`2 ^ Λ`.
Suppose that the right sides of Liouville's inequality for `F` (`adelicLogBounds`) imply the smaller
bound `2 ^ (Λ - 2 #B)` for it (`cheap`). Let `ℓ b` bound the length of the polygonal paths from
`start b` to `stop b` through one end of any segment, or through `p b` and `q b`. Then the distances
from `start b` to `stop b` add up to at most `∑ ℓ b - 1`, so these paths are not all nearly
straight. The first section has a worked case. -/
theorem Functional.sum_dist_le_sum_sub_one [Nonempty B] :
    ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
  -- We show this length for the wires between the far points, whose value is `2` to the sum of the
  -- distances.
  classical
  suffices woven : F (card B • ∑ b, wire (𝓞 K) (start b) (stop b)) ≤
      exp (card B * (∑ b, ℓ b - 1) * log 2) by
    simpa [← exp_sum, ← exp_nat_mul, ← sum_mul, log_pos, mul_assoc, Fintype.card_pos] using woven
  -- On long words we need this bound for the diagonal copy of a power. Multiply the jumps and moves
  -- of all arrangements.
  obtain ⟨D, bounds, hD, each⟩ := F.exists_finite_jumps_add_moves_mem through along cheap
  refine F.le_exp_of_forall_mem_wordBounds (𝒱 := 𝒱) hD bounds (2 * card B * 𝒱.massCoeff)
    fun A _ large => ?_
  let Ω := Arrangement A B
  have product := sum_mem fun (ω : Ω) (_ : ω ∈ univ) => each A large ω
  -- The product has the sum of the bounds, and the set `#Ω • D` at each position. Compare its wires
  -- and its bound with those required.
  simp only [← prod_mk_sum, sum_const] at product
  refine ⟨card Ω, Fintype.card_pos, isAsympRestriction_mono product ?joined (le_of_eq ?balanced)⟩
  case joined =>
    -- The paths join the constant words, by weaving for the triangle inequality of wires.
    rw [sum_add_distrib, ← smul_sum]
    simpa [smul_comm (card Ω)] using card_nsmul_sum_le_sum_jumps_add_moves p q
      (wire_le_add_wire (𝓞 K)) (fun b => const A (start b)) fun b => const A (stop b)
  case balanced =>
    -- All colours occur equally often, so the surplus has the mean zero.
    let len (b) := F.dist (p b) (q b)
    have colours : card B * ∑ ω : Ω, ∑ a, len (ω.colour a) = card Ω * (card A * ∑ b, len b) := by
      simpa using card_nsmul_sum_colour (A := A) len
    simp [← sum_mul, sum_add_distrib, ← mul_sum, len, colours]
    ring

end Weaving

/-! ### Segments in the plane -/

namespace GeodesicFunctional

variable {F : GeodesicFunctional (𝓞 K)}

/-- Translation keeps the adelic log bounds made from the values of `F`, as `F` is invariant under
translation. -/
theorem push_add_mem_adelicLogBounds (q) (hq : q ∈ F.adelicLogBounds 𝒱) (a) :
    (.push (· + a) q.1, q.2) ∈ F.adelicLogBounds 𝒱 :=
  𝒱.push_mem_adelicLogBounds hq fun z hz => by simpa [F.comap_add_const] using hz

/-- The adelic log bounds made from the values of `F` bound lengths up to the excess `λ`, as a wire
has mass two and distances are binary logarithms. -/
theorem wire_mem_adelicLogBounds (v) :
    Functional.lengthBound (𝓞 K) (F.norm v + 𝒱.massCoeff) v ∈ F.adelicLogBounds 𝒱 := by
  rw [Functional.lengthBound, add_mul]
  exact 𝒱.add_massCoeff_mul_mem_adelicLogBounds (by simp [F.dist_eq_norm_sub]) (mass_wire_le ..)

/-- **Finitely many segments stay long.** For finitely many segments, from `p b` to `p b + v b`,
some functional obeys the right sides of Liouville's inequality for `F` at the weighted valued
points `𝒱` (`adelicLogBounds`), and gives the segments a total length of at least
`∑ (F.norm (v b) - 2)`: the loss is `2` (`IsLong`). -/
theorem isLong_adelicLogBounds :
    Functional.IsLong (O := 𝓞 K) F.norm (F.adelicLogBounds 𝒱) 2 := by
  intro B _ p v
  wlog nonempty : Nonempty B generalizing B p v
  · -- Without segments both sums are empty. Take the functional for a family of one segment.
    obtain ⟨f, hf, -⟩ := this Unit 0 0 inferInstance
    have : IsEmpty B := not_nonempty_iff.1 nonempty
    exact ⟨f, hf, by simp⟩
  -- The adelic log bounds form a monoid `U`, invariant under translation. Suppose that all
  -- functionals under `U` give a smaller length.
  by_contra! contra
  let q := p + v
  let U := F.adelicLogBounds 𝒱
  let L := ∑ b, F.dist (p b) (q b) - 2 * card B
  have short (f : Functional (𝓞 K) Plane) (below : U ≤ f.logBounds) :
      ∑ b, f.dist (p b) (q b) < L := by
    simpa [L, q, F.dist_eq_norm_sub, mul_comm] using
      contra f fun c y hy => below (push_add_mem_adelicLogBounds y hy c)
  -- Each tensor `a` has a bound in `U`, namely `log (F a) + λ log (mass a)`. So duality applies,
  -- and `U` implies this length for the product of the wires.
  have bounded (a) : ∃ x, (a, x) ≼ U := ⟨_, isAsympRestriction_of_mem
    (𝒱.add_massCoeff_mul_mem_adelicLogBounds (le_exp_log (F a) :) (le_exp_log a.mass))⟩
  have cheap : (∑ b, wire (𝓞 K) (p b) (q b), L * log 2) ≼ U := by
    refine rel_of_forall_lt bounded fun f below => ?_
    show f (∑ b, wire (𝓞 K) (p b) (q b)) < exp (L * log 2)
    simpa [← exp_sum, ← sum_mul, log_pos] using short f below
  -- Far out in the directions of the segment `b` lie `start b` and `stop b`. The segment and the
  -- ends of all segments are on the way between them, up to `η`.
  obtain ⟨η, pos, small⟩ : ∃ η > (0 : ℝ), card B * η < 1 :=
    exists_pos_mul_lt one_pos _
  have far (b) : ∃ s t, ∀ x ∈ Set.range p ∪ .range q,
      F.dist s x + F.dist x (x + v b) + F.dist (x + v b) t ≤ F.dist s t + η := by
    simpa only [F.dist_eq_norm_sub, add_sub_cancel_left] using
      F.norm.exists_nearly_straight_paths (v b) (Set.toFinite _) pos
  choose start stop straight using far
  -- So `ℓ b` bounds the lengths of the paths through an end `x`, and along the segment `b`.
  let ℓ (b) := F.dist (start b) (stop b) + η
  have woven : ∑ b, F.dist (start b) (stop b) ≤ ∑ b, ℓ b - 1 := by
    refine F.sum_dist_le_sum_sub_one (fun b x hx => ?through) (fun b => ?along) cheap
    case through =>
      -- Go on from `x` by way of `x + v b`.
      grw [F.dist_triangle x (x + v b) (stop b), ← add_assoc, straight b x hx]
    case along => exact straight b (p b) (.inl ⟨b, rfl⟩)
  -- The distances cancel.
  have large : 1 ≤ card B * η := by simpa [ℓ, sum_add_distrib, add_sub_assoc] using woven
  exact small.not_ge large

end GeodesicFunctional

end Tensor
