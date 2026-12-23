import New.Model.Geodesic.Compactness
import Lib.AsymptoticSpectrum.Tensor.RealPowers

/-!
# Extension of scalars to a valued point

The folder `ValuedPoints` is the arithmetic half of step 2. Liouville's argument shows that an
algebraic integer vanishes if it is small at several places and has bounded conjugates. For tensors
over a ring of integers `O`, bounds for a functional `F` imply bounds at each of finitely many
places (this file), which the product formula combines into global numbers (`AdelicLogBounds`). Let
the distances of `F` come from a norm on the plane. For
`n` segments, some functional that obeys these gives a total length of at least that for `F` minus
a constant times `n` (`Segments`), and then one has exactly the distances of `F`
(`IsLong.exists_dist_eq` in `ExactMetric`). Read this file, `AdelicLogBounds`, `ExactMetric` (which
says what is asked of segments, `IsLong`, and why), `Weave` (a count on words) and `Segments`.

A valued point `v` (`ValuedPoint`; not a position of a leg) stands for a finite place: an absolute
value `≤ 1` on an `O`-algebra `O'`, which on `O` may be `exp (-t ord_𝔭)` or trivial. It has a valued
ring `v.Ω ⊇ O'` on which all positive reals are values; step 3 uses this to give rows and columns
real weights. Tensors extend to `v.Ω` (`TensorClass.map`). The main definition is
`ValuedPoint.localLogBounds`: a set `B` of pairs `(b, y)`, read as `b / exp y`, *implies the bound*
`u` for `a` at `v` if `(a, u) ≼ B` holds over `v.Ω`. For `O = ℤ` and the `ℓ`-adic absolute value,
the pair `(b, y)` implies the bound `y - k log ℓ` for the tensor `ℓ ^ k b`. Main result
(`exists_images_val_le`): such a comparison involves only extensions of arrays over `O`. So it
bounds the values in `O` of linear forms at `v`, to which `AdelicLogBounds` applies the product
formula.
-/

open Finset Filter Real

namespace Tensor

open TensorClass

variable {O O' V W A : Type} [CommRing O] [CommRing O'] [Algebra O O'] {v : ValuedPoint O'}
  [Fintype A] {g : V → W} {τ : Partitions W A}

namespace ValuedPoint

/-! ### Implied bounds at a valued point

A pair `(a, x)` of a tensor class and a real number, its log bound, stands for the proposed bound
`log (F a) ≤ x`. An *image* of `a` is the array obtained by applying a 0-1 matrix to each leg, such
as `L M R` for a matrix `M` and 0-1 matrices `L`, `R` (`TensorClass.images`). -/

variable (v) in
/-- Extension of scalars to the ring of the valued point, on pairs of a tensor class and a log
bound, which is unchanged. -/
noncomputable abbrev boundBaseChange : TensorClass O V × ℝ →+ TensorClass v.Ω V × ℝ :=
  (TensorClass.map (algebraMap O v.Ω)).prodMap (.id ℝ)

variable {p : TensorClass O V × ℝ} {B : Set (TensorClass O V × ℝ)}

variable (v B) in
/-- The pairs `p = (a, x)` such that the given bounds `B` *imply the bound* `x` for `a` at the
valued point: after extension of scalars, `p ≼ B` holds over its ring (the relation
`IsAsympRestriction` for one pair). Roughly, each image `S` of `a ^ k` has
`|φ S| exp (-k x) ≤ exp o(k) * max |φ R| exp (-y)` for all linear forms `φ`, over few images `R` of
products of `k` members of `B` with total log bounds `y`. The scalar `1` with the bound `0` implies
the bound `log |z|_v` for a scalar `z` with `|z|_v ≠ 0`. The laws of `≼` (products, moving legs,
finiteness) apply to it. This is the local condition in `WeightedValuedPoints.adelicLogBounds`. -/
def localLogBounds : Set (TensorClass O V × ℝ) := {p | v.boundBaseChange p ≼ v.boundBaseChange '' B}

/-- Each given bound is implied at the valued point. -/
theorem subset_localLogBounds : B ⊆ v.localLogBounds B :=
  fun _ h => isAsympRestriction_of_mem ⟨_, h, rfl⟩

/-- An implied bound persists for smaller classes, as the order of classes persists after extension
of scalars. -/
theorem mem_localLogBounds_of_le {a b x} (hb : (b, x) ∈ v.localLogBounds B) (le : a ≤ b) :
    (a, x) ∈ v.localLogBounds B :=
  isAsympRestriction_mono hb (map_mono le) le_rfl

open scoped Pointwise in
/-- Implied bounds add up under the Kronecker product, as extension of scalars is multiplicative. -/
theorem add_mem_localLogBounds {q B' C} (hp : p ∈ v.localLogBounds B) (hq : q ∈ v.localLogBounds B')
    (subset : B + B' ⊆ C) : p + q ∈ v.localLogBounds C := by
  have product := IsAsympRestriction.add hp hq
  rw [← map_add, ← Set.image_add] at product
  exact product.mono (Set.image_mono subset)

/-- **Descent to `O`.** Let `p = (a, x)` lie in the hull of `B` after extension of scalars
(`ImagesInHull`). Merge the legs along `g`, and let `S` be the array over `O` that some 0-1 matrices
with rows indexed by `τ` make from `a` (an image). Then there are pairs `q j = (b j, y j)` and
arrays `R j` over `O`, indexed by a finite type `J`, with the four properties of `ImagesInHull`:
* there are at most `exp e` of them;
* each `q j` is a member of `B`;
* each `R j` is an image of `b j`, for the same `g` and `τ`;
* they bound the values of linear forms `φ`, here at the valued point: if `φ (R j) = 0` whenever
  `y j ≤ t`, then `|φ S|_v ≤ exp (x + e - t)`. The exponent `δ` plays no role, since the seminorm
  of `v.Ω` is zero. -/
theorem exists_images_val_le {δ e : ℝ} {S : A → O}
    (hull : ImagesInHull δ e (v.boundBaseChange p) (v.boundBaseChange '' B))
    (hS : S ∈ (push g p.1).images τ) :
    ∃ (J : Type) (_ : Fintype J) (q : J → TensorClass O V × ℝ) (R : J → A → O),
      Fintype.card J ≤ exp e ∧
      (∀ j, q j ∈ B) ∧
      (∀ j, R j ∈ (push g (q j).1).images τ) ∧
      ∀ (φ : A → O) (t : ℝ), (∀ j, (q j).2 ≤ t → φ ⬝ᵥ R j = 0) →
        v.val (algebraMap O O' (φ ⬝ᵥ S)) ≤ exp (p.2 + e - t) := by
  -- The terms `D j` at the valued point are extensions of images `R j` of members `q j` of `B`.
  let f := algebraMap O v.Ω
  obtain ⟨J, _, _, D, few, mem, image, bound⟩ :=
    hull g τ (f ∘ S) ((images_push_map g).ge ⟨S, hS, rfl⟩)
  choose q mem extension using mem
  obtain rfl := funext extension
  choose R image D_eq using fun j => (images_push_map g).le (image j)
  refine ⟨J, _, q, R, few, mem, image, fun φ t vanishes => ?_⟩
  -- The extension of the form has the mass zero. On a term it vanishes or is at most one.
  have form : mass (f ∘ φ) ≤ exp (0 : NNReal) := by simp [mass, v.norm_eq_zero]
  have term (j) : abv v.Ω (f ∘ φ ⬝ᵥ D j) < exp ((q j).2 - t) := by
    rw [← D_eq, ← RingHom.map_dotProduct, abv_algebraMap]
    obtain le | lt := le_or_gt (q j).2 t
    · simp [vanishes j le, exp_pos]
    · grw [v.le_one]
      simpa
  simpa [← RingHom.map_dotProduct, f] using! (bound _ 0 form (-t) term).le

end ValuedPoint

end Tensor
