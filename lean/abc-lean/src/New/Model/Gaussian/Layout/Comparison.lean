import Lib.Analysis.TensorPowerTrick
import Lib.Entropy.MethodOfTypes
import Lib.Growth.Logarithm
import New.Model.Gaussian.Layout.Basic

/-!
# Rules for the size of a layout: dilation, types, degeneration

This file, in step 3 (the Gaussian model), gives three tools for comparing sizes of layouts; the
size itself is defined in `Layout.Basic`. A layout `L` is a partition of a finite set `Ω` of
samples at each point of `ℝ²`, trivial outside the support `L.support`; a point *knows* a function
that is constant on its classes. The size `L.size F μ` is the supremum of a geodesic functional `F`
over the tensors that weights `μ : Ω → K` define on finite sets of points, and `V` is the GHZ rate
(`ghzRateOn`).

* Dilation (`rpow_le_size_of_smul_add`): for homogeneous `F` the dilate of `L` by `t > 0` has at
  least the size `size L ^ t`. `TwistedProduct` uses this to shrink a layout towards a point.
* Types (`size_le_of_types`): cut the `n`-th power of the tensor into parts that permutations of
  the `n` factors preserve. If all parts have size at most `b ^ n`, for all `n`, the size is at
  most `b`. It computes the size of a direct sum (`size_indexed`) and serves `Rank.MatrixLayout`.
* Degeneration (`size_ite_le_of_sum_nonneg`): if points know integers whose sum is nonnegative,
  keeping only the samples with the sum zero does not raise the size; so the diagonal of a
  triangular matrix has at most the size of the matrix. This is combinatorial degeneration
  (Christandl–Vrana–Zuiddam 2017, Prop. 4.10). `Sums` uses it for the rate of three points and
  for block triangular tensors.
-/

open Finset Tensor Real Filter Topology Discrete
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω ι : Type} [ValuedSeminormedRing K] [Fintype Ω]
    (F : GeodesicFunctional K)
  {L L' : Layout Ω} {μ : Ω → K} {b : ℝ}

/-- **Dilation.** Let `F` be homogeneous: dilating the positions of the legs by `t > 0` raises the
value of a tensor to the power `t`. If `L'` at `t p + c` refines `L` at `p` for all `p`, then
`size L ^ t ≤ size L'`. -/
theorem rpow_le_size_of_smul_add [F.IsHomogeneous] {t : ℝ} (ht : 0 < t) (c : Plane)
    (h : ∀ p, L'.partitionAt (t • p + c) ≤ L.partitionAt p) : L.size F μ ^ t ≤ L'.size F μ := by
  -- Move the tensor on each finite set `P` of points.
  refine le_of_tendsto' ((tendsto_size F L μ).rpow_const (.inr ht.le)) fun P => ?_
  calc F (L.tensorOn μ P) ^ t = F.comap (t • · + c) (L.tensorOn μ P) := by
        simpa [F.comap_add_const] using!
          (GeodesicFunctional.IsHomogeneous.comap_smul (F := F) id _ ht).symm
    _ ≤ _ := comap_le_size F fun p => (h p).trans (Partitions.le_restrict p)

/-- If `F` is homogeneous and `L'` at `p + c` refines `L` at `p` for all `p`, then
`size L ≤ size L'`. -/
theorem size_le_of_add [F.IsHomogeneous] (c : Plane)
    (h : ∀ p, L'.partitionAt (p + c) ≤ L.partitionAt p) : L.size F μ ≤ L'.size F μ := by
  simpa using rpow_le_size_of_smul_add F one_pos c (by simpa using h)

/-- **Convexity.** Let the layouts `L x` depend on a parameter, and let the mean of `L x` and `L y`
refine the layout at the mean of `x` and `y`, for all real proportions with the sum one. Then the
size is a convex function of `x`. -/
theorem convexOn_size {E : Type} [AddCommMonoid E] [SMul ℝ E] {L : E → Layout Ω}
    (h : ∀ x y θ θ', θ + θ' = 1 → (L x).mean (L y) θ θ' ≤ (L (θ • x + θ' • y)).partitionAt) :
    ConvexOn ℝ .univ fun x => (L x).size F μ :=
  ⟨convex_univ, fun x _ y _ θ θ' hθ hθ' sum =>
    (size_le_rpow_mul_rpow F hθ hθ' sum (h x y θ θ' sum)).trans
      (geom_mean_le_arith_mean2_weighted hθ hθ' (size_nonneg ..) (size_nonneg ..) sum)⟩

/-! ### Sums and types

Both lemmas come from the bound for sums in `Layout.Basic`. The first serves
`Spreading.CutTightSet`. -/

/-- If the weights `μ` and their part off an event `E` give sizes at most `b`, the part on `E` gives
a size at most `b * 2 ^ V`, where `V` is the GHZ rate (`ghzRateOn`) of the support. -/
theorem size_ite_le_of_compl {E : Ω → Prop} [DecidablePred E] (all : L.size F μ ≤ b)
    (rest : L.size F (fun s => if E s then 0 else μ s) ≤ b) :
    L.size F (fun s => if E s then μ s else 0) ≤ b * exp (F.ghzRateOn L.support * log 2) := by
  -- The part on `E` is a sum of two terms of size at most `b`: `μ` and minus the part `ν` off `E`.
  set ν := fun s => if E s then 0 else μ s
  have negative : L.size F ((-1 : K) • ν) ≤ b :=
    (size_smul_le F L (-1) ν).trans (by simpa using rest)
  calc _ = L.size F (∑ i, ![μ, (-1 : K) • ν] i) :=
        congrArg _ (funext fun s => by by_cases h : E s <;> simp [ν, h])
    _ ≤ _ := size_sum_le_mul_exp_rate_of_size_le F _ _ ((size_nonneg ..).trans all)
        fun i _ => by fin_cases i <;> assumption

variable [Fintype ι]

/-- **Bounds by types.** A *word* is a tuple `s : Fin n → Ω` of samples; the `n`-th power of the
tensor gives it the weight `∏ l, μ (s l)`. Let `τ` be a function of words that is invariant under
permutation of the positions, such as the *type* in the sense of information theory (how often each
sample occurs). If for every `n` the part of the power on each nonempty fibre of `τ` has size at
most `b ^ n`, then the size is at most `b`. Example: for two samples the type cuts the power into
`n + 1` parts, as in the binomial theorem. -/
theorem size_le_of_types {T : ℕ → Type} [∀ n, DecidableEq (T n)]
    (τ : ∀ {n : ℕ}, (Fin n → Ω) → T n)
    (hτ : ∀ {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → Ω), τ (σ • s) = τ s) (hb : 0 ≤ b)
    (h : ∀ n (w : Fin n → Ω),
      (L.pow n).size F (fun s => if τ s = τ w then ∏ l, μ (s l) else 0) ≤ b ^ n) :
    L.size F μ ≤ b := by
  -- There are only polynomially many fibres, and a polynomial factor is lost in the `n`-th root.
  refine le_of_forall_pow_le_pow_mul_exp (c := 0)
    (d := F.ghzRateOn L.support * card Ω) hb fun n _ => ?_
  let types := univ.image (τ (n := n))
  have few : log #types ≤ card Ω * log (n + 1) := by
    simpa using log_natCast_le_log_natCast (card_image_le_of_smul hτ)
  -- The power is the sum of its parts on the fibres.
  calc L.size F μ ^ n
    _ = (L.pow n).size F (∑ i ∈ types, fun s => if τ s = i then ∏ l, μ (s l) else 0) := by
        simp [types, sum_fn, size_pow]
    _ ≤ b ^ n * exp (F.ghzRateOn L.support * log #types) :=
        size_sum_le_mul_exp_rate_of_size_le F _ _ (by positivity) (by simpa [types] using h n)
    _ ≤ _ := by
        grw [few, zero_add, mul_assoc]
        bound

/-! ### Degeneration -/

/-- **Degeneration.** Let points `p i` know integer-valued functions `f i` whose sum is nonnegative
where `μ ≠ 0`. Restricting `μ` to the event that the sum vanishes does not increase the size,
although no single point may know this event. Example: one point knows the row `i` and another the
column `j` of an upper triangular matrix; with `-i` and `j` the restriction is its diagonal. -/
theorem size_ite_le_of_sum_nonneg {p : ι → Plane} {f : ι → Ω → ℤ}
    (knows : ∀ i, L.partitionAt (p i) ≤ .ker (f i)) (nonneg : ∀ s, μ s ≠ 0 → 0 ≤ ∑ i, f i s) :
    L.size F (fun s => if ∑ i, f i s = 0 then μ s else 0) ≤ L.size F μ := by
  -- In a power the event says that the totals of the `f i` along a word add up to zero (below).
  -- Fix each total to be that of a word `w` (bound by types); the point `p i` can check its own.
  classical
  let total {n} (s : Fin n → Ω) (i) := ∑ l, f i (s l)
  refine size_le_of_types F total (fun σ s => funext fun i => Equiv.sum_comp σ⁻¹ (f i ∘ s))
    (size_nonneg ..) fun n w => ?_
  -- On a word with a nonzero weight the sums at the positions are nonnegative. So all of them
  -- vanish if and only if the totals add up to zero.
  have power (s : Fin n → Ω) : ∏ l, (if ∑ i, f i (s l) = 0 then μ (s l) else 0) =
      if ∑ i, total s i = 0 then ∏ l, μ (s l) else 0 := by
    by_cases zero : ∏ l, μ (s l) = 0
    · simp [Fintype.prod_ite_zero, zero]
    rw [sum_comm, Fintype.prod_ite_zero]
    simp [sum_eq_zero_iff_of_nonneg fun l hl => nonneg (s l) (zero <| prod_eq_zero hl ·)]
  -- Each `p i` checks its own total, so the points can cut the part out of the power of `μ`. Let
  -- the word `t` be equivalent, at each point `q`, to a word `s q` with a nonzero weight in
  -- the part. The claim is that `t` has there its full weight `∏ l, μ (t l)`.
  simp only [power, ← size_pow]
  refine size_le_of_isSimulatedBy F (.of_eq fun t near => ?_)
  choose s support same using near
  have kept (q) : total (s q) = total w ∧ ∑ i, total w i = 0 := by
    grind [Function.mem_support.1 (support q)]
  have passes : total t = total w := funext fun i =>
    (sum_congr rfl fun l _ => knows i (same (p i) l)).trans (congrFun (kept _).1 i)
  simp [passes, (kept 0).2]

end Gaussian.Layout
