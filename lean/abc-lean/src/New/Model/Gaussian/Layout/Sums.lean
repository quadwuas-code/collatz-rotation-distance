import New.Model.Gaussian.Layout.RateAdditivity

/-!
# Triangles, and sizes of sums

This is the main file of the folder `Layout`, in step 3 (the Gaussian model): it shows that a power
of the size has the laws of a matrix rank. A layout `L` is a partition of a finite set `Ω` of
samples at each point of `ℝ²`, trivial outside the support `L.support`; a point *knows* a function
constant on its classes, and `L.size F μ` extends the geodesic functional `F` to weights `μ`
(`Layout.Basic`). An index with `m` values known exactly on `S` has the size `m ^ V(S)`, where `V`
is the GHZ rate `F.ghzRateOn`.

Main results. Let `V = V(L.support) > 0` and `r(μ) = L.size F μ ^ (1 / V)`; an index known on the
whole support has `r = m`, the rank of the `m × m` identity matrix. Then `r (⨁ μᵢ) = ∑ r μᵢ`
(`size_indexed`), `r (∑ μᵢ) ≤ ∑ r μᵢ` (`size_sum_le`), and `∑ r μₘ ≤ r μ` for the diagonal blocks
`μₘ` of a block triangular `μ`, if one point knows the row block, one knows the column block, and
each point of the support knows one of the two (`rpow_sum_le_size_of_triangular`). `Rank.Existence`
gets two laws of a `GaussianRank` from the last two. The tools are the bound by types and
degeneration (`size_ite_le_of_sum_nonneg`): if points know integers whose sum is nonnegative,
keeping only the samples with the sum zero does not raise the size.

The file opens with an independent result: on a triangle `V` is at most half the perimeter
(`two_mul_ghzRateOn_triangle_le`), by a known degeneration (Strassen 1987; Vrana–Christandl 2017,
§2). `Rank.Edge` needs it for the thin triangle on which matrices are drawn.
-/

open Finset Tensor Real Discrete Gaussian Layout TopologicalSpace MulAction
open Fintype (card)

variable {K Ω ι : Type} [ValuedSeminormedRing K] (F : GeodesicFunctional K)

/-! ### Triangles -/

namespace Tensor.GeodesicFunctional

/-- The rate of three points is at most half the perimeter, for `F.dist`, of their triangle
(Strassen's degeneration of three edges to a unit tensor). -/
theorem two_mul_ghzRateOn_triangle_le (p q r : Plane) :
    2 * F.ghzRateOn {p, q, r} ≤ F.dist p q + F.dist q r + F.dist r p := by
  -- The ends of the sides `p q`, `q r`, `r p` know numbers `x`, `y`, `z` of `n`, `n`, `n + 1` bits,
  -- so each corner knows two of them. Restricting to `z = x + y` does not raise the size
  -- (degeneration), and there each corner knows all three: a unit tensor with `2 n` bits.
  refine le_of_mul_le_mul_right
    (le_of_forall_nat_mul_le_add (c := F.dist r p * log 2) fun n => exp_le_exp.1 ?_)
    (log_pos one_lt_two)
  let A (n : ℕ) := Fin (2 ^ n)
  let side (p q : Plane) (n : ℕ) := discreteOn {p, q} (A n)
  let L := ((side p q n).prod (side q r n)).prod (side r p (n + 1))
  let solve (w : A n × A n) : _ × A (n + 1) := (w, ⟨w.1 + w.2, by omega⟩)
  -- The square `(z - (x + y)) ^ 2` is a sum of three terms, each known at one corner.
  let f : Fin 3 → (A n × A n) × A (n + 1) → ℤ := ![fun ((x, _), z) => z * (z - 2 * x),
    fun ((x, y), _) => (x + y) ^ 2, fun ((_, y), z) => -2 * y * z]
  have square (x y z) : ∑ i, f i ((x, y), z) = (z - (x + y)) ^ 2 := by
    simp [f, Fin.sum_univ_three]
    ring
  have knows (i) : L.partitionAt (![p, q, r] i) ≤ .ker (f i) := by
    fin_cases i <;> simp +contextual [f, L, side, Setoid.le_def]
  calc exp (n * (2 * F.ghzRateOn {p, q, r} * log 2))
    _ = (discreteOn {p, q, r} (A n × A n)).size F 1 := by
        simp [A, size_discreteOn, ← sq]
        ring
    _ = L.size F fun s => if ∑ i, f i s = 0 then 1 else 0 := by
        -- The solutions are the `solve w`, and any two of the numbers determine `w`.
        refine .symm (size_eq_of_injective F (f := solve)
          (fun _ _ => congrArg Prod.fst) ?_ ?_ ?_) <;>
          simp [A, L, side, solve, square, Fin.ext_iff] <;> grind
    _ ≤ L.size F 1 := size_ite_le_of_sum_nonneg F (p := ![p, q, r]) knows
        fun _ _ => square .. ▸ sq_nonneg _
    _ = (side p q n).size F 1 * (side q r n).size F 1 * (side r p (n + 1)).size F 1 := by
        simp only [← size_prod, kron_one]
        rfl
    _ = _ := by
        simp [A, side, size_discreteOn, F.ghzRateOn_pair, ← exp_add]
        ring

end Tensor.GeodesicFunctional

/-! ### The laws of a rank -/

namespace Gaussian.Layout

variable [Fintype Ω] [Fintype ι] {L : Layout Ω} {μ : Ω → K} {b : ℝ}

variable (L ι) in
/-- The layout `L` with an index in `ι` that all points of the support know. With the weight
`μ i s` on the sample `(s, i)` it is the direct sum of the tensors with the weights `μ i`. -/
abbrev indexed : Layout (Ω × ι) := L.prod (discreteOn L.support ι)

/-- **Direct sums.** Let the region `L.support` of the legs have the GHZ rate `V > 0`. Then the
`V`-th root of the size, the value of `F`, is additive: for the direct sum (`indexed`) of the
tensors with the weights `μ i` it is the sum of the roots for the terms. -/
theorem size_indexed (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) :
    (L.indexed ι).size F (fun s => μ s.2 s.1) =
      (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  classical
  set V := F.ghzRateOn L.support
  let D := L.indexed ι
  let a (i) := L.size F (μ i) ^ V⁻¹
  have nonneg (i) : 0 ≤ a i := rpow_nonneg (size_nonneg ..) _
  -- In a power keep the words of indices that rearrange `v`. This part is the direct sum of copies
  -- of the product of the terms along `v`, one for each of the `N` rearrangements. On finitely many
  -- points of the support, which all know the indices, this is an identity of tensors.
  let part {n} (v : Fin n → ι) (s : Fin n → Ω × ι) :=
    if rearrangements (Prod.snd ∘ s) = rearrangements v then ∏ l, μ (s l).2 (s l).1 else 0
  have copies {n} (v : Fin n → ι) : (D.pow n).size F (part v) =
      ((L.pow n).indexed (rearrangements v)).size F fun z => ∏ l, μ (v l) (z.1 l) := by
    -- Both layouts are tensors on the support of `L`, where all points know the index.
    let κ : Partitions L.support Ω := fun p => L.partitionAt p
    have power : (D.pow n).partitionAt = (Partitions.pi fun _ => κ.prod ⊥).push Subtype.val :=
      Partitions.eq_push_val (fun _ hp => partitionAt_of_notMem _ (by simpa [D] using hp))
        (by simp +contextual [D, κ])
    have sum : ((L.pow n).indexed (rearrangements v)).partitionAt =
        ((Partitions.pi fun _ => κ).prod ⊥).push Subtype.val :=
      Partitions.eq_push_val (fun _ hp => partitionAt_of_notMem _ (by simpa using hp))
        (by simp +contextual [κ])
    obtain ⟨ge, le⟩ := isSimulatedBy_pow_ite_rearrangements (κ := κ) (μ := μ) v
    apply le_antisymm <;> apply size_le_of_isSimulatedBy <;> rw [power, sum]
    · exact le.push _
    · exact ge.push _
  -- So the root of its size is one term `N ∏ a (v l)` of the expansion of `(∑ a i) ^ n`.
  have type {n} (v : Fin n → ι) :
      (D.pow n).size F (part v) ^ V⁻¹ = card (rearrangements v) * ∏ l, a (v l) :=
    calc _ = ((∏ l, L.size F (μ (v l))) * exp (V * log (card (rearrangements v)))) ^ V⁻¹ := by
          rw [copies, ← size_eq_prod (X := L.pow n) F _ _ (.refl _) fun _ _ _ => .rfl,
            ← size_prod_discreteOn]
          rfl
      _ = _ := by
          rw [mul_comm, mul_comm V, exp_mul, exp_log (by positivity)]
          simp [a, mul_rpow, prod_nonneg, size_nonneg, finsetProd_rpow, rpow_nonneg, pos.ne']
  have sum_nonneg := sum_nonneg fun i (_ : i ∈ univ) => nonneg i
  apply le_antisymm
  · -- It suffices to bound each type of a power by `((∑ a i) ^ n) ^ V`.
    refine size_le_of_types F (fun s => rearrangements (Prod.snd ∘ s))
      (fun σ s => orbit_smul σ (Prod.snd ∘ s)) (by positivity) fun n s => ?_
    have root : (D.pow n).size F (part (Prod.snd ∘ s)) ^ V⁻¹ ≤ (∑ i, a i) ^ n :=
      (type _).trans_le (rearrangements.card_mul_prod_le _ nonneg)
    rwa [rpow_pow_comm sum_nonneg, ← rpow_inv_le_iff_of_pos (by bound) (by positivity) pos]
  -- It suffices to bound each term of the expansion by the `n`-th power of the root of the size.
  rw [← le_rpow_inv_iff_of_pos sum_nonneg (size_nonneg ..) pos]
  refine sum_le_of_card_mul_prod_le (by bound) fun n v => ?_
  let Z := D.size F fun s => μ s.2 s.1
  have part_le : (D.pow n).size F (part v) ≤ Z ^ n := by
    -- One point knows the word of indices, hence the type.
    have knows : (D.pow n).partitionAt L.support.nonempty.some ≤ .ker (Prod.snd ∘ ·) :=
      fun _ _ known => funext fun l => (known l).2 L.support.nonempty.some_mem
    rw [← size_pow]
    exact size_ite_le_of_le_ker F fun _ _ known => congrArg (rearrangements · = _) (knows known)
  calc _ = (D.pow n).size F (part v) ^ V⁻¹ := (type v).symm
    _ ≤ (Z ^ n) ^ V⁻¹ := rpow_le_rpow (size_nonneg ..) part_le (by positivity)
    _ = (Z ^ V⁻¹) ^ n := (rpow_pow_comm (size_nonneg ..) ..).symm

/-- **Sums.** If the support has the rate `V > 0`, then `size ^ (1 / V)` is subadditive: a sum
arises from the direct sum by forgetting the index. -/
theorem size_sum_le (pos : 0 < F.ghzRateOn L.support) (μ : ι → Ω → K) : L.size F (∑ i, μ i) ≤
    (∑ i, L.size F (μ i) ^ (F.ghzRateOn L.support)⁻¹) ^ F.ghzRateOn L.support := by
  rw [← size_indexed F pos]
  exact size_le_of_isSimulatedBy F (.sum μ (discreteOn L.support ι).partitionAt)

/-- **Triangular tensors.** The rank of a block triangular matrix is at least the sum of the ranks
of the diagonal blocks; here `size` takes the place of the rank. Think of a sample `s` as an entry,
in the row block of number `c s` and the column block of number `c' s`. A point *knows* a function
that is constant on the parts of its partition. Let `p` know `c`, let `q` know `c'`, and let each
point of `L.support`, the region of the legs, know one of them. Let this region have the GHZ rate
`V > 0`, and let `c' s ≤ c s` whenever `μ s ≠ 0`. Then `size ^ (1 / V)` is at least the sum of its
values on the diagonal blocks `c = c' = m`. The simplest case is a matrix with its rows at `p` and
its columns at `q`. In `Rank.Existence` the region is the union of two segments, one from `p` that
knows the row and one from `q` that knows the column. -/
theorem rpow_sum_le_size_of_triangular {n : ℕ} {c c' : Ω → Fin n} {p q : Plane}
    (hc : L.partitionAt p ≤ .ker c) (hc' : L.partitionAt q ≤ .ker c')
    (either : ∀ z ∈ L.support, L.partitionAt z ≤ .ker c ∨ L.partitionAt z ≤ .ker c')
    (triangular : ∀ s, μ s ≠ 0 → c' s ≤ c s) (pos : 0 < F.ghzRateOn L.support) :
    (∑ m, L.size F (fun s => if c s = m ∧ c' s = m then μ s else 0) ^ (F.ghzRateOn L.support)⁻¹) ^
      F.ghzRateOn L.support ≤ L.size F μ := by
  -- Degenerate: the diagonal blocks are the samples with `c s - c' s = 0`.
  classical
  let f : Fin 2 → Ω → ℤ := ![(c ·), (-c' ·)]
  have numbers : ∀ i, L.partitionAt (![p, q] i) ≤ .ker (f i) := Fin.forall_fin_two.2
    ⟨fun _ _ same => congr(($(hc same) : ℤ)), fun _ _ same => congr(-($(hc' same) : ℤ))⟩
  let ν (s : Ω) : K := if c s = c' s then μ s else 0
  have degenerate : L.size F ν ≤ L.size F μ := by
    simpa [f, add_neg_eq_zero, Fin.val_inj] using
      size_ite_le_of_sum_nonneg F numbers (by simpa [f] using triangular)
  -- The direct sum of the blocks lives on the graph of `c`, where the index is no news.
  have diagonal {s} (ne : ν s ≠ 0) : c s = c' s := (ite_ne_right_iff.1 ne).1
  have knows (z) (hz : z ∈ L.support) {s t} (hs : ν s ≠ 0) (ht : ν t ≠ 0)
      (known : L.partitionAt z s t) : c s = c t :=
    (either z hz).elim (· known) fun le => (diagonal hs).trans ((le known).trans (diagonal ht).symm)
  -- The left side is the size of this direct sum, which is `ν` along `s ↦ (s, c s)`.
  rw [← size_indexed F pos]
  refine (size_eq_of_injective F (f := fun s => (s, c s)) (fun _ _ => congrArg Prod.fst)
    ?support ?coeff fun z s t hs ht => ?known).trans_le degenerate
  case support => grind -- A nonzero entry `s` of the block `m` has `c s = m`.
  case coeff => grind -- In the block `c s` the entry `s` has the weight `ν s`.
  case known => exact and_iff_left_of_imp fun known hz => knows z hz hs ht known

end Gaussian.Layout
