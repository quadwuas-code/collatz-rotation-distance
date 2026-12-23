import New.Model.Gaussian.Rank.Existence
import New.Model.Gaussian.ProductFormula.Defs
import New.Model.Gaussian.ProductFormula.LocalFunctional

/-!
# The product inequality for ranks

This file has the main theorem of the folder `ProductFormula`, in step 3 of the overview (Gaussian
model), and is the only user of the main theorem of step 2 (`exists_obeysLiouville`). It proves a
matrix analogue, the *product inequality*, of the inequality for `a ≠ 0` in `𝓞 K`
`∑ w_𝔭 ord_𝔭 a ≤ log (house a)`, `w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`. Rows and
columns carry labels: a profile and a real shift, a log weight. A `Stage` draws the matrix as a
tensor along two sides of a thin triangle, and a functional gives it a size (`stageSize`). The limit
of the sizes along `lateStages`, as the triangle gets thinner, is a Gaussian rank
(`Rank.Existence`): `N` over `K` for the functional `F` of step 2, and `N_𝔭` for local functionals
at `𝔭`.

Main result (`RankFamily.frequently_weightedLoss_le`): fix a matrix `v` that is surjective over
`𝓞 K`, with at least one row and row labels zero, and a nonempty finite set `P` of primes. For some
arbitrarily small `t > 0`, with the column labels multiplied by `t`, there are ranks `N_𝔭 ≤ N` for
the absolute values `exp (-t ord_𝔭)`, which may depend on `v`, its labels and `P`, with
`∑ 𝔭 ∈ P, w_𝔭 (N - N_𝔭)(v) ≤ t (H + 4)`, where `H = ∑ j, log ∑ i, house (v j i)`.

The tool is Liouville's inequality of step 2, in the form of `ProductFormula.LocalFunctional`. It
has weights `wᵢ` of sum one on absolute values `|·|ᵢ` (here the primes of `P`) and a number `λ > 0`
(here `t / ∑ w_𝔭`). If all local sizes of a tensor `T` at `i` are below `exp yᵢ`, then
`log (size of T) ≤ ∑ wᵢ yᵢ + λ log (mass of T)`,
where the mass is the sum of the houses of the entries, and this stays true if on the left `T` is
*spread*: its legs are copied along a compact set of rate `λ` (`exists_spreadSizeLE`).

One entry `a ≠ 0` (surjective only if it is a unit) shows the use. Without labels the size is `1`
and the local sizes are `|a|ᵢ`. For `T = aⁿ` we get `0 ≤ n ∑ wᵢ log |a|ᵢ + λ n log (house a)`, and
`log Z ≤ Z - 1` gives `∑ wᵢ (1 - |a|ᵢ) ≤ λ log (house a)`. The `r × r` identity shows the
obstacle: `H = 0`, but its `n`-th Kronecker power has the mass `rⁿ`, the number of rows. Spreading
repairs this, as it raises the log size by about `λ` times the log of that number.

For a general `v` take as `T` a *block* of the `n`-th Kronecker power, the part whose rows and
columns are rearrangements of those of one entry. On a block the real weights of the labels are one
common factor, so without it `T` has integral entries, and `Sₙ` permutes its rows and its columns
transitively, which the gain from spreading needs. Let `exp ℓ` be the number of its rows or columns,
whichever is less, let `z` be just below the rank (which is near the number of rows of `v` for
small `t`), and let `Zᵢ` bound all local sizes of `v` at `i`.
* There are polynomially many blocks, so one has a size above `zⁿ`; its mass is at most
  `exp (n B / z + ℓ)` with `B = H + 2` (`eventually_exists_pow_lt_blockSize`). Its local sizes are
  at most `Zᵢⁿ ≤ zⁿ exp (n (Zᵢ - z) / z)`.
* Remove the common factor, and let `exp ζ` be what becomes of `zⁿ`. The log size of the spread
  block is at least about the left side (`Spreading.Triangle`) and at most the right side of
  `ζ + λ ℓ ≤ ζ + n (∑ wᵢ Zᵢ - z) / z + λ (n B / z + ℓ)`.
  So `ζ + λ ℓ` cancels, and `z < ∑ wᵢ Zᵢ + λ (B + 1)` (`lt_sum_of_stageSize_le`).
* The ranks `N_𝔭` are limits of nearly largest local sizes, so `Zᵢ = N_𝔭 + λ` serves
  (`exists_eventually_stageSize_le`).

Read by `ProductFormula.InvariantMean`.
-/

open Finset Tensor Real Filter Topology Discrete NumberField IsDedekindDomain
open Fintype (card)
open scoped NNReal Classical House

namespace Gaussian

open Layout

section Array

variable {K O O' κ ι : Type} [Field K] [NumberField K] [CommRing O] [CommRing O'] [Algebra (𝓞 K) O]
  [Algebra (𝓞 K) O'] [Fintype κ] [Fintype ι] {n : ℕ} {m : Matrix κ ι (𝓞 K)} {m' : Matrix κ ι O}
  {F : GeodesicFunctional (𝓞 K)} {σ : ValuedPoint O} {G : F.LocalFunctional σ} {S : Stage}
  {b : κ → Label} {a : ι → Label} {z B : ℝ}

/-! ### Blocks of powers

Setting: `𝓞 K` is the ring of integers of a number field, with the house as norm `‖·‖`, and `F` is
a geodesic functional over it. The `𝓞 K`-algebras `O` and `O'` are in use `K` and the ring
of all algebraic integers. A valued point `σ` of `O` has a valued ring, `TensorClass.map` extends
tensors to that ring, and `G` is a local functional there. The matrices `m` over `𝓞 K` and `m'` over
`O` have the row labels `b` and the column labels `a`. A sample is a row, a column and a random part
(`Patterns S`).

Example, without random part: in the Kronecker square of a `2 × 2` matrix `m` the block of the entry
`m₀₀ m₁₁` has the rows `01`, `10`, the columns `01`, `10`, and the entries `m₀₀ m₁₁` on the diagonal
and `m₀₁ m₁₀` off it. All rows of a block have the same total shift, and so have all columns; so the
weights multiply a block by one factor (`blockWeight`). -/

/-- A block of a matrix over `𝓞 K` has the size of a tensor over `𝓞 K`, extended to the valued
ring, times the common weight of the block (`blockWeight`). -/
theorem blockSize_mapAlgebraMap (x : Fin n → κ × ι × Patterns S) :
    blockSize b a (m.mapAlgebraMap O) G x = blockWeight F b a x *
      (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) := by
  simp [blockSize, Function.comp_def, blockCoeff, ← IsScalarTower.algebraMap_apply]

variable (G) in
/-- A local functional gives a layout with coefficients in `𝓞 K` at most the size that `F` gives. -/
theorem size_algebraMap_le {Ω : Type} [Fintype Ω] (E : Layout Ω) (μ : Ω → 𝓞 K) :
    E.size G.functional (algebraMap (𝓞 K) σ.Ω ∘ μ) ≤ E.size F μ :=
  ciSup_le fun P => (G.le (E.tensorOn μ P)).trans (apply_tensorOn_le_size F P)

/-- Let `G` have the values of `F` on all tensors over `𝓞 K`. A local functional gives a matrix over
`𝓞 K` at most the size that `G` gives. -/
theorem stageSize_le_of_localFunctional
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    {u : ValuedPoint O'} (G' : F.LocalFunctional u) :
    stageSize S b a (m.mapAlgebraMap O') G' ≤ stageSize S b a (m.mapAlgebraMap O) G := by
  refine stageSize_le_of_blockSize_le _ _ (stageSize_nonneg ..) fun n x => ?_
  -- The block has the same size for `G` as for `F`, and this bounds its size for `G'`.
  have same : (blockLayout b a x).size G.functional (algebraMap (𝓞 K) σ.Ω ∘ blockCoeff x m) =
      (blockLayout b a x).size F (blockCoeff x m) :=
    iSup_congr fun P => extension (tensorOn _ _ P)
  grw [← blockSize_le_pow _ G x, blockSize_mapAlgebraMap, blockSize_mapAlgebraMap, same,
    size_algebraMap_le G']

/-- If the size is at most `z + B` with `z > 0`, a block of the `n`-th power has size at most
`(z exp (B / z)) ^ n`. The block is that of a sequence `x` of triples of a row, a column and the
random part of a sample (`Patterns S`). -/
theorem blockSize_le_pow_mul_exp (hz : 0 < z) (le : stageSize S b a m' G ≤ z + B)
    (x : Fin n → κ × ι × Patterns S) : blockSize b a m' G x ≤ z ^ n * exp (n / z * B) := by
  have tangent : z + B ≤ z * exp (B / z) := by
    grw [← add_one_le_exp, mul_add_one, mul_div_cancel₀ _ hz.ne', add_comm]
  calc _ ≤ stageSize S b a m' G ^ n := blockSize_le_pow ..
    _ ≤ (z * exp (B / z)) ^ n := pow_le_pow_left₀ (stageSize_nonneg ..) (le.trans tangent) n
    _ = _ := by rw [mul_pow, ← exp_nat_mul, div_mul_comm, mul_comm _ (n : ℝ)]

/-- Let the row labels be zero and `z > 0`. Let the block (`Block`, a type class) of the sequence
`x` in the `n`-th Kronecker power have a size above `z ^ n`. Add `d` to the shifts (log weights) of
the rows and `e` to those of the columns, and suppose that the matrix then has a size of at most
`z + B`. Then the values of `d` and `e` at the rows and columns of `x` add up to at most
`n B / z`. -/
theorem sum_le_of_pow_lt_blockSize (hz : 0 < z) {x : Fin n → κ × ι × Patterns S}
    (large : z ^ n < blockSize 0 a m' G x) {d : κ → ℝ} {e : ι → ℝ}
    (le : stageSize S (0, d ·) (e +ᵥ a) m' G ≤ z + B) :
    ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  -- Raising the shifts multiplies the block by one factor `exp D`. So it gets a size above
  -- `exp D z ^ n`, and at most `(z + B) ^ n ≤ z ^ n exp (n B / z)`.
  set D := ∑ l, (d (x l).1 + e (x l).2.1)
  have raised : blockWeight F (0, d ·) (e +ᵥ a) x = exp D * blockWeight F 0 a x := by
    rw [← exp_add, ← sum_add_distrib]
    exact congrArg exp (sum_congr rfl fun _ _ => by simp [logWeight, Label.vadd_def]; ring)
  refine exp_le_exp.1 (le_of_mul_le_mul_right ?_ (pow_pos hz n))
  calc exp D * z ^ n ≤ exp D * blockSize 0 a m' G x := by grw [large]
    _ ≤ _ := by simpa only [blockSize, raised, mul_assoc, mul_comm (z ^ n)] using!
        blockSize_le_pow_mul_exp hz le x

variable {h : κ → ℝ} {c : ι → ℝ}

/-- **Scaling a matrix.** Let `exp (h j)` bound the sum of the norms in the row `j` of `m`
(`mass`), and divide each row by its bound. The sums of the norms in the columns then have
bounds `exp (c i)` whose sum exceeds the number of rows by less than one. -/
theorem exists_sum_exp_lt (rows : ∀ j, mass (m j) ≤ exp (h j)) :
    ∃ c : ι → ℝ, (∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i)) ∧ ∑ i, exp (c i) < card κ + 1 := by
  let s (i) := ∑ j, ‖m j i‖ / exp (h j)
  have total : ∑ i, s i ≤ card κ := by
    simpa [s, mass, sum_comm (γ := ι), ← sum_div] using
      sum_le_sum (s := univ) fun j _ => (div_le_one (exp_pos _)).2 (rows j)
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt one_pos (card ι : ℝ)
  have pos (i) : 0 < s i + ε := by positivity
  refine ⟨(log <| s · + ε), fun i => by grw [exp_log (pos i), ← hε, add_zero], ?_⟩
  simpa [exp_log, pos, sum_add_distrib] using add_lt_add_of_le_of_lt total small

/-- Let `exp (g v)` bound the sum of the weights `u s ≥ 0` over the fibre `f s = v`, and let `g` add
up to at most `C` along `w`. Take any set of sequences `y` whose images `f ∘ y` are rearrangements
of `w`. Then the products of the weights along them add up to at most `exp C` times the number of
rearrangements of `w`. -/
theorem sum_prod_le_of_comp_mem_rearrangements {Ω α : Type} [Fintype Ω] [Fintype α] [DecidableEq α]
    {p : (Fin n → Ω) → Prop} [Fintype (Subtype p)] (f : Ω → α) {w : Fin n → α}
    (mem : ∀ y : Subtype p, f ∘ y.1 ∈ rearrangements w) {u : Ω → ℝ} (nonneg : ∀ s, 0 ≤ u s)
    {g : α → ℝ} (fibres : ∀ v, ∑ s with f s = v, u s ≤ exp (g v)) {C : ℝ}
    (total : ∑ l, g (w l) ≤ C) :
    ∑ y : Subtype p, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements w))) := by
  -- Sort the sequences `y` by their images `k y`. Those with the image `w'` are among all choices
  -- of an `s` in the fibre over `w' l` for each `l`.
  let k (y : Subtype p) : rearrangements w := ⟨f ∘ y.1, mem y⟩
  have same_image (w') : ∑ y with k y = w', ∏ l, u (y.1 l) ≤ exp C :=
    calc _ ≤ ∏ l, ∑ s with f s = w'.1 l, u s := by
          -- Expand the product.
          rw [prod_univ_sum]
          exact sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn
            (by simp +contextual [image_subset_iff, k, Subtype.ext_iff, funext_iff])
            (fun _ _ => le_rfl) fun y _ _ => prod_nonneg fun l _ => nonneg (y l)
      _ ≤ exp (∑ l, g (w'.1 l)) := by
          rw [exp_sum]
          exact prod_le_prod₀ (fun _ _ => sum_nonneg fun s _ => nonneg s) fun _ _ => fibres _
      _ ≤ exp C := exp_le_exp.2 ((rearrangements.sum_comp w' g).trans_le total)
  grw [← sum_fiberwise _ k, same_image, sum_const, nsmul_eq_mul', exp_add, ← le_exp_log, card_univ]

/-- **The mass of a block**, as in Schur's test. Let `exp (h j)` bound the sum of the norms in the
row `j` of `m`, and `exp (c i)` that in the column `i` after the rows are divided by their bounds.
Let `h` and `c` add up to at most `H` and `C ≥ 0` along the sequence `x`. Then the norms of the
entries of the block of `x` add up to at most `exp (H + C)` times the number of its rows or of its
columns, whichever is less (`logCardMinRowsColumns` is the log of this number). -/
theorem mass_blockCoeff_le {A : Type} [Fintype A] {x : Fin n → κ × ι × A} {H C : ℝ} (hC : 0 ≤ C)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) (columns : ∀ i, ∑ j, ‖m j i‖ / exp (h j) ≤ exp (c i))
    (rows_le : ∑ l, h (x l).1 ≤ H) (columns_le : ∑ l, c (x l).2.1 ≤ C) :
    mass (blockCoeff x m) ≤ exp (H + C + logCardMinRowsColumns x) := by
  -- Divide each row by its bound. On the block this is one factor.
  let u (s : κ × ι × A) := ‖m s.1 s.2.1‖ / exp (h s.1)
  have factor (y : Block x) : ‖blockCoeff x m y‖ ≤ exp H * ∏ l, u (y.1 l) := by
    have same : ∑ l, h (y.1 l).1 = ∑ l, h (x l).1 := rearrangements.sum_comp (Block.row y) (h ·.1)
    grw [← rows_le, prod_div_distrib, ← exp_sum, same, mul_div_cancel₀ _ (exp_ne_zero _)]
    exact Finset.norm_prod_le ..
  have nonneg (s) : 0 ≤ u s := by positivity
  -- After the division the entries in a row add up to at most one. Sum row by row.
  have row_le (v : κ × A) : ∑ s with row s = v, u s ≤ exp 0 := by
    simpa [u, sum_filter, Fintype.sum_prod_type, Prod.ext_iff, ite_and, ← sum_div,
      div_le_one (exp_pos _), mass] using rows v.1
  have byRows : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (row ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements row (fun y => (Block.row y).2) nonneg row_le (by simpa)
  -- The entries in the column `i` add up to at most `exp (c i)`. Sum column by column.
  have column_le (v : ι × A) : ∑ s with s.2 = v, u s ≤ exp (c v.1) := by
    simpa [u, sum_filter, Fintype.sum_prod_type (α₁ := κ)] using columns v.1
  have byColumns :
      ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + log (card (rearrangements (Prod.snd ∘ x)))) :=
    sum_prod_le_of_comp_mem_rearrangements Prod.snd (fun y => (Block.column y).2) nonneg column_le
      columns_le
  have both : ∑ y : Block x, ∏ l, u (y.1 l) ≤ exp (C + logCardMinRowsColumns x) := by
    rw [← min_add_add_left, exp_monotone.map_min]
    exact le_min byRows byColumns
  grw [mass, factor, ← mul_sum, both, ← exp_add, add_assoc]

/-! ### Late stages -/

variable [F.IsCurved] [F.IsHomogeneous]

variable (a) in
/-- **Shifts along large blocks.** Let `F` be curved and homogeneous. Let `m'` be surjective with at
least one row, so that without labels its rank (`profileRank`) is `#κ`, and let the shifts (log
weights) `d` on the rows and `e` on the columns give a rank below `#κ + B`. Give `m'` the row labels
zero and the column labels `a`, multiplied by a small `t`, and let `z` be just below its rank. For
thin triangles (`lateStages`), if the block (`Block`, a type class) of `x` in the `n`-th Kronecker
power has a size above `z ^ n`, the values of `d` and `e` at the rows and columns of `x` add up to
at most `n B / z`. This bounds the mass of a large block (`eventually_exists_pow_lt_blockSize`). -/
theorem eventually_sum_le_of_rank_lt [Nonempty κ] (hm : m'.mulVec.Surjective) {d : κ → ℝ}
    {e : ι → ℝ} (lt : (profileRank fun _ => G).rank (0, d ·) (0, e ·) m' < card κ + B) :
    ∀ᶠ t : ℝ≥0 in 𝓝 0, ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) m', 0 < z ∧
      ∀ᶠ S in lateStages, ∀ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) m' G x → ∑ l, (d (x l).1 + e (x l).2.1) ≤ n / z * B := by
  -- Ranks are continuous at `t = 0`, and `r t` tends to `#κ > 0`. So for small `t` the bound holds
  -- with `r t` in place of `#κ`, and then with any `z` just below `r t`.
  set N := profileRank fun _ => G
  let r (t : ℝ≥0) := N.rank 0 (t • a) m'
  have limit : Tendsto r (𝓝 0) (𝓝 (card κ)) := by
    simpa [← N.rank_zero_zero hm] using! N.tendsto_rank_smul_add m' a 0 0
  filter_upwards [limit.eventually_const_lt (Nat.cast_pos.2 Fintype.card_pos),
    (N.tendsto_rank_smul_add m' a _ e).eventually_lt (limit.add_const B) lt]
    with t (pos : 0 < r t) (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < r t + B)
  filter_upwards [Ioo_mem_nhdsLT pos,
    nhdsWithin_le_nhds ((tendsto_id.add_const B).eventually_const_lt lt)]
    with z ⟨hz, _⟩ (lt : N.rank (0, d ·) (e +ᵥ t • a) m' < z + B)
  -- The rank is the limit of the sizes, so the bound holds for the size at a late stage.
  exact ⟨hz, (tendsto_stageSize.eventually_le_const lt).mono fun S le n x large =>
    sum_le_of_pow_lt_blockSize hz large le⟩

variable (G a) in
/-- **A large block of small mass.** Let `F` be curved and homogeneous. Let `m` be surjective, with
at least one row and row labels zero, and let `exp (h j)` bound the sum of the norms in its row `j`.
Multiply the column labels `a` by a small `t > 0`, and let `z` be just below
the real-valued rank of `m` (`profileRank`). For thin triangles (`lateStages`) some block (`Block`,
a type class) of some `n`-th Kronecker power has a size (`blockSize`) above `z ^ n`, and the norms
of its entries add up to at most `exp (n (∑ h j + 2) / z)` times the number of its rows or of its
columns, whichever is less. -/
theorem eventually_exists_pow_lt_blockSize [Nonempty κ] (hm : m.mulVec.Surjective)
    (rows : ∀ j, mass (m j) ≤ exp (h j)) : ∀ᶠ t : ℝ≥0 in 𝓝 0,
      ∀ᶠ z in 𝓝[<] (profileRank fun _ => G).rank 0 (t • a) (m.mapAlgebraMap O), 0 < z ∧
      ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
        z ^ n < blockSize 0 (t • a) (m.mapAlgebraMap O) G x ∧
        mass (blockCoeff x m) ≤ exp (n / z * (∑ j, h j + 2) + logCardMinRowsColumns x) := by
  -- At `t = 0` the rank is `#κ`. Raising the shifts of the rows by `δ h`, for a small `δ`, adds
  -- less than `δ B`, and raising those of the columns by suitable bounds `c` adds less than
  -- one.
  set m' := m.mapAlgebraMap O
  let N := profileRank fun _ => G
  let B := ∑ j, h j + 1
  obtain ⟨δ, hδ, tangent⟩ : ∃ δ > 0, ∑ j, exp (δ * h j) < card κ + δ * B := by
    -- The left side has at `δ = 0` the value `#κ` and the slope `∑ h j < B`.
    have slope : Tendsto (fun δ => (∑ j, exp (δ * h j) - card κ) / δ) (𝓝[>] 0) (𝓝 (∑ j, h j)) := by
      simpa using tendsto_slope_sum_laplace (0, h ·)
    obtain ⟨δ, lt, pos : 0 < δ⟩ :=
      ((slope.eventually_lt_const (lt_add_one _)).and self_mem_nhdsWithin).exists
    exact ⟨δ, pos, by rwa [div_lt_iff₀' pos, sub_lt_iff_lt_add'] at lt⟩
  obtain ⟨c, columns, total : ∑ i, exp (c i) < card κ + 1⟩ := exists_sum_exp_lt rows
  -- No matrix has a larger rank than the identity on its rows or on its columns, and without
  -- profiles the identity has as its rank the sum of the exponentials of the shifts.
  have rows_lt := calc N.rank (0, δ * h ·) 0 m'
    _ ≤ ∑ j, exp (δ * h j) := by
        simpa [Function.comp_def] using! N.rank_const_le 1 (0, δ * h ·) 0 m'
    _ < card κ + δ * B := tangent
  have columns_lt := calc N.rank 0 (0, c ·) m'
    _ ≤ ∑ i, exp (c i) := by simpa [frames.eq_unfold] using! N.rank_zero_le m' 1 (0, c ·)
    _ < card κ + 1 := total
  -- Take `t`, `z` and a stage `S` at which the size exceeds `z`. Some block `x` is large.
  have onto : m'.mulVec.Surjective := m.mulVec_surjective_map _ hm
  filter_upwards [eventually_sum_le_of_rank_lt a onto (e := 0) rows_lt,
    eventually_sum_le_of_rank_lt a onto (d := 0) columns_lt] with t rows_sum columns_sum
  filter_upwards [self_mem_nhdsWithin, rows_sum, columns_sum]
    with z below ⟨hz, rows_sum⟩ ⟨_, columns_sum⟩
  refine ⟨hz, ?_⟩
  filter_upwards [tendsto_stageSize.eventually_const_lt below, rows_sum, columns_sum]
    with S (lt : z < stageSize S 0 (t • a) m' G) rows_sum columns_sum
  obtain ⟨n, x, large⟩ : ∃ (n : ℕ) (x : Fin n → _), z ^ n < blockSize 0 (t • a) m' G x := by
    by_contra! small
    exact lt.not_ge (stageSize_le_of_blockSize_le m' G hz.le small)
  -- The numbers `δ h` and `c` have small sums along `x`. Cancel `δ`.
  have rows_le : ∑ l, h (x l).1 ≤ n / z * B := by
    refine le_of_mul_le_mul_left ?_ hδ
    simpa [← mul_sum, mul_left_comm δ] using rows_sum n x large
  have columns_le : ∑ l, c (x l).2.1 ≤ n / z := by simpa using columns_sum n x large
  refine ⟨n, x, large, ?_⟩
  rw [show n / z * (∑ j, h j + 2) = n / z * B + n / z by ring]
  exact mass_blockCoeff_le (by positivity) rows columns rows_le columns_le

/-- **Product inequality for sizes**, the analogue for matrices of
`∑ w i log |a|_i + λ log ‖a‖ ≥ 0`. Let `F` be curved and homogeneous and obey Liouville's
inequality, as the `F` of step 2 does. Here `𝒱` consists of absolute values `|·|_i` and weights
`w i` for which this inequality holds on `𝓞 K`, with `λ = 𝒱.massCoeff > 0`, and `G ≤ F` is any local
functional. Let `m` have row labels zero, and let `z > 0`. Let the
following hold for all thin enough triangles (`lateStages`). A block of some `n`-th Kronecker power
of `m` has for `G` a size above `z ^ n`, and the norms of its entries add up to at most
`exp (n B / z)` times the number of its rows or of its columns, whichever is less. And `Z i`,
which takes the place of `|a|_i`, bounds the sizes of `m` (`stageSize`) for all functionals `G' ≤ F`
that belong to `|·|_i` (`LocalFunctional`). Then `z < ∑ w i Z i + λ (B + 1)`. The `1` pays
for the error in `eventually_size_mul_exp_le`. -/
theorem lt_sum_of_stageSize_le (hF : F.ObeysLiouville) {𝒱 : WeightedValuedPoints K}
    (price : 0 < 𝒱.massCoeff) (hz : 0 < z)
    (blocks : ∀ᶠ S in lateStages, ∃ (n : ℕ) (x : Fin n → κ × ι × Patterns S),
      z ^ n < blockSize 0 a (m.mapAlgebraMap O) G x ∧
      mass (blockCoeff x m) ≤ exp (n / z * B + logCardMinRowsColumns x)) {Z : 𝒱.ι → ℝ}
    (le : ∀ i, ∀ᶠ S in lateStages, ∀ G' : F.LocalFunctional (𝒱.valuedPoint i),
      stageSize S 0 a (m.mapAlgebraMap _) G' ≤ Z i) :
    z < ∑ i, 𝒱.weight i * Z i + 𝒱.massCoeff * (B + 1) := by
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  set l := 𝒱.massCoeff
  have spreads := eventually_size_mul_exp_le (F := F) k (div_pos price hz) 0 a m
  obtain ⟨S, ⟨n, x, large, mass_le⟩, le, spreads⟩ :=
    (blocks.and ((eventually_all.2 le).and spreads)).exists
  let μ := blockCoeff x m
  let M := logCardMinRowsColumns x
  -- Without its weight the block `E` has a size above `z ^ n / weight`. Let `exp ζ` lie in between.
  let E := blockLayout 0 a x
  let weight := blockWeight F 0 a x
  have unweighted : z ^ n / weight < E.size F μ := by
    grw [div_lt_iff₀' (exp_pos _), large, blockSize_mapAlgebraMap, size_algebraMap_le]
  obtain ⟨s, below, above⟩ := exists_between unweighted
  obtain ⟨ζ, rfl⟩ : ∃ ζ, exp ζ = s := ⟨log s, exp_log (below.trans_le' (by positivity))⟩
  -- Local functionals at `i` give it a size below `exp (y i)`.
  let y (i) := ζ + n / z * (Z i - z)
  have small (i) (G' : F.LocalFunctional (𝒱.valuedPoint i)) :
      E.size G'.functional (algebraMap (𝓞 K) (𝒱.valuedPoint i).Ω ∘ μ) < exp (y i) := by
    refine lt_of_mul_lt_mul_left (a := weight) ?_ (exp_nonneg _)
    calc _ = blockSize 0 a (m.mapAlgebraMap _) G' x := (blockSize_mapAlgebraMap x).symm
      _ ≤ z ^ n * exp (n / z * (Z i - z)) := blockSize_le_pow_mul_exp hz (by simp [le]) x
      _ < weight * exp ζ * exp (n / z * (Z i - z)) := by grw [(div_lt_iff₀' (exp_pos _)).1 below]
      _ = _ := by rw [mul_assoc, ← exp_add]
  have mean : ∑ i, 𝒱.weight i * y i = ζ + n / z * (∑ i, 𝒱.weight i * Z i - z) := by
    simp [y, mul_add, mul_sub, sum_add_distrib, ← sum_mul, mul_left_comm _ (n / z), ← mul_sum]
  -- Spreading gains `λ M`, and keeps Liouville's bound for each finite part.
  have liouville := calc exp (ζ + (l * M - n * (l / z)))
    _ < E.size F μ * exp (F.ghzRateOn k * M - n * (l / z)) := by grw [exp_add, above, rate]
    _ ≤ exp (∑ i, 𝒱.weight i * y i + l * (n / z * B + M)) :=
        spreads n x _ (size_spread_le keeps rate E mass_le small)
  -- The terms `ζ` and `λ M` cancel. What is left is `n / z` times the claim.
  refine lt_of_mul_lt_mul_left ?_ (show 0 ≤ n / z by positivity)
  linear_combination exp_lt_exp.1 liouville + mean

variable (b a m) in
/-- **Nearly largest local sizes.** Let `F` be curved and homogeneous (`IsCurved`, `IsHomogeneous`),
`m` an integral matrix with row labels `b` and column labels `a`, and `ε > 0`. Let `F` have a local
functional at `u`, an absolute value on `O'` (`ValuedPoint`). Then one can choose local functionals
`G' S` at `u`, one for each stage `S`, such that at late stages every local functional at `u` gives
`m` a size (`stageSize`) of at most `ε` plus the limit of the sizes for the `G' S` (`profileRank`).
The hypothesis `extension` says that a local functional `G` at another point `σ` agrees with `F` on
tensors over `𝓞 K`; the size for `G` bounds the local sizes at each stage. So the bounds `Z i` of
`lt_sum_of_stageSize_le` can be ranks, up to `ε`. -/
theorem exists_eventually_stageSize_le
    (extension : ∀ a, G.functional (.map (algebraMap (𝓞 K) σ.Ω) a) = F a)
    (u : ValuedPoint O') [Nonempty (F.LocalFunctional u)] {ε : ℝ} (hε : 0 < ε) :
    ∃ G' : Stage → F.LocalFunctional u, ∀ᶠ S in lateStages,
      ∀ G'' : F.LocalFunctional u, stageSize S b a (m.mapAlgebraMap O') G'' ≤
        (profileRank G').rank b a (m.mapAlgebraMap O') + ε := by
  -- The sizes at a stage are bounded by that for `G`, which has the values of `F`. Choose `G' S`
  -- within `ε / 2` of their supremum.
  let size (S) (G' : F.LocalFunctional u) := stageSize S b a (m.mapAlgebraMap O') G'
  have bounded (S) : BddAbove (.range (size S)) :=
    ⟨_, Set.forall_mem_range.2 (stageSize_le_of_localFunctional extension)⟩
  choose G' (near : ∀ S, iSup (size S) - ε / 2 < size S (G' S)) using
    fun S => exists_lt_of_lt_ciSup (sub_lt_self (iSup (size S)) (half_pos hε))
  have close : ∀ᶠ S in lateStages,
      size S (G' S) ≤ (profileRank G').rank b a (m.mapAlgebraMap O') + ε / 2 :=
    tendsto_stageSize.eventually_le_const (lt_add_of_pos_right _ (half_pos hε))
  exact ⟨G', close.mono fun S _ G'' => by linarith [le_ciSup (bounded S) G'', near S]⟩

end Array

/-- **The product inequality**, or Hadamard's bound up to a fixed error. Let `v` be a surjective
integral matrix with at least one row, `p` the labels of its columns, and `P` a nonempty finite set
of primes. Then for some families `(t, N, N_𝔭)` (`RankFamily`) with one rank `N` and arbitrarily
small scales `t > 0` the weighted loss (`weightedLoss`) obeys
`∑ 𝔭 ∈ P, w_𝔭 (N(t) - N_𝔭(t)) / t ≤ ∑ j, log ∑ i, house (v j i) + 4`, where
`w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`, and `N(t)`, `N_𝔭(t)` are the ranks of `v` over `K` and at `𝔭`
after its column labels are multiplied by `t`. The rows, the columns, the spreading and the choice
of the local functionals cost one each; it matters only that the error does not depend on `v`, `p`
and `P`. -/
theorem RankFamily.frequently_weightedLoss_le {K ρ κ : Type} [Field K] [NumberField K] [Fintype ρ]
    [Fintype κ] [Nonempty ρ] {v : Matrix ρ κ (𝓞 K)} {P p} (hv : v.mulVec.Surjective)
    (hP : P.Nonempty) :
    ∃ᶠ i in smallScaleFilter K, weightedLoss P v p i ≤ ∑ j, log (mass (v j)) + 4 := by
  -- The rank `N` over `K` is that of an extension `G₀` of `F` to the trivial valued point.
  obtain ⟨F, _, _, hF : F.ObeysLiouville⟩ := exists_obeysLiouville K
  let w₀ : ValuedPoint K := ⟨1, Valuation.one_apply_le_one⟩
  have trivial (a : 𝓞 K) (ne : a ≠ 0) : w₀.val a = 1 := Valuation.one_apply_of_ne_zero (by simpa)
  obtain ⟨G₀, extension⟩ := F.exists_localFunctional_eq trivial hF
  let N := profileRank fun _ => G₀
  -- For each small scale `t` we need a family `L` with the rank `N`.
  let H := ∑ j, log (mass (v j))
  suffices ∀ᶠ t in 𝓝[>] 0, ∃ L : RankFamily K,
      (L.rank, L.scale) = (N, t) ∧ weightedLoss P v p L ≤ H + 4 from
    frequently_comap.2 <| (frequently_curry_iff _).2 <| frequently_top.2 ⟨N, this.frequently⟩
  -- Fix valued points `w 𝔭` above the primes. In `𝒱` those of `P` have the weights `w_𝔭 / W`, and
  -- the coefficient `λ` is `t / W`.
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds <|
    eventually_exists_pow_lt_blockSize G₀ p hv fun j => le_exp_log (mass (v j))]
    with t (ht : 0 < t) blocks
  choose w hw using fun 𝔭 =>
    exists_valuedPoint_val_eq_exp_ord (K := K) (t := t) (AlgebraicClosure K) 𝔭 ht
  obtain ⟨W, total⟩ : ∃ W, ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = W := ⟨_, rfl⟩
  have pos : 0 < W := total ▸ sum_pos (fun 𝔭 _ => 𝔭.normalizedLogNorm_pos) hP
  let 𝒱 : WeightedValuedPoints K := .ofPrimes ht hw total pos
  have price : 0 < 𝒱.massCoeff := mul_pos (inv_pos.2 pos) ht
  -- At each prime, taken alone, there are local functionals. The ranks `M 𝔭` are limits for those
  -- that give `v` the largest size, up to `λ`.
  have nonempty (𝔭) : Nonempty (F.LocalFunctional (w 𝔭)) := by
    simpa [WeightedValuedPoints.ofPrimes] using! exists_nonempty_localFunctional
      (.ofPrimes ht hw (sum_singleton _ 𝔭) 𝔭.normalizedLogNorm_pos) hF
  choose G largest using fun 𝔭 => exists_eventually_stageSize_le v 0 (t • p) extension (w 𝔭) price
  let M (𝔭) := profileRank (G 𝔭)
  -- On integral matrices the `M 𝔭` lie below `N`, since at each stage a local functional gives at
  -- most the size that `G₀` gives.
  let L : RankFamily K :=
    { scale := t
      rank := N
      rankAt := M
      hasOrderGE 𝔭 e a mem := hasOrderGE_profileRank _ t fun ne => by
        -- For `a ≠ 0` in `𝔭 ^ e` the absolute value `exp (-t ord a)` is at most `exp (-t e)`.
        replace ne := ne_zero_of_map ne
        have order : e ≤ 𝔭.ord (a : K) := (𝔭.le_ord_iff_mem_pow ne).2 mem
        grw [hw 𝔭 a ne, ← order, Int.cast_natCast]
      rank_le 𝔭 b a m := le_of_tendsto_of_tendsto' tendsto_stageSize tendsto_stageSize fun S =>
        stageSize_le_of_localFunctional extension (G 𝔭 S) }
  -- Apply the product inequality for sizes to all `z` just below the rank `r`.
  let r := N.rank 0 (t • p) (v.mapAlgebraMap K)
  let Z (𝔭) := (M 𝔭).rank 0 (t • p) (v.mapAlgebraMap _)
  have product : r ≤ ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) + 𝒱.massCoeff * (H + 2 + 1) :=
    le_of_tendsto (tendsto_id.mono_left nhdsWithin_le_nhds) <| blocks.mono fun z ⟨hz, blocks⟩ =>
      (lt_sum_of_stageSize_le hF price hz blocks (largest ·.1)).le
  -- Times `λ = t / W`, the loss is the mean of the `r - Z 𝔭` for the weights of `𝒱`, which add up
  -- to one. Cancel `λ`.
  have terms : weightedLoss P v p L = ∑ 𝔭 : P, 𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t) := by
    simp [weightedLoss, GaussianRank.dilationSlope, ← sum_coe_sort P, ← sub_div, L, r, Z]
  have loss := calc 𝒱.massCoeff * weightedLoss P v p L
    _ = ∑ 𝔭 : P, W⁻¹ * t * (𝔭.1.normalizedLogNorm * ((r - Z 𝔭) / t)) := terms ▸ mul_sum ..
    _ = ∑ 𝔭 : P, W⁻¹ * 𝔭.1.normalizedLogNorm * (r - Z 𝔭) := sum_congr rfl fun _ _ => by field
    _ = ∑ i : 𝒱.ι, 𝒱.weight i * (r - Z i.1) := rfl
    _ = r + 𝒱.massCoeff - ∑ i, 𝒱.weight i * (Z i.1 + 𝒱.massCoeff) := by
        simp [mul_sub, mul_add, sum_add_distrib, ← sum_mul]
    _ ≤ 𝒱.massCoeff * (H + 4) := by linear_combination product
  exact ⟨L, rfl, le_of_mul_le_mul_left loss price⟩

end Gaussian

