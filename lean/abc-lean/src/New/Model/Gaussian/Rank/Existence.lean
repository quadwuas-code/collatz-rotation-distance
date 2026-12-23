import Lib.Topology.Ultralimit
import New.Model.Gaussian.Rank.Defs
import New.Model.Gaussian.Rank.MatrixLayout

/-!
# Existence of Gaussian ranks

The picture, drawn in the head of `Rank.MatrixLayout`, which should be read first: the rows of a
matrix are spread along one short edge in the plane and the columns along another at distance about
one, and the functional gives this tensor a size. This file lets the edges shrink and so constructs
Gaussian ranks (`GaussianRank`), the link in step 3 (Gaussian model) between the geodesic functional
`F` of step 2 and the log volumes. Here `F` is homogeneous (`IsHomogeneous`: dilating the plane by
`c` raises values to the power `c`) and curved (`IsCurved`: its norm has
`‖(t, 1)‖ = 1 + t² + o(t²)`). The ring `O` of entries has a non-archimedean absolute value `σ ≤ 1`
(`ValuedPoint`). At a stage `S` (`Stage`) a labelled matrix (an array) is drawn on two short edges,
and `stageSize` is its size for a local functional `G S` of `F` at `σ` (`LocalFunctional`). It may
vary with `S`, because `ProductFormula.Rank`, which uses this file, chooses the functionals at
primes stage by stage.

Main result (`profileRank`): the limit `N` of the sizes along the ultrafilter
`lateStages`, where the edges shrink to two points at distance one, is a Gaussian rank. The laws:
* `N(p m q) ≤ N(m)` if `p`, `q` keep profiles and raise no shift (`HasArrayRank.mul_mul`);
* `N(∑ mⱼ) ≤ ∑ N(mⱼ)` (`HasArrayRank.sum`), and the reverse for the diagonal blocks of a triangular
  matrix (in `profileRank`);
* convexity in the coefficients and shifts of labels in fixed frames (`HasArrayRank.convex`);
* invariance under local permutations (in `profileRank`, by `stageSize_smul` of `MatrixLayout`);
* `N(1) = exp (α + β + siteVariance (ξ - η) / 2)` in a frame (`hasArrayRank_frame`).

They also show that the limit exists (`tendsto_stageSize`). The last section
(`hasOrderGE_profileRank`) shows that `N` sees the absolute value of `σ`.
-/

open Filter Finset Tensor Real Matrix Topology Discrete Discrete.PartitionProfile NumberField
open Fintype (card)
open scoped NNReal

noncomputable section

namespace Gaussian

open Layout

variable {K O κ κ' ι ι' J : Type} [Field K] [NumberField K] [CommRing O] [Algebra (𝓞 K) O]
  [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι'] [Fintype J] {F : GeodesicFunctional (𝓞 K)}
  {σ : ValuedPoint O} (G : Stage → F.LocalFunctional σ) (b : κ → Label) (a : ι → Label)
  (m : Matrix κ ι O)

/-- The sizes of the labelled matrix `m` converge to `y` at late stages. -/
abbrev HasArrayRank (y : ℝ) : Prop := Tendsto (fun S => stageSize S b a m (G S)) lateStages (𝓝 y)

variable {G b a m} {y y' : ℝ}

/-! ### Upper bounds

Convergence is proved only later, from these bounds. So they have the form
`∃ z ≤ y, HasArrayRank … z`: the sizes converge, with a limit at most `y`. -/

/-- Sizes that lie below a convergent family are bounded, so they converge along the ultrafilter. -/
theorem exists_hasArrayRank_of_le {f} (hf : Tendsto f lateStages (𝓝 y))
    (le : ∀ᶠ S in lateStages, stageSize S b a m (G S) ≤ f S) : ∃ z ≤ y, HasArrayRank G b a m z :=
  have bounded : ∀ᶠ S in lateStages, ‖stageSize S b a m (G S)‖ ≤ y + 1 := by
    filter_upwards [le, hf.eventually_le_const (lt_add_one y)] with S le near
    grw [norm_of_nonneg (stageSize_nonneg ..), le, near]
  have limit := Ultrafilter.tendsto_limUnder_of_norm_le _ bounded
  ⟨_, le_of_tendsto_of_tendsto limit hf le, limit⟩

/-- If the values at late stages converge to a number at most `y`, their limit is at most `y`. -/
theorem limUnder_le {f} : (∃ z ≤ y, Tendsto f lateStages (𝓝 z)) → limUnder lateStages f ≤ y
  | ⟨_, le, limit⟩ => limit.limUnder_eq.trans_le le

/-- **Convexity.** Fix local permutations `g` for the rows and `g'` for the columns (`frames`). Let
`m` have the rank `y` (`HasArrayRank`) for the coefficients and shifts `b` of the rows and `a` of
the columns, and `y'` for `b'`, `a'`. For a convex combination of the two families the rank exists
and is at most the combination of `y` and `y'`. -/
theorem HasArrayRank.convex [F.IsHomogeneous] {θ θ' : ℝ} {g g' b b' a a'}
    (h : HasArrayRank G (frames g b) (frames g' a) m y)
    (h' : HasArrayRank G (frames g b') (frames g' a') m y') (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) : ∃ z ≤ θ * y + θ' * y',
      HasArrayRank G (frames g (θ • b + θ' • b')) (frames g' (θ • a + θ' • a')) m z := by
  -- Block by block, the size is at most the weighted geometric mean of the two others, because the
  -- log weights and the layouts are affine in the labels.
  have weight := eventually_logWeight_smul_add_smul F add_eq
  refine exists_hasArrayRank_of_le ((h.const_mul θ).add (h'.const_mul θ')) ?_
  filter_upwards [eventually_mean_le g hθ hθ' add_eq b b',
    eventually_mean_le g' hθ hθ' add_eq a a',
    eventually_all.2 fun k => weight (g k) (b k) (b' k),
    eventually_all.2 fun i => weight (g' i) (a i) (a' i)] with S rows columns hb ha
  set b'' := θ • b + θ' • b'
  set a'' := θ • a + θ' • a'
  let Z (b a) := stageSize S (frames g b) (frames g' a) m (G S)
  suffices geometric : Z b'' a'' ≤ Z b a ^ θ * Z b' a' ^ θ' from
    geometric.trans (geom_mean_le_arith_mean2_weighted hθ hθ' (by bound) (by bound) add_eq)
  refine stageSize_le_of_blockSize_le m _ (by bound) fun n x => ?_
  -- The size of the block of `x` is its weight `w` times the size `z` of its unscaled entries.
  let w (b a) := blockWeight F (frames g b) (frames g' a) x
  let z (b a) := (blockLayout (frames g b) (frames g' a) x).size (G S).functional
      (algebraMap O σ.Ω ∘ blockCoeff x m)
  have affine : w b'' a'' = w b a ^ θ * w b' a' ^ θ' := by
    -- Compare the exponents, position by position.
    simp only [w, blockWeight, ← exp_mul, ← exp_add, sum_mul, ← sum_add_distrib]
    congr! 2 with l
    simp only [frames, b'', a'', Pi.add_apply, Pi.smul_apply, hb, ha]
    ring
  have logConvex : z b'' a'' ≤ z b a ^ θ * z b' a' ^ θ' := by
    let L (b a) := arrayLayout S (frames g b) (frames g' a)
    have refines : (L b a).mean (L b' a') θ θ' ≤ (L b'' a'').partitionAt :=
      le_inf (mean_le_comap (rows _) _ inf_le_left inf_le_left)
        (mean_le_comap (columns _) _ inf_le_right inf_le_right)
    -- The layout of the block is the common refinement of the pullbacks of `L` to the positions.
    have position (b a l) : (blockLayout (frames g b) (frames g' a) x).partitionAt ≤
        ((L b a).comap fun y => y.1 l).partitionAt := fun _ _ _ known => known l
    exact size_le_rpow_mul_rpow _ hθ hθ' add_eq fun p _ _ known l =>
      mean_le_comap refines _ (position b a l) (position b' a' l) p known
  have block (b a) : w b a * z b a ≤ Z b a ^ n := blockSize_le_pow ..
  calc w b'' a'' * z b'' a'' ≤ w b a ^ θ * w b' a' ^ θ' * (z b a ^ θ * z b' a' ^ θ') := by
        grw [affine, logConvex]
    _ = (w b a * z b a) ^ θ * (w b' a' * z b' a') ^ θ' := by
        rw [mul_mul_mul_comm, ← mul_rpow, ← mul_rpow] <;> bound
    _ ≤ (Z b a ^ n) ^ θ * (Z b' a' ^ n) ^ θ' := by grw [block, block] <;> bound
    _ = (Z b a ^ θ * Z b' a' ^ θ') ^ n := by rw [mul_pow, rpow_pow_comm, rpow_pow_comm] <;> bound

omit [Fintype κ] [Fintype ι] in
/-- A matrix that raises no shift (`RespectsLabels`) meets the weaker condition `RespectsLabelsAt`,
in which small entries may raise shifts, as all entries have absolute value at most one. -/
theorem _root_.Matrix.RespectsLabels.respectsLabelsAt (h : m.RespectsLabels a b) :
    m.RespectsLabelsAt σ a b := fun k i ne => (h k i ne).imp_right fun lower => by
  grw [σ.le_one, NNReal.coe_one, one_mul, lower]

/-- **Operations** on rows and columns that respect the labels do not raise the rank. -/
theorem HasArrayRank.mul_mul (h : HasArrayRank G b a m y) {b' a'} {p : Matrix κ' κ O}
    {q : Matrix ι ι' O} (hp : pᵀ.RespectsLabelsAt σ b' b) (hq : q.RespectsLabelsAt σ a' a) :
    ∃ z ≤ y, HasArrayRank G b' a' (p * m * q) z := by
  -- The edges shrink to points, so sharing an index along them is free in the limit.
  have free {E o} (short : Tendsto E lateStages (𝓝 {o})) (d) :
      Tendsto (fun S => exp (F.ghzRateOn (E S) * d)) lateStages (𝓝 1) := by
    simpa using (((F.continuous_ghzRateOn.tendsto _).comp short).mul_const d).rexp
  refine exists_hasArrayRank_of_le ?_ (.of_forall fun _ => stageSize_mul_mul_le _ _ hp hq)
  simpa using (h.mul (free tendsto_fullEdges.snd_nhds _)).mul (free tendsto_fullEdges.fst_nhds _)

/-- If `f j` tends to `y j` at late stages and `V` to one, then `(∑ j, f j ^ (1 / V)) ^ V` tends to
`∑ j, y j`. At a stage the rules for sums and triangular blocks hold for `size ^ (1 / V)`, where `V`
is the rate of the two edges (`size_sum_le`, `rpow_sum_le_size_of_triangular`). -/
theorem tendsto_rpow_sum {f : J → Stage → ℝ} {y : J → ℝ} {V : Stage → ℝ}
    (h : ∀ j, Tendsto (f j) lateStages (𝓝 (y j))) (hV : Tendsto V lateStages (𝓝 1)) :
    Tendsto (fun S => (∑ j, f j S ^ (V S)⁻¹) ^ V S) lateStages (𝓝 (∑ j, y j)) := by
  simpa using (tendsto_finsetSum _ fun j _ => (h j).rpow (hV.inv₀ one_ne_zero) (by simp)).rpow hV
    (.inr one_pos)

variable [F.IsCurved]

variable (G) in
/-- The rate of the two edges tends to one, the distance of their limits; the local functionals have
the rates of `F`. -/
theorem tendsto_rate_fullEdges :
    Tendsto (fun S => (G S).functional.ghzRateOn S.fullEdges) lateStages (𝓝 1) := by
  have ends : F.ghzRateOn {rowStart, -rowStart} = 1 := by
    norm_num [F.ghzRateOn_pair, F.dist_eq_norm_sub, rowStart]
  simp only [GeodesicFunctional.LocalFunctional.ghzRateOn_eq]
  exact (F.continuous_ghzRateOn.tendsto' _ _ ends).comp
    (tendsto_fullEdges.fst_nhds.sup_nhds tendsto_fullEdges.snd_nhds)

/-- **Sums.** The rank is subadditive. -/
theorem HasArrayRank.sum {m : J → Matrix κ ι O} {y : J → ℝ}
    (h : ∀ j, HasArrayRank G b a (m j) (y j)) :
    ∃ z ≤ ∑ j, y j, HasArrayRank G b a (∑ j, m j) z := by
  refine exists_hasArrayRank_of_le (tendsto_rpow_sum h (tendsto_rate_fullEdges G))
    (((tendsto_rate_fullEdges G).eventually_const_lt one_pos).mono fun S pos => ?_)
  -- The scaled entries of the sum are the sums of the scaled entries.
  have coeff : arrayCoeff S F σ b a (∑ j, m j) = ∑ j, arrayCoeff S F σ b a (m j) := by
    simp [funext_iff, arrayCoeff, Matrix.sum_apply, mul_sum]
  simpa [stageSize, coeff] using size_sum_le (G S).functional (L := arrayLayout S b a) pos _

/-! ### The rank -/

variable [F.IsHomogeneous]

/-- **Gaussian limit.** Label the row of the matrix `(1)` by `frame g (η, β)` and its column by
`frame g (ξ, α)`: after one local permutation `g` the two profiles give the site `n` the real
coefficients `η n` and `ξ n`, and the shifts (log weights) are `β` and `α`. The rank is
`laplace (ξ - η, α + β) = E exp (X + α + β)` for a centred Gaussian `X` of variance
`siteVariance (ξ - η) = ∑ n, (ξ n - η n)² log (q n)`, where the site `n` has `q n` symbols. -/
theorem hasArrayRank_frame (g η ξ β α) : HasArrayRank G (fun _ : Unit => frame g (η, β))
    (fun _ : Unit => frame g (ξ, α)) 1 (laplace (ξ - η, α + β)) := by
  -- The log size of the entry is `E η ξ`, and the weights take off `(E η η + E ξ ξ) / 2`. So each
  -- site `n` adds its net rate (`Stage.netRate`), which tends to half a square.
  have squares : siteVariance (ξ - η) / 2 = ∑ n ∈ (ξ - η).support, (η n - ξ n) ^ 2 / 2 * log n.1 :=
    (sum_div ..).trans (sum_congr rfl fun _ _ => by simp; ring)
  rw [laplace, squares]
  refine .congr' ?_
    ((tendsto_finsetSum _ fun _ _ => (tendsto_netRate F ..).mul_const _).const_add _).rexp
  filter_upwards [tendsto_sites.eventually_ge_atTop (ξ - η).support,
    eventually_entrySize_eq σ.Ω g η ξ, eventually_entrySize_eq (𝓞 K) g η η,
    eventually_entrySize_eq (𝓞 K) g ξ ξ] with S inside entry row column
  let E (η ξ : Site →₀ ℝ) :=
    S.count * ∑ n ∈ S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1
  calc _ = exp (α + β + ∑ n ∈ S.sites, S.netRate F (η n) (ξ n) * log n.1) := by
        -- The other sites have the net rate zero.
        rw [sum_subset inside (by simp +contextual [Stage.netRate, sub_eq_zero])]
    _ = exp (β - E η η / 2 + (α - E ξ ξ / 2) + E η ξ) := by
        simp only [E, Stage.netRate, mul_assoc, sub_mul, div_mul_eq_mul_div, add_mul, ← mul_sum,
          sum_sub_distrib, ← sum_div, sum_add_distrib]
        ring_nf
    _ = exp (logWeight S F (frame g (η, β)) + logWeight S F (frame g (ξ, α))) *
          entrySize S (G S).functional (g • ofCoeffs η) (g • ofCoeffs ξ) := by
        simp only [E, logWeight, frame, entry, row, column, (G S).ghzRateOn_eq, log_exp, exp_add]
    _ = _ := by
        rw [← size_realPower_smul, stageSize]
        exact congrArg _ (by simp [funext_iff, arrayCoeff])

/-- **The sizes of every labelled matrix converge.** Along an ultrafilter it is enough to bound
them. A matrix is a sum of single entries, each obtained from the matrix `(1)` by operations. The
row and the column of `(1)` may lie in different frames, with the coefficients `η` and `ξ`. But the
zero profile lies in every frame, so the pairs `(2 η; 0)` and `(0; 2 ξ)` have the Gaussian value
(`hasArrayRank_frame`), and convexity bounds their mean `(η; ξ)`. -/
theorem tendsto_stageSize :
    HasArrayRank G b a m (limUnder lateStages fun S => stageSize S b a m (G S)) := by
  -- First the matrix `(1)` with any row label `x` and column label `y`.
  classical
  let one : Matrix Unit Unit O := 1
  have pair (x y) : ∃ z, HasArrayRank G (fun _ => x) (fun _ => y) one z := by
    obtain ⟨g, ⟨η, β⟩, rfl⟩ := exists_frame x
    obtain ⟨g', ⟨ξ, α⟩, rfl⟩ := exists_frame y
    have left := hasArrayRank_frame (G := G) g ((2 : ℝ) • η) 0 β α
    have right := hasArrayRank_frame (G := G) g' 0 ((2 : ℝ) • ξ) β α
    -- The zero profile lies in all frames.
    rw [frame_zero, ← frame_zero g'] at left
    rw [frame_zero, ← frame_zero g] at right
    obtain ⟨z, -, limit⟩ := left.convex (g := fun _ => g) (g' := fun _ => g') right
      one_half_pos.le one_half_pos.le (add_halves 1)
    exact ⟨z, by simpa [frames.eq_unfold, ← two_mul] using limit⟩
  -- A matrix is the sum of its entries, and each is a column times `1` times a row.
  have entry (k i) :
      ∃ z, HasArrayRank G b a (single k () (1 : O) * one * single () i (m k i)) z := by
    obtain ⟨_, limit⟩ := pair (b k) (a i)
    refine (limit.mul_mul ?_ ?_).imp fun _ => And.right <;>
      exact RespectsLabels.respectsLabelsAt (by simp +contextual [RespectsLabels, single_apply])
  choose y entry using entry
  obtain ⟨z, -, limit⟩ := HasArrayRank.sum fun x : κ × ι => entry x.1 x.2
  exact tendsto_nhds_limUnder
    ⟨z, by simpa [one, Fintype.sum_prod_type, ← matrix_eq_sum_single] using limit⟩

variable (G)

/-- **The rank of matrices labelled by profiles** (`PartitionProfile`, the stand-ins for Gaussian
variables). Here `F` is a homogeneous, curved geodesic functional, `σ` a valued point of the ring
`O` of entries, and `G S` a local functional of `F` at `σ` for each stage `S`. The rank of `m` with
row labels `b` and column labels `a` is the limit of the sizes `stageSize` for `G S` along the
ultrafilter `lateStages`. It has the laws of a `GaussianRank`: the three inequalities of
`SylvesterRank` (operations, sums, triangular blocks), convexity in the labels, the Gaussian value
on one entry, and invariance under permutations of the patterns on finitely many sites
(`LocalPerm`). -/
def profileRank : GaussianRank O where
  rank b a m := limUnder lateStages fun S => stageSize S b a m (G S)
  rank_mul_mul_le _ _ _ hp hq :=
    limUnder_le (tendsto_stageSize.mul_mul hp.respectsLabelsAt hq.respectsLabelsAt)
  rank_sum_le _ _ _ := limUnder_le (HasArrayRank.sum fun _ => tendsto_stageSize)
  sum_le_rank b a m d d' triangular := by
    -- The maps `d`, `d'` sort the rows and the columns into numbered blocks. At a stage the law
    -- holds for `size ^ (1 / V)`, and the rate `V` of the two edges tends to one.
    refine le_of_tendsto_of_tendsto
      (tendsto_rpow_sum (fun _ => tendsto_stageSize) (tendsto_rate_fullEdges G)) tendsto_stageSize
      (((tendsto_rate_fullEdges G).eventually_const_lt one_pos).mono fun S rate_pos => ?_)
    -- Each point of the two edges knows the block of the row or that of the column of a sample.
    let L := arrayLayout S b a
    have rows (p) (hp : p ∈ S.fullEdge _) : L.partitionAt p ≤ .ker fun (k, _, _) => d k :=
      fun _ _ same => congrArg d (same.1 hp).1
    have columns (p) (hp : p ∈ S.fullEdge _) : L.partitionAt p ≤ .ker fun (_, i, _) => d' i :=
      fun _ _ same => congrArg d' (same.2 hp).1
    have scaled (s) (ne : arrayCoeff S F σ b a m s ≠ 0) : d' s.2.1 ≤ d s.1 :=
      triangular _ _ (ne_zero_of_map (right_ne_zero_of_mul ne))
    have stage := rpow_sum_le_size_of_triangular (G S).functional (rows _ start_mem_edge)
      (columns _ start_mem_edge) (fun p => .imp (rows p) (columns p)) scaled rate_pos
    unfold stageSize arrayCoeff at *
    simpa [apply_ite (algebraMap O σ.Ω), L, Stage.fullEdges] using stage
  convexOn_prod _ _ _ := ⟨convex_univ, fun _ _ _ _ _ _ hθ hθ' add_eq =>
    limUnder_le (tendsto_stageSize.convex tendsto_stageSize hθ hθ' add_eq)⟩
  rank_frame_one _ _ _ := (hasArrayRank_frame ..).limUnder_eq
  rank_localPerm_smul g _ _ _ := by
    refine (tendsto_stageSize.congr' ?_).limUnder_eq
    filter_upwards [tendsto_sites.eventually g.eventually_mem_localPermsOn] with _ hg
    exact (stageSize_smul _ _ hg).symm

/-! ### The order of a scalar -/

/-- **The rank sees the absolute value.** Let `t ≥ 0` be a scale, and let `a ∈ O` have
`|a| ≤ exp (-t e)` at `σ` (nothing is asked of `a = 0`). Give all rows and columns the profile zero
and the row the shift `0`. Let `N` be the rank of the row `(a 1)` with the column shifts `0`,
`-t e`, and `N'` that of `(1)` with the column shift `-t e`. Then `(N - 1) / t = (N' - 1) / t`, so
`N = N'` if `t > 0`. These quotients are values of the log volume `dilationSlope t`, with `1` the
number of rows, and their equality is `HasOrderGE a e`. The case `|a| = exp (-t ord_𝔭 a)`,
`a ∈ 𝔭 ^ e` fills the field `RankFamily.hasOrderGE`. -/
theorem hasOrderGE_profileRank (t : ℝ≥0) {a : O} {e : ℝ}
    (size : a ≠ 0 → σ.val a ≤ exp (-(t * e))) :
    ((profileRank G).dilationSlope t).HasOrderGE a e := by
  -- Both slopes are `(rank - 1) / t`, so compare the ranks. The matrix `v = (a 1)` has the
  -- submatrix `1`, and it is itself the column operation that makes it from this last column.
  let N := profileRank G
  let one : Matrix Unit Unit O := 1
  let v := (a • one).bordered
  let p : Unit → Label := fun _ => (0, -e)
  let p' : Unit ⊕ Unit → Label := Sum.elim 0 p
  suffices ranks : N.rank 0 (t • p') v = N.rank 0 (t • p) one from
    congrArg (fun r : ℝ => (r - Fintype.card Unit) / t) ranks
  have lower : N.rank 0 (t • p) one ≤ N.rank 0 (t • p') v :=
    N.rank_submatrix_le 0 (t • p') v id .inr (columns := by simp [p'])
  refine le_antisymm ?_ lower
  have rows : oneᵀ.RespectsLabelsAt σ 0 0 := RespectsLabels.respectsLabelsAt .const
  -- For the entry `a` the condition on the labels is `|a| exp 0 ≤ exp (-t e)`.
  have columns : v.RespectsLabelsAt σ (t • p') (t • p) := by
    simpa [v, one, p, p', RespectsLabelsAt] using! size
  have limit : HasArrayRank G 0 (t • p) one (N.rank 0 (t • p) one) := tendsto_stageSize
  calc N.rank 0 (t • p') v = N.rank 0 (t • p') (one * one * v) := by simp [one]
    _ ≤ N.rank 0 (t • p) one := limUnder_le (limit.mul_mul rows columns)

end Gaussian
