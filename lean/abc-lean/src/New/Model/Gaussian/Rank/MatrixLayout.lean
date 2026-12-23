import New.Model.Gaussian.Rank.Edge
import New.Model.Gaussian.Profile.Frame
import New.Model.Geodesic.ValuedPoints.BaseChange

/-!
# The size of a labelled matrix drawn in the plane

This file defines the finite approximations, the stage sizes (`stageSize`), whose limit is the
Gaussian rank of step 3 (`Rank.Existence`). A matrix `m` over `O`, with a label (profile, real
shift) on each row and column (an *array* in Lean names), becomes a layout (`Layout`): a partition
of samples at each point of the plane, which says what the point knows. A `Stage` gives two short
edges that run from `B` and `A` towards `0`, finitely many sites and a number `M`. A sample
`(k, i, w)` is a row, a column and a list `w` of `M` patterns (a symbol at each site). In the
picture the triangle `0 A B` of `Rank.Edge` is drawn flat.

```
   B •━━━━━━┿━━━━━━•  ·  ·  ·  0  ·  ·  ·  •━━━━━━┿━━━━━━• A
         level t                               level t
   edge of the rows                        edge of the columns
   knows k, and what the profile           knows i, and what the profile
   of row k knows of w at level t          of column i knows of w at level t
```

The coefficient of the sample is `m k i`, scaled by the weights of row and column (`arrayCoeff`).
Real weights need room: `σ` is a *valued point* (`ValuedPoint`), a non-archimedean absolute value
`≤ 1` on `O`, such as `exp (-t ord_𝔭)` or the trivial one, and not a point of the plane.
Its ring `σ.Ω` (not a sample set) has an element `σ.realPower w` of absolute value `exp w` for each
real `w`. Then `stageSize` is the size for a functional `G` over `σ.Ω`. Without sites and shifts the
`n × n` identity is the unit tensor on the two edges, of size `n ^ V`; the edges shrink to two
points at distance one, so `V → 1` and the size tends to the rank. The weights (`logWeight`) come
from one functional `F` over `𝓞 K`, of which `G` is a local functional (`LocalFunctional`), so that
sizes for different `σ` can be compared. Here `𝓞 K` is the ring of integers of a number field,
trivially valued, and `O` is an `𝓞 K`-algebra, in use `K` or the ring of all algebraic integers.

Why patterns act as random weights: take the matrix `(1)` and one site with `q` symbols, with the
coefficient `s` for the row and `t` for the column. Each of the `M` symbols is known on the two
edges up to the levels `s` and `t`, so the size is `q ^ (M V(s, t))` for the rate `V(s, t)` of that
set. The weights divide by the square roots of the cases `s, s` and `t, t`. What remains tends to
`q ^ ((s - t)² / 2)` (`tendsto_netRate`), which is `E exp (X - Y)` for `X = t Z`, `Y = s Z` and a
centred Gaussian `Z` of variance `log q`. The limits in these comments are for `F` homogeneous and
curved (`IsHomogeneous`, `IsCurved`).

Invariance under local permutations, which true Gaussian variables lack (`GaussianModel`), is free
here: the layout sees only partitions, and a permutation renames the patterns (`stageSize_smul`).
The work lies in the other laws: `eventually_entrySize_eq` serves the value on one entry,
`stageSize_mul_mul_le` operations, and `eventually_mean_le` with the blocks of the last section
convexity. `ProductFormula.Rank` and `Spreading.Triangle` also use the blocks.
-/

open Filter Finset Tensor Matrix Real Discrete Discrete.PartitionProfile MulAction NumberField
open Fintype (card)
open scoped Classical NNReal

noncomputable section

namespace Gaussian

open Layout

variable {K O κ κ' ι ι' : Type} (S : Stage) (o : Plane)

/-! ### One edge -/

/-- The lists of `S.count` patterns on the sites `S.sites`. Such a list is the random part of a
sample, common to row and column. A pattern `w` is read as the point `ω[w]` of `SampleSpace` that is
zero at all other sites (`ofPattern`). -/
abbrev Patterns : Type := Fin S.count → Pattern S.sites

local notation "ω[" w "]" => ofPattern _ w

/-- The partitions for the rows, or the columns, of a matrix, at the points `p` of the edge
`S.fullEdge o`. The index `i` has a profile `(a i).1`, a family of partitions of `SampleSpace`
indexed by the real level `t`. The point `p` stands for the least `t` with `p ∈ S.edgeUntil t o`
(the start `o` lies in all of these and stands for all `t`).
It separates pairs (index, list of patterns) with different indices, and for the index `i` it
applies the partition `(a i).1 t` to each pattern of the list (`refineFibers`). Example: for the
profile `ofCoeffs ξ` the symbols at a site `n` of the stage are known from the start up to the level
`ξ n` and forgotten after it. For partitions `≤` means finer: `⨅` is the common refinement, `⊥` is
discrete, and `Y ≤ .ker c` says that `Y` knows the function `c`. -/
@[simps! support] def fullEdgeLayout (a : ι → Label) : Layout (ι × Patterns S) :=
  .on (S.fullEdge o) fun p => .refineFibers Prod.fst fun i =>
    ⨅ (t) (_ : p ∈ S.edgeUntil t o) (l), ((a i).1 t).comap (ω[·.2 l])

section FullEdge

variable {S o} {a : ι → Label} {g : ι → LocalPerm} {p : Plane} {v w : ι × Patterns S}

/-- The partition at `p`, written out. -/
theorem partitionAt_fullEdgeLayout :
    (fullEdgeLayout S o a).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧
      ∀ t, p ∈ S.edgeUntil t o → ∀ l, (a v.1).1 t ω[v.2 l] ω[w.2 l]) :=
  imp_congr_right fun _ => and_congr_right' (by simp only [Setoid.iInf_iff, Setoid.comap_rel])

/-- The start of the edge knows the index and the whole list of patterns. -/
theorem fullEdgeLayout_start : (fullEdgeLayout S o a).partitionAt o ≤ ⊥ := fun _ _ same =>
  have ⟨index, letter⟩ := partitionAt_fullEdgeLayout.1 same start_mem_edge
  Prod.ext index <| funext fun l => Function.LeftInverse.injective (pattern_updateFinset 0)
    (eq_of_forall _ (letter · start_mem_edge l))

/-- What a point of the edge knows, in coordinates. Let the index `i` have the label
`frame (g i) (a i)`, with the coefficients `ξ = (a i).1`. The point knows the index and, after the
local permutation `(g i)⁻¹`, the symbols at each site `n` such that the level `ξ n` lies at the
point or beyond. -/
theorem partitionAt_fullEdgeLayout_frames {a} :
    (fullEdgeLayout S o (frames g a)).partitionAt p v w ↔ (p ∈ S.fullEdge o → v.1 = w.1 ∧ ∀ l n,
      p ∈ S.edgeUntil ((a v.1).1 n) o → (g v.1).1.symm ω[v.2 l] n = (g v.1).1.symm ω[w.2 l] n) := by
  rw [partitionAt_fullEdgeLayout]
  refine imp_congr_right fun _ => and_congr_right' ⟨fun h l n mem => ?_, fun h t mem l => ?_⟩
  · exact ofCoeffs_iff.1 (h _ mem l) n le_rfl
  · exact ofCoeffs_iff.2 fun n later => h l n (edge_mono (by gcongr) mem)

/-- At late stages all coefficients `ξ n`, read as levels, lie between the start and the end of the
edge. -/
theorem eventually_edgeUntil_le (ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ n,
    S.ε + S.ε ^ 2 * ξ n ∈ Set.Icc 0 1 ∧ ∀ o, S.edgeUntil (ξ n) o ≤ S.fullEdge o := by
  filter_upwards [ξ.finite_range.eventually_all.2 fun t _ =>
    tendsto_ε.eventually (eventually_mem_Ioo t)] with S fits n
  have ⟨⟨_, early⟩, _⟩ := fits _ ⟨n, rfl⟩
  exact ⟨by grind, fun o => edge_mono early.le⟩

variable (g) in
/-- **The mean of two layouts refines the layout of the mean labels.** Fix a local permutation
`g i` for each index `i`, so that pairs `a i` of coefficients and a shift give labels
`frame (g i) (a i)` and a layout `L a` on the edge from `o`. Let `θ, θ' ≥ 0` have sum one.
Eventually along `lateStages`, for all `o`, the mean of `L a` and `L a'` (`Layout.mean`) refines
`L (θ a + θ' a')`: what the latter knows at `p` is determined by functions that both `L a` knows
at `q` and `L a'` at `q'`, for `p = θ q + θ' q'`. This serves convexity (`HasArrayRank.convex`). -/
theorem eventually_mean_le [Finite ι] {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ')
    (add_eq : θ + θ' = 1) (a a') : ∀ᶠ S in lateStages, ∀ o,
      let L (a) := fullEdgeLayout S o (frames g a)
      (L a).mean (L a') θ θ' ≤ (L (θ • a + θ' • a')).partitionAt := by
  -- Levels are laid along the edge by an affine map, so means of levels go to means of points.
  filter_upwards [eventually_all.2 fun i => eventually_edgeUntil_le (a i).1,
    eventually_all.2 fun i => eventually_edgeUntil_le (a' i).1]
    with S fits fits' o L p (i, x) (j, w) known
  -- The samples `(i, x)` and `(j, w)` agree in each function `c` that the first layout knows at `q`
  -- and the second at `q'`, if `p` is the mean of these points.
  have agree {Y : Type} (c : ι × Patterns S → Y) {q q'} (centre : θ • q + θ' • q' = p)
      (left : (L a).partitionAt q ≤ .ker c) (right : (L a').partitionAt q' ≤ .ker c) :
      c (i, x) = c (j, w) := mean_le centre left right known
  refine partitionAt_fullEdgeLayout_frames.2 fun hp : p ∈ S.fullEdge o => ?_
  -- The point `p` is a mean of `p` and `p`, where both layouts know the index.
  have index (a) : (L a).partitionAt p ≤ .ker Prod.fst := fun _ _ same => (same hp).1
  obtain rfl : i = j := agree Prod.fst (Convex.combo_self add_eq p) (index a) (index a')
  refine ⟨rfl, fun l n (mem : p ∈ S.edgeUntil (θ * (a i).1 n + θ' * (a' i).1 n) o) => ?_⟩
  show (g i).1.symm ω[x l] n = (g i).1.symm ω[w l] n
  -- The point `p` comes before the mean of the two levels of `n`. As levels are laid out by an
  -- affine map, it is a mean of points `q`, `q'` that come before these levels.
  have affine (t t') : S.ε + S.ε ^ 2 * (θ * t + θ' * t') =
      θ * (S.ε + S.ε ^ 2 * t) + θ' * (S.ε + S.ε ^ 2 * t') := by linear_combination -S.ε * add_eq
  obtain ⟨q, hq, q', hq', centre⟩ : ∃ q ∈ S.edgeUntil ((a i).1 n) o,
      ∃ q' ∈ S.edgeUntil ((a' i).1 n) o, θ • q + θ' • q' = p :=
    exists_smul_add_smul_eq hθ hθ' add_eq (edge_mono (affine ..).le mem)
  -- Both know the function that is the symbol at `n` if the index is `i`, and zero otherwise.
  let symbol (v : ι × Patterns S) := if v.1 = i then (g i).1.symm ω[v.2 l] n else 0
  have knows {a q} (hq : q ∈ S.edgeUntil ((a i).1 n) o) (inside : q ∈ S.fullEdge o) :
      (L a).partitionAt q ≤ .ker symbol := by
    rintro ⟨k, y⟩ ⟨k', z⟩ same
    obtain ⟨rfl : k = k', symbols⟩ := partitionAt_fullEdgeLayout_frames.1 same inside
    show symbol (k, y) = symbol (k, z)
    obtain rfl | other := eq_or_ne k i
    · simpa [symbol] using symbols l n hq
    · simp [symbol, other]
  simpa [symbol] using
    agree symbol centre (knows hq ((fits i n).2 o hq)) (knows hq' ((fits' i n).2 o hq'))

end FullEdge

/-! ### Rows and columns together -/

/-- The pair (row index, patterns) of a sample (row index, column index, patterns). -/
abbrev row {A : Type} (s : κ × ι × A) : κ × A := (s.1, s.2.2)

/-- The layout of a matrix with row labels `b` and column labels `a`, from which `stageSize` is
taken. At each point of the plane it partitions the samples (row index, column index, patterns) by
the common refinement of two partitions (`fullEdgeLayout`): that for the rows, on the edge that
starts at the point `B`, and that for the columns, on the edge that starts at `A`. The default
points are those drawn in the head of this file; the transpose exchanges them. -/
abbrev arrayLayout (b : κ → Label) (a : ι → Label) (B := rowStart) (A := S.columnStart) :
    Layout (κ × ι × Patterns S) :=
  ((fullEdgeLayout S B b).comap row).commonRefinement ((fullEdgeLayout S A a).comap Prod.snd)

section Bare

variable [ValuedSeminormedRing K] (F : GeodesicFunctional K) {S} [Fintype κ] [Fintype ι]
  {b : κ → Label} {a : ι → Label} {g : LocalPerm}

/-- **Invariance under local permutations.** Let the permutation `g` of `SampleSpace` involve only
the coordinates in the finite set `S.sites`. Give the triple (row `k`, column `i`, patterns) the
coefficient `μ k i`. Moving the profiles (the families of partitions in the labels) of all rows and
columns by `g` does not change the size. -/
theorem size_arrayLayout_smul (hg : g.1 ∈ localPermsOn S.sites) (μ : κ → ι → K) :
    ((arrayLayout S (g • b) (g • a)).size F fun (k, i, _) => μ k i) =
      (arrayLayout S b a).size F fun (k, i, _) => μ k i := by
  -- The inverse of `g` permutes the patterns by some `e`. Apply it to all patterns of the list.
  obtain ⟨e, eq⟩ := inv_mem hg
  have he (w) : g.1⁻¹ ω[w] = ω[e w] := by
    simp [← eq, ofPattern, extendPerm_apply, pattern_updateFinset,
      Function.updateFinset_updateFinset_of_subset]
  let back : Equiv.Perm (κ × ι × Patterns S) :=
    .prodCongr (.refl κ) (.prodCongr (.refl ι) (.piCongrRight fun _ => e))
  -- A moved profile relates two patterns as the old profile relates their images under `e`.
  have moved (y : Label) (t v w) : (g • y).1 t ω[v] ω[w] ↔ y.1 t ω[e v] ω[e w] :=
    calc _ ↔ y.1 t (g.1⁻¹ ω[v]) (g.1⁻¹ ω[w]) := .rfl
      _ ↔ _ := by rw [he, he]
  -- So `back` matches the partitions of the two layouts, on the rows and on the columns.
  have known (p s s') : (arrayLayout S b a).partitionAt p (back s) (back s') ↔
      (arrayLayout S (g • b) (g • a)).partitionAt p s s' :=
    and_congr (by simp [partitionAt_fullEdgeLayout, back, ← moved])
      (by simp [partitionAt_fullEdgeLayout, back, ← moved])
  exact .symm (size_eq_of_injective _ back.injective (by simp) (fun _ => rfl)
    fun p s s' _ _ => known p s s')

variable (S) in
/-- The size for `F` of the layout of one row with the profile `y` and one column with the profile
`x`, with the scalar one on all samples. The case `y = x` fixes the scaling of rows and columns. -/
abbrev entrySize (y x : PartitionProfile) : ℝ :=
  (arrayLayout S (fun _ : Unit => (y, 0)) fun _ : Unit => (x, 0)).size F 1

variable (K g) in
/-- **The size of one entry.** Let the profiles of the row and of the column have the real
coefficients `η` and `ξ` after one local permutation `g`. Then the partitions separate the values of
the coordinate `n` exactly at the points of `S.edgesUntil (η n) (ξ n)`, initial parts of the two
edges; let `V n` be the GHZ rate (`ghzRateOn`) of this set. Eventually along `lateStages` the size
is `∏ n ∈ S.sites, q n ^ (M V n)`, where the coordinate `n` has `q n` values and `M = S.count`
independent points are drawn: the tensor is a product of unit tensors `∑ eᵢ ⊗ ⋯ ⊗ eᵢ` of `q n`
terms. -/
theorem eventually_entrySize_eq (η ξ : Site →₀ ℝ) : ∀ᶠ S in lateStages, ∀ F : GeodesicFunctional K,
    entrySize S F (g • ofCoeffs η) (g • ofCoeffs ξ) =
      exp (S.count * ∑ n ∈ S.sites, F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1) := by
  filter_upwards [tendsto_sites.eventually g.eventually_mem_localPermsOn,
    eventually_edgeUntil_le η, eventually_edgeUntil_le ξ] with S hg rows columns F
  -- Outside the sites of the stage the point of a pattern is zero.
  have agree (v w : Pattern S.sites) (n) :
      ω[v] n = ω[w] n ↔ ∀ site : n ∈ S.sites, v ⟨n, site⟩ = w ⟨n, site⟩ := by
    simp +contextual [ofPattern, Function.updateFinset, dite_eq_iff']
  -- Undo `g`. A point of an edge knows the symbols at `n` if it comes before the level of `n`.
  have sees {ζ o q v w} (inside : ∀ n o, S.edgeUntil (ζ n) o ≤ S.fullEdge o) :
      (fullEdgeLayout S o fun _ => (ofCoeffs ζ, 0)).partitionAt q ((), v) ((), w) ↔
        ∀ l (n : S.sites), q ∈ S.edgeUntil (ζ n) o → v l n = w l n := by
    calc _ ↔ (q ∈ S.fullEdge o → () = () ∧
            ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n) :=
          partitionAt_fullEdgeLayout_frames (g := 1) (a := fun _ => (ζ, 0))
      _ ↔ ∀ l n, q ∈ S.edgeUntil (ζ n) o → ω[v l] n = ω[w l] n :=
          ⟨fun h l n hq => (h (inside n o hq)).2 l n hq, fun h _ => ⟨rfl, h⟩⟩
      _ ↔ _ := by simp only [agree, Subtype.forall, forall_comm (α := q ∈ _)]
  -- A point knows a symbol if it does so on one of the two edges. So the layout is a product of
  -- unit tensors `L i`, one for each pattern and site.
  let L (i : Fin S.count × S.sites) :=
    discreteOn (S.edgesUntil (η i.2) (ξ i.2)) (Discrete.Symbol i.2)
  let symbols : Unit × Unit × Patterns S ≃ ∀ i : Fin S.count × S.sites, Discrete.Symbol i.2 :=
    { toFun s i := s.2.2 i.1 i.2
      invFun v := ((), (), fun l n => v (l, n)) }
  have known (q s t) :
      (arrayLayout S (fun _ => (ofCoeffs η, 0)) fun _ => (ofCoeffs ξ, 0)).partitionAt q s t ↔
        ∀ i, (L i).partitionAt q (symbols s i) (symbols t i) := by
    obtain ⟨⟨_, _, v⟩, _, _, w⟩ := s, t
    calc _ ↔ _ := and_congr (sees fun n => (rows n).2) (sees fun n => (columns n).2)
      _ ↔ ∀ l (n : S.sites), q ∈ S.edgesUntil (η n) (ξ n) → v l n = w l n := by
          simp [or_imp, forall_and]
      _ ↔ _ := by simp [L, symbols]
  calc _ = entrySize S F (ofCoeffs η) (ofCoeffs ξ) := size_arrayLayout_smul F hg 1
    _ = ∏ i, (L i).size F 1 := by simpa using! size_eq_prod F L 1 symbols known
    _ = (∏ n : S.sites, exp (F.ghzRateOn (S.edgesUntil (η n) (ξ n)) * log n.1.1)) ^ S.count := by
        -- The size of the unit tensor `L (l, n)` does not depend on `l`.
        simp [L, size_discreteOn, Fintype.prod_prod_type]
    _ = _ := by rw [← sum_coe_sort S.sites, exp_nat_mul, exp_sum]

end Bare

variable [Field K] [NumberField K] [CommRing O] [Algebra (𝓞 K) O] (F : GeodesicFunctional (𝓞 K))

/-- The log of the absolute value of the scalar by which a row or column with the label `x` is
multiplied. It is the shift `x.2` less half the log size of the entry whose row and column both have
the profile `x.1`. So the matrix `(1)` with the labels `(y, β)`, `(x, α)` gets
`exp (α + β) E(y, x) / √(E(y, y) E(x, x))`, for `E = entrySize` (in a frame and at late stages `E`
depends on the rates alone). In a frame this tends to the expectation of `exp (β - Y) exp (α + X)`,
which is `exp (α + β)` if `y = x` (`hasArrayRank_frame`). -/
def logWeight (x : Label) : ℝ := x.2 - log (entrySize S F x.1 x.1) / 2

/-- Each row or column of a matrix carries a label, a family of partitions with a real shift, and is
scaled by a factor with the logarithm `logWeight`. The labels `frame g a`, for fixed `g`, are
parametrised by vectors `a` (`Profile.Frame`). Let `F` be homogeneous: dilating the plane by `t`
raises values to the power `t`. Then this logarithm is affine in `a`: it respects a given affine
combination `θ a + θ' a'` eventually in the parameter `S` of the finite approximation
(`lateStages`). This is used for convexity in the labels (`HasArrayRank.convex`). -/
theorem eventually_logWeight_smul_add_smul [F.IsHomogeneous] {θ θ' : ℝ} (add_eq : θ + θ' = 1)
    (g a a') : ∀ᶠ S in lateStages, logWeight S F (frame g (θ • a + θ' • a')) =
      logWeight S F (frame g a) * θ + logWeight S F (frame g a') * θ' := by
  -- The site `n` adds the rate of the two edges up to the level `a.1 n`, which is affine in it.
  let V (S : Stage) (t) := F.dist S.columnStart rowStart +
    (S.ε + S.ε ^ 2 * t) * F.gromovProduct 0 S.columnStart rowStart
  have formula (a) : ∀ᶠ S in lateStages, logWeight S F (frame g a) =
      a.2 - S.count * (∑ n ∈ S.sites, V S (a.1 n) * log n.1) / 2 := by
    filter_upwards [eventually_entrySize_eq (𝓞 K) g a.1 a.1, eventually_edgeUntil_le a.1]
      with S entry fits
    -- The log size of the entry is a sum of rates (`entry`), and each rate is `V S (a.1 n)`.
    simp only [logWeight, frame, entry F, log_exp, F.ghzRateOn_edge_sup_edge_self (fits _).1, V]
  filter_upwards [formula a, formula a', formula (θ • a + θ' • a')] with S left right mean
  -- Put `θ = 1 - θ'`. The formula is a constant plus a linear form in `a`; expand the sums.
  obtain rfl := eq_sub_of_add_eq add_eq
  rw [left, right, mean]
  simp [V, add_mul, mul_add, mul_assoc, sum_add_distrib, ← mul_sum]
  ring

variable (σ : ValuedPoint O) (b : κ → Label) (a : ι → Label) (m : Matrix κ ι O)

/-- A local functional of `F`: a functional `G` over the valued ring of `σ` that agrees with `F` on
unit tensors and is at most `F` on tensors over `𝓞 K`. Example: for `a ≠ 0` in `𝓞 K`, `a` times the
`m × m` identity matrix with legs at `p` and `q` has the value `m ^ dist p q` under `F`, as `𝓞 K`
has the trivial absolute value, and `|a|_σ m ^ dist p q` under `G`. -/
structure _root_.Tensor.GeodesicFunctional.LocalFunctional extends Functional σ.Ω Plane where
  /-- The values on unit tensors `e₀ ⊗ ⋯ ⊗ e₀ + e₁ ⊗ ⋯ ⊗ e₁` are those of `F`. -/
  comap_ghz {n} (y : Fin (n + 1) → Plane) : toFunctional.comap y (.ghz Bool) = F.comap y (.ghz Bool)
  /-- The value of the extension of a tensor over `𝓞 K` is at most its value under `F`. -/
  le (T : TensorClass (𝓞 K) Plane) : toFunctional (T.map (algebraMap (𝓞 K) σ.Ω)) ≤ F T

variable {F σ} in
/-- A local functional has the distances of `F`, so it is geodesic. -/
def _root_.Tensor.GeodesicFunctional.LocalFunctional.functional (G : F.LocalFunctional σ) :
    GeodesicFunctional σ.Ω :=
  { G, F with dist_eq_norm_sub p q := (congrArg _ (G.comap_ghz _)).trans (F.dist_eq_norm_sub p q) }

variable {F σ} in
/-- A local functional has the rates of `F`. So the weights `logWeight S F` serve all of them. -/
theorem _root_.Tensor.GeodesicFunctional.LocalFunctional.ghzRateOn_eq (G : F.LocalFunctional σ) :
    G.functional.ghzRateOn = F.ghzRateOn :=
  funext fun _ => iSup_congr fun _ => congrArg _ (G.comap_ghz _)

variable {σ} in
/-- A real power is a unit of absolute value `exp w`, so it multiplies sizes exactly by `exp w`. -/
theorem size_realPower_smul {Θ : Type} [Fintype Θ] (L : Layout Θ) (G w) (μ : Θ → σ.Ω) :
    L.size G (σ.realPower w • μ) = exp w * L.size G μ := by
  have le (w μ) : L.size G (σ.realPower w • μ) ≤ exp w * L.size G μ := by
    grw [size_smul_le, σ.abv_realPower]
  refine (le w μ).antisymm ?_
  simpa [smul_smul, ← AddChar.map_add_eq_mul, exp_neg, le_inv_mul_iff₀ (exp_pos w)] using
    le (-w) (σ.realPower w • μ)

/-- The entries of `m` in the valued ring of `σ`, scaled by the weights of their row and column;
`σ.realPower w` is an element of absolute value `exp w`. -/
def arrayCoeff (s : κ × ι × Patterns S) : σ.Ω :=
  σ.realPower (logWeight S F (b s.1) + logWeight S F (a s.2.1)) * algebraMap O _ (m s.1 s.2.1)

/-- The condition on a column operation `v ↦ v * m`. The labels `b` of the rows of `m` are those of
the old columns, and `a` those of the new ones. If `m k i ≠ 0`, the labels `a i` and `b k` have one
profile and their shifts satisfy `log |m k i| + (a i).2 ≤ (b k).2`, for the absolute value of `σ`.
So an entry of absolute value `exp (-1)` may raise a shift by one, and an entry `1` not at all. -/
def _root_.Matrix.RespectsLabelsAt (a : ι → Label) (b : κ → Label) : Prop :=
  ∀ k i, m k i ≠ 0 → (a i).1 = (b k).1 ∧ σ.val (m k i) * exp (a i).2 ≤ exp (b k).2

variable {F σ} [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι'] (G : F.LocalFunctional σ)

/-- The *stage size* of the matrix `m` with row labels `b` and column labels `a` at the stage `S`:
the size for `G` of the layout `arrayLayout` with the scaled entries `arrayCoeff`. It obeys the
rules of a rank up to factors and exponents that tend to one.

Example: `m = (1)`, shifts zero, one site with two symbols, the coefficient `0` for the row and `1`
for the column. A sample is a list of `M` bits. Each bit is known on the edge of the rows up to the
level `0` and on that of the columns up to the level `1`, so it gives a unit tensor of two terms on
this set, and the layout has the size `2 ^ (M V(0, 1))`. With the weights the stage size is
`2 ^ (M (V(0, 1) - (V(0, 0) + V(1, 1)) / 2))`, which tends to `√2 = E exp X` for a centred Gaussian
`X` of variance `log 2`. -/
def stageSize : ℝ := (arrayLayout S b a).size G.functional (arrayCoeff S F σ b a m)

variable {S b a}

@[bound] theorem stageSize_nonneg : 0 ≤ stageSize S b a m G := size_nonneg ..

/-- A local permutation of the sites of the stage keeps the weights, hence the size. -/
theorem stageSize_smul {g : LocalPerm} (hg : g.1 ∈ localPermsOn S.sites) :
    stageSize S (g • b) (g • a) m G = stageSize S b a m G := by
  have weight (x) : logWeight S F (g • x) = logWeight S F x :=
    congrArg (_ - log · / 2) (size_arrayLayout_smul F hg 1)
  have same : arrayCoeff S F σ (g • b) (g • a) m = arrayCoeff S F σ b a m := by
    simp [funext_iff, arrayCoeff, weight]
  rw [stageSize, same]
  exact size_arrayLayout_smul _ hg (arrayCoeff S F σ b a m ⟨·, ·, 0⟩)

/-- **Row operations.** The size of a matrix `m` is the value of `G` on a tensor whose factors sit
on two segments of the plane, from `B` for the rows and from `A` for the columns (`arrayLayout`).
Multiply `m` on the left by a matrix `p` with `N = #κ * #κ'` entries that is compatible with the
labels `b` and `b'` of the old and new rows (`RespectsLabelsAt`). Then the size grows at most by the
factor `N ^ V`, where `V` is the rate (`ghzRateOn`) of the segment of the rows, which is its length.
-/
theorem size_arrayLayout_mul_le {B A b'} {p : Matrix κ' κ O} (hp : pᵀ.RespectsLabelsAt σ b' b) :
    (arrayLayout S b' a B A).size G.functional (arrayCoeff S F σ b' a (p * m)) ≤
      (arrayLayout S b a B A).size G.functional (arrayCoeff S F σ b a m) *
        exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) := by
  -- Draw `p` on the edge: all its points know the old row `j` and the new row `j'` of an entry. The
  -- weights of the rows scale the entries to integral `p' (j, j')`, and `p * m` is a contraction.
  set old := arrayLayout S b a B A
  set new := arrayLayout S b' a B A
  set μ := arrayCoeff S F σ b a m
  set μ' := arrayCoeff S F σ b' a (p * m)
  let X := discreteOn (S.fullEdge B) (κ × κ')
  let p' : κ × κ' → σ.Ω := fun (j, j') =>
    σ.realPower (logWeight S F (b' j') - logWeight S F (b j)) * algebraMap O _ (p j' j)
  have respects {j j'} (ne : p' (j, j') ≠ 0) := hp j j' (ne_zero_of_map (right_ne_zero_of_mul ne))
  have integral : ∀ e, abv σ.Ω (p' e) ≤ 1 := fun (j, j') => by
    by_cases zero : p' (j, j') = 0
    · simp [zero]
    -- The two rows have one profile, so their weights differ by the shifts only.
    obtain ⟨profile, shift⟩ := respects zero
    exact_mod_cast calc (abv σ.Ω (p' (j, j')) : ℝ)
      _ = σ.val (p j' j) * exp (b' j').2 / exp (b j).2 := by
          simp [p', logWeight, profile, exp_sub, field]
      _ ≤ 1 := (div_le_one (exp_pos _)).2 shift
  have contracted (j' s) : μ' (j', s) = ∑ j, μ (j, s) * p' (j, j') := by
    -- Expand `p * m`. In each term the weight of the old row `j` cancels.
    let w := logWeight S F
    calc _ = ∑ j, σ.realPower (w (b' j') + w (a s.1)) * algebraMap O _ (p j' j * m j s.1) := by
          simp [μ', arrayCoeff, Matrix.mul_apply, mul_sum, w]
      _ = ∑ j, σ.realPower ((w (b j) + w (a s.1)) + (w (b' j') - w (b j))) *
            algebraMap O _ (m j s.1 * p j' j) := by grind
      _ = _ := by
          simp only [μ, p', w, arrayCoeff, AddChar.map_add_eq_mul, map_mul, mul_mul_mul_comm]
  -- So in the product keep the pairs of a sample `s` and an entry `e` with the same old row, and
  -- sum over this row.
  let ν : _ × κ × κ' → σ.Ω := fun (s, e) => if s.1 = e.1 then μ s * p' e else 0
  let forget : (κ × _) × κ × κ' → κ' × ι × Patterns S := fun (s, e) => (e.2, s.2)
  have sum : ∀ s, μ' s = ∑ x with forget x = s, ν x := fun (j', s) =>
    calc μ' (j', s) = ∑ j, ν ((j, s), (j, j')) := by simp [ν, contracted]
      -- Over `(j', s)` lie the pairs of `(j, s)` and `(i, j')`, and `ν` vanishes unless `i = j`.
      _ = ∑ j, ∑ i, ν ((j, s), (i, j')) := by simp [ν]
      _ = _ := by
          simp [forget, sum_filter, Fintype.sum_prod_type (α₁ := κ),
            Fintype.sum_prod_type (α₂ := κ × κ'), ite_and]
  -- The product is finer than the new layout. The columns are as before, `e` names the new row, and
  -- this row has the profile of the old one if `p' e ≠ 0`.
  have finer (z) : ∀ x ∈ ν.support, ∀ y ∈ ν.support, (old.prod X).partitionAt z x y →
      new.partitionAt z (forget x) (forget y) := by
    rintro ⟨s, e⟩ ne ⟨s', e'⟩ - ⟨⟨rows, columns⟩, entry : z ∈ S.fullEdge B → e = e'⟩
    obtain ⟨same : s.1 = e.1, ne : μ s * p' e ≠ 0⟩ := ite_ne_right_iff.1 ne
    have profile : (b' e.2).1 = (b s.1).1 := same ▸ (respects (right_ne_zero_of_mul ne)).1
    refine ⟨partitionAt_fullEdgeLayout.2 fun hz => ⟨?index, ?patterns⟩, columns⟩
    case index => exact congrArg Prod.snd (entry hz)
    case patterns =>
      rw [profile]
      exact (partitionAt_fullEdgeLayout.1 rows hz).2
  -- The start knows the row of `s` and the entry `e`, so it can compare them.
  have compare : (old.prod X).partitionAt B ≤ .ker fun (s, e) => s.1 = e.1 := by
    rintro ⟨s, e⟩ ⟨s', e'⟩ ⟨⟨rows, -⟩, entry⟩
    obtain ⟨same, rfl⟩ : s.1 = s'.1 ∧ e = e' := ⟨(rows start_mem_edge).1, entry start_mem_edge⟩
    exact congr($same = e.1)
  have small : X.size G.functional p' ≤ exp (F.ghzRateOn (S.fullEdge B) * log (card (κ × κ'))) :=
    G.ghzRateOn_eq ▸ size_le_exp _ X integral
  calc new.size G.functional μ'
    _ ≤ (old.prod X).size G.functional ν :=
        size_le_of_isSimulatedBy _ (.of_sum_fiber forget sum finer)
    _ ≤ (old.prod X).size G.functional (μ ⊠ p') := size_ite_le_of_le_ker _ compare
    _ = old.size G.functional μ * X.size G.functional p' := size_prod ..
    _ ≤ _ := mul_le_mul_of_nonneg_left small (size_nonneg ..)

/-- **Operations.** Let `p` respect the row labels `b`, `b'`, and `q` the column labels `a`, `a'`
(`RespectsLabelsAt`). Then `p * m * q` has at most the size of `m` times two factors: the number of
entries of `q`, raised to the GHZ rate of the edge of the columns, and the same for `p` and the
rows. -/
theorem stageSize_mul_mul_le {b' a'} {p : Matrix κ' κ O} {q : Matrix ι ι' O}
    (hp : pᵀ.RespectsLabelsAt σ b' b) (hq : q.RespectsLabelsAt σ a' a) :
    stageSize S b' a' (p * m * q) G ≤ stageSize S b a m G *
      exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) *
      exp (F.ghzRateOn (S.fullEdge rowStart) * log (card (κ × κ'))) := by
  -- Column operations are row operations on the transpose.
  have transpose {ι : Type} [Fintype ι] (a : ι → Label) (m) : stageSize S b a m G =
      (arrayLayout S a b S.columnStart rowStart).size G.functional (arrayCoeff S F σ a b mᵀ) :=
    size_eq_of_injective _ (f := fun (i, k, x) => (k, i, x)) (fun _ => by grind)
      (fun (k, i, x) _ => ⟨(i, k, x), rfl⟩) (by simp [arrayCoeff, add_comm])
      fun _ _ _ _ _ => and_comm
  have columns : stageSize S b a' (m * q) G ≤
      stageSize S b a m G * exp (F.ghzRateOn (S.fullEdge S.columnStart) * log (card (ι × ι'))) := by
    rw [transpose, transpose, transpose_mul]
    exact size_arrayLayout_mul_le _ G (p := qᵀ) hq
  grw [Matrix.mul_assoc, ← columns]
  exact size_arrayLayout_mul_le _ G hp

/-! ### Blocks of the powers

Log-convexity of sizes compares layouts with the same coefficients, but the weights in `arrayCoeff`
change with the labels. The method of types separates the two. Cut the `n`-th Kronecker power into
type classes, here called blocks (neither triangular blocks nor the profiles `block`). On a block
the product of the weights has one value, and its absolute value comes out as the real factor
`blockWeight`. There are polynomially many blocks, so the size is the growth rate of the largest
(`blockSize_le_pow`, `stageSize_le_of_blockSize_le`). In this section `x` is a sequence of `n`
samples. -/

section Blocks

omit [Fintype κ] [Fintype ι]
variable {A : Type} {n : ℕ} (x : Fin n → κ × ι × A)

/-- The two types of a sequence of samples (row, column, patterns): the rearrangements of its
pairs (row, patterns), and those of its pairs (column, patterns). -/
abbrev blockType : Set (Fin n → κ × A) × Set (Fin n → ι × A) :=
  (rearrangements (row ∘ x), rearrangements (Prod.snd ∘ x))

theorem blockType_smul (τ : Equiv.Perm (Fin n)) (x : Fin n → κ × ι × A) :
    blockType (τ • x) = blockType x :=
  Prod.ext (orbit_smul τ (row ∘ x)) (orbit_smul τ (Prod.snd ∘ x))

/-- A block of the `n`-th Kronecker power, a type class in the sense of the method of types: the
sequences of `n` samples whose pairs (row, patterns), and whose pairs (column, patterns), are
rearrangements of those of the sequence `x`. The positions in the sequences can be permuted. -/
def Block : SubMulAction (Equiv.Perm (Fin n)) (Fin n → κ × ι × A) where
  carrier := {y | blockType y = blockType x}
  smul_mem' _ _ same := (blockType_smul ..).trans same

instance [Fintype A] : Fintype (Block x) := Subtype.fintype _

/-- The entries of the `n`-th Kronecker power of `m` on a block, without the weights. -/
def blockCoeff (m : Matrix κ ι O) (y : Block x) : O := ∏ l, m (y.1 l).1 (y.1 l).2.1

variable {x}

/-- The row of a member of the block: its sequence of pairs (row, patterns). -/
def Block.row : Block x →[Equiv.Perm (Fin n)] rearrangements (row ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.fst y.2)⟩, fun _ _ => rfl⟩

/-- The column of a member of the block: its sequence of pairs (column, patterns). -/
def Block.column : Block x →[Equiv.Perm (Fin n)] rearrangements (Prod.snd ∘ x) :=
  ⟨fun y => ⟨_, orbit_eq_iff.1 (congrArg Prod.snd y.2)⟩, fun _ _ => rfl⟩

variable (b a) (x : Fin n → κ × ι × Patterns S)

/-- The partitions of the `n`-th power of `arrayLayout`, restricted to a block. -/
abbrev blockLayout : Layout (Block x) := ((arrayLayout S b a).pow n).comap (·.1)

variable (F) in
/-- The absolute value of the product of the weights along a sequence. It is the same for all
members of a block. -/
abbrev blockWeight : ℝ := exp (∑ l, (logWeight S F (b (x l).1) + logWeight S F (a (x l).2.1)))

/-- The size of a block of the `n`-th Kronecker power of `m` for the functional `G`, times the
common absolute value of the row and column weights on it (`blockSize_eq`). -/
abbrev blockSize : ℝ :=
  blockWeight F b a x * (blockLayout b a x).size G.functional (algebraMap O σ.Ω ∘ blockCoeff x m)

variable {b a x}

/-- In a block the start of the rows knows the row. -/
theorem blockLayout_row : (blockLayout b a x).partitionAt rowStart ≤ .ker Block.row :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).1)

/-- In a block the start of the columns knows the column. -/
theorem blockLayout_column :
    (blockLayout b a x).partitionAt S.columnStart ≤ .ker Block.column :=
  fun _ _ same => Subtype.ext (funext fun l => fullEdgeLayout_start (same l).2)

end Blocks

variable {n : ℕ} (x : Fin n → κ × ι × Patterns S)

/-- The size of a block is that of the `n`-th power of the layout, with the scaled entries outside
the block replaced by zero. -/
theorem blockSize_eq : blockSize b a m G x = ((arrayLayout S b a).pow n).size G.functional fun y =>
    if blockType y = blockType x then ∏ l, arrayCoeff S F σ b a m (y l) else 0 := by
  -- A member `y` of the block has the rows and the columns of `x` in another order, so the same
  -- weights.
  let w := logWeight S F
  have rows (y : Block x) : ∑ l, w (b (y.1 l).1) = ∑ l, w (b (x l).1) :=
    rearrangements.sum_comp (Block.row y) (w <| b ·.1)
  have columns (y : Block x) : ∑ l, w (a (y.1 l).2.1) = ∑ l, w (a (x l).2.1) :=
    rearrangements.sum_comp (Block.column y) (w <| a ·.1)
  have power (f : Fin n → ℝ) : ∏ l, σ.realPower (f l) = σ.realPower (∑ l, f l) :=
    (map_prod σ.realPower.toMonoidHom ..).symm
  rw [blockSize, ← size_realPower_smul]
  refine .symm (size_eq_of_injective _ Subtype.val_injective ?support ?coeff (by simp))
  case support => exact fun y ne => ⟨⟨y, (ite_ne_right_iff.1 ne).1⟩, rfl⟩
  case coeff =>
    intro y
    simp [show blockType y.1 = blockType x from y.2, arrayCoeff, blockCoeff, prod_mul_distrib,
      power, sum_add_distrib, w, rows y, columns y]

/-- A block of the `n`-th power has at most the size of the power, since the two starts know the
two types. -/
theorem blockSize_le_pow : blockSize b a m G x ≤ stageSize S b a m G ^ n := by
  -- Cut by the type of the rows, then by that of the columns. Sequences that a start does not tell
  -- apart have the same rows (columns), so the same type.
  simp only [blockSize_eq, Prod.ext_iff, ite_and]
  grw [size_ite_le_of_le_ker _ ?rows, size_ite_le_of_le_ker _ ?columns, size_pow, stageSize]
  case rows =>
    exact fun _ _ same => congr(rearrangements (fun l => $(fullEdgeLayout_start (same l).1)) = _)
  case columns =>
    exact fun _ _ same => congr(rearrangements (fun l => $(fullEdgeLayout_start (same l).2)) = _)

/-- **Method of types.** If every block of every `n`-th power has size at most `z ^ n`, the matrix
has size at most `z`. -/
theorem stageSize_le_of_blockSize_le {z : ℝ} (hz : 0 ≤ z)
    (le : ∀ n (x : Fin n → κ × ι × Patterns S), blockSize b a m G x ≤ z ^ n) :
    stageSize S b a m G ≤ z :=
  size_le_of_types _ blockType blockType_smul hz (by simpa only [blockSize_eq] using le)

attribute [irreducible] stageSize

end Gaussian
