import New.Model.Gaussian.Layout.Sums
import Lib.Probability.SampleSpace

/-!
# Two segments in a thin triangle

This file has the plane geometry behind the Gaussian factor `exp ((s - t)² / 2)` in the matrix ranks
of step 3 (Gaussian model); it comes from the second-order term of a norm on `ℝ²`. A geodesic
functional `F` (`GeodesicFunctional`) gives each compact set `S` a *rate* `V(S)`: the unit tensor
`∑_{i < m} eᵢ ⊗ ⋯ ⊗ eᵢ` with factors (legs) all over `S` has the value `m ^ V(S)`. If `F` is
homogeneous (`IsHomogeneous`) and over the integers of a number field, as in this file, `V` is
submodular for sets that meet, additive under Minkowski sums, and on triangles at
most half the perimeter for `F.norm`. So adding a point raises `V` by at most half a detour
(`ghzRateOn_insert_le`). An `edge` is an initial part of the segment from a point towards `0`, and
`⊔` is the union. The rate of two edges from `A` and `B` is half the perimeter of the triangle
`0 A B` less the Gromov product at `0` of their ends `r A`, `r' B` (`ghzRateOn_edge_sup_edge`).

Let `‖(x, 1)‖ = 1 + x² + o(x²)` (`IsCurved`), and let the triangle have a small width `φ` (drawn at
`Stage.columnStart`). The Gromov product is then about `φ² r r' / (r + r')`, which is
`φ² (r + r' - (r - r')² / (r + r')) / 4`. Main result (`tendsto_netRate`): put `r = 1 - ε - ε² t`,
`r' = 1 - ε - ε² s`, so that `(r - r')² = ε⁴ (s - t)²`. Subtracting from the rate the mean of the
cases `s, s` and `t, t` removes every term of the form `f(s) + f(t)`, and only the square remains.
Multiply by the number `M` with `M φ² ε⁴ = 4`. Along `lateStages`, an ultrafilter that refines the
limit `φ → 0`, then `ε → 0`, the limit is `(s - t)² / 2`. A `Stage` fixes `ε` and `M`, hence the
triangle. Read by `Rank.MatrixLayout`, `Rank.Existence` and `Spreading.Triangle`.
-/

open Tensor Filter Topology Finset Discrete TopologicalSpace NumberField

noncomputable section

namespace Gaussian

variable {d d' : ℝ} {a b p : Plane}

variable (d a) in
/-- The segment from `a` to `(1 - d) • a`, the share `d` of the way to the origin. For `d ≤ 0` it
is the point `a`. -/
def edge : NonemptyCompacts Plane :=
  .map (fun r : unitInterval => (1 - max d 0 * r) • a) (by fun_prop) ⊤

/-- The points of the edge are the `(1 - r) • a` for the shares `r` with `0 ≤ r ≤ max d 0`. -/
theorem mem_edge : p ∈ edge d a ↔ ∃ r ∈ Set.Icc 0 (max d 0), (1 - r) • a = p := by
  have scaled : Set.Icc 0 (max d 0) = (max d 0 * ·) '' Set.Icc 0 1 := by
    simp [Set.image_mul_left_Icc]
  simp [scaled, edge, ← SetLike.mem_coe]

/-- For `d ≥ 0` an edge is the segment from `a` to `(1 - d) a`. -/
theorem coe_edge (hd : 0 ≤ d) : ↑(edge d a) = segment ℝ a ((1 - d) • a) := by
  have path (r : ℝ) : (1 - d * r) • a = a + r • ((1 - d) • a - a) := by module
  simp [edge, hd, path, segment_eq_image', Set.ext_iff]

@[simp] theorem start_mem_edge : a ∈ edge d a := ⟨0, by simp⟩

@[simp] theorem edge_zero : edge 0 a = {a} := SetLike.ext (by simp [mem_edge, eq_comm])

@[fun_prop] theorem continuous_edge : Continuous fun x : ℝ × Plane => edge x.1 x.2 :=
  continuous_const.nonemptyCompacts_map' (by fun_prop)

@[gcongr] theorem edge_mono (le : d ≤ d') : edge d a ≤ edge d' a := fun _ mem =>
  have ⟨r, _, eq⟩ := mem_edge.1 mem
  mem_edge.2 ⟨r, by grind, eq⟩

/-- Let `θ, θ' ≥ 0` have the sum one. Each point of the edge from `a` with the share `θ d + θ' d'`
is `θ q + θ' q'` for points `q`, `q'` of the edges with the shares `d`, `d'`. -/
theorem exists_smul_add_smul_eq {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (hp : p ∈ edge (θ * d + θ' * d') a) :
    ∃ q ∈ edge d a, ∃ q' ∈ edge d' a, θ • q + θ' • q' = p := by
  -- Take the same share `r` of all three edges.
  obtain ⟨r, -, rfl⟩ : p ∈ edge (θ * max d 0 + θ' * max d' 0) a :=
    edge_mono (by grw [← le_max_left, ← le_max_left]) hp
  refine ⟨_, ⟨r, trivial, rfl⟩, _, ⟨r, trivial, rfl⟩, ?_⟩
  simp (disch := positivity) only [max_eq_left]
  linear_combination (norm := module) add_eq • a

end Gaussian

namespace Tensor.GeodesicFunctional

open Gaussian Functional

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous] {s t : ℝ} {a b : Plane}

/-- **Adding a point.** If `S` contains `a` and `b`, adding a point `c` raises the rate by at most
the Gromov product of `a` and `b` at `c`, half the detour from `a` to `b` through `c`. -/
theorem ghzRateOn_insert_le {S} (ha : a ∈ S) (hb : b ∈ S) (c : Plane) :
    F.ghzRateOn (insert c S) ≤ F.ghzRateOn S + F.gromovProduct c a b := by
  -- Glue the triangle `c, a, b` to `S` along its side `a, b`.
  have glued : F.ghzRateOn (insert c S) + F.ghzRateOn {a, b} ≤
      F.ghzRateOn S + F.ghzRateOn {c, a, b} := by
    grw [F.ghzRateOn_mono (T := S ⊔ {c, a, b}), F.ghzRateOn_submodular] <;>
      simp +contextual [IsConcreteLE.le_iff, ha, hb]
  rw [gromovProduct]
  linarith [F.two_mul_ghzRateOn_triangle_le c a b, F.ghzRateOn_pair a b, F.dist_comm b c]

/-- **Two edges.** The edges from `a` to `a' = (1 - s) a` and from `b` to `b' = (1 - t) b` span a
quadrilateral, the triangle `0 a b` with the corner at `0` cut off. Its rate is half its perimeter:
half the perimeter `‖b - a‖ + (a | b)` of the triangle less `(a' | b')`, with Gromov products at
`0`. -/
theorem ghzRateOn_edge_sup_edge (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge t b ⊔ edge s a) =
      F.dist a b + F.gromovProduct 0 a b - F.gromovProduct 0 ((1 - s) • a) ((1 - t) • b) := by
  have length {s : ℝ} (hs : s ∈ Set.Icc 0 1) (a) :
      F.norm (a - (1 - s) • a) + F.norm ((1 - s) • a) = F.norm a := by
    rw [map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
    simp [sub_smul, sub_mul, map_smul_eq_mul, abs_of_nonneg hs.1]
  set Q := edge t b ⊔ edge s a
  set a' := (1 - s) • a
  set b' := (1 - t) • b
  have sides : ↑Q = segment ℝ b b' ∪ segment ℝ a a' := by simp [Q, a', b', coe_edge, hs.1, ht.1]
  -- Add `a'` and `b'` to the side `a, b` to get the quadrilateral.
  have upper := calc F.ghzRateOn Q
    _ ≤ F.ghzRateOn {b', a', a, b} :=
        F.ghzRateOn_le_of_subset_convexHull (by simp [sides, segment_subset_convexHull])
    _ ≤ F.ghzRateOn {a', a, b} + F.gromovProduct b' a' b := by
        apply F.ghzRateOn_insert_le <;> simp
    _ ≤ F.dist a b + F.gromovProduct a' a b + _ := by
        grw [F.ghzRateOn_insert_le, F.ghzRateOn_pair] <;> simp
  -- Add `0` and `a + b` to the quadrilateral to get the parallelogram with the sides `a` and `b`.
  have lower := calc F.norm a + F.norm b
    _ = F.ghzRateOn ({0, a} + {0, b}) := by
        simp [F.ghzRateOn_add, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn (insert (a + b) (insert 0 Q)) := F.ghzRateOn_mono <| by
        rintro _ ⟨_, rfl | rfl, _, rfl | rfl, rfl⟩ <;> simp [Q]
    _ ≤ F.ghzRateOn (insert 0 Q) + F.gromovProduct (a + b) a b := by
        apply F.ghzRateOn_insert_le <;> simp [Q]
    _ ≤ F.ghzRateOn Q + F.gromovProduct 0 a' b' + _ := by
        grw [F.ghzRateOn_insert_le] <;> simp [← SetLike.mem_coe, sides, right_mem_segment]
  -- Both bounds are half the perimeter; the diagonal from `a'` to `b` cancels.
  simp [gromovProduct, F.dist_eq_norm_sub] at upper lower ⊢
  linarith [length hs a, length ht b, map_sub_rev F.norm a' b']

/-- The rate of two edges that cover the same share `s` of the way to `0` is affine in `s`. -/
theorem ghzRateOn_edge_sup_edge_self (hs : s ∈ Set.Icc 0 1) :
    F.ghzRateOn (edge s b ⊔ edge s a) = F.dist a b + s * F.gromovProduct 0 a b := by
  -- The Gromov product is homogeneous.
  simp only [F.ghzRateOn_edge_sup_edge hs hs, gromovProduct, F.dist_eq_norm_sub, sub_zero,
    ← smul_sub, map_smul_eq_mul, Real.norm_of_nonneg (sub_nonneg.2 hs.2)]
  ring

end Tensor.GeodesicFunctional

/-! ### Stages -/

namespace Gaussian

open Real GeodesicFunctional

/-- The parameters of one finite approximation `stageSize` to the matrix rank of `Rank.Existence`.
The tensor of a matrix has its legs on two edges, which run towards `0` from `rowStart` and from
`Stage.columnStart`. A point of the edge from `o` is named by a real *level* `t`: it lies at the
share `ε + ε² t` of the way to `0`. The unit `ε²` makes every fixed level fit on the edge as `ε → 0`
(`eventually_mem_Ioo`).
```
   o              (1 - ε) o          (1 - 2 ε) o
   •━━━━━━━━━━━━━━━━━━┿━━━━━━━━━━━━━━━━━━•  ·  ·  ·  ·  ·  0
   level -1 / ε    level 0           level 1 / ε
```
The tensor has a random part, set up in `Rank.MatrixLayout`; this file only carries `sites` along. A
*site* (`Site`) is a coordinate of the sample space with values (symbols) in a finite set, a
*pattern* is a choice of a symbol at each site of `sites`, and `M = count` independent patterns are
drawn. Example: one site with `q` symbols, known on the edge of the rows up to the level `s` and on
that of the columns up to `t`. Each of the `M` symbols gives a unit tensor of `q` terms on
`edgesUntil s t`. If `V` is the rate of this set, the product has the size `q ^ (M V)`. -/
structure Stage where
  /-- A finite set of coordinates of the sample space. -/
  sites : Finset Site
  /-- Each edge covers the share `2 ε` of the way from its start to `0`, and one unit of the level
  covers the share `ε ^ 2`. -/
  ε : ℝ
  /-- The number `M` of independent patterns (choices of a symbol at each of the sites). -/
  count : ℕ

/-- The width `φ` of the thin triangle in which a stage draws a matrix (`Stage.columnStart`). Its
sides are longer than their heights by terms of order `φ²`, and each of the `M` patterns gains such
a term; so `φ` has the order `1 / √M`. The exact value solves `M φ² ε⁴ = 4`, which makes the net
rate tend to `(s - t)² / 2` for two levels `s` and `t` (`tendsto_netRate`). -/
abbrev width (ε : ℝ) (M : ℕ) : ℝ := 2 / ε ^ 2 / √M

/-- The vertex `B` at which the edge of the rows starts, the same at all stages. -/
def rowStart : Plane := (0, 2⁻¹)

namespace Stage

variable (S : Stage)

/-- The vertex `A = -(φ, 1 / 2)` at which the edge of the columns starts. As the width `φ` tends to
zero, the triangle `0 A B` flattens to a segment of length one with the midpoint `0`.
```
      B      the rows: from B down to (1 - 2 ε) B
     /|
    / 0
   / /
   A         the columns: from A up to (1 - 2 ε) A
``` -/
def columnStart : Plane := -(width S.ε S.count, 2⁻¹)

/-- The full edge of the stage from `o`: the segment from `o` to `(1 - 2 ε) • o`, only a short part
of the side `o 0` of the triangle. For the two starts `o` these are the edge of the rows and the
edge of the columns. -/
abbrev fullEdge : Plane → NonemptyCompacts Plane := edge (2 * S.ε)

/-- The union of the full edges of the rows and of the columns. -/
abbrev fullEdges : NonemptyCompacts Plane := S.fullEdge rowStart ⊔ S.fullEdge S.columnStart

/-- The part of the edge from `o` up to the level `t`, which lies at `(1 - ε - ε ^ 2 t) • o`. The
middle of the edge is the level zero, and higher levels are further from the start. -/
abbrev edgeUntil (t : ℝ) : Plane → NonemptyCompacts Plane := edge (S.ε + S.ε ^ 2 * t)

/-- The edge of the rows up to the level `s` and that of the columns up to the level `t`. -/
abbrev edgesUntil (s t : ℝ) : NonemptyCompacts Plane :=
  S.edgeUntil s rowStart ⊔ S.edgeUntil t S.columnStart

end Stage

/-- The filter of `∀ᶠ a in l, ∀ᶠ b in m` is proper if `l` and `m` are, so an ultrafilter refines it
(`lateStages`). -/
instance {α β} {l : Filter α} {m : Filter β} [l.NeBot] [m.NeBot] : (l.curry m).NeBot :=
  ⟨by simp [← empty_mem_iff_bot, mem_curry_iff]⟩

/-- An ultrafilter on the stages, chosen once, that refines an iterated limit: first the number `M`
tends to infinity, then `ε` tends to zero, and last the set of sites exhausts all sites. "At late
stages" means eventually along it. The rank of `Rank.Existence` is a limit along it. -/
abbrev lateStages : Filter Stage :=
  (Ultrafilter.of ((atTop.curry ((𝓝[>] 0).curry atTop)).map ↿Stage.mk)).toFilter

/-- A property holds at late stages if, for large sets of sites and then small `ε`, it holds for all
large `M`. -/
theorem eventually_lateStages {P : Stage → Prop}
    (h : ∀ᶠ I in atTop, ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ M in atTop, P ⟨I, ε, M⟩) : ∀ᶠ S in lateStages, P S :=
  Ultrafilter.of_le _ (eventually_map.2 h)

/-- At late stages the sets of sites exhaust all sites. -/
theorem tendsto_sites : Tendsto Stage.sites lateStages atTop :=
  fun _ large => eventually_lateStages (by simpa only [eventually_const] using! large)

/-- At late stages `ε` tends to zero from above. -/
theorem tendsto_ε : Tendsto Stage.ε lateStages (𝓝[>] 0) :=
  fun _ small => eventually_lateStages (by simpa only [eventually_const] using! small)

/-- An iterated limit, first in the number `M` and then in `ε`, is a limit at late stages. -/
theorem tendsto_lateStages {X : Type} [TopologicalSpace X] {f : Stage → X} {g : ℝ → X}
    (inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0, Tendsto (f ⟨I, ε, ·⟩) atTop (𝓝 (g ε)))
    (outer : ContinuousAt g 0) : Tendsto f lateStages (𝓝 (g 0)) :=
  tendsto_nhds.2 fun _ hU mem => eventually_lateStages <| .of_forall fun I => by
    filter_upwards [inner I, outer.continuousWithinAt (hU.mem_nhds mem)]
      with ε inner mem using inner (hU.mem_nhds mem)

/-- For small `ε` the level `t` lies inside the edge, and the edge ends before `0`. -/
theorem eventually_mem_Ioo (t : ℝ) :
    ∀ᶠ ε in 𝓝[>] 0, ε + ε ^ 2 * t ∈ Set.Ioo 0 (2 * ε) ∧ 2 * ε < 1 := by
  have small (s : ℝ) : ∀ᶠ ε in 𝓝[>] 0, s * ε < 1 :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp))
  filter_upwards [self_mem_nhdsWithin, small t, small (-t), small 2]
    with ε (pos : 0 < ε) late early short using ⟨⟨by nlinarith, by nlinarith⟩, short⟩

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))

/-- The net rate `M (V(s, t) - (V(s, s) + V(t, t)) / 2)`, where `M = S.count` and `V(s, t)` is the
rate `ghzRateOn` of `S.edgesUntil s t`, the two edges up to the levels `s` and `t`. In the example
of `Stage` the size is `q ^ (M V(s, t))`. `Rank.MatrixLayout` divides each row and column by the
square root of the size that it has against itself, here `q ^ (M V(s, s))` and `q ^ (M V(t, t))`
(`logWeight`). What remains is `q` to the net rate, which vanishes for `s = t`. -/
def Stage.netRate (S : Stage) (s t : ℝ) : ℝ :=
  let V (s t) := F.ghzRateOn (S.edgesUntil s t)
  S.count * (V s t - (V s s + V t t) / 2)

/-- For fixed `ε` the triangle gets thin as `M` grows. -/
theorem tendsto_width (ε : ℝ) : Tendsto (width ε) atTop (𝓝 0) :=
  (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop _

/-- At late stages the edges of the rows and of the columns converge, in the Hausdorff metric, to
the points `B` and `-B`. -/
theorem tendsto_fullEdges :
    Tendsto (fun S => (S.fullEdge rowStart, S.fullEdge S.columnStart)) lateStages
      (𝓝 ({rowStart}, {-rowStart})) := by
  -- The pair of edges is `f ε φ` at the width `φ` of the stage. First `φ → 0`, then `ε → 0`.
  let f (ε φ : ℝ) := (edge (2 * ε) rowStart, edge (2 * ε) (-(φ, 2⁻¹)))
  have thin (ε) : Tendsto (fun M => f ε (width ε M)) atTop (𝓝 (f ε 0)) :=
    (Continuous.tendsto (by fun_prop) 0).comp (tendsto_width ε)
  have late : Tendsto (fun S => f S.ε (width S.ε S.count)) lateStages (𝓝 (f 0 0)) :=
    tendsto_lateStages (g := (f · 0)) (fun _ => .of_forall thin) (by fun_prop)
  rwa [show f 0 0 = ({rowStart}, {-rowStart}) by simp [f, rowStart]] at late

variable [F.IsCurved]

/-- **Thin triangles.** Take the multiples `s A` and `t B` of the nearly opposite starts
`A = -(φ, 1 / 2)` and `B = (0, 1 / 2)`, where `φ = width ε M`; here `s` and `t` are the scale
factors `r`, `r'` of the head, not levels. For fixed `ε`, `M` times their Gromov product at `0`
converges to `4 s t / (s + t) / ε⁴`. -/
theorem tendsto_mul_gromovProduct (ε : ℝ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    Tendsto (fun M : ℕ => M * F.gromovProduct 0 (s • -(width ε M, 2⁻¹)) (t • rowStart))
      atTop (𝓝 (4 * s * t / (s + t) / ε ^ 4)) := by
  -- Magnify a vector of width `s φ` and height `h` by `√M`, to the fixed width `x`. Then it is
  -- longer than its height `h √M` by about `x ^ 2 / (h √M)`.
  let x := s * (2 / ε ^ 2)
  have excess {h} (hh : 0 < h) : Tendsto (fun M : ℕ => M * (F.norm (s * width ε M, h) - h))
      atTop (𝓝 (x ^ 2 / h)) := by
    have tall : Tendsto (fun M : ℕ => √M * h) atTop atTop :=
      (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hh
    refine (((IsCurved.tendsto_mul_norm_sub (F := F) x).comp tall).div_const h).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with M pos
    have magnified : F.norm (x, √M * h) = √M * F.norm (s * width ε M, h) := by
      rw [show x = √M * (s * width ε M) by simp [x, field]]
      simpa [abs_of_nonneg] using map_smul_eq_mul F.norm √M (s * width ε M, h)
    calc √M * h * (F.norm (x, √M * h) - √M * h) / h
      _ = √M * √M * (F.norm (s * width ε M, h) - h) := by rw [magnified]; field
      _ = _ := by rw [mul_self_sqrt M.cast_nonneg]
  -- The slanted sides have the heights `s / 2` and `(t + s) / 2`, and the third side is vertical.
  have sides (φ) : F.gromovProduct 0 (s • -(φ, 2⁻¹)) (t • (0, 2⁻¹)) =
      (F.norm (s * φ, s / 2) + t / 2 - F.norm (s * φ, (t + s) / 2)) / 2 := by
    simp [Functional.gromovProduct, F.dist_eq_norm_sub, abs_of_pos ht, div_eq_mul_inv _ (2 : ℝ),
      add_mul, -Prod.neg_mk]
  convert ((excess (half_pos hs)).sub (excess (half_pos (add_pos ht hs)))).div_const 2 using 2
  · rw [rowStart, sides]
    ring
  · field

/-- **The Gaussian term.** For two levels `s` and `t` the net rate
`M (V(s, t) - (V(s, s) + V(t, t)) / 2)` (`Stage.netRate`) tends to `(s - t)² / 2` at late stages
(`lateStages`). This is why the matrix `(1)`, with both labels in one frame and without shifts, has
a rank of the form `exp (σ² / 2)`, which is `E exp X` for a centred Gaussian `X` of variance `σ²`
(`hasArrayRank_frame`). -/
theorem tendsto_netRate [F.IsHomogeneous] (s t : ℝ) :
    Tendsto (·.netRate F s t) lateStages (𝓝 ((s - t) ^ 2 / 2)) := by
  -- The level `t` lies at `tip ε t = 1 - ε - ε² t` times the start.
  -- For fixed `ε` the limit is `g ε`.
  let tip (ε t : ℝ) := 1 - (ε + ε ^ 2 * t)
  let g (ε) := (s - t) ^ 2 / (tip ε t + tip ε s)
  suffices inner : ∀ I, ∀ᶠ ε in 𝓝[>] 0,
      Tendsto (fun M => Stage.netRate F ⟨I, ε, M⟩ s t) atTop (𝓝 (g ε)) by
    rw [show (s - t) ^ 2 / 2 = g 0 by norm_num [g, tip]]
    exact tendsto_lateStages inner (by fun_prop (disch := simp [tip]))
  intro I
  filter_upwards [eventually_mem_Ioo s, eventually_mem_Ioo t] with ε row column
  let x := tip ε s
  let y := tip ε t
  have ⟨hε, hx, hy⟩ : 0 < ε ∧ 0 < x ∧ 0 < y := by grind
  -- The Gromov product of two tips, times `M`, converges.
  let corner (x y : ℝ) (M : ℕ) := M * F.gromovProduct 0 (x • -(width ε M, 2⁻¹)) (y • rowStart)
  let limit (x y : ℝ) := 4 * x * y / (x + y) / ε ^ 4
  have converges {x y} (hx : 0 < x) (hy : 0 < y) : Tendsto (corner x y) atTop (𝓝 (limit x y)) :=
    tendsto_mul_gromovProduct F ε hx hy
  -- Each of the three rates is that of the triangle less a Gromov product. The triangle cancels.
  have rate (M) :
      Stage.netRate F ⟨I, ε, M⟩ s t = (corner x x M + corner y y M) / 2 - corner y x M := by
    simp (disch := grind) only [Stage.netRate, F.ghzRateOn_edge_sup_edge, Stage.columnStart]
    ring
  -- In the same combination of the limits only the square remains.
  have square : g ε = (limit x x + limit y y) / 2 - limit y x :=
    calc (s - t) ^ 2 / (y + x) = (y - x) ^ 2 / (y + x) / ε ^ 4 := by
          rw [show y - x = ε ^ 2 * (s - t) by ring]
          field
      _ = _ := by
          simp only [limit, add_comm y x]
          field
  simpa only [rate, square] using
    (((converges hx hx).add (converges hy hy)).div_const 2).sub (converges hy hx)

end Gaussian
