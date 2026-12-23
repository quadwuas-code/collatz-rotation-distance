import New.Foundations.Filtration.BusemannPairing
import Lib.ValuedLattice.RealFiltration.LimitMap

/-!
# Local height pairings of filtrations

This is the main file of the folder (*Basics* of the overview): heights of filtrations are sums over
places of local terms, and the file gives their rules and their construction. The model: `V` is a
vector space over a discretely valued field with uniformiser `π`, and `o ⊆ V` is a lattice (a
module). A flag `x` with integer jumps stands for the lattice `Λ = ∑ π ^ (-k) (o ∩ x_k)`, `k ∈ ℤ`;
if a basis `e_i` of `o` is adapted to `x`, with jumps `a_i`, the `π ^ (-a_i) e_i` span `Λ`. The
*degree change* `χ T` of a subspace `T` is the length of `T ∩ Λ` less that of `T ∩ o`, both modulo
`T ∩ Λ ∩ o`. The pairing `b (y, x)` sums jump times change of `χ` over the graded
pieces of `y`: for the jumps `c` on `V / T` and `c' > c` on `T` it is `c (χ V - χ T) + c' χ T`. It
is at least `⟪y, x⟫`.

A `FiltrationPairing` with the factor `ν ≥ 0` has the rules of `ν b`, for real jumps and with an
*order lattice* `L` with a real dimension in place of the subspaces. Main construction (`ofTower`):
a limit of inner products of reductions modulo `π ^ n`, with the factor one. It gives the pairing at
a prime (`Place.Pairing`; step 4 scales it by a normalised `log N𝔭`) and at a point of `ℙ¹`
(`Sections.LocalDegree`, steps 4 and 5). Main rule (`shift_right`): raising the jumps of `x` by
`c` adds `c ν` times `y.mean`, the sum of the jumps of `y` with multiplicity. Limits of filtrations
are paired by the limit of `b (y, q • x) / q` along scales `q` (`atScales`).
-/

open Filter Topology RealFiltration CatZeroCone.Ultralimit CatZeroCone
open scoped NNReal RealInnerProductSpace

/-- A real function `b (y, x)` of two filtrations (decreasing families `x_a ∈ L`, the steps) that
behaves like `ν` times the inner product. As a `BusemannPairing` it has `b (y, x) ≥ ν ⟪y, x⟫`,
`b (t y, x) = t b (y, x)` and an inequality in four points, which bounds
`b (y, x) - b (y', x) - b (y, x') + b (y', x')` by `ν d(y, y') d(x, x')`. Two more axioms tie it to
the steps and the order. It imitates a local height pairing of two flags. The example, with the
factor one, is the model in the head: `b (1_T, x)` is the degree change of `T` from the lattice `o`
to the lattice `Λ` of `x`, and `eq_lovasz` extends it to all `y`. Then
`b (1_T, 1_S) = dim (T̄ ∩ S̄)`, with bars for the reductions modulo `π`. With `q` residue classes,
the factor `ν = log q` makes the degree change `log [T ∩ Λ : T ∩ o]`, the gain in the Arakelov
degree of `T` when `Λ` replaces `o` at this place. -/
structure FiltrationPairing (L : Type*) [CompleteMetricLattice L] (ν : ℝ) extends
    BusemannPairing (RealFiltration L) ν where
  /-- Let `χ T = b (1_T, x)` be the degree change of `T`, where `1_T` has steps `⊤, T, ⊥` and jumps
  `0, 1`. If `y` has finitely many steps `⊤ = T_1 > ⋯ > T_r > T_(r + 1) = ⊥` and jumps
  `c_1 < ⋯ < c_r`, then `b (y, x) = ∑ c_i (χ T_i - χ T_(i + 1))`. This sum is the Lovász extension
  of `χ` at `y` (`RealFiltration.lovasz`). -/
  eq_lovasz : ∀ {y}, y.IsFinite → ∀ x, pair y x = y.lovasz fun T => pair (indicator T) x
  /-- If `x ≤ x'`, the difference `b (y, x') - b (y, x)` is monotone in `y`. In the example
  `Λ ⊆ Λ'`, and the length of `(T ∩ Λ') / (T ∩ Λ)` is monotone in `T`. -/
  monotone_sub : ∀ {x x'}, x ≤ x' → Monotone fun y => pair y x' - pair y x

namespace FiltrationPairing

variable {L : Type*} [CompleteMetricLattice L] {ν : ℝ} (P : FiltrationPairing L ν)
    (x y : RealFiltration L)
  (c : ℝ)

@[simp] theorem pair_indicator_bot : P.pair (indicator ⊥) x = 0 := P.zero_left x

/-- Moving the jumps of `y` up by `c` adds `c` times the degree change of `⊤`. -/
theorem shift_left : P.pair (y.shift c) x = P.pair y x + c * P.pair (indicator ⊤) x := by
  -- Both sides are continuous in `y`, so let `y` have finitely many steps.
  have continuous : Continuous (shift (L := L) · c) := by
    simp only [← coneAdd_const]
    fun_prop
  refine dense_isFinite.induction (fun y hy => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) y
  rw [P.eq_lovasz (hy.shift c), P.eq_lovasz hy, lovasz_shift _ (hy.integrable_sub _),
    pair_indicator_bot, sub_zero]

/-- The degree change of the whole space is `ν` times the mean of `x`, the sum of its jumps weighted
by the dimensions of the graded pieces. -/
@[simp] theorem pair_indicator_top : P.pair (indicator ⊤) x = ν * x.mean := by
  -- The pairing is linear in a constant, and at least the inner product at `1` and at `-1`.
  have le (c : ℝ) : ν * (c * x.mean) ≤ c * P.pair (indicator ⊤) x := by
    simpa [inner_comm (const c), inner_const_right] using
      (P.inner_le (const c) x).trans_eq (P.shift_left x 0 c)
  linarith [le 1, le (-1)]

/-- **Homotheties.** Moving the jumps of `x` up by `c`, which in the model multiplies its lattice by
`π ^ (-c)`, gives `b (y, x + c) = b (y, x) + c ν mean y`. -/
theorem shift_right : P.pair y (x.shift c) = P.pair y x + c * (ν * y.mean) := by
  -- For a constant the pairing is `ν` times the inner product. This gives `≥` on adding `c`, and
  -- again on adding `-c`.
  have constant (x c) : P.pair (const c) x = ν * ⟪const c, x⟫ := by
    rw [inner_comm, inner_const_right, const, shift_left, P.zero_left, pair_indicator_top]
    ring
  have le (x c) : P.pair y x + ν * (c * y.mean) ≤ P.pair y (x.shift c) := by
    simpa only [coneAdd_const, inner_comm (const c), inner_const_right] using
      P.pair_add_inner_le_pair_coneAdd_of_pair_le y (constant x c).le
  have back := le (x.shift c) (-c)
  rw [x.shift_shift, add_neg_cancel, x.shift_zero] at back
  linarith [le x c]

/-! ### Constructions -/

/-- The pairing `c b (y, e • x)` for `c, e ≥ 0`, with the factor `c e ν`. Its four-point inequality
is that of `b` with all arguments scaled by `e`, multiplied by `c / e`. -/
noncomputable def scale (e : ℝ≥0) {c ν' : ℝ} (hc : 0 ≤ c) (weight : ν' = c * e * ν) :
    FiltrationPairing L ν' where
  pair y x := c * P.pair y (e • x)
  weight_nonneg := weight ▸ by positivity [P.weight_nonneg]
  inner_le y x := by
    grw [← P.inner_le, CatZeroCone.inner_smul_right, weight, mul_left_comm ν, mul_assoc,
      mul_assoc]
  smul_left t y x := by rw [P.smul_left, mul_left_comm]
  four_points y y' x x' := by
    obtain rfl | pos := eq_zero_or_pos e
    · simp [BusemannPairing.zero_right, weight]
    have law := P.four_points (e • y) (e • y') (e • x) (e • x')
    simp only [P.smul_left, dist_smul_smul, CatZeroCone.norm_smul] at law
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 pos)
    rw [weight]
    linear_combination c * law
  eq_lovasz hy x := by simp only [lovasz_const_mul, ← P.eq_lovasz hy]
  monotone_sub le := by
    simpa only [mul_sub] using! (P.monotone_sub (smul_le_smul_of_le e le)).const_mul hc

section

variable {q : ℕ → ℝ≥0} (pos : ∀ i, 0 < q i)

/-- The pairing `b = P.pair` seen at a sequence of scales `q i > 0` (`pos`). It lives on the
ultrapower of the cone of filtrations (`Ultralimit`: bounded sequences, up to distance tending to
zero) and pairs the classes of `y`, `x` by the limit of `b (y i, q i • x i) / q i` along the
nonprincipal ultrafilter `hyperfilter ℕ`. For `q i → ∞` it keeps the part of `b (y, ·)` that grows
linearly and forgets bounded errors. In the model let `y i`, `x i` be indicators of two lines that
agree modulo `π ^ m i` and no further; if `m i / q i → c` it is `min 1 c`, so a fixed congruence is
not seen. Steps 5 and 6 of the overview pair limits of filtrations in this way
(`localParabolicDegree`, `HeightOneSpectrum.pairing`). -/
noncomputable def atScales : BusemannPairing (Ultrapower (RealFiltration L)) ν :=
  .ultralimit _ fun i =>
    (P.scale (q i) (inv_nonneg.2 (q i).2) (by simp [(pos i).ne'])).toBusemannPairing

/-- The pairing `atScales` may be computed on any families that represent the two points. -/
theorem tendsto_atScales {x y : ℕ → RealFiltration L} {ξ η} (hy : Represents y η)
    (hx : Represents x ξ) :
    Tendsto (fun i => P.pair (y i) (q i • x i) / q i) (hyperfilter ℕ)
      (𝓝 ((P.atScales pos).pair η ξ)) := by
  simpa only [div_eq_inv_mul] using! BusemannPairing.tendsto_pair _ hy hx

variable {P} in
/-- A map of lattices that keeps the pairings of filtrations keeps their limits `atScales`. -/
theorem atScales_mapUltralimit {L' : Type*} [CompleteMetricLattice L'] {P' : FiltrationPairing L' ν}
    {f : MetricLatticeHom L L'} (eq : ∀ y x, P'.pair (y.map f) (x.map f) = P.pair y x) (η ξ) :
    (P'.atScales pos).pair (f.mapUltralimit η) (f.mapUltralimit ξ) = (P.atScales pos).pair η ξ := by
  -- Both sides are limits of pairings of representatives, and these agree term by term.
  have out (ξ : Ultrapower (RealFiltration L)) := ξ.represents_out
  refine tendsto_nhds_unique (P'.tendsto_atScales pos (f.represents_mapUltralimit (out η))
    (f.represents_mapUltralimit (out ξ))) ?_
  simpa only [← RealFiltration.map_smul, eq] using P.tendsto_atScales pos (out η) (out ξ)

end

open Finset in
/-- The sum of finitely many pairings; the factors add. The axioms are linear in the pairing, so
they add up. -/
noncomputable def sum {ι : Type*} (s : Finset ι) {μ : ι → ℝ} (P : ∀ i, FiltrationPairing L (μ i))
    (hν : ν = ∑ i ∈ s, μ i) : FiltrationPairing L ν where
  pair y x := ∑ i ∈ s, (P i).pair y x
  weight_nonneg := hν ▸ sum_nonneg fun i _ => (P i).weight_nonneg
  inner_le y x := by simpa only [hν, sum_mul] using sum_le_sum fun i _ => (P i).inner_le y x
  smul_left t y x := by simp only [BusemannPairing.smul_left, mul_sum]
  four_points y y' x x' := by
    simpa only [hν, ← sum_mul, ← mul_sum, sum_sub_distrib, sum_add_distrib] using
      sum_le_sum fun i _ => (P i).four_points y y' x x'
  eq_lovasz hy x :=
    (sum_congr rfl fun i _ => (P i).eq_lovasz hy x).trans (hy.lovasz_sum ..).symm
  monotone_sub le _ _ h := by
    simpa only [sum_sub_distrib] using! sum_le_sum fun i _ => (P i).monotone_sub le h

variable {L' : ℕ+ → Type*} [∀ n, CompleteMetricLattice (L' n)]
  (f : ∀ n, MetricLatticeHom L (L' n)) (Ξ : ∀ n, RealFiltration (L' n))

/-- **The pairing of a tower.** Let `f n` be monotone maps to order lattices `L' n` that preserve
the dimension `val` and `⊤`, and `Ξ n` filtrations of the `L' n`. This *tower* is only a sequence;
no maps between the `L' n` are asked for. The pairing of `y` and `x`, with the factor one, is the
limit over `n` of `⟪f y, Ξ ∔ f x⟫ - ⟪f y, Ξ⟫` along a nonprincipal ultrafilter; `f` acts step by
step, and `∔` is the sum of filtrations, which for flags adds the jumps in a common adapted basis.
The terms are bounded by `‖x‖ ‖y‖`, even if the base points `Ξ n` tend to infinity.

In the model `L' n` holds the submodules of `o / π ^ n o` with `val = length / n`, and `f n T` is
the image of `T ∩ o`. Up to a shift of all jumps by `-n`, which cancels in the difference, the
step of `Ξ n` at `k` is the image of `π ^ k o`, and that of `Ξ n ∔ f x` is the image of
`π ^ k Λ ∩ o`. For `y = 1_T` the term sums over `k` the difference of the `val` of `T` in these two
steps. For all but boundedly many of the `n` values of `k` this is `χ T / n`, so the limit is `χ T`.
In rank one, if `x` has the jump `a`, then `Ξ n ∔ f x` is `Ξ n` with all jumps raised by `a`, and
for `y = 1_V` each term is `a`, the length of `π ^ (-a) o` relative to `o`. A second example is
given by polynomials of degree less than `n`, with the order of vanishing at a point. -/
noncomputable def ofTower : FiltrationPairing L 1 :=
  let Q (n) := (BusemannPairing.ofPoint (Ξ n)).comap (isNormPreservingContraction_map (f n))
  let P := (BusemannPairing.ultralimit (hyperfilter ℕ+) Q).comap
    isConeEmbedding_ofConst.isNormPreservingContraction
  have pair (y x) : Tendsto (Q · |>.pair y x) (hyperfilter ℕ+) (𝓝 (P.pair y x)) :=
    BusemannPairing.tendsto_pair _ (.const y) (.const x)
  { toBusemannPairing := P
    eq_lovasz {y} hy x := by
      have level (n) : (Q n).pair y x = lovasz (fun S => (Q n).pair (indicator S) x) y := by
        simpa only [lovasz_map, ← RealFiltration.map_indicator] using!
          inner_sub_inner_eq_lovasz (y.map (f n)) (Ξ n ∔ x.map (f n)) (Ξ n)
      have limit := (hy.continuous_lovasz.tendsto _).comp
        (tendsto_pi_nhds.2 fun S => pair (indicator S) x)
      exact tendsto_nhds_unique ((pair y x).congr level) limit
    monotone_sub {x x'} le := by
      have level (n) : Monotone fun y => (Q n).pair y x' - (Q n).pair y x := by
        simpa only [Q, BusemannPairing.comap, BusemannPairing.ofPoint, sub_sub_sub_cancel_right]
          using! (monotone_inner_sub (coneAdd_mono le_rfl (map_mono _ le))).comp (map_mono _)
      exact monotone_of_frequently_monotone_of_tendsto (.of_forall level)
        fun _ => (pair ..).sub (pair ..) }

/-- The pairing of a tower is the limit of the pairings seen from the base points. -/
theorem tendsto_ofTower :
    Tendsto (fun n => ⟪y.map (f n), Ξ n ∔ x.map (f n)⟫ - ⟪y.map (f n), Ξ n⟫) (hyperfilter ℕ+)
      (𝓝 ((ofTower f Ξ).pair y x)) :=
  BusemannPairing.tendsto_pair _ (.const y) (.const x)

/-- Positive integers tend to infinity along the nonprincipal ultrafilter. -/
theorem _root_.PNat.tendsto_hyperfilter_atTop : Tendsto PNat.val (hyperfilter ℕ+) atTop := by
  simpa only [Nat.cofinite_eq_atTop] using
    PNat.coe_injective.tendsto_cofinite.mono_left hyperfilter_le_cofinite

variable {f} in
/-- **The limit does not see small changes.** The degree change `b (1_S, x)` for the pairing of a
tower may be computed on any elements `A n` within `O(1 / n)` of the images `f n S`. This is needed
as reduction modulo `π ^ n` commutes with images and kernels only up to such errors. -/
theorem tendsto_ofTower_indicator {S} {A : ∀ n, L' n} {C : ℝ}
    (near : ∀ n : ℕ+, n * dist (f n S) (A n) ≤ C) :
    Tendsto (fun n => ⟪indicator (A n), Ξ n ∔ x.map (f n)⟫ - ⟪indicator (A n), Ξ n⟫)
      (hyperfilter ℕ+) (𝓝 ((ofTower f Ξ).pair (indicator S) x)) := by
  -- The pairings are `‖x‖`-Lipschitz, and the indicators are within `√(C / n)`.
  let b (n y) := (BusemannPairing.ofPoint (Ξ n)).pair y (x.map (f n))
  have error (n : ℕ+) := calc |b n ((indicator S).map (f n)) - b n (indicator (A n))|
    _ ≤ ‖x‖ * √(dist (f n S) (A n)) := by
        grw [BusemannPairing.abs_pair_sub_le]
        simp [RealFiltration.norm_map, RealFiltration.map_indicator, dist_indicator_indicator]
    _ ≤ ‖x‖ * √(C / n) := by
        grw [(le_div_iff₀' (by simp)).2 (near n)]
        exact CatZeroCone.norm_nonneg x
  have small : Tendsto (fun n : ℕ => ‖x‖ * √(C / n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).sqrt.const_mul ‖x‖
  exact (tendsto_ofTower ..).congr_dist
    (squeeze_zero (fun _ => dist_nonneg) error (small.comp PNat.tendsto_hyperfilter_atTop))

end FiltrationPairing
