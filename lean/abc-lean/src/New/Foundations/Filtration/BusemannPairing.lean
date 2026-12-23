import Lib.CatZero.Basic
import Lib.CatZero.Ultralimit

/-!
# Busemann pairings

**The folder.** A real filtration is a flag with a real number, its *jump*, on each graded piece
(`Lib.ValuedLattice.RealFiltration.Basic`). This file and `Filtration.FiltrationPairing` (the main
file) treat local height pairings of two filtrations. `Split` treats gradings and has the glossary
of filtrations. `Events` (union bounds) and `QuotientVolume` (a local slope inequality) serve
step 8.

**This file.** Local terms of height pairings of filtrations (steps 4 to 8) are not bilinear, but
they satisfy Cauchy–Schwarz inequalities. This file states these as axioms;
`Filtration.FiltrationPairing` adds those special to filtrations. Example: let `S`, `T` be the lines
through `(1, 0)` and `(1, p ^ m)` in `ℚ_p ^ 2`, and `1_S` the flag with the jump `1` on `S` and `0`
on the quotient (see `Filtration.Split`). For `r ∈ ℕ` the flag `r • 1_S` enlarges `ℤ_p ^ 2` to
`p ^ (-r) ℤ_p ⊕ ℤ_p`, and the points of `T` in it grow by the length `b (1_T, r • 1_S) = min r m`,
while `⟪1_T, r • 1_S⟫ = r dim (T ∩ S) = 0`. The pairing at a place, of which this is a case, is
defined in `Place.Pairing`; a reader may start there and return for the axioms.

Let `X` be a CAT(0) cone (`CatZeroCone`): a complete metric space with an apex `0`, multiples
`t • x` for `t ≥ 0`, an inner product given by the law of cosines, and a sum `x ∔ y`, twice the
midpoint, with `⟪y, x ∔ x'⟫ ≥ ⟪y, x⟫ + ⟪y, x'⟫`. A base point `Ξ` plays the lattice `ℤ_p ^ 2`, and
`Ξ ∔ x` the enlarged one. A `BusemannPairing` with the factor `ν ≥ 0` is a function `b (y, x)` with
some inequalities of `ν (⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫)`; the name is from `⟪y, ·⟫`, a multiple of a Busemann
function. Local pairings are limits in which `Ξ` goes to infinity (`ultralimit`). Main result
(`sub_sub_le`): `b (y, x) - b (y', x) - b (y, x') + b (y', x') ≤ ν d(y, y') d(x, x')`.

## Glossary

* `ofPoint`: the model pairing `⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫`; for `Ξ = 0` it is the inner product.
* *mixed difference*: the number `b (y, x) - b (y', x) - b (y, x') + b (y', x')`.
* `defect`: `ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')`, which lies between `0` and `ν d(x, x')² / 2`.
* `excess`: `b (y, x) - ν ⟪y, x⟫ ≥ 0`; it is `min r m` in the example.
-/

open Filter Topology
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X Y : Type*} [CatZeroCone X] [CatZeroCone Y] {ν : ℝ}

variable (X ν) in
/-- A Busemann pairing with the factor `ν` on a CAT(0) cone: a real function of two points that
satisfies some inequalities of `ν (⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫)`, where `Ξ` is a base point and `∔` the sum
of the cone. Think of `x` as the point `x̃ = Ξ ∔ x` and of `y ≠ 0` as the function `⟪y, ·⟫`, which
is `-‖y‖` times the Busemann function `lim (d(·, t y / ‖y‖) - t)` of the ray through `y`. No base
point is part of the structure, so limits in which `Ξ` tends to infinity are still pairings. The
axioms are linear in `b` and `ν`, so they also pass to sums and nonnegative multiples.

Examples. In a Hilbert space the model is `ν ⟪y, x⟫`. On a tripod, three rays from `0` with unit
points `e₁, e₂, e₃`, one has `e₁ ∔ e₂ = 0` and `⟪e₃, e₂⟫ = -1`, while `b (e₃, e₂) = 1` for `Ξ = e₁`,
`ν = 1`. -/
structure BusemannPairing where
  /-- The pairing `b (y, x)`; in the model, `ν` times the increase of `⟪y, ·⟫` from `Ξ` to
  `x̃ = Ξ ∔ x`. -/
  pair : X → X → ℝ
  /-- The factor `ν` is not negative. -/
  weight_nonneg : 0 ≤ ν
  /-- The pairing is at least `ν ⟪y, x⟫`; in the model, the inner product is superadditive. -/
  inner_le : ∀ y x, ν * ⟪y, x⟫ ≤ pair y x
  /-- The pairing is positively homogeneous in `y`. -/
  smul_left : ∀ (t : ℝ≥0) y x, pair (t • y) x = t * pair y x
  /-- A form of the Cauchy–Schwarz inequality: in a Hilbert space, with `b = ν ⟪·, ·⟫`, it is
  `ν ‖(y - y') - (x - x')‖² ≥ 0`. Put `Δ = ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')` (`defect`), there
  `ν ‖x - x'‖² / 2`. The axiom says that the mixed difference
  `b (y, x) - b (y', x) - b (y, x') + b (y', x')` is at most `ν d(y, y')² / 2 + Δ`.
  After scaling `y` and `y'` this means that `b (·, x) - b (·, x')` is `√(2 ν Δ)`-Lipschitz
  (`sub_sub_le_sqrt`). -/
  four_points : ∀ y y' x x', pair y x - pair y' x - (pair y x' - pair y' x') ≤
    ν * (dist y y' ^ 2 / 2) + (ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - pair x x')

namespace BusemannPairing

variable (P : BusemannPairing X ν) (y y' x w x' : X)

@[simp] theorem zero_left : P.pair 0 x = 0 := by simpa using P.smul_left 0 0 x

/-- **Young's inequality** `b (y, x) ≤ ν (‖y‖² + ‖x‖²) / 2`, the case of `four_points` in which the
mixed difference vanishes. -/
theorem pair_le_mul_sq_add_sq : P.pair y x ≤ ν * ((‖y‖ ^ 2 + ‖x‖ ^ 2) / 2) := by
  simpa using P.four_points 0 0 y x

/-- On the diagonal the pairing is `ν` times the inner product. -/
theorem pair_self : P.pair x x = ν * ‖x‖ ^ 2 :=
  le_antisymm (by simpa using P.pair_le_mul_sq_add_sq x x) (inner_self x ▸ P.inner_le x x)

/-- The pairing vanishes at `x = 0`, which stands for the base point: Young's inequality for `t • y`
and `0` reads `2 t b (y, 0) ≤ t² ν ‖y‖²` for all `t ≥ 0`. -/
theorem zero_right : P.pair y 0 = 0 := by
  refine le_antisymm (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
    (by simpa using P.inner_le y 0)
  have young := P.pair_le_mul_sq_add_sq (t • y) 0
  rw [smul_left, norm_smul, norm_zero] at young
  linarith

/-! ### The defect -/

/-- The defect `ν (‖x‖² + ‖x'‖²) / 2 - b (x, x')`: by the law of cosines, half the squared distance
of `x` and `x'` with the pairing in place of `ν` times the inner product. It is not symmetric in
general, like a Bregman divergence. For the pairing of a base point `Ξ` it is at least
`d(Ξ ∔ x, Ξ ∔ x')² / 2`. A small defect means that `b (·, x)` and `b (·, x')` are close
(`sub_sub_le_sqrt`), although `x` and `x'` may be far apart. -/
noncomputable def defect : ℝ := ν * ((‖x‖ ^ 2 + ‖x'‖ ^ 2) / 2) - P.pair x x'

theorem defect_nonneg : 0 ≤ P.defect x x' := sub_nonneg.2 (P.pair_le_mul_sq_add_sq x x')

/-- The defect is at most `ν d(x, x')² / 2`. -/
theorem defect_le_dist_sq : 2 * P.defect x x' ≤ ν * dist x x' ^ 2 := by
  grw [defect, ← P.inner_le, dist_sq_eq]
  linarith

/-- **Cauchy–Schwarz inequality with the defect**, the sharp form of `sub_sub_le`. The mixed
difference `b (y, x) - b (y', x) - b (y, x') + b (y', x')` is at most `d(y, y') √(2 ν Δ)`, where `Δ`
is the defect of `x, x'`. In the model it is the inequality for `y - y'` and `x̃ - x̃'`. -/
theorem sub_sub_le_sqrt :
    P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
      dist y y' * √(ν * (2 * P.defect x x')) := by
  -- Let `D` be the mixed difference, `A = d(y, y') √ν` and `B = √(2 Δ)`. For `D ≤ A B` it is enough
  -- that `2 t D ≤ t² A² + B²` for all `t ≥ 0`: take the best `t`.
  rw [Real.sqrt_mul P.weight_nonneg, ← mul_assoc]
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity) (by positivity) fun t => ?_
  -- This is twice `four_points` for `t • y` and `t • y'`.
  have scaled : t * (P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x')) ≤
      ν * ((t * dist y y') ^ 2 / 2) + P.defect x x' := by
    simpa only [mul_sub, ← smul_left, ← dist_smul_smul] using! P.four_points ..
  simp only [mul_pow, Real.sq_sqrt, P.weight_nonneg, mul_nonneg zero_le_two (defect_nonneg ..)]
  linarith

/-- **Cauchy–Schwarz inequality for pairings.** The mixed difference
`b (y, x) - b (y', x) - b (y, x') + b (y', x')` is at most `ν d(y, y') d(x, x')`. -/
theorem sub_sub_le : P.pair y x - P.pair y' x - (P.pair y x' - P.pair y' x') ≤
    dist y y' * (ν * dist x x') := by
  have weight_nonneg := P.weight_nonneg
  grw [sub_sub_le_sqrt, defect_le_dist_sq, ← mul_assoc ν, ← sq, ← mul_pow,
    Real.sqrt_sq (by positivity)]

/-- The pairing is `ν ‖x‖`-Lipschitz in `y`. -/
theorem pair_sub_pair_le_mul_dist_left : P.pair y x - P.pair y' x ≤ ν * ‖x‖ * dist y y' := by
  simpa [zero_right, norm_def, mul_comm] using P.sub_sub_le y y' x 0

/-- The pairing is `ν ‖y‖`-Lipschitz in `x`. -/
theorem pair_sub_pair_le_mul_dist_right : P.pair y x - P.pair y x' ≤ ‖y‖ * (ν * dist x x') := by
  simpa [norm_def] using P.sub_sub_le y 0 x x'

/-- The pairing has the modulus of continuity of `ν` times an inner product. -/
theorem abs_pair_sub_le : |P.pair y x - P.pair y' x'| ≤
    ν * ‖x‖ * dist y y' + ‖y'‖ * (ν * dist x x') := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [P.pair_sub_pair_le_mul_dist_left y y' x, P.pair_sub_pair_le_mul_dist_right y' x x']
  · rw [dist_comm, dist_comm x]
    linarith [P.pair_sub_pair_le_mul_dist_left y' y x, P.pair_sub_pair_le_mul_dist_right y' x' x]

/-- The pairing is continuous in its first argument. -/
@[fun_prop] theorem continuous_pair : Continuous (P.pair · x) :=
  (LipschitzWith.of_le_add_mul' (ν * ‖x‖) fun y y' => by
    linarith [P.pair_sub_pair_le_mul_dist_left y y' x]).continuous

/-- The Cauchy–Schwarz bound `|b (y, x)| ≤ ν ‖x‖ ‖y‖`. -/
theorem abs_pair_le : |P.pair y x| ≤ ν * ‖x‖ * ‖y‖ := by
  simpa [norm_def y] using P.abs_pair_sub_le y 0 x x

/-- Adding `y` to `x` raises `b (·, x)` by at most `ν (⟪y, x⟫ + ‖y‖² / 2)`; for short `y` the first
term dominates. -/
theorem pair_coneAdd_le : P.pair (y ∔ x) x ≤ P.pair x x + ν * (⟪y, x⟫ + ‖y‖ ^ 2 / 2) := by
  grw [pair_self, pair_le_mul_sq_add_sq, norm_coneAdd_sq]
  exact le_of_eq (by ring)

variable {w x x'}

/-- If the defect of `x, x'` vanishes, every `y` has the same pairing with `x` and with `x'`. -/
theorem pair_eq_of_defect_nonpos (h : P.defect x x' ≤ 0) : P.pair y x = P.pair y x' := by
  simpa [h.antisymm (P.defect_nonneg ..), ← le_antisymm_iff] using
    And.intro (P.sub_sub_le_sqrt y 0 x x') (P.sub_sub_le_sqrt 0 y x x')

/-! ### Moving the point

The pairing need not be superadditive in `x`: in the example of the head, with `m = 1`, the flags
`1_S` and `1_S ∔ 1_S = 2 • 1_S` both pair with `1_T` to `1`. The lemma on `b` below gives a
condition under which adding `w` to `x` raises `b (y, ·)` by at least `ν ⟪w, y⟫`. It holds if `w` is
a constant `c`, which multiplies the lattice by `p ^ (-c)` (`FiltrationPairing.shift_right`). Step 5
uses it for the local parabolic degree (`ModP.ParabolicBundle.LocalParabolicDegree`), and step 6 at
a prime (`Lift.FiltrationCone.LocalPairing`). -/

/-- **Steepest ascent.** Think of a homogeneous `ν ‖w‖`-Lipschitz function with the values `A` at
`w` and `B` at `y`. If `A ≥ ν ‖w‖²`, the most possible, then `B ≥ ν ⟪w, y⟫`. -/
theorem _root_.CatZeroCone.mul_inner_le_of_lipschitz (nonneg : 0 ≤ ν) {A B : ℝ}
    (lipschitz : ∀ t : ℝ≥0, A - t * B ≤ dist w (t • y) * (ν * ‖w‖)) (gain : ν * ‖w‖ ^ 2 ≤ A) :
    ν * ⟪w, y⟫ ≤ B := by
  -- If `s` is the left side less the right side, then `2 t s ≤ t² ν ‖y‖²` for all `t ≥ 0`. So
  -- `s ≤ 0`.
  refine sub_nonpos.1 (Real.nonpos_of_forall_two_mul_le_sq_mul (μ := ν * ‖y‖ ^ 2) fun t => ?_)
  have mixed := calc 2 * (A - t * B)
    _ ≤ ν * (2 * dist w (t • y) * ‖w‖) := by linarith [lipschitz t]
    _ ≤ ν * (dist w (t • y) ^ 2 + ‖w‖ ^ 2) := by grw [two_mul_le_add_sq]
  rw [dist_sq_eq, norm_smul, inner_smul_right] at mixed
  linarith

/-- If `b (w, x) ≤ ν ⟪w, x⟫`, so that equality holds, then `b (y, ·)` increases from `x` to `x ∔ w`
by at least `ν ⟪w, y⟫`. -/
theorem pair_add_inner_le_pair_coneAdd_of_pair_le (exact : P.pair w x ≤ ν * ⟪w, x⟫) :
    P.pair y x + ν * ⟪w, y⟫ ≤ P.pair y (x ∔ w) := by
  -- The increase is a homogeneous `ν ‖w‖`-Lipschitz function of `y`, and it is `ν ‖w‖²` at `w`.
  let increase (y) := P.pair y (x ∔ w) - P.pair y x
  have lipschitz (t : ℝ≥0) := calc increase w - t * increase y
    _ = increase w - increase (t • y) := by simp only [increase, smul_left, mul_sub]
    _ ≤ dist w (t • y) * (ν * ‖w‖) := by
        grw [sub_sub_sub_comm, P.sub_sub_le, dist_comm _ x, dist_self_coneAdd]
  have gain := calc ν * ‖w‖ ^ 2
    _ = ν * ⟪w, x ∔ w⟫ - ν * ⟪w, x⟫ := by simp [coneAdd_comm x, inner_self_coneAdd, mul_add]
    _ ≤ increase w := sub_le_sub (P.inner_le ..) exact
  exact le_sub_iff_add_le'.1 (mul_inner_le_of_lipschitz y P.weight_nonneg lipschitz gain)

/-- The excess `b (y, x) - ν ⟪y, x⟫ ≥ 0` of the pairing over `ν` times the inner product. It plays
the local height of `y` relative to `x`: for indicators of subspaces `T`, `S` over `ℚ_p` it is
`dim (T̄ ∩ S̄) - dim (T ∩ S)`, with bars for the reductions modulo `p`. -/
def excess (y x : X) : ℝ := P.pair y x - ν * ⟪y, x⟫

/-! ### Constructions -/

/-- The model pairing `⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫` of a base point `Ξ`, with the factor one. For `Ξ = 0` it
is the inner product. -/
noncomputable def ofPoint (Ξ : X) : BusemannPairing X 1 where
  pair y x := ⟪y, Ξ ∔ x⟫ - ⟪y, Ξ⟫
  weight_nonneg := zero_le_one
  inner_le y x := by linarith [inner_add_inner_le y Ξ x]
  smul_left t y x := by simp only [inner_smul_left, mul_sub]
  four_points y y' x x' := by
    have cosines : dist (Ξ ∔ x) (Ξ ∔ x') ^ 2 ≤ ‖x'‖ ^ 2 + ‖x‖ ^ 2 - 2 * (⟪x, Ξ ∔ x'⟫ - ⟪x, Ξ⟫) := by
      grw [dist_comm, dist_coneAdd_sq_le, dist_comm, dist_self_coneAdd]
    linarith [inner_sub_sub_add_le_dist_mul_dist y y' (Ξ ∔ x) (Ξ ∔ x'),
      two_mul_le_add_sq (dist y y') (dist (Ξ ∔ x) (Ξ ∔ x'))]

/-- The pull-back `b (f y, f x)` along a 1-Lipschitz map `f` that preserves norms
(`IsNormPreservingContraction`), such as the reduction of filtrations modulo a prime. Such a map
commutes with multiples and does not lower inner products, which gives the axioms. -/
def comap {f : Y → X} (hf : IsNormPreservingContraction f) : BusemannPairing Y ν :=
  have weight_nonneg := P.weight_nonneg
  { pair y x := P.pair (f y) (f x)
    weight_nonneg
    inner_le y x := by grw [hf.inner_le_inner_map, P.inner_le]
    smul_left t y x := by rw [hf.map_smul, P.smul_left]
    four_points y y' x x' := by grw [P.four_points, hf.dist_le, hf.map_norm, hf.map_norm] }

/-! ### Ultralimits

A point of the ultralimit of cones `Z i` along `𝒰` is a class of bounded families of points
`u i ∈ Z i`; `Represents u ξ` says that `u` is bounded along `𝒰` and has the class `ξ`. -/

open Ultralimit

variable {I : Type*} {𝒰 : Ultrafilter I} {Z : I → Type*} [∀ i, CatZeroCone (Z i)]
  (Q : ∀ i, BusemannPairing (Z i) ν) {u v : ∀ i, Z i} {ξ η : Ultralimit 𝒰 Z}

/-- The pairings converge along the ultrafilter, to the same limit for all bounded families that
represent `η` and `ξ`. -/
private theorem tendsto_limUnder_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰
      (𝓝 (limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i))) := by
  -- The pairings of the chosen representatives are bounded, so they converge.
  have hξ := ξ.represents_out
  have hη := η.represents_out
  have bound : Tendsto (fun i => ν * ‖ξ.out i‖ * ‖η.out i‖) 𝒰 (𝓝 (ν * ‖ξ‖ * ‖η‖)) :=
    (hξ.tendsto_norm.const_mul ν).mul hη.tendsto_norm
  have limit : Tendsto (fun i => (Q i).pair (η.out i) (ξ.out i)) 𝒰 _ :=
    𝒰.tendsto_limUnder_of_norm_le
    ((bound.eventually_le_const (lt_add_one _)).mono fun i => (abs_pair_le ..).trans)
  -- Other representatives change them by an error that tends to zero.
  have error : Tendsto (fun i => ν * ‖ξ.out i‖ * dist (η.out i) (v i) +
      ‖v i‖ * (ν * dist (ξ.out i) (u i))) 𝒰 (𝓝 0) := by
    simpa using ((hξ.tendsto_norm.const_mul ν).mul (hη.tendsto_dist hv)).add
      (hv.tendsto_norm.mul ((hξ.tendsto_dist hu).const_mul ν))
  exact limit.congr_dist (squeeze_zero (fun _ => abs_nonneg _) (fun _ => abs_pair_sub_le ..) error)

variable (𝒰) in
/-- **The ultralimit of pairings.** Pairings with one factor on cones `Z i` define a pairing on the
ultralimit of the cones: the limit along `𝒰` of the pairings of representing families. The axioms
pass to the limit, as all their terms converge. -/
noncomputable def ultralimit : BusemannPairing (Ultralimit 𝒰 Z) ν :=
  have pair (η ξ : Ultralimit 𝒰 Z) := tendsto_limUnder_pair Q η.represents_out ξ.represents_out
  have inner (η ξ : Ultralimit 𝒰 Z) := η.represents_out.tendsto_inner ξ.represents_out
  have norm_sq (ξ : Ultralimit 𝒰 Z) := ξ.represents_out.tendsto_norm.pow 2
  have dist_sq (ξ η : Ultralimit 𝒰 Z) := (ξ.represents_out.tendsto_dist η.represents_out).pow 2
  { pair η ξ := limUnder 𝒰 fun i => (Q i).pair (η.out i) (ξ.out i)
    weight_nonneg := (nonempty_of_neBot (𝒰 : Filter I)).elim (Q · |>.weight_nonneg)
    inner_le η ξ := by
      exact le_of_tendsto_of_tendsto' ((inner η ξ).const_mul ν) (pair η ξ)
        fun i => (Q i).inner_le ..
    smul_left t η ξ := by
      refine tendsto_nhds_unique
        (tendsto_limUnder_pair Q (η.represents_out.smul t) ξ.represents_out) ?_
      simpa only [smul_left] using (pair η ξ).const_mul (t : ℝ)
    four_points η η' ξ ξ' := by
      refine le_of_tendsto_of_tendsto' (b := 𝒰) ?_ ?_ fun i =>
        (Q i).four_points (η.out i) (η'.out i) (ξ.out i) (ξ'.out i)
      all_goals apply_rules (transparency := .reducible)
        [Tendsto.add, Tendsto.sub, Tendsto.const_mul, Tendsto.div_const] }

/-- If the bounded families `v`, `u` represent the points `η`, `ξ` of the ultralimit, their pairings
tend to the pairing of `η` and `ξ`. -/
theorem tendsto_pair (hv : Represents v η) (hu : Represents u ξ) :
    Tendsto (fun i => (Q i).pair (v i) (u i)) 𝒰 (𝓝 ((ultralimit 𝒰 Q).pair η ξ)) :=
  tendsto_limUnder_pair Q hv hu

end BusemannPairing

end CatZeroCone
