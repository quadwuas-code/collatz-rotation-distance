import Lib.ValuedLattice.RealFiltration.LimitLattice
import New.Model.Adelic.LocalPairing
import New.Model.Gaussian.Model.ConditionalProjection
import New.Lift.FiltrationCone.LocalPairing

/-!
# Heights of limits of definable filtrations, and local terms

The folder `New.Lift.Height` ends the part `Lift` (first half of step 6): it gives the points of the
filtration cone a height, with the laws that replace the product formula. This file treats the
limits of filtrations with finitely many steps. For each `Λ`, `Lipschitz` takes the largest
`Λ`-Lipschitz function below their heights as a height of all points.
Read `Limit`, then `Lipschitz`, which has the main theorems, for `New.WittVanishing` and `New.Zeta`,
then `DigitPoints`, which applies them to digit points.

Let `A` be a `FiltrationCone` over a number field `F`. Its points are ultralimits of real
filtrations of a module whose subspaces have an Arakelov degree `deg`, bounded above; `⊓`, `⊔` are
the intersection and the sum of steps. A filtration `y` has the height `-∫ deg y_a da`, where the
degree of the whole module is subtracted for `a ≤ 0`. Its steps
`y_a` are *definable* if they are made from the steps of the filtrations of the model by sums,
intersections, images and preimages under matrices over `F`. The laws for heights concern definable
steps and integer
jumps. So write a point `ξ` as the limit of `w k / k!` for such filtrations `w k`
(`IsDefinableApproximation`); then `(ξ, c)` is a *height witness* if their heights are at most
`c (k!) ^ 2` (`heightWitnesses`). Approximations pass to meets, joins, truncations and
Harder–Narasimhan fibres. By rounding, real jumps give no more witnesses
(`mem_heightWitnesses_of_represents`).

At a prime `𝔭` replace the lattice `M` by `∑_a 𝔭 ^ (-a) (x_a ∩ M)` for the steps of `k! x`. The
height of `w k` falls by about `β(ξ, x) (k!) ^ 2 log N𝔭 / [F : ℚ]` (`𝔭.pairing`); for the
lines through `(1, 0)` and `(1, p ^ (c * k!))`, `β` is `min 1 c` times the rank. Sums of such terms
(`IsLocalSum`) are the local side of the product formula.
-/

open NumberField IsDedekindDomain Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  Filter RankModule ValuedModule Topology ParabolicBundle
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

namespace FiltrationCone

variable {ξ η : A} {R R' : ℕ} {c : ℝ} {w w' : ℕ → A.M.Filtration}

/-- The truncation of a point at `R` has norm at most `R`. -/
theorem norm_truncate_le (ξ : A) (R : ℝ≥0) : ‖ξ.truncate R‖ ≤ R :=
  le_of_tendsto' (ξ.represents_out.truncate R).tendsto_norm fun k => by
    simpa using ((ξ.out k).isBounded_truncate R).norm_le R.2

/-- The filtrations `w k` are a *definable approximation* of the point `ξ`, of range `R`: they have
definable steps and integer jumps in `[-k! * R, k! * R]`, and `ξ` is the ultralimit of the
`w k / k!`. Example, in the picture `W = ℚ²`: `k!` times the indicator of
the line through `(1, 3 ^ k!)`. -/
structure IsDefinableApproximation (R : ℕ) (ξ : A) (w : ℕ → A.M.Filtration) : Prop
    extends RealFiltration.IsIntegralApproximation (·.factorial) ξ w (·.factorial * R) where
  /-- Every step is a definable subspace. -/
  stepsIn k : (w k).StepsIn {U | IsDefinableFrom A.steps U}

namespace IsDefinableApproximation

/-- Place points `z v` as weights at marked points `ν v` of `ℙ¹`. The fibre at another point `s` of
their Harder–Narasimhan filtration is approximated by the fibres for their approximations. -/
protected theorem fibre_hnFiltration {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint F} {s}
    (off : s ∉ Set.range ν) {z : ι → A} {R : ι → ℕ} {w : ι → ℕ → A.M.Filtration}
    (h : ∀ v, IsDefinableApproximation (R v) (z v) (w v)) :
    IsDefinableApproximation (∑ v, R v) ((hnFiltration ν z).fibre s)
      fun k => (harderNarasimhanFiltration ν (w · k)).fibre s where
  toIsIntegralApproximation := by
    simpa only [Finset.mul_sum] using
      isIntegralApproximation_fibre_hnFiltration ν s (h · |>.toIsIntegralApproximation)
  stepsIn k :=
    stepsIn_fibre_harderNarasimhanFiltration_of_notMem (h · |>.hasIntegerJumps k)
      (h · |>.stepsIn k) off

variable (h : IsDefinableApproximation R ξ w)
include h

theorem mono (le : R ≤ R') : IsDefinableApproximation R' ξ w :=
  { h with hasIntegerJumps k := (h.hasIntegerJumps k).mono (by gcongr) }

/-- The meets of two approximations approximate the meet. -/
theorem inf (h' : IsDefinableApproximation R η w') :
    IsDefinableApproximation R (ξ ⊓ η) fun k => w k ⊓ w' k where
  hasIntegerJumps k := (h.hasIntegerJumps k).inf (h'.hasIntegerJumps k)
  represents := by simpa only [RealFiltration.smul_inf] using h.represents.inf h'.represents
  stepsIn k a := (h.stepsIn k a).inf (h'.stepsIn k a)

/-- The joins of two approximations approximate the join. -/
theorem sup (h' : IsDefinableApproximation R η w') :
    IsDefinableApproximation R (ξ ⊔ η) fun k => w k ⊔ w' k where
  hasIntegerJumps k := (h.hasIntegerJumps k).sup (h'.hasIntegerJumps k)
  represents := by simpa only [RealFiltration.smul_sup] using h.represents.sup h'.represents
  stepsIn k a := (h.stepsIn k a).sup (h'.stepsIn k a)

open RealFiltration in
/-- The truncation of `ξ` at `R'` has an approximation of range `R'`. -/
theorem truncate (R' : ℕ) :
    IsDefinableApproximation R' (ξ.truncate R')
      fun k : ℕ => (w k).truncate (k.factorial * R' : ℕ) where
  hasIntegerJumps k := (h.hasIntegerJumps k).truncate _
  represents := by
    simpa [RealFiltration.truncate, RealFiltration.smul_sup, RealFiltration.smul_inf, smul_const,
      NeZero.ne] using h.represents.truncate R'
  stepsIn k := (h.stepsIn k).truncate .top .bot _

/-- In the limit, truncation does not raise the height: if almost all `w k` have height at most
`c (k!) ^ 2` and `c < c'`, almost all truncations have height at most `c' (k!) ^ 2`. -/
theorem eventually_height_truncate_le (R' : ℕ) {c'} (lt : c < c')
    (low : ∀ᶠ k in hyperfilter ℕ, A.height (w k) / k.factorial ^ 2 ≤ c) : ∀ᶠ k in hyperfilter ℕ,
      A.height ((w k).truncate (k.factorial * R' : ℕ)) / k.factorial ^ 2 ≤ c' := by
  -- The error `C k! (R + R')` vanishes against `(k!) ^ 2`.
  obtain ⟨C, le⟩ := A.exists_height_truncate_le
  have small : ∀ᶠ k : ℕ in hyperfilter ℕ, C * (R + R') / k.factorial ≤ c' - c :=
    (tendsto_factorial_hyperfilter.const_div_atTop _).eventually_le_const (sub_pos.2 lt)
  filter_upwards [low, small] with k low small
  grw [le (h.hasIntegerJumps k), add_div, low, ← le_sub_iff_add_le', ← small]
  simp [field]

/-- Let `w` approximate `ξ` and let the `x k / k!` tend to `η`. Then the pairings of `w k` and
`x k`, divided by `(k!) ^ 2`, tend to the pairing of `ξ` and `η` at the scales `k!`. -/
theorem tendsto_pair {ν} (P : FiltrationPairing _ ν) {x : ℕ → A.M.Filtration}
    (hx : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • x k) η) :
    Tendsto (fun k => P.pair (w k) (x k) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 ((P.atScales NNReal.factorial_pos).pair ξ η)) := by
  simpa [BusemannPairing.smul_left, inv_mul_eq_div, div_div, sq, NeZero.ne] using!
    P.tendsto_atScales NNReal.factorial_pos h.represents hx

/-- The squared norms of the `w k`, divided by `(k!) ^ 2`, tend to the squared norm of `ξ`. -/
theorem tendsto_norm_sq :
    Tendsto (fun k => ‖w k‖ ^ 2 / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 (‖ξ‖ ^ 2)) := by
  simpa [CatZeroCone.norm_smul, inv_mul_eq_div, div_pow] using h.represents.tendsto_norm.pow 2

end IsDefinableApproximation

/-! ### Witnesses -/

variable (A) in
/-- The *height witnesses*: the pairs `(ξ, c)` of a point and a bound such that `ξ` has a definable
approximation of Arakelov height at most `c (k!) ^ 2` for almost all `k`.
One factor `k!` is the unit of the jumps, the other that of heights. In the picture `W = ℚ²`
the limit of the lines through `(1, 3 ^ k!)` has every bound above `log 3` times the rank. -/
def heightWitnesses : Set (A × ℝ) :=
  {q | ∃ R w, IsDefinableApproximation R q.1 w ∧
    ∀ᶠ k in hyperfilter ℕ, A.height (w k) / k.factorial ^ 2 ≤ q.2}

open RealFiltration in
/-- Bounds for the height are nonnegative, as in the limit truncation does not raise the height. -/
theorem nonneg_of_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) : 0 ≤ c := by
  -- The truncation at zero is the zero filtration, of height zero.
  obtain ⟨R, w, h, low⟩ := mem
  exact le_of_forall_gt_imp_ge_of_dense fun c' lt => by
    simpa [truncate_zero] using h.eventually_height_truncate_le 0 lt low

/-- **Rounding**: in the definition of a witness the jumps may be real. Let `ξ` be the limit of
`y k / k!` for filtrations `y k` with finitely many steps, all definable, and real jumps in
`[-k! * R, k! * R]`. If almost all have height at most `c (k!) ^ 2`, then `(ξ, c)` is a witness. -/
theorem mem_heightWitnesses_of_represents {y : ℕ → A.M.Filtration} {R : ℝ}
    (hy : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • y k) ξ) (finite : ∀ k, (y k).IsFinite)
    (bounded : ∀ k, (y k).IsBounded (k.factorial * R))
    (steps : ∀ k, (y k).StepsIn {U | IsDefinableFrom A.steps U})
    (low : ∀ᶠ k in hyperfilter ℕ, A.height (y k) / k.factorial ^ 2 ≤ c) :
    (ξ, c) ∈ heightWitnesses A := by
  -- Round each `y k` at the levels where the degree is largest, so that the height does not grow.
  have range (k : ℕ) : (y k).IsBounded (k.factorial * ⌈R⌉₊ : ℕ) :=
    (bounded k).mono (by simp [Nat.le_ceil, Nat.factorial_pos])
  have round (k : ℕ) : ∃ z : A.M.Filtration, z.HasIntegerJumps (k.factorial * ⌈R⌉₊) ∧
      z.StepsIn {U | IsDefinableFrom A.steps U} ∧ A.height z ≤ A.height (y k) ∧
      dist (y k) z ≤ 1 := by
    simpa [AdelicModel.height] using
      (finite k).exists_hasIntegerJumps_lovasz_le (range k) (steps k) (A.boxDeg 0)
  choose w jumps definable lower near using round
  -- The distance from `y k / k!` to `w k / k!` is at most `1 / k!`, so the limit is still `ξ`.
  have limit : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • w k) ξ :=
    hy.inv_smul_of_dist_smul_le tendsto_factorial_hyperfilter
      (.of_forall fun k => by simpa [NeZero.ne] using near k)
  exact ⟨⌈R⌉₊, w, ⟨⟨jumps, limit⟩, definable⟩, low.mono fun k low => by grw [lower, low]⟩

/-- The apex of the cone with the bound zero is a witness. -/
theorem zero_mem_heightWitnesses : (0, 0) ∈ heightWitnesses A :=
  have approx : IsDefinableApproximation 0 (0 : A) 0 :=
    { hasIntegerJumps _ := .zero
      represents := by simpa using .zero
      stepsIn _ := RealFiltration.stepsIn_zero .top .bot }
  ⟨0, 0, approx, by simp⟩

/-- Scaling by `t ≥ 0` scales the bound for the height. -/
theorem smul_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) (t : ℝ≥0) :
    (t • ξ, t * c) ∈ heightWitnesses A := by
  -- The multiples `t • w k` of an approximation have real jumps, so they are rounded again.
  obtain ⟨R, w, ⟨⟨jumps, hw⟩, steps⟩, low⟩ := mem
  have limit : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • t • w k) (t • ξ) := by
    simpa only [smul_comm t] using hw.smul t
  have bounded (k : ℕ) : (t • w k).IsBounded (k.factorial * (t * R)) :=
    ((jumps k).isBounded.smul t).mono (by simp [field])
  refine mem_heightWitnesses_of_represents limit (fun k => (jumps k).isFinite.smul t) bounded
    (fun k => ?_) (low.mono fun k low => ?_)
  · -- The steps of `t • w k` are steps of `w k`, or `⊤`, `⊥` if `t = 0`.
    exact (steps k).smul .top .bot t
  · grw [A.height_smul, mul_div_assoc, low]

/-- A local permutation of the sample space keeps the bound for the height. -/
theorem localPerm_smul_mem_heightWitnesses (mem : (ξ, c) ∈ heightWitnesses A) (g : LocalPerm) :
    (g • ξ, c) ∈ heightWitnesses A := by
  obtain ⟨R, w, h, low⟩ := mem
  have approx : IsDefinableApproximation R (g • ξ) fun k => g • w k :=
    ⟨h.toIsIntegralApproximation.map _, fun k a => A.isDefinableFrom_smul g (h.stepsIn k a)⟩
  exact ⟨R, _, approx, by simpa only [A.height_localPerm_smul] using low⟩

/-! ### Local terms -/

/-- The function `T` is a sum of local terms, of norm at most `G`: for finitely many primes `𝔭` and
points `x 𝔭` it is `∑ w 𝔭 * β_𝔭(·, x 𝔭)`, where `β_𝔭` is the pairing at `𝔭` (`𝔭.pairing`),
`w 𝔭 = log N𝔭 / [F : ℚ]` and `∑ w 𝔭 ‖x 𝔭‖ ≤ G`. Moving the lattice at each `𝔭` along `x 𝔭`, that is
allowing denominators on its steps, lowers heights by `T`. Picture: for `x` the line through
`(1, 0)` at `p`, the line through `(1, p ^ k!)` has `T = log p` times the rank, its whole height,
as `(p ^ (-k!), 1)` has become integral and is short. -/
class IsLocalSum (G : ℝ≥0) (T : A → ℝ) : Prop where
  exists_eq_sum : ∃ (s : Finset (HeightOneSpectrum (𝓞 F))) (x : _ → A),
    ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * ‖x 𝔭‖ ≤ G ∧
      T = (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.pair · (x 𝔭))

/-- The empty sum of local terms, for which no lattice is moved. -/
instance (G) : IsLocalSum (A := A) G 0 := ⟨∅, 0, G.coe_nonneg, rfl⟩

/-- The bound for the norm may be raised. -/
instance {Λ G : ℝ≥0} {T : A → ℝ} [hT : IsLocalSum G T] : IsLocalSum (Λ + G) T :=
  let ⟨s, x, le, eq⟩ := hT
  ⟨s, x, le.trans (by simp), eq⟩

namespace IsLocalSum

variable {G : ℝ≥0} {T : A → ℝ} (hT : IsLocalSum G T)
include hT

/-- A sum of local terms of norm at most `G` is `G`-Lipschitz. -/
theorem lipschitzWith : LipschitzWith G T := .of_le_add_mul G fun ξ η => by
  obtain ⟨s, x, le, rfl⟩ := hT
  grw [← sub_le_iff_le_add', ← le, Finset.sum_mul, ← Finset.sum_sub_distrib]
  gcongr with 𝔭
  have pos := 𝔭.normalizedLogNorm_pos
  grw [← mul_sub, BusemannPairing.pair_sub_pair_le_mul_dist_left, one_mul, mul_assoc]

theorem map_smul (t : ℝ≥0) (ξ) : T (t • ξ) = t * T ξ := by
  obtain ⟨s, x, -, rfl⟩ := hT
  simp [BusemannPairing.smul_left, Finset.mul_sum, mul_left_comm]

/-- Let `T` be a sum of local terms (`IsLocalSum`). There are a finite set `s` of primes and
filtrations `x k 𝔭` that serve for all points `ξ` and all definable approximations `w` of `ξ`: the
sum over `𝔭 ∈ s` of the local pairings of `w k` with `x k 𝔭`, weighted by `log N𝔭 / [F : ℚ]`
(`GlobalLattices.pair`) and divided by `(k!) ^ 2`, tends to `T ξ` along the ultrafilter
`hyperfilter ℕ`. -/
theorem exists_tendsto : ∃ (s : Finset _) (x : ℕ → _), ∀ {R ξ w}, IsDefinableApproximation R ξ w →
    Tendsto (fun k => A.lattices.pair s (w k) (x k) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (T ξ)) := by
  -- Choose filtrations `y k 𝔭` with `y k 𝔭 / k! → x 𝔭`. Both sides are sums over `s` with the same
  -- weights, and the terms converge by `tendsto_pair`.
  obtain ⟨s, x, -, rfl⟩ := hT
  let y (k : ℕ) (𝔭) := (k.factorial : ℝ≥0) • (x 𝔭).out k
  have hy (𝔭) : Represents (fun k => (k.factorial : ℝ≥0)⁻¹ • y k 𝔭) (x 𝔭) := by
    simpa [y, NeZero.ne] using (x 𝔭).represents_out
  refine ⟨s, y, fun hw => ?_⟩
  simp only [GlobalLattices.pair, RankModule.Filtration.pow_unit, Finset.sum_div, mul_div_assoc]
  exact tendsto_finsetSum s fun 𝔭 _ => (hw.tendsto_pair _ (hy 𝔭)).const_mul _

end IsLocalSum

end FiltrationCone
