import New.WittVanishing.DigitHeight.DivisorPairing
import New.Model.Adelic.Pencil.Law

/-!
# The pencil law at a far fraction, for limits of filtrations

This file bounds the height of a filtration obtained by interpolation on `ℙ¹` at a fraction with a
large denominator. Let `A` be the cone of ultralimits of real filtrations over a number field `F`
(`FiltrationCone`), with the height `H = lipschitzHeight Λ`: the largest `Λ`-Lipschitz function
below the Arakelov height `-∫ deg y_a da`. Place points `z v` of `A` as parabolic weights at
`v = ∞, -1, …, -K`, and let `w` be the fibre at `t / Q` of the Harder–Narasimhan filtration of the
trivial bundle with these weights (`farFibre`). A *pencil law* is a bound `H w ≤ ∑ H (z v) + error`.
Here `t ∈ 𝓞 F` and `Q ∈ ℕ` are coprime and all conjugates of `t / Q` have absolute value at most
`1 / 2` (`HasDominantDenominator`), so the fraction is *far* from the marked points. The law for a
fibre at an integer is `lipschitzHeight_fibre_hnFiltration_le`.

Main result (`lipschitzHeight_farFibre_le`): for `z v` of norm at most `R`,
`H w + log Q ‖w‖² ≤ ∑ (H' (z v) + b v (w, z v))` up to an error free of `t` and `Q`, and a second
one that vanishes if the `z v` equal their truncations at `R`. Both the second error and the
Lipschitz constant of the height `H'` grow with `log Q`. The term `b v` is the local term of the
height (`divisorPairing`) at the primes of `u v = Q, t + Q, …, t + K Q`, modulo which `t / Q` is
congruent to `v`. If the data are allowed a denominator `a` along `z ∞`, made of primes of `Q`, then
`a Q` takes the place of `Q` at `∞`, and the local term of `(z v, z ∞)` at `a` is subtracted from
each `H' (z v)`. For limits of `Z k / k!`, where the flags `Z k` have integer
jumps, divide the law for finite flags (`Adelic.Pencil.Law`) by `(k!) ^ 2`. For other points apply
this to nearby limits; a larger constant `Λ` pays for the way back. Used in
`FractionHeight.OneStep`.
-/

open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

/-- The squared norm is Lipschitz on bounded sets. -/
theorem CatZeroCone.norm_sq_sub_norm_sq_le {X : Type*} [CatZeroCone X] (x y : X) :
    ‖x‖ ^ 2 - ‖y‖ ^ 2 ≤ 2 * ‖x‖ * dist y x := by
  have le : ‖x‖ ≤ dist y x + ‖y‖ := dist_triangle_left ..
  nlinarith [norm_nonneg x, sq_nonneg (‖x‖ - ‖y‖)]

open DigitHeight

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {t : 𝓞 F} {K Q a R : ℕ} {A : FiltrationCone F}
  {Λ : ℝ≥0} (far : HasDominantDenominator t Q) {z : Option (Fin K) → A}

variable (t Q z) in
/-- The Harder–Narasimhan fibre at `t / Q` of the parabolic weights `z v` at `∞, -1, …, -K`. -/
abbrev farFibre : A := (hnFiltration (negMarkedPoints F K) z).fibre ((t : F) / Q : F)

variable (t Q a z) in
/-- The main terms of the pencil law at the far fraction `t / Q`, besides heights. Up to small
errors, the height of the Harder–Narasimhan fibre `w` exceeds the sum of the heights of the weights
`z v` by at most this amount, `∑ b_{u v}(w, z v) - ∑ b_a(z v, z ∞) - log Q ‖w‖²`. Here
`u v = a Q, t + Q, …, t + K Q` (`markedPointModulus`), and `b_c(y, x)` (`divisorPairing`) is the
fall in the height of `y` when the lattice `M` becomes `∑ c ^ (-s) (x_s ∩ M)`. The number `a` is a
denominator that the weights are already allowed along `z ∞`; for `a = 1` the second term
vanishes. -/
def farTerms : ℝ :=
  ∑ v, (A.divisorPairing (markedPointModulus t Q a v)).pair (farFibre t Q z) (z v) -
    ∑ v, (A.divisorPairing a).pair (z v) (z none) - Real.log Q * ‖farFibre t Q z‖ ^ 2

variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include far dvd

/-- The height of the Harder–Narasimhan fibre at `t / Q` of weights `z v` with bounded jumps. Let
`t`, `Q` be coprime with `2 house t ≤ Q`, and let `a` divide a power of `Q`. Let each `z v` be
the ultralimit of the `Z v k / k!`, for filtrations `Z v k` with definable steps and integer jumps
in `[-k! R, k! R]` (`IsDefinableApproximation`), of height at most `c v (k!) ^ 2` for almost all `k`
(along `hyperfilter ℕ`). Then for every Lipschitz constant `Λ` the fibre has `lipschitzHeight` at
most `∑ c v + 47 (K + 1)⁴ R²` plus `farTerms`, a sum of local pairings less `log Q` times the
squared norm of the fibre. -/
theorem lipschitzHeight_farFibre_le_of_isDefinableApproximation {Z : _ → ℕ → A.M.Filtration}
    {c : _ → ℝ} (approx : ∀ v, IsDefinableApproximation R (z v) (Z v))
    (low : ∀ v, ∀ᶠ k in hyperfilter ℕ, A.height (Z v k) / k.factorial ^ 2 ≤ c v) :
    lipschitzHeight Λ (farFibre t Q z) ≤
      ∑ v, c v + (farTerms t Q a z + 47 * (K + 1) ^ 4 * R ^ 2) := by
  -- Let `W k` be the fibre for the flags `Z v k`, at the scale `h = k!`.
  let W (k) := (harderNarasimhanFiltration (negMarkedPoints F K) (Z · k)).fibre ((t : F) / Q : F)
  have fibres : IsDefinableApproximation _ (farFibre t Q z) W :=
    .fibre_hnFiltration far.notMem_range_negMarkedPoints approx
  let φ (k) := ∑ v, (A.pairing (markedPointModulus t Q a v)).pair (W k) (Z v k) -
    ∑ v, (A.pairing a).pair (Z v k) (Z none k) - Real.log Q * ‖W k‖ ^ 2
  set e : ℝ := 47 * (K + 1) ^ 4 * R ^ 2
  -- The law for finite flags, in which `ρ = (K + 1) h R` is the sum of the ranges of the jumps.
  have law (k) : A.height (W k) ≤ ∑ v, A.height (Z v k) + (φ k + e * k.factorial ^ 2) := by
    let ρ : ℕ := ∑ _ : Option (Fin K), k.factorial * R
    have error : (47 * ρ ^ 2 * (K + 1) ^ 2 : ℝ) = e * k.factorial ^ 2 := by
      simp [ρ, e, -Fintype.sum_option]
      ring
    have finite_law := A.height_fibre_harderNarasimhanFiltration_le far
      (approx · |>.hasIntegerJumps k) (approx · |>.stepsIn k) dvd
    rw [sum_sub_distrib, error] at finite_law
    unfold φ
    linarith
  -- All terms of the law have degree two in the scale. Divided by `h²` they tend to those of the
  -- cone.
  have terms : Tendsto (fun k => φ k / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (farTerms t Q a z)) := by
    simp only [φ, farTerms, sub_div, sum_div, mul_div_assoc]
    refine .sub (.sub (tendsto_finsetSum _ fun v _ => ?nodes)
      (tendsto_finsetSum _ fun v _ => ?data)) (.const_mul _ ?norm)
    case nodes => exact fibres.tendsto_pair _ (approx v).represents
    case data => exact (approx v).tendsto_pair _ (approx none).represents
    case norm => exact fibres.tendsto_norm_sq
  have limit : Tendsto (fun k => (φ k + e * k.factorial ^ 2) / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (farTerms t Q a z + e)) := by
    simpa [add_div, NeZero.ne] using terms.add_const e
  simpa using fibres.lipschitzHeight_le_sum_add (T := 0) low law limit

/-- Let `t`, `Q` be coprime with `2 house t ≤ Q`, and let `a` divide a power of `Q`.
For weights `z v` at `∞, -1, …, -K` with the Harder–Narasimhan fibre `w` at `t / Q`, consider
the local pairings less `log Q ‖w‖²` (`farTerms`). On weights whose norms have sum at most `r` this
function is Lipschitz for the sum of the distances, with the constant `6 (log a + log Q + K) r`.
This carries the height bound for `w` from limits of finite filtrations to nearby points. -/
theorem farTerms_sub_le {p : Option (Fin K) → A} {r : ℝ} (z_le : ∑ v, ‖z v‖ ≤ r)
    (p_le : ∑ v, ‖p v‖ ≤ r) :
    farTerms t Q a p - farTerms t Q a z ≤
      6 * ((Real.log a + Real.log Q + K) * r) * ∑ v, dist (p v) (z v) := by
  -- The fibres `w'`, `w` are within the sum `D` of the distances, and `‖w‖ ≤ r`.
  set w := farFibre t Q z
  set w' := farFibre t Q p
  set D := ∑ v, dist (p v) (z v)
  have near : dist w' w ≤ D := dist_fibre_hnFiltration_le ..
  have w_le : ‖w‖ ≤ r := (norm_fibre_hnFiltration_le ..).trans z_le
  have r_nonneg : 0 ≤ r := (norm_nonneg w).trans w_le
  -- All terms have weights at most `l`.
  set l := Real.log a + Real.log Q + K
  let u : Option (Fin K) → _ := markedPointModulus t Q a
  have weight : ∀ v, normalizedLogAbsNorm (u v : F) ≤ l
    | none => by simp [u, l, normalizedLogAbsNorm_mul, (far.pos_of_dvd dvd).ne', far.pos.ne']
    | some j => (far.normalizedLogAbsNorm_mem_Icc j).2.trans (by simp [l, Real.log_natCast_nonneg])
  have a_le : normalizedLogAbsNorm ((a : 𝓞 F) : F) ≤ l := by
    simpa [l, add_assoc] using by positivity
  have Q_le : Real.log Q ≤ l := by simpa [l, add_right_comm] using by positivity
  -- So the pairings vary like `l` times an inner product, and each of the three terms changes by at
  -- most `2 l r D`.
  let b (c) := (A.divisorPairing c).pair
  have vary {c : 𝓞 F} (le : normalizedLogAbsNorm (c : F) ≤ l) (y y' x x') :
      b c y x - b c y' x' ≤ l * (‖x‖ * dist y y' + ‖y'‖ * dist x x') := by
    grw [le_abs_self (_ - _), BusemannPairing.abs_pair_sub_le, ← le]
    · exact le_of_eq (by ring)
    · positivity [norm_nonneg x, norm_nonneg y']
  have nodes : ∑ v, (b (u v) w' (p v) - b (u v) w (z v)) ≤ l * (r * D + r * D) := by
    grw [vary (weight _), ← mul_sum, sum_add_distrib, ← mul_sum, ← sum_mul, p_le, near, w_le]
  have data : ∑ v, (b a (z v) (z none) - b a (p v) (p none)) ≤ l * (r * D + r * D) := by
    have infty : dist (p none) (z none) ≤ D := single_le_sum (fun _ _ => dist_nonneg) (mem_univ _)
    have short : ‖z none‖ ≤ r :=
      (single_le_sum (fun v _ => norm_nonneg (z v)) (mem_univ _)).trans z_le
    grw [vary a_le]
    simp only [sum_add_distrib, ← mul_sum, ← sum_mul, dist_comm (z _)]
    grw [short, p_le, infty]
  have norms : Real.log Q * (‖w‖ ^ 2 - ‖w'‖ ^ 2) ≤ l * (2 * r * D) := by
    grw [norm_sq_sub_norm_sq_le, w_le, near, Q_le]
  rw [farTerms, farTerms]
  rw [sum_sub_distrib] at nodes data
  linear_combination nodes + data + norms

/-- **The pencil law at a fraction with a large denominator**: interpolation at `t / Q` gains
`log Q` times the squared norm. Let `t`, `Q` be coprime with `2 house t ≤ Q`, and let `w` be the
fibre at `t / Q` of points `z v` at `∞, -1, …, -K`, of norm at most `R`. Let `b_c` be the pairing at
the primes of `c`, let `a` divide a power of `Q`, and put `u v = a Q, t + Q, …, t + K Q`. Then
`H w + log Q ‖w‖² ≤ ∑ (H (z v) - b_a(z v, z ∞)) + ∑ b_{u v}(w, z v)` (`farTerms`) up to the errors
`47 (K + 1)⁴ R²` and `Λ + G` times the sum of the distances from the `z v` to their truncations at
`R`. On the right `H` has the Lipschitz constant `Λ + G` in place of `Λ`, where `G` is one for the
other terms (`farTerms_sub_le`). -/
theorem lipschitzHeight_farFibre_le {G : ℝ≥0} (short : ∀ v, ‖z v‖ ≤ R)
    (le : 6 * ((Real.log a + Real.log Q + K) * ((K + 1) * R)) ≤ G) :
    lipschitzHeight Λ (farFibre t Q z) ≤ ∑ v, lipschitzHeight (Λ + G) (z v) +
      (farTerms t Q a z + (47 * (K + 1) ^ 4 * R ^ 2 +
        (Λ + G) * ∑ v, dist (z v) ((z v).truncate R))) := by
  -- By the definition of `H` as an infimum, we may replace `H (z v)` on the right by
  -- `c v + (Λ + G) dist (ξ v) (z v)`, for any limits `ξ v` of height at most `c v`. The law holds
  -- for their truncations `p v`, at the total distance `D` from the `z v`. The way back costs
  -- `Λ D` for the height and `G D` for the other terms.
  refine le_sum_lipschitzHeight_add fun ξ c mem _ => ?_
  set e : ℝ := 47 * (K + 1) ^ 4 * R ^ 2
  let Φ : (Option (Fin K) → A) → ℝ := farTerms t Q a
  let p (v) := (ξ v).truncate R
  let D := ∑ v, dist (p v) (z v)
  set ε := ∑ v, dist (z v) ((z v).truncate R)
  -- The `ξ v` are limits of flags `w v k`, whose truncations have heights at most `c v + δ`.
  choose _ w approx low using mem
  have near (δ) (pos : δ > 0) : lipschitzHeight Λ (farFibre t Q p) ≤ ∑ v, (c v + δ) + (Φ p + e) :=
    lipschitzHeight_farFibre_le_of_isDefinableApproximation far dvd (approx · |>.truncate R)
      fun v => (approx v).eventually_height_truncate_le R (by simpa) (low v)
  have law : lipschitzHeight Λ (farFibre t Q p) ≤ ∑ v, c v + (Φ p + e) := by
    simpa only [add_zero] using le_apply_zero near
  have total {y : _ → A} (le : ∀ v : Option (Fin K), ‖y v‖ ≤ R) : ∑ v, ‖y v‖ ≤ (K + 1) * R := by
    grw [le]
    simp
  have terms_back : Φ p - Φ z ≤ G * D := by
    grw [farTerms_sub_le far dvd (total short) (total fun v => norm_truncate_le (ξ v) R), le]
  have height_back : lipschitzHeight Λ (farFibre t Q z) ≤
      lipschitzHeight Λ (farFibre t Q p) + Λ * D := by
    grw [lipschitzHeight_le_add_dist, dist_comm, dist_fibre_hnFiltration_le]
  -- Truncation does not increase distances.
  have D_le : D ≤ ∑ v, dist (ξ v) (z v) + ε := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    grw [dist_triangle_right _ _ ((z v).truncate R), dist_truncate_le]
  rw [sum_add_distrib, ← mul_sum, NNReal.coe_add]
  linear_combination height_back + law + terms_back + (Λ + G) * D_le

end FiltrationCone
