import New.Lift.Height.DigitPoints

/-!
# Heights of digit points: plan, and pairings at the primes of an integer

The folder `DigitHeight` is the first half of step 6(b) (Lift) of the overview; it lies under
`WittVanishing` because step 8 reads it and step 7 does not. Its aim is to show that the filtrations
given by the digits of small random integers have a height far below the unit `J`, as constants have
height zero in a function field (`hasNegligibleHeight_point` in the main file `SmallIntegers`).
No expansion in digits is meant; the head of `DigitUniformTuple` has the working definition.
`FractionHeight` interpolates from this to fractions, which cost only their denominators. Read this
file (local terms), `Scales` (the setting and the height `ht`), `ProjectionsAndTails` (tails of
digit points), `DigitUniformTuple` (the points), `OneMoreDigit` (induction on
the number of digits), `SmallIntegers`, then `FarPencilLaw` (interpolation at a fraction). What it
takes from steps 3 to 6 is listed in `WittVanishing.Main`. Glossaries: `Lift.Height.Lipschitz`
(heights), `Lift.DigitPoint.DigitFiltration` (digit points), `FractionHeight.Basic`
(band, excess, defect, moderate, far point).

Let `F` be a number field and `A` a `FiltrationCone F`: ultralimits of decreasing filtrations
`(y_a)`, `a ∈ ℝ`, of a space over `F` whose subspaces have an Arakelov degree and lattices at all
primes. It has a norm, an inner product and a sum `∔`. The height `H = lipschitzHeight Λ` is the
`Λ`-Lipschitz envelope of `-∫ deg y_a da`. For `v ∈ 𝓞 F` put `ν v = log |N v| / [F : ℚ]`. Moving
the lattice `M` to `∑ v ^ (-a) (x_a ∩ M)` lowers the height of `y` by the *pairing* `b(y, x)`
(`divisorPairing`). Its *excess* `b(y, x) - ν v ⟪y, x⟫ ≥ 0` is a local height at the primes of `v`.

Main results. *General position* (`excess_le_add_sqrt`), the analogue of `log den(r) ≤ h(r)` for
`r ∈ ℚ`: the excess is at most `H y + ‖y‖ √(2 ν v H x)` if `Λ ≥ 2 ν v ‖x‖`. Apply the product
formula for the moved lattices to `t • y ∔ x` and optimise in `t`. The *local slope inequality*
(`mul_relVal_le_submodularGap`, proved in `Foundations.Filtration.QuotientVolume`) bounds from below
what divisibility by `v` gains.
The Liouville inequality of `FiltrationLiouville.Main` plays the two against each other.
-/

open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset MetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ G : ℝ≥0}
    {x y y' z w η : A}

local notation "ν" v:max => normalizedLogAbsNorm ((v : 𝓞 F) : F)

/-! ### The pairing along a divisor -/

variable (A) in
/-- The pairing `b(y, x)` of two limits of filtrations along the divisor of the integer `u`: the
ultralimit of the pairings (`AdelicModel.pairing`) of the `k`-th terms of sequences that represent
`y`, `x`, at the scales `k!` (`atScales`). It is a sum over the primes `𝔭 ∣ u`
(`divisorPairing_pair`). The second argument moves the lattice `M` to `∑ u ^ (-a) (x_a ∩ M)`, and
the pairing is the logarithmic index by which the lattices of the steps of `y` grow, so the fall in
the height of `y`. As heights of limits are measured in the unit `h = k!`, one pairs the `k`-th
terms after multiplying `x` by `h`, and divides by `h`. With `ν = log |N u| / [F : ℚ]` the result is
at least `ν ⟪y, x⟫` (`BusemannPairing` with the factor `ν`).

It detects congruences. In `M = 𝓞²` take the lines `S` through `(1, 0)` and `T` through
`(1, u ^ e)`, and let `x`, `y` be their indicators (the one jump `1` on the line). The lattice
`M + u ^ (-h) (S ∩ M)` meets `T` in `u ^ (-min e h) (T ∩ M)`. So for `e = λ h` growing with `k` the
pairing is `min λ 1 * ν * dim T`, all of it excess as `S ∩ T = 0`; for fixed `e` it is zero. -/
def divisorPairing (u : 𝓞 F) : BusemannPairing A (ν u) :=
  (A.pairing u).atScales NNReal.factorial_pos

/-- The pairing along `u` is the sum over the primes `𝔭 ∣ u`, or over any larger finite set `s`,
with weights `log N𝔭 / [F : ℚ]`, of the pairings at `𝔭` (`𝔭.pairing`) of `y` with
`ord_𝔭 (u) • x`. -/
theorem divisorPairing_pair {u : 𝓞 F} {s} (subset : (divisor u).support ⊆ s) (y x : A) :
    (A.divisorPairing u).pair y x =
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.pair y (divisor u 𝔭 • x) := by
  -- Both sides are limits of pairings of the `k`-th terms at the scale `k!`, globally and at `𝔭`.
  let global (k : ℕ) :=
    (A.pairing u).pair (y.out k) ((k.factorial : ℝ≥0) • x.out k) / (k.factorial : ℝ≥0)
  let atPrime (𝔭) (k : ℕ) := (A.lattices 𝔭).pairing.pair (y.out k)
    ((k.factorial : ℝ≥0) • divisor u 𝔭 • x.out k) / (k.factorial : ℝ≥0)
  have global_limit : Tendsto global _ (𝓝 ((A.divisorPairing u).pair y x)) :=
    (A.pairing u).tendsto_atScales NNReal.factorial_pos y.represents_out x.represents_out
  have prime_limit (𝔭) : Tendsto (atPrime 𝔭) _ (𝓝 (𝔭.pairing.pair y (divisor u 𝔭 • x))) :=
    (A.lattices 𝔭).pairing.tendsto_atScales NNReal.factorial_pos y.represents_out
      (x.represents_out.smul _)
  -- For the terms the formula is `AdelicModel.pair_eq_of_subset`.
  have terms (k) : global k = ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * atPrime 𝔭 k := by
    simp only [global, atPrime, A.pair_eq_of_subset subset, GlobalLattices.pair, sum_div,
      RankModule.Filtration.pow_unit, mul_div_assoc, smul_comm (divisor u _)]
  exact tendsto_nhds_unique (global_limit.congr terms)
    (tendsto_finsetSum _ fun 𝔭 _ => (prime_limit 𝔭).const_mul _)

/-- Let `g` be a permutation of the sample space that involves finitely many sites (`LocalPerm`) and
fixes `x`. Then `b(g • y, x) = b(y, x)` for the pairing `b` at `v`. -/
theorem divisorPairing_localPerm_smul (v : 𝓞 F) {g : LocalPerm} (fixed : g • x = x) (y) :
    (A.divisorPairing v).pair (g • y) x = (A.divisorPairing v).pair y x := by
  simp only [divisorPairing_pair subset_rfl, ← pairing_localPerm_smul _ g y,
    smul_comm g, fixed]

/-- The excess `b(y, η) - ν v ⟪y, η⟫` does not change when all jumps of `y` are moved by `c`. -/
theorem excess_shift_left (v : 𝓞 F) (c : ℝ) :
    (A.divisorPairing v).excess (y.shift c) η = (A.divisorPairing v).excess y η := by
  -- The pairing moves by `c ν v` times the mean of `η`; so does `ν v ⟪y, η⟫`.
  simp only [BusemannPairing.excess, divisorPairing, FiltrationPairing.atScales_shift_left,
    inner_comm _ η, inner_shift]
  ring

/-- For nonzero `u`, `v`, `v'` with `v`, `v'` coprime, the excesses at `u v` and `u v'` have the
same sum as those at their greatest common divisor `u` and their least common multiple `u v v'`. -/
theorem excess_add_excess {u v v' : 𝓞 F} (coprime : IsCoprime v v')
    (ne : u * v * v' ≠ 0) (y x : A) :
    letI e (c) := (A.divisorPairing c).excess y x
    e (u * v) + e (u * v') = e u + e (u * v * v') := by
  -- Each excess is a sum of local excesses over the primes `s` of the four numbers.
  classical
  let C : Finset (𝓞 F) := {u * v, u * v', u, u * v * v'}
  let s := C.biUnion (divisor · |>.support)
  have excess (c) (mem : c ∈ C) : (A.divisorPairing c).excess y x =
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.excess y (divisor c 𝔭 • x) := by
    have subset : _ ⊆ s := subset_biUnion_of_mem _ mem
    simp [BusemannPairing.excess, divisorPairing_pair subset,
      normalizedLogAbsNorm_eq_sum_of_subset subset,
      CatZeroCone.inner_smul_right, mul_sub, sum_mul, mul_assoc]
  simp (disch := simp [C]) only [excess, ← sum_add_distrib]
  -- At each prime `v` or `v'` is a unit.
  obtain ⟨⟨hu, hv⟩, hv'⟩ : (u ≠ 0 ∧ v ≠ 0) ∧ v' ≠ 0 := by simpa [not_or] using ne
  refine sum_congr rfl fun 𝔭 _ => ?_
  obtain zero | zero := coprime.divisor_eq_zero_or 𝔭 <;> simp [divisor_mul, add_comm, *]

/-- The local slope inequality for the inner product: if `y ≤ z + c` and `(y ⊔ y') ⊓ (z + c') ≤ y'`,
the gap `f y + f y' - f (y ⊔ y') - f (y ⊓ y')` of `f = ⟪·, z⟫` is at least
`(c' - c) (mean y - mean (y ⊓ y'))`. It is used with `c' < c`, to bound the cost of denominators. -/
theorem mul_relVal_le_submodularGap_inner {c c' : ℝ} (le : y ≤ z.shift c)
    (inf_le : (y ⊔ y') ⊓ z.shift c' ≤ y') :
    (c' - c) * relVal y y' ≤ submodularGap (⟪·, z⟫) y y' := by
  -- The inner product is the pairing `b` of the base point `0`, with the factor one. Apply the
  -- local slope inequality with `ω = y ⊔ y'` and `ζ = ζ' = z`: excess and defect vanish.
  let b := BusemannPairing.ofPoint (0 : A)
  have pair (x w) : b.pair x w = ⟪x, w⟫ := by simp [b, BusemannPairing.ofPoint]
  have slope := b.mul_relVal_le_submodularGap
    (mono := fun le => by simpa only [pair] using monotone_inner_sub le)
    (shift := by simp [pair, inner_shift]) le (sup_le := le_rfl) inf_le
  simpa [BusemannPairing.excess, BusemannPairing.defect, pair, inner_self] using slope

/-! ### Moved lattices

The height less a sum of local terms (`IsLocalSum`) is the height for the lattices that these terms
move. It is subadditive and submodular at the cost of a larger Lipschitz constant (the product
formula for heights, `Lift.Height.Lipschitz`). The pairings at integers are such sums. -/

/-- Let `v`, `v'` be coprime integers and `ν v = log |N v| / [F : ℚ]`. The sum of the pairings of
`y` with `x` at `v` and with `x'` at `v'` is, as a function of `y`, a sum of local terms
(`IsLocalSum`) of norm at most `G`, for any `G ≥ ν v ‖x‖ + ν v' ‖x'‖`. So the lattice may be
moved along `x` at the primes of `v` and along `x'` at those of `v'` at once. -/
theorem isLocalSum_divisorPairing_add {v v' : 𝓞 F} (coprime : IsCoprime v v') {x' : A}
    (le : ν v * ‖x‖ + ν v' * ‖x'‖ ≤ G) :
    IsLocalSum G fun y => (A.divisorPairing v).pair y x + (A.divisorPairing v').pair y x' := by
  -- Sum over the primes `s` of both, and add the multiples of `x` and `x'`. At each prime one of
  -- the two multiples is zero, so every `f` with `f 0 = 0` is additive on them.
  classical
  let s := (divisor v).support ∪ (divisor v').support
  obtain ⟨left, right⟩ : _ ⊆ s ∧ _ ⊆ s := union_subset_iff.1 subset_rfl
  let ζ (𝔭) := divisor v 𝔭 • x ∔ divisor v' 𝔭 • x'
  have additive (f : A → ℝ) (zero : f 0 = 0) (𝔭) :
      f (ζ 𝔭) = f (divisor v 𝔭 • x) + f (divisor v' 𝔭 • x') := by
    obtain unit | unit := coprime.divisor_eq_zero_or 𝔭 <;> simp [ζ, unit, zero, zero_smul]
  -- Take the norm for `f`, with the product formula for `ν`; then the pairing with `y` at `𝔭`.
  have norms : ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * ‖ζ 𝔭‖ = ν v * ‖x‖ + ν v' * ‖x'‖ := by
    rw [normalizedLogAbsNorm_eq_sum_of_subset left, normalizedLogAbsNorm_eq_sum_of_subset right]
    simp [additive norm, CatZeroCone.norm_smul, mul_add, sum_add_distrib, sum_mul, mul_assoc]
  have pairs (y) : (A.divisorPairing v).pair y x + (A.divisorPairing v').pair y x' =
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * 𝔭.pairing.pair y (ζ 𝔭) := by
    rw [divisorPairing_pair left, divisorPairing_pair right]
    simp only [additive _ (BusemannPairing.zero_right ..), mul_add, sum_add_distrib]
  exact ⟨s, ζ, norms.trans_le le, funext pairs⟩

/-- The pairing with `x` at `v` is a sum of local terms (`IsLocalSum`) of norm at most `G`, for any
`G ≥ ν v ‖x‖`. -/
theorem isLocalSum_divisorPairing {v : 𝓞 F} (le : ν v * ‖x‖ ≤ G) :
    IsLocalSum G ((A.divisorPairing v).pair · x) := by
  simpa [BusemannPairing.zero_right] using
    isLocalSum_divisorPairing_add isCoprime_one_right (x' := 0) (by simpa)

/-- **General position**: the pairing of points of small height is nearly `ν v` times their inner
product, where `ν v = log |N v| / [F : ℚ]`. The pairing of `y`, `z` at `v` exceeds `ν v ⟪y, z⟫` by
at most `H y + ‖y‖ √(2 ν v H z)`, for the height `H` with any Lipschitz constant `Λ ≥ 2 ν v ‖z‖`. -/
theorem excess_le_add_sqrt {v : 𝓞 F} (le : 2 * (ν v * ‖z‖) ≤ Λ) :
    (A.divisorPairing v).excess y z ≤
      lipschitzHeight Λ y + ‖y‖ * √(ν v * (2 * lipschitzHeight Λ z)) := by
  -- Move the lattices from `0` to `z`.
  set b := A.divisorPairing v
  let H (w : A) := lipschitzHeight Λ w
  have moved : IsLocalSum (Λ / 2) (b.pair · z) :=
    isLocalSum_divisorPairing ((le_div_iff₀' two_pos).2 le)
  -- There the height is subadditive, and the height of `w ∔ z` is nonnegative.
  have quadratic (w) : b.excess w z ≤ H w + H z + ν v * (‖w‖ ^ 2 / 2) := by
    have product : lipschitzHeight 0 (w ∔ z) - b.pair (w ∔ z) z ≤
        H w - b.pair w z + (H z - b.pair z z) := by
      simpa [H, mul_div_cancel₀] using moved.lipschitzHeight_coneAdd_sub_le (Λ := 0)
    have growth : b.pair (w ∔ z) z ≤ b.pair z z + ν v * (⟪w, z⟫ + ‖w‖ ^ 2 / 2) :=
      b.pair_coneAdd_le w z
    unfold BusemannPairing.excess
    linarith [lipschitzHeight_nonneg (Λ := 0) (x := w ∔ z)]
  -- Put `w = t • y`, and take the best `t`.
  have scaled (t : ℝ≥0) : t * b.excess y z ≤ t * H y + H z + ν v * ((t * ‖y‖) ^ 2 / 2) := by
    simpa [H, BusemannPairing.excess, b.smul_left, CatZeroCone.inner_smul_left, mul_sub,
      lipschitzHeight_smul, CatZeroCone.norm_smul, mul_left_comm] using quadratic (t • y)
  have height_nonneg : 0 ≤ 2 * H z := mul_nonneg zero_le_two lipschitzHeight_nonneg
  have squares (t : ℝ≥0) :
      2 * (t * (b.excess y z - H y)) ≤ (t * (‖y‖ * √(ν v))) ^ 2 + √(2 * H z) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt b.weight_nonneg, Real.sq_sqrt height_nonneg]
    linarith [scaled t]
  rw [← sub_le_iff_le_add', Real.sqrt_mul b.weight_nonneg, ← mul_assoc]
  exact Real.le_mul_of_forall_two_mul_le_sq_add_sq (by positivity [CatZeroCone.norm_nonneg y])
    (by positivity) squares

end FiltrationCone

