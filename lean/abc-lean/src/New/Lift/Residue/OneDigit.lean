import Lib.Growth.Magnitudes
import New.Lift.Pencil.CheapestLifts
import New.Lift.Pencil.Pairs
import New.Lift.Residue.Supermodular

/-!
# The estimate for one more digit

This is the core of the induction in `New.Lift.Residue`: if weights `c` on digits record a class
modulo `𝔮 ^ r`, for a prime `𝔮` of `R = ℤ` or `R = 𝓞 F` with `R / 𝔮 ^ j = ℤ / p ^ j`, it relates
weights `a` with one more digit on a period `(lo, p lo]` to the class modulo `𝔮 ^ (r + 1)`. Let `A`
be the filtration cone, `𝓘(Z) = info A Z` the point of squared norm the entropy of `Z`, and let a
bar denote reduction at the prime. Let `X`, `Y` be a box pair (`IsBoxPair`) and `τ s` the limit
modulo large primes that weighs the digits of `X + s Y`, `Y` by `a`, `c`. These are zero or one, so
`α = profileMass a` and `γ = profileMass c` are squared norms. Let height cost `χ ≥ 0`, and let
`y s` be the cheapest lift of `τ s` to `A` (`cheapestLift`; the digit point if `χ = 0`).

Main result (`HasScales.exists_dist_sq_le`): let the scale `q` of the boxes be a large power of `p`,
let `χ lo` be small (`HasScales`), and let the pairs have nearly full norm. Put
`z = 𝓘̄(X mod 𝔮 ^ (r + 1), Y mod 𝔮 ^ r)`. Then some point `w` modulo the prime is as near to the
reduction of each point `o` as some `y s` is to `o`, and has
`dist w z ^ 2 ≤ ‖y s‖ ^ 2 - (α + γ) + 2 e` for some `s`. Here `e` is a small term plus `3 χ` times
the height of the digit point of `Y`. For `R = ℤ`, `c = 0`: `α = log p` and `z = 𝓘̄(X mod p)`. The
proof shows `⟪w, z⟫ ≥ α + γ - e`, where `α + γ = ‖z‖ ^ 2`.
1. A mean `ξ` of many `y s` over `ℙ¹` nearly meets all *light* conditions, those of bounded norm at
   listed points (`IsLightCondition`, in `Pencil.CheapestLifts`), and `w` is the fibre at `0` of its
   reduction.
2. *Fine classes* `U` of `X + s Y` and `K` of `Y`, modulo the side of a box, give such conditions:
   `lo 𝓘(U)` at `s` adds `lo α`, as `min lo μ = lo` on the period, and `p lo 𝓘(K)` at `∞` adds
   `p lo γ` and the whole degree, as `min (p lo) μ = μ` there (`isLightCondition_info`). A slightly
   smaller weight at `∞` loses little.
3. The count over `0, …, p - 1, ∞` shows that conditions survive reduction
   (`profileMass_le_inner_fibre`). So `⟪w, 𝓘̄(U)⟫ ≥ α` nearly, for each listed `s` of residue zero
   such that `X + s Y` fills a box.
4. What the classes for `s = 0, ϖ, q ^ 3` have in common is the residue, if `𝔮 = (q ^ 3, ϖ)`
   (`Residue.Supermodular`).

It is read twice. `Residue.Main` takes `χ = 0`: the `y s` are no longer than `(a, c)`, so `w` is
near `z`. `WittVanishing.DigitHeight.OneMoreDigit` takes `χ > 0`: some `y s` is long, which bounds a
height.
-/

open NumberField Function Discrete CatZeroCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology House

noncomputable section

namespace FiltrationCone

variable {F R κ δ : Type} [Field F] [NumberField F] [CommRing R] [Fintype κ]
  [Fintype δ] {A : FiltrationCone F}
  {ω : Module.Basis δ ℤ R} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a : κ → DigitProfile} {lo : ℝ≥0} {𝔮 : Ideal R} {r : ℕ} {ϖ : R}

local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭

/-- For each coordinate `k` let `a k` be a sum of `e k` periods `(t, p t]` (`IsPeriodSum`). If `E`
is uniform on a set of `∏ k, p ^ e k` elements, such as the vectors of residues modulo the
`p ^ e k`, then `info A E` is as long as `a`: both squared norms are `∑ k, e k * log p`. -/
theorem norm_info_sq_eq_profileInner (A : FiltrationCone F) {p : ℕ}
    {e : κ → ℕ} (h : ∀ k, IsPeriodSum p (e k) (a k)) {Γ : Type}
    {E : SampleSpace → Γ} (uniform : Uniform E) (card : Nat.card Γ = ∏ k, p ^ e k) :
    ‖info A E‖ ^ 2 = profileInner a a := by
  have ne (k) : (p : ℝ) ^ e k ≠ 0 := by positivity [(h k).prime.pos]
  rw [uniform.norm_info_sq, card, profileInner_eq_profileMass fun k => (h k).eq_one]
  simp [Real.log_prod fun k _ => ne k, profileMass, (h _).logMass_eq]

/-- With `a` and `E` as in `norm_info_sq_eq_profileInner`, let the digit point of `V` have the same
reduction at a prime as `info A E`. Then `V` has full norm, and its digit point lifts the limit
`A.limitDigitFiltration a V`. -/
theorem hasFullNorm_and_reduce_eq_of_red_eq {p : ℕ} {e : κ → ℕ}
    (h : ∀ k, IsPeriodSum p (e k) (a k)) {V : SampleSpace → κ → 𝓞 F} (hV : DependsOnFinite V)
    {Γ : Type} {E : SampleSpace → Γ} (uniform : Uniform E) (card : Nat.card Γ = ∏ k, p ^ e k)
    (reads : red (A.digitPoint a V) = red (info A E)) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  -- Reduction preserves norms, so the digit point is as long as `info A E`.
  have long : ‖A.digitPoint a V‖ ^ 2 = profileInner a a := by
    rw [← 𝔭.norm_red, reads, 𝔭.norm_red, norm_info_sq_eq_profileInner A h uniform card]
  exact hasFullNorm_and_reduce_eq (isCompactlySupported_of_isPeriodSum h) hV long.ge

/-- The weights of the step from residues in `ℤ / p ^ r` to residues in `ℤ / p ^ (r + 1)`.
The *profiles* `c ≤ a` give each digit `i` in a large prime base a weight `0` or `1` at each
`μ > 0`; they are period sums of `r` and `r + 1` periods. The profile `a` weighs at most one
more digit than `c` (`IsPencilProfile`), and only for `μ` in the period `(lo, p lo]`. Example:
`r = 0`, `c = 0`, and `a` is one on the digit `0` over `(lo, p lo]`. -/
structure IsOneDigitExtension (p r : ℕ) (lo : ℝ≥0) (a c : Unit → DigitProfile) :
    Prop extends IsPencilProfile a c where
  left : ∀ s, IsPeriodSum p (r + 1) (a s)
  right : ∀ s, IsPeriodSum p r (c s)
  lo_pos : 0 < lo
  /-- The profiles differ only at the parameters in `(lo, p lo]`. -/
  gap : ∀ s i μ, a s i μ ≠ c s i μ → μ ∈ Set.Ioc (lo : ℝ) (p * lo)
  compact := isCompactlySupported_of_isPeriodSum left

variable {a c : Unit → DigitProfile} {p : ℕ}

namespace IsOneDigitExtension

variable (h : IsOneDigitExtension p r lo a c)
include h

/-- As the weights are zero or one, the squared norm of `(a, c)` is the sum of the masses. -/
theorem profileNorm_sq_eq : profileNorm (Sum.elim a c) ^ 2 = profileMass a + profileMass c := by
  simp [profileNorm_sq, ← profileInner_eq_profileMass (h.left · |>.eq_one),
    ← profileInner_eq_profileMass (h.right · |>.eq_one)]

/-- The multiple `lo (a, c)` drops by at most `μ` from `a` to `c`: where the weights differ, `a = 1`
and `μ > lo`. -/
theorem hasSmallGaps : (linearPolynomialCoords Unit).HasSmallGaps (lo • Sum.elim a c) :=
  .linear fun x d μ pos => by
    suffices (lo : ℝ) * a x d μ ≤ lo * c x d μ + μ by simpa
    obtain eq | ne := eq_or_ne (a x d μ) (c x d μ)
    · simp [eq, pos.le]
    · rw [(h.left x).eq_one (h.ne_zero ne), NNReal.coe_one, mul_one]
      exact le_add_of_nonneg_of_le (by positivity) (h.gap x d μ ne).1.le

/-- Let the upper end `p lo` of the new period be `(1 + θ) t`. Then `∑ ∫ (min t μ) (a - c) dμ / μ`
(`gapWeight`) falls short of the degree bound `∑ ∫ (a - c) dμ` by at most `t (r + 1) θ ^ 2`: on
each of the `r + 1` digits `min t μ` falls short of `μ` by at most `θ t`, on a set of measure
`log (1 + θ) ≤ θ`. -/
theorem orbitDegreeBound_le_gapWeight_add {t θ : ℝ≥0} (pos : 0 < t) (eq : p * lo = (1 + θ) * t) :
    (linearPolynomialCoords Unit).orbitDegreeBound (Sum.elim a c) ≤
      h.gapWeight t + t * ((r + 1) * θ ^ 2) := by
  -- The weight `w` is one on the strip `t < μ ≤ u = p lo`.
  set u : ℝ≥0 := p * lo
  let w (_ : Unit) := DigitProfile.window (r + 1) t u
  have le : a ≤ 1 := fun k => (h.left k).le_one
  have t_le : (t : ℝ) ≤ u := eq ▸ le_mul_of_one_le_left t.2 (by simp)
  have strip := calc h.gapIntegral w
    _ ≤ profileInner a w := sub_le_self _ (profileInner_nonneg c w)
    _ ≤ profileMass w := by
        grw [profileInner_comm, profileInner_mono (a := w)
          ⟨pos, fun _ => DigitProfile.isSupportedIn_window ..⟩ le_rfl le,
          profileInner_one_right]
    _ = (r + 1) * Real.log (1 + θ) := by
        simp only [profileMass, w, DigitProfile.logMass_window (NNReal.coe_pos.2 pos) t_le]
        simp [eq, pos.ne']
    _ ≤ (r + 1) * θ := by grw [Real.log_le_sub_one_of_pos (by positivity), add_sub_cancel_left]
  -- Where `a ≠ c`, we have `μ ≤ u`, so `min u μ` is at most `min t μ + θ t w`.
  have above (x i μ) (ne : a x i μ ≠ c x i μ) : μ ≤ u := (h.gap x i μ ne).2
  have cut : h.gapWeight u ≤ h.gapWeight t + h.gapIntegral ((θ * t) • w) := by
    rw [← map_add]
    refine h.gapIntegral_mono fun x i μ ne => ?_
    obtain ⟨_, -, _, box⟩ := (h.left x).exists_isSupportedIn
    have digit : i < r + 1 := (box.mem_box (h.ne_zero ne)).1
    obtain low | high := le_or_gt μ t
    · simp [MeasureTheory.Profile.ramp, Real.toNNReal_le_iff_le_coe.2 low]
    · have inside : w x i μ = 1 := by
        simp [w, DigitProfile.window_apply, digit, above x i μ ne, high]
      simp [MeasureTheory.Profile.ramp, inside, eq, one_add_mul,
        (Real.lt_toNNReal_iff_coe_lt.2 high).le]
  calc _ ≤ h.gapWeight u := h.orbitDegreeBound_le_gapWeight above
    _ ≤ h.gapWeight t + θ * t * ((r + 1) * θ) := by
        grw [cut, map_smul, NNReal.smul_def, smul_eq_mul, strip, NNReal.coe_mul]
    _ = _ := by ring

end IsOneDigitExtension

/-! ### Orders of magnitude -/

variable {q i j B : ℕ} {η χ Λ : ℝ≥0}

local notation "𝐚" => Sum.elim a c

variable (δ) in
/-- The orders of magnitude in the estimate for one more digit: a bound `B` for the data `p`, `r` of
`IsOneDigitExtension` and the rank `#δ`, the scale `q = p ^ B` of the boxes, the accuracy `1 / i`,
the loss of norm `η` and the cost `χ` of height. All parabolic weights and degrees are multiples of
`lo`, the lower end of the new period, so its size matters only for the cost of height. -/
structure HasScales (p r : ℕ) (lo : ℝ≥0) (q i B : ℕ) (η χ : ℝ≥0) : Prop where
  /-- The prime, the number of periods and the rank are below `B`. -/
  sizes : 10 + p + r + Fintype.card δ ≤ B
  eq_pow : q = p ^ B
  pos : 0 < i
  /-- Carries out of the boxes are rare. -/
  large : (2 * i ^ 8 : ℝ) ≤ q
  /-- In use the pairs have full norm up to `η` (`HasFullNorm`). -/
  small : (η : ℝ) ≤ 1 / i ^ 8
  /-- In use `χ` is the factor of the height in `cheapestLift`. -/
  cheap : (χ * lo : ℝ) ≤ 1 / i ^ 18

namespace HasScales

section

variable (S : HasScales δ p r lo q i B η χ)
include S

/-- A number that is at most the sum of the data is at most `B`. -/
theorem cast_le {n : ℕ} (le : n ≤ 10 + p + r + Fintype.card δ := by omega) : (n : ℝ) ≤ B :=
  mod_cast le.trans S.sizes

/-- The variables `B ≥ 10` and `i ≥ 1`, in which all errors are bounded by monomials (`Magnitudes`).
The term `S.magnitudes.le_monomial` proves such a bound by comparing exponents. -/
def magnitudes : Magnitudes ![10, 1] :=
  ⟨![B, i], by simpa [S.pos.nat_succ_le] using S.cast_le (n := 10)⟩

instance : S.magnitudes.IsMonomial B 1 (Pi.single 0 1) := S.magnitudes.isMonomial_var 0

instance : S.magnitudes.IsMonomial i 1 (Pi.single 1 1) := S.magnitudes.isMonomial_var 1

-- The following numbers are at most `B`.
local notation "AtMostB" x:max => Magnitudes.IsBoundedBy (magnitudes S) x |1| (Pi.single 0 1)

instance : AtMostB p := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le

instance : AtMostB r := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le

instance : AtMostB (Fintype.card δ) := S.magnitudes.boundedBy_of_nonneg_of_le S.cast_le

theorem log_le : Real.log q ≤ B * p := by
  grw [S.eq_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self (by simp)]

theorem lt : r < B := by lia [S.sizes]

/-- The scale `q` is a multiple of `p ^ j` for `j ≤ r + 1`. -/
theorem pow_dvd (le : j ≤ r + 1) : p ^ j ∣ q := S.eq_pow ▸ pow_dvd_pow p (le.trans S.lt)

/-- The squared norm of the weights is `(2 r + 1) log p`, so the norm is at most `B ^ 2`. -/
theorem profileNorm_le (h : IsOneDigitExtension p r lo a c) : profileNorm 𝐚 ≤ B ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  have mass : profileNorm 𝐚 ^ 2 = (2 * r + 1) * Real.log p := by
    simp [h.profileNorm_sq_eq, profileMass, (h.left _).logMass_eq, (h.right _).logMass_eq]
    ring
  grw [mass, Real.log_le_self (by simp)]
  exact S.magnitudes.le_monomial

theorem p_dvd : p ∣ q := S.eq_pow ▸ dvd_pow_self _ S.lt.ne_zero

theorem p_le [NeZero q] : p ≤ q := Nat.le_of_dvd (NeZero.pos q) S.p_dvd

variable [NeZero q] {V : SampleSpace → R} (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) V)
include fills

local notation "U" => coordMod ω (q ^ (j + 1)) ∘ V

/-- Let `V` be uniform modulo the side of a box, and leave the box by at most `2 / q` times the side
(`FillsBox`). Then its class `U` modulo the side nearly determines `V`: the points `info` of `V` and
`U`, of squared norm the entropy, are within `B ^ 2 / i ^ 2`. -/
theorem dist_info_le : dist (info A V) (info A U) ≤ B ^ 2 / i ^ 2 := by
  -- The margin `2 q ^ j` is at most the side over `(i ^ 2) ^ 4`, as `2 i ^ 8 ≤ q`.
  have margin : (i ^ 2 : ℝ) ^ 4 * (2 * q ^ j : ℕ) ≤ (q ^ (j + 1) : ℕ) := calc
    _ = (2 * i ^ 8 : ℝ) * q ^ j := by push_cast; ring
    _ ≤ q * q ^ j := by grw [S.large]
    _ = _ := by simp [pow_succ']
  -- What remains is `4 |δ| ≤ B ^ 4`, from `|δ| ≤ B` and `10 ≤ B`.
  have root : 2 * √(Fintype.card δ) ≤ B ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by simp)]
    exact S.magnitudes.le_monomial
  calc _ ≤ 2 * √(Fintype.card δ) / i ^ 2 :=
        fills.dist_info_le (one_le_pow₀ (mod_cast S.pos)) margin
    _ ≤ _ := by grw [root]

/-- If the side is at most `q ^ 7`, the point `info` of the class has norm at most `B ^ 2`. -/
theorem norm_info_le (hj : j + 1 ≤ 7) : ‖info A U‖ ≤ B ^ 2 := by
  -- The squared norm is the logarithm of the number of classes.
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _ = Fintype.card δ * ((j + 1 : ℕ) * Real.log q) := by
        simp [fills.uniform.norm_info_sq, Nat.card_fun]
    _ ≤ Fintype.card δ * (7 * (B * p)) := by grw [hj, S.log_le, Nat.cast_ofNat]
    _ ≤ _ := S.magnitudes.le_monomial

end

/-! ### Pairs of boxes

From here on `R` is a ring with a map `ι` to `𝓞 F`, in use `ℤ` or `𝓞 F`, and `𝔮` is the prime of `R`
below `𝔭`. The ring maps `ρ` and `π` take residues in `ℤ / p ^ (r + 1)` and `ℤ / p ^ r`; in use
their kernels are `𝔮 ^ (r + 1)` and `𝔮 ^ r`. Let `X` and `Y` fill boxes of sides `q ^ 6` and `q ^ 4`
(`IsBoxPair`); `W` is the pair of their images in `𝓞 F`, and `h` is the standing hypothesis on the
weights `𝐚 = (a, c)`. A number `B` bounds all data, and `θ = 1 / i` is the accuracy (`HasScales`).
`Test` is the set of light conditions at the points `T`, that is `∞`, `q ^ 3`, `ϖ` and
`0, …, p - 1`. They have norm at most `lo B ^ 3`. The loss of norm and the carries out of the boxes
cost each of them at most `lo B ^ 6 θ ^ 2`. With the errors of the mean this raises the degree bound
`Δ = ∑ ∫ (a - c) dμ` by at most `lo ε`, where `ε = B ^ 19 θ ^ 2`. The count divides by about
`θ lo`, so results hold up to `B ^ 20 θ`. -/

variable [Algebra R (𝓞 F)] [NeZero q] (S : HasScales δ 𝔭.p r lo q i B η χ)
  (h : IsOneDigitExtension 𝔭.p r lo a c) {X Y : SampleSpace → R} (box : IsBoxPair ω q X Y)
  {ρ : R →+* ZMod (𝔭.p ^ (r + 1))} {π : R →+* ZMod (𝔭.p ^ r)}
include S h

local notation "ι" => algebraMap R (Unit → 𝓞 F)
local notation "𝓘" => info A
local notation "W" => concat (ι ∘ X) (ι ∘ Y)
local notation "Δ" =>
  SpectralMeasure.PolynomialCoords.orbitDegreeBound 𝐚 (linearPolynomialCoords Unit)
local notation "T" => OnePoint.infty :: List.map OnePoint.some
  ((q ^ 3 : 𝓞 F) :: algebraMap R (𝓞 F) ϖ :: List.map Nat.cast (List.range 𝔭.p))
local notation "Test" => IsLightCondition (linearPolynomialCoords Unit) 𝐚 W η Λ χ
  (lo * B ^ 3) (lo * (B ^ 6 / i ^ 2)) T
local notation "θ" => (i : ℝ≥0)⁻¹
local notation "ε" => (B ^ 19 / i ^ 2 : ℝ)

/-- **Classes modulo the side of a box give conditions.** Let the first member of the pair
(`line`) at a point `s` of `T`, that is `X + s Y`, or `Y` at infinity, be the
image of a variable `V` that fills a box of side `q ^ (j + 1)`, `j ≤ 6`, with a margin of `2 / q`
times the side, and let `U` be the class of `V` modulo the side. Then the flag `t • 𝓘(U)`,
`t ≤ p lo`, is a light condition at `s` of value `t profileMass c + g`, where
`g = ∑ ∫ (min t μ) (a - c) dμ / μ` (`gapWeight`). -/
theorem isLightCondition_info {s V} (top : line s ∘ W = ι ∘ V)
    (listed : s ∈ T) (hj : j + 1 ≤ 7)
    (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) V) {t : ℝ≥0} (t_le : t ≤ 𝔭.p * lo) {b}
    (le : b ≤ t * profileMass c + h.gapWeight t) :
    Test s (t • 𝓘 (coordMod ω (q ^ (j + 1)) ∘ V)) b := by
  -- The point `𝓘(V)` undoes translation by `V` in the weights `a`, which are zero or one.
  set U := coordMod ω (q ^ (j + 1)) ∘ V
  have le_one : a ≤ (1 : ℝ≥0) • 1 := fun x => by simp [(h.left x).le_one]
  have absorbs : A.AbsorbsTranslation a (ι ∘ V) (A.reduce (𝓘 V)) := by
    simpa using A.absorbsTranslation_info fills.dependsOnFinite (.comp_left .rfl ι) le_one
  -- So `t • 𝓘(V)` is a condition, whose only error is the failure of uniformity modulo large
  -- primes.
  let b' := t * profileMass c + h.gapWeight t - t * (η * profileNorm a)
  have exact : IsLocalDegreeCondition _ 𝐚 W s b' (t • 𝓘 V) η :=
    h.isCondition_smul_of_eq_one h.compact (fun x => (h.left x).eq_one) (top ▸ absorbs)
      (by simp [b'])
  -- Move from `𝓘(V)` to `𝓘(U)`. Both errors have the order `lo θ ^ 2`.
  have short : profileNorm a ≤ profileNorm 𝐚 :=
    Real.sqrt_le_sqrt (by simpa [profileInner] using profileInner_nonneg c c)
  have errors := calc t * (profileNorm 𝐚 * dist (𝓘 V) (𝓘 U) + η * profileNorm a)
    _ ≤ lo * (𝔭.p * (B ^ 4 / i ^ 2 + B ^ 2 / i ^ 8)) := by
        grw [t_le, S.dist_info_le fills, S.small, short, S.profileNorm_le h]
        exact le_of_eq (by push_cast; ring)
    _ ≤ lo * (B ^ 6 / i ^ 2) := mul_le_mul_of_nonneg_left S.magnitudes.le_monomial lo.2
  have moved : b - lo * (B ^ 6 / i ^ 2) + profileNorm 𝐚 * (t * dist (𝓘 V) (𝓘 U)) ≤ b' := by
    linear_combination le + errors
  have light : t * ‖𝓘 U‖ ≤ lo * B ^ 3 := by
    grw [S.norm_info_le fills hj, t_le, NNReal.coe_mul, NNReal.coe_natCast, S.cast_le (n := 𝔭.p)]
    exact le_of_eq (by ring)
  refine ⟨⟨exact.of_dist_le ?_, inferInstance⟩, listed, (CatZeroCone.norm_smul ..).trans_le light⟩
  -- The distance is `t dist (𝓘 V) (𝓘 U)`, and `t • 𝓘(U)` has height zero, so it costs nothing.
  rw [dist_smul_smul, dist_comm, lipschitzHeight_smul, lipschitzHeight_info]
  simpa using moved

/-- **A filtration over `F` that nearly meets the conditions.** Let the pairs `(X + u Y, Y)` have
full norm up to `η`, let `y u ∈ A` be the cheapest lifts of their limit digit filtrations, and let
all conjugates of the image of `ϖ` have absolute value at most `q ^ 3` (`near`). There is a limit
`ξ` of filtrations by subbundles on `ℙ¹`, of finite degree, with three properties.
* For light conditions `(s, z, b)` (`Test`, see `IsLightCondition`) at distinct points, the
  parabolic degree of `ξ` is at least `∑ b - (Δ + lo ε)`, where `Δ = ∑ ∫ (a - c) dμ` and
  `ε = B ^ 19 / i ^ 2`.
* For each `o ∈ A` the distance of `ξ` from the constant filtration of fibre `o` is at most that of
  some `y u` from `o`.
* If `b ≤ ⟪y u, o⟫` for all `u`, then `b` is at most the product of `ξ` with that filtration. -/
theorem exists_meetsConditions (loss : ∀ u : 𝓞 F, A.HasFullNorm 𝐚 (taylorCoordsAt u ∘ W) η)
    (near : ‖algebraMap R (𝓞 F) ϖ‖₊ ≤ q ^ 3) :
    letI y (u : 𝓞 F) := cheapestLift Λ χ (A.limitDigitFiltration 𝐚 (taylorCoordsAt u ∘ W))
    ∃ ξ : LimitBundleFiltration A, ξ.MeetsConditions Test (Δ + lo * ε) ∧
      (∀ o, ∃ u, dist ξ (.const o) ≤ dist (y u) o) ∧
      ∀ o b, (∀ u, b ≤ ⟪y u, o⟫) → b ≤ ⟪ξ, .const o⟫ := by
  -- The `p + 3 ≤ B` points of `T` have house at most `q ^ 3`.
  have few : (T).length ≤ B := by simpa using by lia [S.sizes]
  have small : ∀ s ∈ T, ‖s.elim 0 id‖₊ ≤ (q ^ 3 : ℕ) := by
    have cube_le : ‖(q : 𝓞 F) ^ 3‖₊ ≤ q ^ 3 := by grw [nnNorm_pow_le, nnnorm_natCast]
    have p_le : 𝔭.p ≤ q ^ 3 := S.p_le.trans (Nat.le_self_pow (by simp) q)
    simpa [near, cube_le] using mod_cast fun v lt => lt.le.trans p_le
  -- Take the mean of `i ^ 6` lifts with the factor `lo θ ^ 4`.
  obtain ⟨lo_pos, i_pos⟩ := And.intro h.lo_pos S.pos
  have : NeZero i := .of_pos i_pos
  have many : i ^ 6 < q ^ 3 := by
    rify [← Nat.add_one_le_iff]
    grw [← S.large]
    exact S.magnitudes.le_monomial
  -- Divide the errors by `lo`. There are two at the nodes, those of the conditions
  -- and of the mean, and the price of height. Put in the bounds for `log (4 q ^ 3)`, `η`, `χ lo`
  -- and `‖𝐚‖ ≤ B ^ 2`. Each error is then at most `θ ^ 2` times a power of `B` below `B ^ 19`
  -- (compare exponents): the second has the order `i ^ (6 - 8)`, the last `i ^ (12 + 4 - 18)`.
  have log_le : Real.log (4 * q ^ 3) ≤ 4 + 3 * (B * 𝔭.p) := by
    grw [← S.log_le]
    simp [Real.log_mul, NeZero.ne, Real.log_le_self]
  let e : ℝ := profileNorm 𝐚 ^ 2 / 2 / i ^ 2 + i ^ 6 * η * profileNorm 𝐚 + B ^ 7 / i ^ 2 +
    B ^ 8 / i ^ 2 + χ * lo * (4 * (i ^ 6 + B + 1) ^ 2 * Real.log (4 * q ^ 3) *
      (i ^ 2 * profileNorm 𝐚 + B ^ 4) ^ 2)
  have errors : e ≤ ε := by
    unfold e
    grw [log_le, S.small, S.cheap, S.profileNorm_le h]
    exact S.magnitudes.le_monomial
  refine A.exists_meetsConditions (t := θ ^ 4) (.linear h.interlaced) loss h.hasSmallGaps
    (by positivity) many few small ?_
  -- The errors in the cited bound, with `m = i ^ 6`, `r = lo`, `n = B`, add up to `lo e`.
  calc _ = Δ + lo * e := by
        push_cast [e]
        field
    _ ≤ Δ + lo * ε := by grw [errors]

include box

/-- **The reduced fibre sees the classes of `X + s Y`.** Put `α = profileMass a` and
`γ = profileMass c`. Let `ξ` meet the light conditions with the degree bound `Δ + lo ε`, where
`Δ = ∑ ∫ (a - c) dμ`, as in `exists_meetsConditions`. Let all fibres of its reduction `ξ'` have
product at least `-(α + γ)` with the reductions of all points `oppositeInfo A Z`, the substitutes
for the negatives `-𝓘(Z)` in the cone (`cap`). Let `s ∈ 𝔮` map into the list `T` of `∞`, `q ^ 3`,
`ϖ`, `0, …, p - 1`, let `X + s Y` fill a box as in `isLightCondition_info`, and let `Z` be its class
modulo the side. Then the fibre of `ξ'` at `0` has product at least `α - B ^ 20 / i` with
`𝓘̄(Z)`, the reduction of `info A Z`. -/
theorem profileMass_le_inner_fibre [𝔭.asIdeal.LiesOver 𝔮] {ξ : LimitBundleFiltration A}
    (meets : ξ.MeetsConditions Test (Δ + lo * ε))
    (cap : ∀ x {β} (Z : SampleSpace → β), -(profileMass a + profileMass c) ≤
      ⟪(𝔭.redBundleFiltration ξ).fibre x, red (oppositeInfo A Z)⟫)
    {s} (mem : s ∈ 𝔮) (listed : ↑(algebraMap R (𝓞 F) s) ∈ T) (hj : j + 1 ≤ 7)
    (fills : FillsBox ω (q ^ (j + 1)) (2 * q ^ j) (X + s • Y)) :
    letI Z := coordMod ω (q ^ (j + 1)) ∘ (X + s • Y)
    profileMass a ≤ ⟪(𝔭.redBundleFiltration ξ).fibre (.some 0), red (𝓘 Z)⟫ + B ^ 20 / i := by
  -- Count over `ℙ¹(𝔽_p)` (`MeetsConditions.le_localParabolicDegree`), with the weights `lo` at
  -- `0, …, p - 1` and a little less than `p lo` at `∞`.
  -- As `a = c` below `lo`, at finite points `lo` times the point of the class `U` of `X + s Y` is a
  -- condition of value `lo α`.
  set ξ' := 𝔭.redBundleFiltration ξ
  let U (j) (s : R) := coordMod ω (q ^ (j + 1)) ∘ (X + s • Y)
  have finite {j s} listed hj fills :
      Test (algebraMap R (𝓞 F) s) (lo • 𝓘 (U j s)) (lo * profileMass a) :=
    S.isLightCondition_info h (by simp [funext_iff, Algebra.smul_def]) listed hj fills
      (le_mul_of_one_le_left' (mod_cast 𝔭.prime_p.one_le))
      (h.mul_profileMass_le_add_gapWeight (h.gap · · · · |>.1.le))
  -- Put these conditions at all `v < p`, where `X + v Y` fills the box of side `q ^ 6`.
  have linear (v : Fin 𝔭.p) : Test (v : 𝓞 F) (lo • 𝓘 (U 5 v)) (lo * profileMass a) := by
    have fills : FillsBox ω (q ^ 6) (2 * q ^ 5) (X + (v : R) • Y) :=
      box.fillsBox_add_smul (box.coordLE_natCast_smul (v.2.le.trans S.p_le))
    simpa only [map_natCast] using finite (by grind [map_natCast]) (Nat.le_succ 6) fills
  -- At infinity the pair is `(Y, X)`. Put there `p t` times the point of the class `K` of `Y`,
  -- where `lo = (1 + θ) t`. It gains a number `g` that is nearly the whole degree.
  obtain ⟨lo_pos, i_pos, p_pos⟩ := And.intro h.lo_pos (And.intro S.pos 𝔭.prime_p.pos)
  obtain ⟨t, t_pos, eq⟩ : ∃ t > 0, lo = (1 + θ) * t := ⟨lo / (1 + θ), by positivity, by field⟩
  have lt : t < lo := eq ▸ lt_mul_left t_pos (lt_add_of_pos_right _ (by positivity))
  let K := coordMod ω (q ^ 4) ∘ Y
  let g := h.gapWeight (𝔭.p * t)
  have hub : Test .infty ((𝔭.p * t) • 𝓘 K) (𝔭.p * t * profileMass c + g) :=
    have fills : FillsBox ω (q ^ 4) (2 * q ^ 3) Y := box.right.mono zero_le
    S.isLightCondition_info h
      (by simp [funext_iff]) (by simp) (by norm_num) fills (by gcongr) le_rfl
  have degree : Δ ≤ g + 𝔭.p * t * ((r + 1) * θ ^ 2) :=
    h.orbitDegreeBound_le_gapWeight_add (by positivity) (by rw [eq, mul_left_comm])
  -- A fibre of `ξ'` cannot pair with the points of two independent classes by more than `α + γ`.
  have flat (v : R) : Uniform (pair (U 5 v) K) :=
    have given := box.uniformMod_add_smul v
    (given.independent.comp id _).uniform_pair given.uniform box.right.uniform
  have sum_le (v : Fin 𝔭.p) (x) : ⟪ξ'.fibre x, red (𝓘 (U 5 v))⟫ + ⟪ξ'.fibre x, red (𝓘 K)⟫ ≤
      profileMass a + profileMass c := 𝔭.inner_red_info_add_le (cap x _) (flat v)
  -- As `t < lo`, the condition at `s` holds for `ξ'` up to a loss, in which the errors of order
  -- `θ ^ 2 t` are divided by `lo - t = θ t`.
  have loss := calc (Δ + lo * ε - g) / (lo - t)
    _ ≤ 𝔭.p * (r + 1) / i + (i + 1) * ε := by
        grw [degree, eq]
        · exact le_of_eq (by push_cast; field)
        · simpa using lt.le
    _ ≤ B ^ 20 / i := S.magnitudes.le_monomial
  have residue : 𝔭.toResidue (algebraMap R (𝓞 F) s) = 0 := by
    rwa [← RingHom.mem_ker, 𝔭.ker_toResidue, ← Ideal.mem_of_liesOver _ 𝔮]
  -- The local parabolic degree is at most the product with the fibre. Divide by `lo`.
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 lo_pos)
  calc lo * profileMass a
    _ ≤ localParabolicDegree (.some 0) (red (lo • 𝓘 (U j s))) ξ' +
        lo * (Δ + lo * ε - g) / (lo - t) :=
        residue ▸ meets.le_localParabolicDegree lt hub linear sum_le (finite listed hj fills)
    _ ≤ lo * (⟪ξ'.fibre (.some 0), red (𝓘 (U j s))⟫ + B ^ 20 / i) := by
        grw [localParabolicDegree_le_inner_fibre, 𝔭.red_smul, CatZeroCone.inner_smul_right,
          mul_div_assoc, loss, mul_add]

/-- **The estimate for one more digit.** Let `τ u` weigh the digits of `(X + u Y, Y)` by `(a, c)`,
with full norm up to `η`, and let `y u` be its cheapest lift when height costs `χ`. Let the kernel
of `ρ` be `𝔮` times that of `π`, and let `𝔮 = (q ^ 3, ϖ)` with `ϖ` small against the boxes. Let
digit points for `c` record uniform residues `π` (`ih`, the induction hypothesis). Put
`Z = (ρ X, π Y)`, and let the loss `e` be three times the price of the digit point of `Y` and
`B ^ 20 / i`; three is the number of lattices in `sub_inner_red_info_le`. Then some point `w` modulo
the prime has three properties.
* Its squared distance from the reduction of `𝓘(Z)` is at most `‖y u‖ ^ 2 - ‖(a, c)‖ ^ 2 + 2 e` for
  some `u`. So it is near this point if no `y u` is longer than `(a, c)`, and in any case some `y u`
  is nearly as long as `(a, c)`.
* Its product with the reduction of `𝓘(E)` is at most `e` if the pair `(E, Z)` is uniform.
* It is as near to the reduction of any point `o` as some `y u` is to `o`. -/
theorem exists_dist_sq_le [𝔭.asIdeal.LiesOver 𝔮] (ker : 𝔮 * RingHom.ker π = RingHom.ker ρ)
    (span_eq : Ideal.span {(q ^ 3 : R), ϖ} = 𝔮)
    (short : CoordLE ω (ϖ • Y) (q ^ 5)) (near : ‖algebraMap R (𝓞 F) ϖ‖₊ ≤ q ^ 3)
    (loss : ∀ u : 𝓞 F, A.HasFullNorm 𝐚 (taylorCoordsAt u ∘ W) η)
    (ih : ∀ {V}, DependsOnFinite V → Uniform (π ∘ V) →
      red (A.digitPoint c (ι ∘ V)) = red (𝓘 (π ∘ V))) :
    letI y (u : 𝓞 F) := cheapestLift Λ χ (A.limitDigitFiltration 𝐚 (taylorCoordsAt u ∘ W))
    letI Z := pair (ρ ∘ X) (π ∘ Y)
    letI e : ℝ := 3 * (χ * lipschitzHeight Λ (A.digitPoint c (ι ∘ Y)) + B ^ 20 / i)
    ∃ w, (∃ u, dist w (red (𝓘 Z)) ^ 2 ≤ ‖y u‖ ^ 2 - profileNorm 𝐚 ^ 2 + 2 * e) ∧
      (∀ {β} {E : SampleSpace → β}, Uniform (pair E Z) → ⟪w, red (𝓘 E)⟫ ≤ e) ∧
      ∀ o, ∃ u, dist w (red o) ≤ dist (y u) o := by
  obtain ⟨ξ, meets, mean, inner_mean⟩ := S.exists_meetsConditions (Λ := Λ) h loss near
  -- All fibres of the reduction `ξ'` see of a point what all limits `τ u` see, less its price.
  set ξ' := 𝔭.redBundleFiltration ξ
  let τ (u : 𝓞 F) := A.limitDigitFiltration 𝐚 (taylorCoordsAt u ∘ W)
  let N (o : A) := χ * lipschitzHeight Λ o
  have sees {o b} [IsCentered o] (le : ∀ u, b ≤ ⟪τ u, A.reduce o⟫) (x) :
      b ≤ ⟪ξ'.fibre x, red o⟫ + N o := by
    have seen : b - N o ≤ ⟪ξ, .const o⟫ := inner_mean o _ fun u => by
      grw [← isGradientOn_cheapestLift.le_inner o IsCentered.mem, le u]
    grw [← ξ'.inner_const_le_inner_fibre, ← 𝔭.inner_const_le_redBundleFiltration, ← seen,
      sub_add_cancel]
  have cap (x) {β} (Z : SampleSpace → β) :
      -(profileMass a + profileMass c) ≤ ⟪ξ'.fibre x, red (oppositeInfo A Z)⟫ := by
    simpa [N, lipschitzHeight_oppositeInfo, profileMass] using sees (fun u =>
      A.neg_profileMass_le_inner_oppositeInfo Z h.isCompactlySupported (loss u).dependsOnFinite) x
  set w := ξ'.fibre (.some 0)
  have nearer (o) : ∃ u, dist w (red o) ≤ dist (cheapestLift Λ χ (τ u)) o :=
    (mean o).imp fun _ => (𝔭.dist_fibre_redBundleFiltration_le ..).trans
  -- It is enough that `w` pairs almost fully with `z`, whose squared norm is the sum of the masses.
  set y := A.digitPoint c (ι ∘ Y)
  set z := red (𝓘 (pair (ρ ∘ X) (π ∘ Y)))
  have residues : Uniform (pair (ρ ∘ X) (π ∘ Y)) :=
    box.uniform_pair (S.pow_dvd le_rfl) (S.pow_dvd r.le_succ)
  have norm_z : ‖z‖ ^ 2 = profileNorm 𝐚 ^ 2 := by
    rw [𝔭.norm_red, profileNorm_sq]
    exact A.norm_info_sq_eq_profileInner (e := Sum.elim (fun _ => r + 1) fun _ => r)
      (Sum.rec h.left h.right) residues (by simp)
  suffices paired : profileMass a + profileMass c ≤ ⟪w, z⟫ + 3 * (N y + B ^ 20 / i) by
    obtain ⟨u, shorter⟩ : ∃ u, ‖w‖ ≤ ‖cheapestLift Λ χ (τ u)‖ := by
      simpa [norm_def] using! nearer 0
    refine ⟨w, ⟨u, ?_⟩, fun {_ E} rest => ?_, nearer⟩
    · rw [dist_sq_eq, norm_z, h.profileNorm_sq_eq]
      linarith only [paired, pow_le_pow_left₀ (CatZeroCone.norm_nonneg w) shorter 2]
    · -- The point `w` holds only the two masses, and gives nearly all to `z`.
      have holds : ⟪w, red (𝓘 E)⟫ + ⟪w, z⟫ ≤ profileMass a + profileMass c :=
        𝔭.inner_red_info_add_le (cap _ _) rest
      linarith only [paired, holds]
  -- The point `y` reduces to `𝓘(π Y)`. So it has full norm, and all `τ u` pair fully with it.
  have reduces : red y = red (𝓘 (π ∘ Y)) := ih box.independent.right residues.snd
  have product : profileInner c c = profileMass c :=
    profileInner_eq_profileMass fun k => (h.right k).eq_one
  obtain ⟨full, lifts⟩ : A.HasFullNorm c (ι ∘ Y) ∧ A.reduce y = A.limitDigitFiltration c (ι ∘ Y) :=
    hasFullNorm_and_reduce_eq_of_red_eq h.right (box.independent.right.comp _) residues.snd
      (by simp) reduces
  have seen (u) : profileMass c ≤ ⟪τ u, A.reduce y⟫ :=
    product.ge.trans <| lifts ▸ full.profileInner_le_inner_of_eq_comp
      (loss u).dependsOnFinite .inr rfl (funext fun _ => by simp)
  -- The points `s = q ^ 3, 0, ϖ` of `𝔮` lie in `T` and have residue zero. So by the count `w` pairs
  -- almost fully with the classes of these `X + s Y`.
  let φ (j) (s : R) := ⟪w, red (𝓘 (coordMod ω (q ^ j) ∘ (X + s • Y)))⟫
  have count {j s} := S.profileMass_le_inner_fibre (𝔮 := 𝔮) (j := j) (s := s) h box meets cap
  have mem : {(q ^ 3 : R), ϖ} ⊆ (𝔮 : Set R) := span_eq ▸ Ideal.subset_span
  have far : profileMass a ≤ φ 7 (q ^ 3) + B ^ 20 / i :=
    count (mem (by simp)) (by simp) le_rfl box.fillsBox_add_pow_smul
  have zero : profileMass a ≤ φ 6 0 + B ^ 20 / i :=
    count 𝔮.zero_mem (by simp [𝔭.prime_p.pos]) (by simp)
      (box.fillsBox_add_smul fun _ _ => by simp)
  replace near : profileMass a ≤ φ 6 ϖ + B ^ 20 / i :=
    count (mem (by simp)) (by simp) (by simp) (box.fillsBox_add_smul short)
  -- It does so with the class of `π Y`, and by supermodularity with what all these have in common.
  have bottom : profileMass c ≤ ⟪w, red (𝓘 (π ∘ Y))⟫ + N y := reduces ▸ sees seen _
  have generate : Ideal.span {(q ^ 3 : R), ϖ} * RingHom.ker π = RingHom.ker ρ := by
    rw [span_eq, ker]
  have erased : φ 7 (q ^ 3) + φ 6 0 + φ 6 ϖ + 3 * ⟪w, red (𝓘 (π ∘ Y))⟫ ≤
      ⟪w, z⟫ + 2 * (profileMass a + profileMass c) := by
    linarith only [box.sub_inner_red_info_le (w := w) (cap _) generate (S.pow_dvd r.le_succ)]
  linarith only [erased, far, zero, near, bottom]

end HasScales

end FiltrationCone
