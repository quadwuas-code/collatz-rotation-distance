import New.WittVanishing.CriticalValue.Defs
import New.WittVanishing.Interpolant.Defs

/-!
# Fractions as values of small polynomials

This is the main file of the folder. It writes fractions with the denominator a power of `t₀` as
values, to order `n`, of polynomials over `ℤ` with very small coefficients, as the fraction height
bound (`FractionHeight.Main`, step 6(b)) requires. A polynomial *interpolates* `y` at `τ` if it
agrees with `y` at `τ` to order `n` (`Interpolates`). Let `F` be a number field with fast growing
scales `L ≪ W ≪ U ≪ J ≤ e ^ L²` (`HeightScales`), and let `R ⊆ 𝓞 F` be a subring all of whose large
elements `x`, times a fixed `m ≠ 0`, have interpolants at one integral point that exceed `x` by at
most a factor `e ^ J` (`SmallInterpolants`, in the last section).

Main results. Let `J ≤ W⁴ log t₀ ≤ 2 J`. For `ℓ = 2, 3` a centre
`(1 / (t₀ ℓ), 1 / ℓ, 1 / ℓ², 1 / ℓ⁴, …, (1 + ℓ y) / ℓ ^ a)` suits the height bound
(`SmallInterpolants.exists_isFarChain`). At it, if `x ∈ R` has house at most `t₀ ^ r e ^ J`, then
`m x / t₀ ^ (r + 3 W⁴)` has an interpolant with coefficients at most `U` and of total degree at most
`r + 4 W⁴` (`IsCentre.hasInterpolant_div`). Idea: expansion in a mixed radix. If the centre has the
coordinate `1 / q`, division by `q ^ r` turns a bound `q ^ r B` for the coefficients into
`B + q ^ (2 n)` (`allowsDivision_pow`); divide again by a power of a smaller base, and so on. For
`n = 1`, `4321 / (100 · 10)` is `4 + 3 Y + (2 + Y) X` at `X = 1 / 100`, `Y = 1 / 10`. Read by
`Subrings`, `FractionHeight.Main` and `FiltrationLiouville.Points`.
-/

open NumberField DigitHeight WittVanishing Finset ParabolicBundle Real Subring MvPolynomial

noncomputable section

namespace MvPolynomial

variable {ι : Type*}

/-! ### Division by a power of the base -/

/-- Let `Y` have degree at most one. Modulo `Y ^ r` the power `(1 - Y) ^ n` has an inverse of degree
at most `r`: expand `1 = (Y + (1 - Y)) ^ (r + n)`, here by Pascal's recursion. -/
theorem exists_pow_dvd_one_sub_mul_pow {Y : MvPolynomial ι ℤ} (hY : Y.totalDegree ≤ 1) (n r : ℕ) :
    ∃ b : MvPolynomial ι ℤ, b.totalDegree ≤ r ∧ Y ^ r ∣ 1 - b * (1 - Y) ^ n := by
  induction n, r using Nat.pincerRecursion with
  | zero_right n => exact ⟨0, by simp⟩
  | zero_left r => exact ⟨1, by simp⟩
  | ind n r ih' ih =>
    simp only [Nat.succ_eq_add_one] at *
    -- Multiply the congruence for `(n + 1, r)` by `Y` and that for `(n, r + 1)` by `1 - Y`, and
    -- add.
    obtain ⟨b, hb, a, eq⟩ := ih
    obtain ⟨b', hb', a', eq'⟩ := ih'
    refine ⟨Y * b + b', ?_, a + (1 - Y) * a', ?_⟩
    · grw [totalDegree_add, totalDegree_mul, hY, hb, hb', add_comm, max_self]
    · linear_combination Y * eq + (1 - Y) * eq'

end MvPolynomial

namespace FractionHeight

variable {F ι : Type} [Field F] [NumberField F] {n k m : ℕ} {τ : ι → F} {B : ℝ}

variable (n τ) in
/-- At the centre `τ` interpolants can be divided by `E`, at the cost `j` in the degree and the
error `c` in the coefficients: if `E y` has an interpolant with coefficients at most `E B`, then `y`
has one with coefficients at most `B + c`, of degree larger by at most `j`. The example is a power
of `q`, if `1 / q` is a coordinate of `τ` (`allowsDivision_pow`). -/
def AllowsDivision (E j : ℕ) (c : ℝ) : Prop :=
  ∀ ⦃k y B⦄, HasInterpolant n k τ (E * y) (E * B) → HasInterpolant n (k + j) τ y (B + c)

omit [NumberField F] in
/-- Divide by `E` and then by `E'`. If the first error is at most `E'`, it becomes at most one. -/
theorem AllowsDivision.mul {E E' j j' : ℕ} {c c' : ℝ} (h : AllowsDivision n τ E j c)
    (h' : AllowsDivision n τ E' j' c') (le : c ≤ E') :
    AllowsDivision n τ (E * E') (j + j') (1 + c') := by
  intro k y B hy
  have first : HasInterpolant n (k + j) τ (E' * y) (E' * (B + 1)) :=
    (h (B := E' * B) (by simpa [mul_assoc] using hy)).mono le_rfl (by linarith)
  simpa only [add_assoc] using h' first

/-- **Division.** Let the centre have the coordinate `1 / q`. If `q ^ r y` has an interpolant with
coefficients at most `q ^ r B`, then `y` has one with coefficients at most `B + q ^ (2 n)`, and the
degree grows by at most `r + n`. For `n = 1`, `43 / 10` is `4 + 3 X` at `X = 1 / 10`. -/
theorem allowsDivision_pow {q r : ℕ} (two_le : 2 ≤ q) (centre : 1 / (q : F) ∈ Set.range τ) :
    AllowsDivision n τ (q ^ r) (r + n) (q ^ (2 * n)) := by
  -- Put `x = 1 - q X`, which vanishes at the centre, and `N = q ^ r`. Modulo `N` the interpolant
  -- `P` is `P b x ^ n`. Reduce the coefficients of `P b` modulo `N`.
  have pos : 0 < q := by omega
  obtain ⟨i, centre⟩ := centre
  intro k y B ⟨P, hP, degree_le, P_le⟩
  rw [Nat.cast_pow] at hP P_le
  have linear : (C (q : ℤ) * X i).totalDegree ≤ 1 := (isHomogeneous_C_mul_X ..).totalDegree_le
  obtain ⟨b, hb, inverse⟩ := exists_pow_dvd_one_sub_mul_pow linear n r
  set x : MvPolynomial ι ℤ := 1 - C (q : ℤ) * X i with x_eq
  set N : ℤ := q ^ r
  have N_pos : 0 < N := by positivity
  replace inverse : C N ∣ 1 - b * x ^ n := by
    rw [mul_pow, ← C_pow] at inverse
    exact dvd_of_mul_right_dvd inverse
  let R : MvPolynomial ι ℤ := AddMonoidAlgebra.ofCoeff ((P * b).coeff.mapRange (· % N) (by simp))
  have R_le (e) : |(R.coeff e : ℝ)| ≤ N := mod_cast
    ((abs_of_nonneg (Int.emod_nonneg _ N_pos.ne')).trans_lt (Int.emod_lt_of_pos _ N_pos)).le
  have reduced : C N ∣ P * b - R := (C_dvd_iff_dvd_coeff ..).2 fun e => Int.dvd_self_sub_emod
  -- So `P - R x ^ n` is `N` times a polynomial `f`.
  obtain ⟨f, eq⟩ : C N ∣ P - R * x ^ n := by
    convert dvd_add (inverse.mul_left P) (reduced.mul_right (x ^ n)) using 1
    ring
  rw [eq_comm, C_mul'] at eq
  refine ⟨f, ?order, ?degree, fun e => ?size⟩
  case order =>
    let φ := MvPolynomial.map (σ := ι) (Int.castRingHom F)
    have root : φ x ∈ RingHom.ker (eval τ) := by simp [φ, x, centre, pos.ne']
    have ne : (q ^ r : F) ≠ 0 := by simp [pos.ne']
    have scaled : C (q ^ r : F) * (φ f - C y) = φ P - C (q ^ r * y) - φ R * φ x ^ n := by
      rw [mul_sub, ← C_mul, sub_right_comm]
      simpa [N] using congr(φ $eq)
    rw [Interpolates, ← Ideal.unit_mul_mem_iff_mem _ (ne.isUnit.map C), scaled]
    exact sub_mem hP (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow root n))
  case degree =>
    have x_degree : x.totalDegree ≤ 1 := (totalDegree_sub ..).trans (by simpa using linear)
    have R_degree := calc R.totalDegree
      _ ≤ (P * b).totalDegree :=
          totalDegree_le_of_support_subset (Finsupp.support_mapRange (hf := by simp))
      _ ≤ k + r := by grw [totalDegree_mul, degree_le, hb]
    calc f.totalDegree = (P - R * x ^ n).totalDegree := by
          rw [← eq, totalDegree, totalDegree, support_smul_eq N_pos.ne']
      _ ≤ max k (k + r + n * 1) := by
          grw [totalDegree_sub, totalDegree_mul, totalDegree_pow, degree_le, R_degree, x_degree]
      _ ≤ k + (r + n) := by omega
  case size =>
    -- The coefficients of `R x ^ n` are at most `N` times the length of `x ^ n`.
    have x_le := calc length ι x
      _ ≤ 1 + q := by
          grw [x_eq, map_sub_le_add, C_mul_X_eq_monomial, length_monomial, ← C_1, length_C]
          simp
      _ ≤ q ^ 2 := mod_cast by nlinarith [two_le]
    have error_le : |((R * x ^ n).coeff e : ℝ)| ≤ N * q ^ (2 * n) := by
      grw [abs_coeff_mul_le R_le, map_pow_le_pow' (by simpa using (length_C 1).le), x_le, pow_mul]
    refine le_of_mul_le_mul_left (a := (N : ℝ)) ?_ (by positivity)
    calc N * |(f.coeff e : ℝ)| = |(P.coeff e - (R * x ^ n).coeff e : ℝ)| := by
          rw_mod_cast [← coeff_sub, ← eq, coeff_smul, smul_eq_mul, abs_mul, abs_of_pos N_pos]
      _ ≤ q ^ r * B + N * q ^ (2 * n) := by grw [abs_sub, P_le, error_le]
      _ = N * (B + q ^ (2 * n)) := by simp [N, mul_add]

/-- **Expansion in a mixed radix.** Let `ℓ ≥ 2`, let the centre have the coordinates
`1 / ℓ ^ 2 ^ j`, `j ≤ m`, and put `E = (ℓ ^ 2 ^ m) ^ (2 n)`. If `E y` has an interpolant with
coefficients at most `E B`, then `y` has one with coefficients at most `B + m + ℓ ^ (2 n)`, and the
degree grows by at most `3 n (m + 1)`. -/
theorem allowsDivision_pow_two_pow {ℓ : ℕ} (two_le : 2 ≤ ℓ)
    (centre : ∀ j ≤ m, 1 / ((ℓ ^ 2 ^ j : ℕ) : F) ∈ Set.range τ) :
    AllowsDivision n τ ((ℓ ^ 2 ^ m) ^ (2 * n))
      ((m + 1) * (2 * n + n)) (m + ℓ ^ (2 * n)) := by
  -- Each division costs `3 n` in the degree, and all but the last take `E` to its square root.
  induction m with
  | zero => simpa using allowsDivision_pow (by simpa) (centre 0 le_rfl)
  | succ m ih =>
    -- With `q = ℓ ^ 2 ^ m` the number `E` is `q ^ (2 n) q ^ (2 n)`. Division by the first factor
    -- has the error `q ^ (2 n)`, which is the second factor.
    set q := ℓ ^ 2 ^ m
    rw [show ℓ ^ 2 ^ (m + 1) = q * q by rw [pow_succ, pow_mul, sq], mul_pow]
    have first : AllowsDivision n τ (q ^ (2 * n)) (2 * n + n) (q ^ (2 * n)) :=
      allowsDivision_pow (two_le.trans (Nat.le_self_pow (by simp) ℓ)) (centre m m.le_succ)
    convert first.mul (ih (centre · <| ·.trans m.le_succ)) (by simp) using 1 <;> push_cast <;> ring

open IntegerVarPolynomial in
/-- **Change of variables.** Let `P` be a polynomial over `ℤ` of degree at most `k` in variables
`T y`, `y ∈ s`, of house norm at most `B`, that interpolates `x` to order `n` at the point `T y = y`
(`HasInterpolantIn`). Let each `y ∈ s` be the value at `τ` of a linear polynomial over `ℤ` whose
coefficients have a sum of absolute values (`length`) at most `K house y`, where `K ≥ 1`. Then `x`
has an interpolant at `τ` of degree at most `k`, with coefficients at most `B K ^ k`. -/
theorem hasInterpolant_of_hasInterpolantIn {s : Finset (𝓞 F)} {x : F}
    (h : HasInterpolantIn s n k x B) {K : ℝ} (hK : 1 ≤ K)
    (centre : ∀ y ∈ s, ∃ φ : MvPolynomial ι ℤ,
      φ.totalDegree ≤ 1 ∧ eval τ (φ.map (Int.castRingHom F)) = y ∧
        length ι φ ≤ K * house (y : F)) :
    HasInterpolant n k τ x (B * K ^ k) := by
  -- The substitution `Φ` of `φ y` for `T y` keeps values, hence orders of vanishing.
  classical
  obtain ⟨P, hP, interpolates, P_le⟩ := h
  choose! φ linear value_φ short using centre
  let Φ : IntegerVarPolynomial F →ₐ[F] MvPolynomial ι F :=
    aeval fun y => if y ∈ s then (φ y).map (Int.castRingHom F) else C (y : F)
  have moved : (Φ P).Interpolates τ n x :=
    interpolates.comp fun y => by by_cases mem : y ∈ s <;> simp [mem, value_φ, -eval_map]
  -- It takes a term `c T ^ m`, `c ∈ ℤ`, to `c` times a product of the `φ y`: induct on the factors.
  have term (c : ℤ) {m} (hm : m ∈ exponents s k) :
      ∃ Q : MvPolynomial ι ℤ, Φ (monomial m c) = Q.map (Int.castRingHom F) ∧ Q.totalDegree ≤ k ∧
        length ι Q ≤ houseNorm (monomial m (c : F)) * K ^ k := by
    refine exponents_induction hm ?one ?succ ?mul_X
    case one =>
      refine ⟨C c, by simp, (totalDegree_C c).le, ?_⟩
      rw [length_C, houseNorm_monomial]
      simp
    case succ =>
      rintro j m ⟨Q, image, degree_le, norm_le⟩
      exact ⟨Q, image, degree_le.trans j.le_succ, by grw [norm_le, pow_le_pow_right₀ hK j.le_succ]⟩
    case mul_X =>
      rintro j m - y hy ⟨Q, image, degree_le, norm_le⟩
      refine ⟨Q * φ y, ?_, by grw [totalDegree_mul, degree_le, linear y hy], ?_⟩
      · rw [monomial_add_single, map_mul, image]
        simp [Φ, hy]
      · calc length ι (Q * φ y) ≤ houseNorm (monomial m (c : F)) * K ^ j * (K * house (y : F)) := by
              grw [map_mul_le_mul, norm_le, short y hy]
          _ = houseNorm (monomial (m + .single y 1) (c : F)) * K ^ (j + 1) := by
              simp [houseNorm_monomial, Finsupp.prod_add_index', pow_add]
              ring
  -- Write the coefficients of `P` as integers `c m`, and add the images `Q m` of its terms.
  obtain ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  choose c c_eq using coeffs
  choose! Q image degree_le norm_le using fun m (hm : m ∈ P.support) => term (c m) (subset hm)
  simp only [show ∀ m, (c m : F) = P.coeff m from c_eq] at image norm_le
  refine ⟨∑ m ∈ P.support, Q m, ?order, totalDegree_finsetSum_le degree_le, fun e => ?size⟩
  case order =>
    -- The sum of the `Q m` is `Φ P`.
    rwa [map_sum, ← sum_congr rfl image, ← map_sum, ← P.as_sum]
  case size =>
    calc _ ≤ ∑ m ∈ P.support, length ι (Q m) := by grw [abs_coeff_le_length, map_sum_le_sum]
      _ ≤ ∑ m ∈ P.support, houseNorm (monomial m (P.coeff m)) * K ^ k := sum_le_sum norm_le
      _ = houseNorm P * K ^ k := by simp only [houseNorm_monomial, houseNorm_apply P, sum_mul]
      _ ≤ B * K ^ k := by gcongr

end FractionHeight

namespace DigitHeight.HeightScales

open FractionHeight IntegerVarPolynomial

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n)

/-! ### Rings with small interpolants -/

/-- *Small (Hermite) interpolants* for a subring `R` of `𝓞 F`: a finite set `s` of integers of `F`
and an integer `m ≠ 0` such that each `m x`, `x ∈ R`, agrees to order `n` at the point `g` given by
`T y = y` with a polynomial over `ℤ` in the variables `T y`, `y ∈ s`, that is no larger than `x`, up
to the loss of a factor `e ^ J`. Precisely, `s` has at most `L³` members, of house at most
`e ^ (W² J)`; the polynomial has degree at most `L⁴` (`ofDegreeLE`), and its `houseNorm`, the sum of
its terms `|c e| ∏ house y ^ e y`, is at most `e ^ J house x + e ^ (W² J)`. For `R = ℤ` take no
variables and `m = 1`. For `R = ℤ[i]` and `n = 2` take `s = {i}` and `m = 2`: the polynomial
`2 a + b (T³ + 3 T)` has the value `2 (a + b i)` at `i`, and its derivative `3 b (T² + 1)` vanishes
there. In general the `m x` are critical values (`IsCriticalValue`) with bounds. This is the
arithmetic hypothesis of `hasVanishing_of_smallInterpolants`, the Witt vanishing theorem for one
denominator. -/
structure SmallInterpolants (R : Subring (𝓞 F)) where
  /-- The names of the variables, which are also their values at `g`. -/
  s : Finset (𝓞 F)
  /-- The fixed factor; the digit points that use the interpolants do not see it. -/
  m : 𝓞 F
  /-- There are at most `L³` variables, of house at most `e ^ (W² J)`. -/
  few : FewSmallIntegers s (S.L ^ 3) (exp (S.W ^ 2 * S.J))
  m_ne : m ≠ 0
  /-- For `x ∈ R` a polynomial of small house norm interpolates `m x` at `g`. -/
  interpolates : ∀ x ∈ R,
    HasInterpolantIn s n (S.L ^ 4) (m * x) (exp S.J * house (x : F) + exp (S.W ^ 2 * S.J))

/-- The number `y` is a fraction `x / t₀ ^ r` with `x ∈ R` and `r ≤ κ`, of house at most `e ^ J`. -/
def IsSmallFraction (R : Subring (𝓞 F)) (t₀ : ℕ) (κ : NNReal) (y : F) : Prop :=
  ∃ r : ℕ, r ≤ κ ∧ ∃ x ∈ R.logHouseBall (r * log t₀ + S.J), y = x / t₀ ^ r

/-- The largest `k` with `2 ^ k ≤ 2 W² J`. The bases of the mixed radix are
`ℓ, ℓ², ℓ⁴, …, ℓ ^ 2 ^ k`, so the last one is about as large as the bound `e ^ (W² J)` in
`SmallInterpolants`. -/
def squarings : ℕ := Nat.log 2 ⌊2 * S.W ^ 2 * S.J⌋₊

theorem le_squarings_iff {j : ℕ} : j ≤ S.squarings ↔ 2 ^ j ≤ 2 * S.W ^ 2 * S.J := by
  have one_le : 1 ≤ 2 * S.W ^ 2 * S.J := S.scales.le_monomial
  rw [squarings, Nat.le_log_iff_pow_le one_lt_two (by simpa), Nat.le_floor_iff (by positivity)]
  simp

/-- There are at most `4 L²` squarings, as `J ≤ e ^ L²`. -/
theorem squarings_le : S.squarings ≤ 4 * S.L ^ 2 :=
  (pow_le_pow_iff_right₀ one_lt_two).1 <|
    calc (2 : ℝ) ^ S.squarings ≤ S.J ^ 2 := (S.le_squarings_iff.1 le_rfl).trans S.scales.le_monomial
      _ ≤ exp (2 * S.L ^ 2) := S.sq_le_exp le_rfl
      _ ≤ 2 ^ (4 * S.L ^ 2) := exp_le_two_pow (by push_cast; linarith)

namespace SmallInterpolants

variable {S} {R : Subring (𝓞 F)} (P : S.SmallInterpolants R) {t₀ ℓ : ℕ}

/-- The variables of the interpolants of fractions `x / t₀ ^ r`, for an auxiliary base `ℓ = 2, 3`.
The variable `none` takes the value `1 / (t₀ ℓ)`, and `inl j` the value `1 / ℓ ^ 2 ^ j` for
`j ≤ squarings`; these serve for division. The `inr y` stand for the variables `y ∈ s` of the small
interpolants `P`. -/
abbrev Variable : Type := Option (Iic S.squarings ⊕ P.s)

theorem card_variable_le : (Fintype.card P.Variable : ℝ) ≤ S.L ^ 5 := by
  grw [Fintype.card_option, Fintype.card_sum, Fintype.card_coe, Nat.card_Iic, S.squarings_le,
    Fintype.card_coe, P.few.card_le]
  simpa using S.scales.le_monomial

variable (t₀ ℓ) in
/-- The point `τ` can serve as the centre, the point of interpolation, for fractions `x / t₀ ^ r`
with `x ∈ R` and the auxiliary base `ℓ`: it has the following numbers among its coordinates. An
interpolant in the variables `s` of `P` (`SmallInterpolants`) is moved to `τ` and then divided by
powers of `t₀ ℓ` and of `ℓ` (`allowsDivision_pow`). The scales are `L ≪ W ≪ J` (`HeightScales`). -/
structure IsCentre {ι : Type} (τ : ι → F) : Prop where
  /-- The inverse of the base `t₀ ℓ` of the first division. -/
  first : 1 / ((t₀ * ℓ : ℕ) : F) ∈ Set.range τ
  /-- The inverses of the bases `ℓ, ℓ², ℓ⁴, …` up to `ℓ ^ (2 W² J)`. -/
  bases : ∀ j ≤ S.squarings, 1 / ((ℓ ^ 2 ^ j : ℕ) : F) ∈ Set.range τ
  /-- For each member `y` of `s` a fraction whose numerator `1 + ℓ y` is prime to `ℓ` and whose
  denominator is not much larger than the house of `y`. -/
  member : ∀ y ∈ P.s, ∃ a : ℕ, (ℓ : ℝ) ^ a ≤ 2 + 6 * house (y : F) ∧
    (1 + ℓ * y : F) / ℓ ^ (a + 1) ∈ Set.range τ

variable (hℓ : ℓ ∈ Set.Icc 2 3) (log_mem : S.W ^ 4 * log t₀ ∈ Set.Icc S.J (2 * S.J))
include hℓ log_mem

/-- The base `t₀ ℓ` is at most `e ^ J`, as `log t₀ ≤ 2 J / W⁴` and `ℓ ≤ 3`. -/
theorem log_mul_le : log (t₀ * ℓ : ℕ) ≤ S.J := by
  have pos := S.pos_of_le_mul_log log_mem.1
  grw [Nat.cast_mul, hℓ.2, log_mul (by positivity) (by positivity), log_le_self (Nat.cast_nonneg 3),
    (le_div_iff₀' S.scales.pos_of_isMonomial).2 log_mem.2]
  · exact S.scales.le_monomial
  · positivity [two_pos.trans_le hℓ.1]

/-- Let `J ≤ W⁴ log t₀ ≤ 2 J` and `ℓ = 2, 3`. Take fractions `(1 + ℓ g i) / ℓ ^ e i`, `e i ≠ 0`,
whose denominators lie between twice the house of the numerator and `e ^ (W³ J)`. With `1 / (t₀ ℓ)`
in front they form a far chain (`IsFarChain`): reduced fractions of house at most `1 / 2` with
bounded denominators, all multiples of `ℓ` and all but the first powers of `ℓ`. -/
theorem isFarChain_of_le_pow {ι : Type} {g : ι → 𝓞 F} {e : ι → ℕ} (e_pos : ∀ i, e i ≠ 0)
    (mem : ∀ i, (ℓ ^ e i : ℝ) ∈ Set.Icc (2 * house (1 + ℓ * g i : F)) (exp (S.W ^ 3 * S.J))) :
    S.IsFarChain (Option.elim' 1 (1 + ℓ * g ·)) (Option.elim' (t₀ * ℓ) (ℓ ^ e ·)) := by
  have ℓ_pos : 0 < ℓ := two_pos.trans_le hℓ.1
  -- The first fraction has the numerator `1`, of house `1`.
  have two_le : 2 ≤ t₀ * ℓ :=
    hℓ.1.trans (Nat.le_mul_of_pos_left ℓ (S.pos_of_le_mul_log log_mem.1))
  have first : HasDominantDenominator (1 : 𝓞 F) (t₀ * ℓ) :=
    { isCoprime := isCoprime_one_left
      pos := two_pos.trans_le two_le
      house_le := by simpa [house] using mod_cast two_le }
  have log_first : log (t₀ * ℓ : ℕ) ≤ S.W ^ 3 * S.J :=
    (log_mul_le hℓ log_mem).trans S.scales.le_monomial
  -- The other numerators are `1` modulo `ℓ`, so prime to the powers of `ℓ`.
  have other (i) : HasDominantDenominator (1 + ℓ * g i : 𝓞 F) (ℓ ^ e i) :=
    { isCoprime := by simpa using (isCoprime_one_left.add_mul_left_left (g i)).pow_right
      pos := pow_pos ℓ_pos _
      house_le := mod_cast (mem i).1 }
  have log_other (i) : log (ℓ ^ e i : ℕ) ≤ S.W ^ 3 * S.J :=
    (log_le_iff_le_exp (by positivity)).2 (mod_cast (mem i).2)
  exact
    { far := Option.rec first other
      log_le := Option.rec log_first log_other
      -- The base `ℓ` divides all denominators, and all but `t₀ ℓ` are powers of it.
      exists_base := ⟨ℓ, none, by simp [Option.forall, e_pos], by simp [Option.forall, pow_mem]⟩ }

/-- **A far chain that serves as centre.** Let `J ≤ W⁴ log t₀ ≤ 2 J`. For `ℓ = 2, 3` there are
reduced fractions `t i / q i` of house at most `1 / 2` whose denominators are at most `e ^ (W³ J)`,
are all multiples of `ℓ` and all but one powers of `ℓ` (`IsFarChain`). They include `1 / (t₀ ℓ)`,
the `1 / ℓ ^ 2 ^ j` and fractions `(1 + ℓ y) / ℓ ^ (a + 1)` for `y ∈ s`, so that the point `t / q`
can be the point of interpolation (`IsCentre`). The product of their denominators is `t₀` times a
power of `ℓ`. -/
theorem exists_isFarChain : ∃ (t : P.Variable → 𝓞 F) (q : P.Variable → ℕ) (M : ℕ),
    S.IsFarChain t q ∧ ∏ i, q i = t₀ * ℓ ^ M ∧ P.IsCentre t₀ ℓ fun i => t i / q i := by
  -- The bases `ℓ ^ 2 ^ j` are at most `e ^ (6 W² J)`.
  have base_mem (j) (hj : j ≤ S.squarings) :
      (ℓ ^ 2 ^ j : ℝ) ∈ Set.Icc 2 (exp (S.W ^ 3 * S.J)) := by
    refine ⟨mod_cast hℓ.1.trans (Nat.le_self_pow (by simp) ℓ), ?_⟩
    calc (ℓ ^ 2 ^ j : ℝ) ≤ exp (2 ^ j * ℓ) := by simpa using pow_le_exp_mul ℓ.cast_nonneg (2 ^ j)
      _ ≤ exp (2 * S.W ^ 2 * S.J * 3) := by grw [hℓ.2, Nat.cast_ofNat, S.le_squarings_iff.1 hj]
      _ ≤ exp (S.W ^ 3 * S.J) := exp_le_exp.2 S.scales.le_monomial
  -- For each integer `y` take the first power `ℓ ^ (a y + 1)` above `2 + 6 house y`, which bounds
  -- twice the house of `1 + ℓ y`. For `y ∈ s` this denominator is not too large.
  have near (y : 𝓞 F) : ∃ a : ℕ, 2 + 6 * house (y : F) ∈ Set.Ico (ℓ ^ a : ℝ) (ℓ ^ (a + 1)) :=
    exists_nat_pow_near (by linarith [house_nonneg (y : F)]) (Nat.one_lt_cast.2 hℓ.1)
  choose a a_le lt_a using near
  have member_mem (y) (hy : y ∈ P.s) :
      (ℓ ^ (a y + 1) : ℝ) ∈ Set.Icc (2 * house (1 + ℓ * y : F)) (exp (S.W ^ 3 * S.J)) := by
    constructor
    · calc 2 * house (1 + ℓ * y : F) ≤ 2 * (1 + 3 * house (y : F)) := by
            have nonneg := house_nonneg (y : F)
            grw [house_add_le, house_nat_mul, hℓ.2]
            simp [house]
        _ ≤ ℓ ^ (a y + 1) := by linarith [lt_a y]
    · have one_le : 1 ≤ exp (S.W ^ 2 * S.J) := one_le_exp (by positivity [S.J_pos])
      calc (ℓ ^ (a y + 1) : ℝ) ≤ (2 + 6 * exp (S.W ^ 2 * S.J)) * 3 := by
            grw [pow_succ, a_le, P.few.house_le y hy, hℓ.2, Nat.cast_ofNat]
        _ ≤ exp (S.W ^ 2 * S.J) * (23 + 1) := by linarith
        _ ≤ exp (S.W ^ 2 * S.J + 23) := by grw [add_one_le_exp, exp_add]
        _ ≤ exp (S.W ^ 3 * S.J) := exp_le_exp.2 S.scales.le_monomial
  -- The first coordinate is `1 / (t₀ ℓ)`. The others are `(1 + ℓ g i) / ℓ ^ e i`, where `g = 0` and
  -- `e = 2 ^ j` for a base, and `g = y` and `e = a y + 1` for a member `y` of `s`.
  let g : Iic S.squarings ⊕ P.s → 𝓞 F := Sum.elim 0 (↑)
  let e : Iic S.squarings ⊕ P.s → ℕ := Sum.elim (2 ^ ·.1) (a · + 1)
  let t : P.Variable → 𝓞 F := Option.elim' 1 (1 + ℓ * g ·)
  let q : P.Variable → ℕ := Option.elim' (t₀ * ℓ) (ℓ ^ e ·)
  have chain : S.IsFarChain t q := isFarChain_of_le_pow hℓ log_mem (by simp [e]) fun
    | .inl j => by simpa [g, e, house] using base_mem j (mem_Iic.1 j.2)
    | .inr y => member_mem y y.2
  have product := calc ∏ i, q i
    _ = t₀ * ℓ * ∏ i, ℓ ^ e i := Fintype.prod_option _
    _ = t₀ * ℓ ^ (1 + ∑ i, e i) := by rw [prod_pow_eq_pow_sum, pow_add, pow_one, mul_assoc]
  have centre : P.IsCentre t₀ ℓ fun i => t i / q i :=
    { first := ⟨none, by simp [t, q]⟩
      bases j le := ⟨some (.inl ⟨j, mem_Iic.2 le⟩), by simp [t, q, g, e]⟩
      member y hy := ⟨a y, a_le y, some (.inr ⟨y, hy⟩), by simp [t, q, g, e]⟩ }
  exact ⟨t, q, _, chain, product, centre⟩

variable {P} {ι : Type} {τ : ι → F} (h : P.IsCentre t₀ ℓ τ)
include h

omit log_mem in
/-- Let `R` have small interpolants with the factor `m` at the scales `L ≪ W ≪ J`, and let `x ∈ R`.
At the point `τ` (`IsCentre`) `m x` agrees to order `n` with a polynomial over `ℤ` of degree at most
`L⁴` with coefficients at most `e ^ J (e ^ J house x + e ^ (W² J))`: the move to `τ` costs a factor
`e ^ J`. -/
theorem IsCentre.hasInterpolant_mul {x} (hx : x ∈ R) : HasInterpolant n (S.L ^ 4) τ (P.m * x)
    (exp S.J * (exp S.J * house (x : F) + exp (S.W ^ 2 * S.J))) := by
  -- Each member `y ≠ 0` of `s` is linear in the coordinates `τ o = 1 / ℓ` and
  -- `τ i = (1 + ℓ y) / ℓ ^ (a + 1)`: it is `ℓ ^ a τ i - τ o`.
  obtain ⟨o, value_o⟩ := h.bases 0 zero_le
  have linear (y) (hy : y ∈ P.s) : ∃ φ : MvPolynomial ι ℤ, φ.totalDegree ≤ 1 ∧
      eval τ (φ.map (Int.castRingHom F)) = y ∧ length ι φ ≤ 9 * house (y : F) := by
    by_cases zero : (y : F) = 0
    · exact ⟨0, by simp [zero, house]⟩
    obtain ⟨a, le, i, value_i⟩ := h.member y hy
    refine ⟨C (ℓ ^ a : ℤ) * X i - X o, ?degree, ?value, ?length⟩
    case degree => exact ((isHomogeneous_C_mul_X ..).sub (isHomogeneous_X ..)).totalDegree_le
    case value =>
      simp [value_i, value_o, pow_succ]
      field [(two_pos.trans_le hℓ.1).ne']
    case length =>
      calc _ ≤ (ℓ ^ a + 1 : ℝ) := by
            grw [map_sub_le_add, C_mul_X_eq_monomial, X, length_monomial, length_monomial]
            simp
        _ ≤ 9 * house (y : F) := by linarith [le, one_le_house_of_isIntegral y.isIntegral_coe zero]
  -- Substitute these in the interpolant of `m x`, at the cost of a factor `9 ^ L⁴ ≤ e ^ J`.
  set B := exp S.J * house (x : F) + exp (S.W ^ 2 * S.J)
  have moved : HasInterpolant n (S.L ^ 4) τ (P.m * x) (B * 9 ^ S.L ^ 4) :=
    hasInterpolant_of_hasInterpolantIn (P.interpolates x hx) (by norm_num) linear
  have slack : (9 : ℝ) ^ S.L ^ 4 ≤ exp S.J :=
    calc _ ≤ exp (S.L ^ 4 * 9) := by grw [pow_le_exp_mul (by norm_num), Nat.cast_pow]
      _ ≤ exp S.J := exp_le_exp.2 S.scales.le_monomial
  have nonneg : 0 ≤ B := by positivity [house_nonneg (x : F)]
  exact moved.mono le_rfl (by grw [slack, mul_comm])

omit log_mem in
/-- At the centre (`IsCentre`) interpolants can be divided by a large number: there is a natural
number `E ≥ e ^ (W² J)` such that, if `E y` has an interpolant with coefficients at most `E B`,
then `y` has one with coefficients at most `B + 2 W`, of degree larger by at most `W`
(`AllowsDivision`). The scales are `L ≪ W ≪ J` (`HeightScales`). -/
theorem IsCentre.exists_exp_le_and_allowsDivision :
    ∃ E : ℕ, exp (S.W ^ 2 * S.J) ≤ E ∧ AllowsDivision n τ E S.W (2 * S.W) := by
  -- The top base `ℓ ^ 2 ^ k` has `2 ^ k > W² J`. Take for `E` its power `2 n`.
  set k := S.squarings
  have lt_pow : 2 * S.W ^ 2 * S.J < 2 ^ (k + 1) := not_le.1 (mt S.le_squarings_iff.2 (by omega))
  refine ⟨(ℓ ^ 2 ^ k) ^ (2 * n), ?large, fun d y B hy => ?divide⟩
  case large =>
    -- Use `ℓ² ≥ 4 > e`.
    calc exp (S.W ^ 2 * S.J) ≤ 2 ^ 2 ^ (k + 1) := exp_le_two_pow (by push_cast; linarith)
      _ = ((2 ^ 2 ^ k) ^ (2 * 1) : ℕ) := mod_cast pow_mul 2 (2 ^ k) 2
      _ ≤ ((ℓ ^ 2 ^ k) ^ (2 * n) : ℕ) := by grw [← hℓ.1, ← S.depth_pos.nat_succ_le]
  case divide =>
    -- Expand in a mixed radix with bases among `ℓ ^ 2 ^ k, …, ℓ², ℓ`, whose inverses are
    -- coordinates of the centre.
    have divided : HasInterpolant n (d + (k + 1) * (2 * n + n)) τ y (B + (k + ℓ ^ (2 * n))) :=
      allowsDivision_pow_two_pow hℓ.1 h.bases hy
    -- There are only `k ≤ 4 L²` squarings.
    have k_le : (k : ℝ) ≤ 4 * S.L ^ 2 := mod_cast S.squarings_le
    have k_bounded := S.scales.boundedBy_of_nonneg_of_le k_le
    have degree_le : (k + 1) * (2 * n + n) ≤ S.W := by
      rify
      exact S.scales.le_monomial
    refine divided.mono (by grw [degree_le]) (add_le_add_right ?_ B)
    calc (k + ℓ ^ (2 * n) : ℝ) ≤ k + ((3 : ℕ) ^ 2) ^ n := by grw [hℓ.2, pow_mul]
      _ ≤ k + S.W := by grw [S.pow_le_W S.scales.le_monomial]
      _ ≤ 2 * S.W := S.scales.le_monomial

/-- **Small interpolants of fractions.** Let `R` have small interpolants with the factor `m` at the
scales `L ≪ W ≪ U ≪ J` (`SmallInterpolants`). Let `J ≤ W⁴ log t₀ ≤ 2 J`, and let `x / t₀ ^ r` with
`x ∈ R` have house at most `e ^ J`. Then `m x / t₀ ^ (r + 3 W⁴)` agrees to order `n` at the point
`τ` (`IsCentre`) with a polynomial over `ℤ` with coefficients at most `U` and of total degree at
most `r + 4 W⁴`. The factor `t₀ ^ (3 W⁴) ≥ e ^ (3 J)` cancels `e ^ J` and the loss `e ^ (2 J)` in
`hasInterpolant_mul`. -/
theorem IsCentre.hasInterpolant_div {r : ℕ} {x} (hx : x ∈ R.logHouseBall (r * log t₀ + S.J)) :
    HasInterpolant n (r + 4 * S.W ^ 4) τ (P.m * (x / t₀ ^ r) / t₀ ^ (3 * S.W ^ 4)) S.U := by
  -- Take a number `E ≥ e ^ (W² J)` by which one can divide, and put `k = r + 3 W⁴`. For the
  -- fraction `y` in question, `N y` with `N = (t₀ ℓ) ^ k E` is `m` times the member `ℓ ^ k E x` of
  -- `R`.
  obtain ⟨E, le_E, divide⟩ := h.exists_exp_le_and_allowsDivision hℓ
  have pos := S.pos_of_le_mul_log log_mem.1
  have ℓ_pos : 0 < ℓ := two_pos.trans_le hℓ.1
  set y := P.m * (x / t₀ ^ r : F) / t₀ ^ (3 * S.W ^ 4)
  let k := r + 3 * S.W ^ 4
  let N := (t₀ * ℓ) ^ k * E
  have value_eq : (P.m * ((ℓ ^ k * E : ℕ) * x : 𝓞 F) : F) = N * y := by
    push_cast [y, N, k, mul_pow, pow_add]
    field [pos.ne']
  -- Interpolate it. Each of the three factors `e ^ J` in the bound is at most `t₀ ^ W⁴`.
  have exp_le : exp S.J ≤ t₀ ^ S.W ^ 4 :=
    le_pow_of_log_le (by positivity) (by simpa using log_mem.1)
  -- The first is in `house x ≤ t₀ ^ r e ^ J`, the others come from `hasInterpolant_mul`.
  have house_le : house ((ℓ ^ k * E : ℕ) * x : F) ≤ (ℓ ^ k * E * t₀ ^ (r + S.W ^ 4) : ℕ) := by
    grw [house_nat_mul, hx.2, exp_add, exp_nat_mul, exp_log (by positivity), exp_le]
    simp [pow_add]
  have start : HasInterpolant n (S.L ^ 4) τ (N * y) (N * 2) := by
    rw [← value_eq]
    refine (h.hasInterpolant_mul hℓ (mul_mem (natCast_mem ..) hx.1)).mono le_rfl ?_
    have pow_le : t₀ ^ S.W ^ 4 ≤ (t₀ * ℓ) ^ k :=
      pow_le_pow (Nat.le_mul_of_pos_right t₀ ℓ_pos) (mul_pos pos ℓ_pos) (by omega)
    calc exp S.J * (exp S.J * house ((ℓ ^ k * E : ℕ) * x : F) + exp (S.W ^ 2 * S.J))
        ≤ t₀ ^ S.W ^ 4 * (t₀ ^ S.W ^ 4 * (ℓ ^ k * E * t₀ ^ (r + S.W ^ 4) : ℕ) + E) := by
          grw [house_le, le_E, exp_le, exp_le]
      _ = N + (t₀ ^ S.W ^ 4 * E : ℕ) := by push_cast [N, k]; ring
      _ ≤ N * 2 := by grw [pow_le, mul_two]
  -- Division by `(t₀ ℓ) ^ k` has an error at most `E`. So one can go on to divide by `E`.
  have error_le := calc ((t₀ * ℓ : ℕ) : ℝ) ^ (2 * n)
    _ ≤ exp S.J ^ (2 * n) := by grw [le_exp_of_log_le (log_mul_le hℓ log_mem)]
    _ = exp (2 * n * S.J) := by simp [← exp_nat_mul]
    _ ≤ E := (exp_le_exp.2 S.scales.le_monomial).trans le_E
  have both : AllowsDivision n τ N (k + n + S.W) (1 + 2 * S.W) :=
    (allowsDivision_pow (hℓ.1.trans (Nat.le_mul_of_pos_left ℓ pos)) h.first).mul divide error_le
  have divided : HasInterpolant n (S.L ^ 4 + (k + n + S.W)) τ y (2 + (1 + 2 * S.W)) := both start
  -- Apart from `k = r + 3 W⁴` the degree is at most `W⁴`, and `3 + 2 W ≤ U`.
  have degree_le : S.L ^ 4 + n + S.W ≤ S.W ^ 4 := by
    rify
    exact S.scales.le_monomial
  exact divided.mono (by omega) S.scales.le_monomial

end SmallInterpolants

end DigitHeight.HeightScales
