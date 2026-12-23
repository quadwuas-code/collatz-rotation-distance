import Lib.Growth.Magnitudes
import Lib.NumberField.Prime.CoprimeIntegers
import Lib.NumberField.House.Ball
import New.WittVanishing.DigitHeight.DivisorPairing
import New.Model.Adelic.Main

/-!
# The setting and the orders of magnitude for heights of filtrations

This file fixes the setting of step 6(b) (Lift) and of the Liouville inequality in step 8.
`S : HeightScales F n` is a filtration cone over a number field `F`, so it carries the adelic model
of step 4 (which enters in `exists_heightScales`), with a number `n` of digits and the *scales*
`n ≪ L ≪ W ≪ U ≪ J ≤ e ^ L²`. The letters `W`, `U` are numbers here. Only the hierarchy
matters, and the exponents are crude.
* `J ≥ U ^ 4096` is the unit of heights and of logarithms of denominators; errors are `J / U ^ k`.
* `L` bounds `n`, `log [F : ℚ]` and `√(log J)`, and `W = L ^ (32 n)` exceeds constants like `4 ^ n`.
* `U = W ^ 16` bounds weights and lengths of tuples; small integers are at most `exp (U³)`.
* `Λ = U ^ 32 J`, the Lipschitz constant of the height `ht`, exceeds the norms of local terms.

The aim is the bound `ht η ≤ J / U ^ 24` for digit points `η` of small integers, whose norm is at
most `U²` (`HasNegligibleHeight`, `hasNegligibleHeight_point`). For such `η`, and `u` with
`log |N u| / [F : ℚ] ≤ U J`, the excess of the pairing of `w` and `η` at `u` is at most
`ht w + J / U ^ 11 ‖w‖` (`excess_le`, at the end). The section on automation can be skipped.
Imported by `OneMoreDigit`, `DigitUniformTuple` and `FiltrationLiouville.Main`.
-/

open NumberField Module ModP Finset ParabolicBundle CatZeroCone Discrete
open Real (exp log)
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

variable (F n) in
/-- The setting of the height bounds: a cone of ultralimits of real filtrations over `F`, with
heights and pairings (`FiltrationCone`), together with numbers `L`, `J` such that
`L ^ (2 ^ 21 n) ≤ J ≤ e ^ L²`. The cone and the numbers are bundled because the height `ht` depends
on both. The filtrations used depend on the lowest `n` digits of integers in base a large prime, and
heights are measured in units of `J`. -/
structure HeightScales extends FiltrationCone F where
  /-- A bound for `n`, `log [F : ℚ]` and `√(log J)`. -/
  L : ℕ
  /-- The unit for the sizes of integers and for heights. -/
  J : ℝ
  /-- There is at least one digit. -/
  depth_pos : 0 < n
  /-- The bound `L` is large against the number of digits. -/
  le_L : 1000 * n ≤ L
  /-- The number `L` bounds the logarithm of the degree of `F`. -/
  log_finrank_le : log (finrank ℚ F) ≤ L
  /-- The number `L²` bounds `log J`. -/
  J_le_exp : J ≤ exp (L ^ 2)
  /-- The unit is at least `U ^ 4096 = L ^ (2 ^ 21 n)`, in the notation below. -/
  le_J : L ^ (2 ^ 21 * n) ≤ J

/-- **Scales exist** for every large `J`. Let `n > 0` and `z ≥ 2 ^ 21 n`. If
`J ≥ (z (1 + log [F : ℚ])) ^ (2 ^ 21 n)`, then `J` is the unit of size of some `HeightScales` whose
bound `L` for logarithms is at least `z`. The cone comes from `AdelicModel.nonempty`. -/
theorem exists_heightScales {z : ℕ} {J : ℝ} (hn : 0 < n) (hz : 2 ^ 21 * n ≤ z)
    (hJ : (z * (1 + log (finrank ℚ F))) ^ (2 ^ 21 * n) ≤ J) :
    ∃ S : HeightScales F n, z ≤ S.L ∧ S.J = J := by
  -- Take for `L` the natural number with `L ^ N ≤ J < (L + 1) ^ N`, where `N = 2 ^ 21 n`.
  set N := 2 ^ 21 * n
  let L := N.nthRoot ⌊J⌋₊
  have le : L ^ N ≤ J := mod_cast
    (Nat.le_floor_iff (hJ.trans' (by positivity))).1 (Nat.pow_nthRoot_le (by omega))
  have lt : J < (L + 1) ^ N := mod_cast Nat.lt_of_floor_lt (Nat.lt_pow_nthRoot_add_one (by omega) _)
  have mul_lt : z * (1 + log (finrank ℚ F)) < L + 1 :=
    lt_of_pow_lt_pow_left₀ N (by positivity) (hJ.trans_lt lt)
  have z_le : z ≤ L := by
    grw [← one_le_one_add_log_finrank, mul_one] at mul_lt
    exact Nat.le_of_lt_succ (mod_cast mul_lt)
  have log_le : log (finrank ℚ F) ≤ L := by
    grw [← show 1 ≤ z by omega, Nat.cast_one] at mul_lt
    linarith
  have J_le := calc J
    _ ≤ exp L ^ N := by grw [lt, Real.add_one_le_exp]
    _ ≤ exp (L ^ 2) := by grw [← Real.exp_nat_mul, show N ≤ L from hz.trans z_le, sq]
  have ⟨A⟩ := AdelicModel.nonempty F
  exact ⟨⟨⟨A⟩, L, J, hn, by omega, log_le, J_le, le⟩, z_le, rfl⟩

namespace HeightScales

variable (S : HeightScales F n)

/-- The number `L ^ (32 n)`. It exceeds the constants that are exponential in `n` (`pow_le_W`), and
bounds degrees and numbers of terms of polynomials. -/
def W : ℕ := S.L ^ (32 * n)

/-- The number `W ^ 16`. Filtrations are built from at most `U` random integers, whose digits get
weights at most `U`. Powers of `U` bound their norms, and errors in heights have the form
`J / U ^ k`. -/
def U : ℕ := S.W ^ 16

/-- The number `J / U ^ 8`, the error allowed each time a height bound is passed from integer points
of `ℙ¹` to a fraction `t / Q` (`FractionHeight.OneStep`). Such errors add up over a few steps. -/
def θ : ℝ := S.J / S.U ^ 8

theorem L_pos : 0 < S.L := by lia [S.le_L, S.depth_pos]

theorem W_pos : 0 < S.W := pow_pos S.L_pos _

theorem U_pos : 0 < S.U := pow_pos S.W_pos _

/-- If `0 ≤ y ≤ L ^ 32`, then `y ^ n ≤ W`. -/
theorem pow_le_W {y : ℝ} (le : y ≤ S.L ^ 32) (nonneg : 0 ≤ y := by positivity) : y ^ n ≤ S.W := by
  grw [le, W, Nat.cast_pow, pow_mul]

/-! ### Automation

Inequalities between monomials in the scales are checked exponent by exponent. This section and all
instances below can be skipped. -/

/-- Three real variables for deciding inequalities between the scales mechanically (`Magnitudes`):
`L` and the ratios `W / L ^ 32`, `J / U ^ (64 · 64)`, with the lower bounds `1000, 1, 1`. The term
`S.scales.le_monomial` proves inequalities such as `1000 ≤ U`. -/
def scales : Magnitudes ![1000, 1, 1] where
  var := ![S.L, S.W / S.L ^ 32, S.J / (S.U ^ 64) ^ 64]
  le_var := by
    have L_pos := S.L_pos
    have U_pos := S.U_pos
    have le_W : (S.L : ℝ) ^ 32 ≤ S.W :=
      mod_cast Nat.pow_le_pow_right L_pos (Nat.le_mul_of_pos_right 32 S.depth_pos)
    have le_J : ((S.U : ℝ) ^ 64) ^ 64 ≤ S.J := by
      simp only [U, W, Nat.cast_pow, ← pow_mul]
      exact S.le_J.trans_eq' (congrArg _ (by ring))
    have le_L : 1000 ≤ S.L := by lia [S.le_L, S.depth_pos]
    simpa (disch := positivity) [Fin.forall_fin_succ, le_div_iff₀, le_W, le_J] using le_L

/-! Each scale is a monomial in the variables `L`, `y = W / L ^ 32`, `z = J / U ^ 4096` of `scales`.
`IsMonomial x c e` says that `x = c L ^ e₀ y ^ e₁ z ^ e₂`. -/

/-- The number `L` is the first variable. -/
instance : S.scales.IsMonomial S.L 1 (Pi.single 0 1) := S.scales.isMonomial_var 0

/-- A monomial that bounds `L / 1000` bounds `n`. -/
instance {c e} [S.scales.IsBoundedBy (S.L / 1000) c e] : S.scales.IsBoundedBy n c e :=
  S.scales.boundedBy_of_nonneg_of_le (x := S.L / 1000)
    ((le_div_iff₀' (by norm_num)).2 (mod_cast S.le_L))

/-- One has `W = L ^ 32 y`. -/
instance : S.scales.IsMonomial S.W 1 ![32, 1, 0] := S.scales.isMonomial_of_var_eq 1 (S.L ^ 32)

/-- One has `U = W ^ 16 = (L ^ 32 y) ^ 16`. -/
instance : S.scales.IsMonomial S.U 1 (16 • ![32, 1, 0]) := by
  simpa only [U, Nat.cast_pow, one_pow] using
    (inferInstance : S.scales.IsMonomial ((S.W : ℝ) ^ 16) _ _)

/-- One has `J = U ^ 4096 z = L ^ 2 ^ 21 y ^ 2 ^ 16 z`, as `32 · 16 · 4096 = 2 ^ 21` and
`16 · 4096 = 2 ^ 16`. -/
instance : S.scales.IsMonomial S.J 1 ![2 ^ 21, 2 ^ 16, 1] :=
  S.scales.isMonomial_of_var_eq 2 ((S.U ^ 64) ^ 64)

/-- The error `θ` is the monomial `J / U ^ 8`. -/
instance {c e} [h : S.scales.IsMonomial (S.J / S.U ^ 8) c e] : S.scales.IsMonomial S.θ c e := h

theorem J_pos : 0 < S.J := S.scales.pos_of_isMonomial

/-- A base `t₀` with `W⁴ log t₀ ≥ J` is not zero. -/
theorem pos_of_le_mul_log {t₀ : ℕ} (le : S.J ≤ S.W ^ 4 * log t₀) : 0 < t₀ :=
  t₀.pos_of_ne_zero fun zero => S.J_pos.not_ge (by simpa [zero] using le)

/-! ### The Lipschitz constant, and integers of prescribed size -/

/-- The Lipschitz constant `U ^ 32 J` of the height `ht`. It is far above the norms
`log |N u| / [F : ℚ] * ‖η‖ ≤ U J * U²` of the local terms in use, so that lattices can be moved. -/
def Λ : ℝ≥0 := ⟨S.U ^ 32 * S.J, by positivity [S.J_pos]⟩

/-- The Lipschitz constant `Λ` is the monomial `U ^ 32 J`. -/
instance {c e} [h : S.scales.IsMonomial (S.U ^ 32 * S.J) c e] : S.scales.IsMonomial S.Λ c e := h

/-- The square of `J` is at most `e ^ y` for `y ≥ 2 L²`. -/
theorem sq_le_exp {y : ℝ} (le : 2 * S.L ^ 2 ≤ y) : S.J ^ 2 ≤ exp y := by
  have J_pos := S.J_pos
  grw [S.J_le_exp, ← Real.exp_nat_mul, ← le, Nat.cast_two]

/-- **A natural number of given size that is prime to `M`.** Let `W ≪ J` be the scales of `S`, and
let the integer `M ≠ 0` have house at most `e ^ J²`. Some `t₀ ∈ ℕ` is prime to `M` and has
`J ≤ W⁴ log t₀ ≤ 2 J`. Its powers are the denominators in `OneDenominator.Main`. -/
theorem exists_isCoprime_mul_log_mem_Icc {M : 𝓞 F} (hM : M ≠ 0)
    (le : house (M : F) ≤ exp (S.J ^ 2)) :
    ∃ t₀ : ℕ, IsCoprime (t₀ : 𝓞 F) M ∧ S.W ^ 4 * log t₀ ∈ Set.Icc S.J (2 * S.J) := by
  -- Take `t₀` in `(x, x²]`, where `x = e ^ (J / W⁴) ≥ e ^ L e ^ (2 L²) ≥ [F : ℚ] J²`.
  have large := calc 100
    _ ≤ S.J ^ 2 := S.scales.le_monomial
    _ ≤ exp (S.J / S.W ^ 4) := S.sq_le_exp S.scales.le_monomial
  have small := calc finrank ℚ F * log (exp (S.J ^ 2))
    _ ≤ exp S.L * exp (2 * S.L ^ 2) := by
        grw [Real.log_exp, Real.le_exp_of_log_le S.log_finrank_le, S.sq_le_exp le_rfl]
    _ ≤ exp (S.J / S.W ^ 4) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        exact S.scales.le_monomial
  obtain ⟨t₀, coprime, lower, upper⟩ := exists_isCoprime_mem_Ioc hM le large small
  have W_pos : (0 : ℝ) < S.W ^ 4 := S.scales.pos_of_isMonomial
  refine ⟨t₀, coprime, ?_, ?_⟩
  · grw [← lower, Real.log_exp, mul_div_cancel₀ _ W_pos.ne']
  · grw [upper, Real.log_pow, Real.log_exp, mul_left_comm, mul_div_cancel₀ _ W_pos.ne',
      Nat.cast_two]
    linarith

/-! ### The height -/

/-- The height of a point `x` of the cone: the infimum of `c + Λ d(ξ, x)`, with `Λ = U ^ 32 J` and
`d` the distance of the cone, over the pairs `(ξ, c)` in `heightWitnesses`. There `ξ` is the limit
of `w k / k!` for filtrations `w k` with finitely many definable steps, and almost all `w k` have
Arakelov height (`AdelicModel.height`) at most `c (k!)²`. The height is nonnegative,
`Λ`-Lipschitz, and subadditive for the sum `∔`, for `⊔` and for `⊓`. -/
abbrev ht (x : S.toFiltrationCone) : ℝ := FiltrationCone.lipschitzHeight S.Λ x

variable {S} {w η : S.toFiltrationCone} {u : 𝓞 F}

variable (η) in
/-- The point `η` has *negligible height*: its height is far below the unit `J`, and it is short.
Such points play the constants of a function field, which have height zero. The example is a digit
point of small integers (`hasNegligibleHeight_point`). -/
structure HasNegligibleHeight : Prop where
  ht_le : S.ht η ≤ S.J / S.U ^ 24
  norm_le : ‖η‖ ≤ S.U ^ 2

open FiltrationCone in
/-- **General position.** Let `η` have height at most `J / U ^ 24` and norm at most `U²`, and let
`ν = log |N u| / [F : ℚ] ≤ U J`. Then for all `w` the pairing of `w` and `η` at the primes dividing
`u` less `ν ⟪w, η⟫` (the *excess*) is at most the height of `w` plus `J / U ^ 11 ‖w‖`, as
`√(2 (U J) (J / U ^ 24)) ≤ J / U ^ 11`. The height of `w` may be taken with any Lipschitz constant
that is at least `U⁴ J`. -/
theorem HasNegligibleHeight.excess_le (low : HasNegligibleHeight η)
    (hu : normalizedLogAbsNorm (u : F) ≤ S.U * S.J) {Λ : ℝ≥0} (hΛ : S.U ^ 4 * S.J ≤ Λ) :
    (S.divisorPairing u).excess w η ≤ lipschitzHeight Λ w + S.J / S.U ^ 11 * ‖w‖ := by
  have J_pos := S.J_pos
  -- Use the Lipschitz constant `M = U⁴ J`, which is below those of both heights.
  let M : ℝ≥0 := ⟨S.U ^ 4 * S.J, by positivity⟩
  have lipschitz : 2 * (normalizedLogAbsNorm (u : F) * ‖η‖) ≤ M := by
    have nonneg := norm_nonneg η
    grw [hu, low.norm_le]
    exact S.scales.le_monomial (y := S.U ^ 4 * S.J)
  have root : √(normalizedLogAbsNorm (u : F) * (2 * lipschitzHeight M η)) ≤ S.J / S.U ^ 11 := by
    have nonneg : 0 ≤ lipschitzHeight M η := lipschitzHeight_nonneg
    rw [Real.sqrt_le_left (by positivity)]
    grw [hu, (lipschitzHeight_mono (S.scales.le_monomial (y := S.Λ))).trans low.ht_le]
    exact S.scales.le_monomial
  grw [excess_le_add_sqrt lipschitz, lipschitzHeight_mono (Λ := M) hΛ,
    mul_le_mul_of_nonneg_left root (norm_nonneg w), mul_comm]

end HeightScales

end DigitHeight
