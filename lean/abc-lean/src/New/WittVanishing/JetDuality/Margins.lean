import New.Foundations.Filtration.Events
import New.WittVanishing.JetDuality.Defs

/-!
# The constants of jet duality

This file fixes the constants of jet duality (`WittVanishing.JetDuality`), which compares digit
filtrations modulo a prime `p` with polynomials in Witt coordinates. Take Witt vectors of length `n`
indexed by `ι`, with `b` blocks. `Margins` chooses three natural numbers: a large ratio `ρ` and an
error `Δ₀`, both small against `p`, and then any exponent `a ≥ n`. They give the following.

| constant | value | in the unit `Δ` | role |
|---|---|---|---|
| `Δ` | `p ^ a Δ₀` | `1` | error of one translation; `10 b Δ` bounds the error of all blocks |
| `σ` | `ρ Δ` | `ρ` | standard deviation of one digit, the scale of `DistributionFiltrations` |
| `N` | `σ / 2 ^ 30` | `ρ / 2 ^ 30` | bound for the degrees of polynomials |

They are in the order `p ^ a ≪ Δ < 10 b Δ ≪ N < σ ≪ R = p ^ (a + 1)`; rounding costs `p ^ a`, and
levels end at `R`. All these numbers are proportional to `p ^ a`, so `a` serves to make the unit `Δ`
of orders and degrees as large as one likes (`exists_corner_eventually_jetDuality`). The probability
`v = ρ ^ (-10 b)` (`relLowerBound`) gives the bound `v / (8 ρ)` in `JetDuality.le_relVal`. The
numerals are crude.

Read a filtration `y` as a random variable, its steps as the events `{y ≥ c}`, and dimension as
probability. Values beyond `R / 2` have a probability of at most `v` (`val_iSup_step_le`), while
`JetDuality.Cell` finds a region of values, a *cell*, of probability at least `2 v`. So
the last level can be neglected.
-/

open MetricLattice WittJet
open scoped NNReal

noncomputable section

namespace LocalComparison

/-- The three numbers that fix all constants of jet duality (`WittVanishing.JetDuality`) at the
prime `p`, in the order in which they are chosen: a ratio `ρ`, an error `Δ₀` and an exponent `a`.
The Witt vectors have length `n` and are indexed by `ι`; `b` is the number of their coordinates
`WittIndex ι n`, or *blocks*. Read as a random variable, the filtration by one digit has the
standard deviation `ρ Δ₀`, and it is then multiplied by `p ^ a`. Its values correspond to orders and
degrees of polynomials, up to multiples of the error `Δ = p ^ a Δ₀`. The inequalities leave wide
margins between the scales `b n`, `ρ` and `p`. -/
structure Margins (p : ℕ) (ι : Type) [Fintype ι] (n : ℕ) where
  /-- There is at least one block. -/
  nonempty : Nonempty (WittIndex ι n)
  /-- The error ratio: errors are measured against `σ = ρ Δ`. It is also the number of independent
  residues among which `JetDuality.Cell` chooses the blocks. -/
  ρ : ℕ
  /-- For sums of `ρ` independent digits, Chebyshev's bound `16 · 2 ^ 60 b n / ρ` for large
  values is below `2 ^ (-46)`, the lower bound for the probability that one digit is below `-8 N`
  (`chebyshev_add_unionBound_lt`). -/
  mul_le_ρ : 2 ^ 113 * (Fintype.card (WittIndex ι n) * n) ≤ ρ
  /-- The error `Δ` before it is multiplied by `p ^ a`. -/
  Δ₀ : ℕ
  /-- A translation operator is estimated as a product of six operators, each with a rounding error
  of at most `2 n p ^ a` (`translation_div_mem`). -/
  le_Δ₀ : 12 * n ≤ Δ₀
  /-- The deviation `ρ Δ₀` is so small against `p` that values beyond `p / 2` have a probability of
  at most `v = ρ ^ (-10 b)` (`val_iSup_step_le`). -/
  le_p : ρ ^ (10 * Fintype.card (WittIndex ι n)) * (ρ * Δ₀) ≤ p
  /-- The exponent of the scale: the filtrations are multiplied by `p ^ a` before they are rounded
  to integer levels. -/
  a : ℕ
  /-- The Witt vectors act through gradings whose degrees are multiples of `p ^ n`
  (`IsTeichmullerAction`), and the gradings used have the factor `p ^ a`. -/
  n_le : n ≤ a

/-- The *grid value* `(2 i - ρ²) / 2 ^ 30`. In the unit `Δ` (`Margins`) the degree scale `N` is
`ρ / 2 ^ 30`, so for `0 ≤ i < ρ²` these are the left ends of the `ρ²` parts, of length `2 / 2 ^ 30`,
of `[-ρ N, ρ N)`. They are the candidates for the *corner*, the base values `A β`, `B β` for each
block `β` from which orders and weights are counted (`DistributionFiltrations`). There are finitely
many, so the pigeonhole principle picks a likely one (`JetDuality.Cell`), and one corner serves many
primes. -/
def gridValue (ρ i : ℕ) : ℝ := (2 * i - ρ ^ 2) / 2 ^ 30

theorem abs_gridValue_le {ρ i : ℕ} (le : i ≤ ρ ^ 2) : |gridValue ρ i| ≤ ρ ^ 2 / 2 ^ 30 := by
  rify at le
  rw [gridValue, abs_le]
  constructor <;> linarith [i.cast_nonneg (α := ℝ)]

namespace Margins

variable {p n : ℕ} {ι : Type} [Fintype ι] (S : Margins p ι n)

local notation "b" => Fintype.card (WittIndex ι n)

/-- The error `Δ = p ^ a Δ₀`: a translation operator (`DistributionModel.translation`) raises orders
by at most `Δ` more than it should. It is also the unit of degrees in `JetDuality`. It is a multiple
of `p ^ a`, as one can integrate by parts to such orders (`exists_isPairingMeasure`). -/
def Δ : ℕ := p ^ S.a * S.Δ₀

/-- The standard deviation (the norm) `σ = ρ Δ` of the scaled filtration of one digit. -/
def σ : ℝ≥0 := S.ρ * S.Δ

/-- The degree scale `N = σ / 2 ^ 30`: jet duality sees the polynomials of degree at most
`N - 10 b Δ`. The factor is chosen so that one digit is below `-8 N = -σ / 2 ^ 27` with
probability at least `2 ^ (-46)` (`HasStandardDigit`), which the choice of a cell needs. -/
def N : ℝ := S.σ / 2 ^ 30

/-- The number `v = ρ ^ (-10 b)`, the lower bound for relative dimensions (`relVal`) in the choice
of the corner. A cell is one of at most `ρ ^ (6 b)` choices (one of `ρ` residues and one of `ρ²`
grid values for each of `2 b` variables), and `ρ ^ (6 b) v` is still small. It also bounds from
above the event that is neglected (`val_iSup_step_le`). -/
def relLowerBound : ℝ := (S.ρ ^ (10 * b))⁻¹

theorem coe_σ : (S.σ : ℝ) = S.ρ * S.Δ := rfl

theorem pow_dvd_Δ : p ^ S.a ∣ S.Δ := dvd_mul_right ..

theorem σ_eq : S.σ = p ^ S.a * (S.ρ * S.Δ₀ : ℕ) := by simp [σ, Δ, mul_left_comm]

include S

theorem n_pos : 0 < n := S.nonempty.elim (·.2.pos)

theorem one_le_b : (1 : ℝ) ≤ b := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 S.nonempty)

theorem one_le_n : (1 : ℝ) ≤ n := Nat.one_le_cast.2 S.n_pos

theorem mul_mul_le_ρ : 2 ^ 58 * (b * n : ℝ) ≤ S.ρ := mod_cast
  S.mul_le_ρ.trans' (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos (by omega)))

theorem le_ρ : (2 ^ 58 : ℝ) ≤ S.ρ := by nlinarith [S.mul_mul_le_ρ, S.one_le_n, S.one_le_b]

theorem relLowerBound_pos : 0 < S.relLowerBound := inv_pos.2 (by positivity [S.le_ρ])

theorem mul_relLowerBound_le : S.ρ * S.relLowerBound ≤ 1 :=
  have := S.nonempty
  mul_inv_le_one_of_le₀ (mod_cast Nat.le_self_pow (by positivity) _) (by positivity)

/-- The deviation is small against the last level: `σ ≤ v p ^ (a + 1)`. -/
theorem σ_le : S.σ ≤ S.relLowerBound * p ^ (S.a + 1) := by
  rw [relLowerBound, le_inv_mul_iff₀ (by positivity [S.le_ρ]), σ_eq]
  norm_cast
  grw [mul_left_comm, S.le_p, pow_succ]

/-- The unit `Δ` grows with the exponent `a`. -/
theorem a_le_Δ (hp : 1 < p) : S.a ≤ S.Δ :=
  (Nat.lt_pow_self hp).le.trans (Nat.le_mul_of_pos_right _ (by lia [S.le_Δ₀, S.n_pos]))

/-- In absolute values the grid of corners lies in `[-ρ N, ρ N]`. -/
theorem abs_gridValue_mul_le {i : ℕ} (le : i ≤ S.ρ ^ 2) :
    |gridValue S.ρ i * S.Δ| ≤ S.ρ * S.N := by
  grw [abs_mul, abs_gridValue_le le, Nat.abs_cast, N, coe_σ]
  exact le_of_eq (by ring)

variable [NeZero p]

/-- The error `Δ`, the unit of errors in orders and degrees, is positive. -/
theorem Δ_pos : (0 : ℝ) < S.Δ := by
  grw [Δ, ← S.le_Δ₀]
  positivity [S.n_pos, NeZero.pos p]

theorem one_le_Δ : (1 : ℝ) ≤ S.Δ := Nat.one_le_cast.2 (Nat.cast_pos.1 S.Δ_pos)

theorem Δ_le_mul : (S.Δ : ℝ) ≤ b * S.Δ := le_mul_of_one_le_left S.Δ_pos.le S.one_le_b

/-- Errors of `Δ` in the blocks of a set `s` add up to at most `b Δ`. -/
theorem card_mul_le (s : Finset (WittIndex ι n)) : (s.card * S.Δ : ℝ) ≤ b * S.Δ :=
  mul_le_mul_of_nonneg_right (mod_cast s.card_le_univ) S.Δ_pos.le

theorem σ_pos : (0 : ℝ) < S.σ := S.coe_σ ▸ mul_pos (by linarith [S.le_ρ]) S.Δ_pos

theorem σ_ne_zero : S.σ ≠ 0 := NNReal.coe_ne_zero.1 S.σ_pos.ne'

theorem N_pos : 0 < S.N := div_pos S.σ_pos (by positivity)

theorem Δ_le_N : S.Δ ≤ S.N := by
  rw [N, coe_σ]
  nlinarith [S.le_ρ, S.Δ_pos]

/-- The grid of corners ends far below the last level, as `ρ σ ≤ ρ v p ^ (a + 1)` and `ρ v ≤ 1`. -/
theorem mul_add_le_pow_div_two : S.ρ * S.N + S.N ≤ p ^ (S.a + 1) / 2 :=
  calc S.ρ * S.N + S.N
    _ ≤ S.ρ * S.σ / 2 := by
        rw [N]
        nlinarith [S.le_ρ, S.σ_pos]
    _ ≤ p ^ (S.a + 1) / 2 := by grw [S.σ_le, ← mul_assoc, S.mul_relLowerBound_le, one_mul]

/-- **Very large values are rare.** For filtrations `y β` of the `b` blocks with
`‖y β‖ ^ 2 ≤ n σ ^ 2`, as for `n` digits, the span of the steps `{y β ≥ p ^ (a + 1) / 2}` has
dimension at most `v = ρ ^ (-10 b)`, by Chebyshev's inequality. -/
theorem val_iSup_step_le {L : Type*} [CompleteMetricLattice L]
    {y : WittIndex ι n → RealFiltration L}
    (short : ∀ β, ‖y β‖ ^ 2 ≤ n * S.σ ^ 2) :
    val (⨆ β, (y β).step (p ^ (S.a + 1) / 2)) ≤ S.relLowerBound := by
  have σ_pos := S.σ_pos
  have v_pos := S.relLowerBound_pos
  have p_pos := NeZero.pos p
  set v := S.relLowerBound
  have mul_le : 4 * (b * n : ℝ) ≤ S.ρ := by linarith [S.mul_mul_le_ρ, S.le_ρ]
  calc _ ≤ (∑ β, ‖y β‖ ^ 2) / (p ^ (S.a + 1) / 2) ^ 2 :=
        RealFiltration.val_iSup_step_le (by positivity)
    _ ≤ b * (n * (v * p ^ (S.a + 1)) ^ 2) / (p ^ (S.a + 1) / 2) ^ 2 := by
        grw [short, S.σ_le, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    _ = 4 * (b * n) * v * v := by field
    _ ≤ S.ρ * v * v := by grw [mul_le]
    _ ≤ v := by grw [S.mul_relLowerBound_le, one_mul]

end Margins

end LocalComparison

