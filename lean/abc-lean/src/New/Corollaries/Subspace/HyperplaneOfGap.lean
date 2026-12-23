import Lib.Approximation.Compound
import Lib.Approximation.ShortestVector
import New.Corollaries.Subspace.BoxInequality

/-!
# The subspace theorem for a box: a gap in the lengths gives a hyperplane

This file deduces from the key inequality (`BoxInequality`) the geometric core of the subspace
theorem (`Subspace.Main`). Let `F` be a number field. Take a box in `F ^ n` (`AdelicBox`) with `q`
*frames*, each of `n` independent linear forms of height at most `η`, where `η ≥ 1`, and with log
volume at most a large number `V`. Main result (`AdelicBox.exists_hyperplane`): a vector that is
shorter than the average member of a Minkowski basis, by a fixed share of `V`, lies on a hyperplane
of height at most `4 ^ n (n + 1) ^ 2 η`.

A member of a Minkowski basis that is shorter than the others by a fixed share of `V` has small
height by the key inequality, hence bounded height (`absLogHeight_le_of_gap`). Between the given
vector and the average member there is a gap in the lengths. The `p` members below the gap span a
proper subspace that contains the vector, and their wedge is such a shortest member in Mahler's
compound box. The number `Λ` bounds the data of a box, and the *error* `ε`, a multiple of `Λ`,
bounds the loss in Minkowski's theorem; it is not Schmidt's exponent.
-/

open NumberField Module Matrix Real Set WittVanishing Size

namespace Subspace

variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι] [Fintype φ] {X : ℕ} {Λ η V γ : ℝ}

local notation "n" => Fintype.card ι
local notation "q" => Fintype.card φ
local notation "d" => finrank ℚ F

/-- Beyond the threshold of the key inequality the error `ε` is at most the share `1 / X` of `V`,
even when it is counted `1 + q` times. -/
theorem add_mul_le_div {N : ℕ} {ε : ℝ} (two_le : 2 ≤ N) (eight_le : 8 ≤ X) (hε : 0 ≤ ε)
    (large : heightThreshold N (q + d) X q * ε ≤ V) : ε + q * ε ≤ V / X := by
  -- The threshold is at least `(q + d) X`, and `d ≥ 1`.
  have threshold : (q + 1) * X ≤ heightThreshold N (q + d) X q :=
    calc _ ≤ (q + d) * X * (64 * (N + (q + d))) := by
          grw [← Nat.le_mul_of_pos_right _ (by positivity), ← Nat.succ_le_of_lt finrank_pos]
      _ ≤ _ := mul_le_heightThreshold two_le eight_le ..
  rw [le_div_iff₀ (by positivity)]
  calc _ = ((q + 1) * X : ℕ) * ε := by push_cast; ring
    _ ≤ V := by grw [threshold, large]

namespace AdelicBox

section Shortest

variable [DecidableEq ι] {B : AdelicBox F ι φ Λ} {Y : Matrix ι ι F} {t : ι → ℝ}

local notation "ε" => error B

variable (B) in
/-- A box as an `ApproximateRootBox`, the input of the key inequality (`height_col_le_of_gap`).
There the forms may involve an algebraic number: their matrix is `A + β E`, with `β` near a root of
a polynomial `g`. Here all coefficients lie in `F`, so `E = 0`, and we take `g = X` with its root `β
= 0`. -/
noncomputable abbrev toApproximateRootBox : ApproximateRootBox F ι φ Λ where
  toAdelicBox := B
  E := 0
  g := .X
  β := 0
  irreducible := by simpa using Polynomial.irreducible_X
  det_eq _ _ _ σ _ := by simp [σ.map_det]
  E_mem _ _ _ := Subring.zero_mem_logHouseBall _
  coeff_mem _ := by
    simp [Polynomial.coeff_X, ite_mem, Subring.zero_mem_logHouseBall,
      Subring.one_mem_logHouseBall _ B.bound_nonneg]
  abs_le _ := by simp [exp_nonneg]

omit [Fintype φ] in
/-- Log lengths in a box are log lengths in its `ApproximateRootBox`: the errors `g(β) E` vanish. -/
theorem IsShort.toApproximateRootBox (short : B.IsShort t Y) :
    B.toApproximateRootBox.IsShort t Y := by
  intro w error i a
  cases error with
  | false =>
    -- As `E = 0`, the forms `A + β E` are the forms `A` of the box.
    simpa [ApproximateRootBox.forms] using! short a w i
  | true =>
    -- The errors `g(β) E` are zero, and the bound is an exponential.
    simp [ApproximateRootBox.forms, exp_nonneg]

/-! ### Large gaps

The key inequality is used with the margin `1 / X`, `X ≥ 8`, and as for `q + d` frames, where
`d = [F : ℚ]`. The bound `V` for the log volume is *large* if `V / ε` is at least the threshold of
the key inequality for these parameters. The class `HasSmallInterpolants F` is no restriction: every
number field has an instance. -/

variable (volume_le : logSize B.side ≤ V) (basis : B.IsMinkowskiBasis Y t)
include volume_le basis

/-- The log lengths of a Minkowski basis are at most `2 n V` in absolute value, if `ε ≤ V`. So
`2 n V` serves as the scale `J` of the key inequality. -/
theorem abs_logLength_le (le_V : ε ≤ V) (a : ι) : |t a| ≤ 2 * n * V := by
  -- The numbers `2 V + t b` bound heights, so they are not negative. Their sum is at most
  -- about `2 n V`.
  have lower (b) : -(2 * V) ≤ t b := by
    have height : absLogHeight (Y.col b) ≤ logSize B.side + ε + t b :=
      (height_le (basis.short b)).1
        fun eq ↦ basis.det_ne (det_eq_zero_of_column_eq_zero b (congrFun eq))
    linarith [absLogHeight_nonneg (Y.col b)]
  have le_sum : t a + 2 * V ≤ ∑ b, t b + n * (2 * V) :=
    Finset.add_le_sum_add_card_mul (fun b _ ↦ lower b) (Finset.mem_univ a)
  have one_le : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos_iff.2 ⟨a⟩
  exact abs_le.2 ⟨by nlinarith [lower a, B.error_pos],
    by linarith [basis.sum_le, B.error_pos, B.logSize_nonneg]⟩

variable [HasSmallInterpolants F] {j : ι} (eight_le : 8 ≤ X)
  (large : heightThreshold (Fintype.card ι) (Fintype.card φ + finrank ℚ F) X
    (Fintype.card φ) * B.error ≤ V)
  (gap : ∀ i ≠ j, t j + 10 * Fintype.card ι ^ 2 * (V / X) ≤ t i)
include eight_le large gap

/-- **The shortest member below a large gap has small height.** Take a Minkowski basis `Y` of a box
with `q` frames and log volume at most `V`. Let `X ≥ 8`, and let `V` be large (`large`). If the log
length `t j` is below the other `t i` by `10 n² V / X` (`gap`), then the column `j` of `Y` has
height at most `2 n V / ((q + 1) X)`. -/
theorem mul_absLogHeight_le_of_gap [Nontrivial ι] (ε_le : ε ≤ V / X) :
    (q + 1) * absLogHeight (Y.col j) ≤ 2 * n * (V / X) := by
  -- Apply the key inequality with the scale `J = 2 n V`, which bounds the lengths and the heights.
  have two_le : (2 : ℝ) ≤ n := mod_cast Fintype.one_lt_card
  have V_nonneg : 0 ≤ V := B.logSize_nonneg.trans volume_le
  have le_V : ε ≤ V := ε_le.trans (div_le_self V_nonneg (mod_cast by lia))
  set J := 2 * n * V with hJ
  have le_J : V ≤ J := le_mul_of_one_le_left V_nonneg (by linarith)
  have t_le (a) : |t a| ≤ J := abs_logLength_le volume_le basis le_V a
  have Y_le (l a) : absLogHeight₁ (Y l a) ≤ 8 * J :=
    have fits : B.Fits (·.arch * J) (Y.col a) := fun w i ↦
      (basis.short a w i).trans (by bound [le_of_abs_le (t_le a)])
    calc _ ≤ affineAbsLogHeight (Y.col a) := absLogHeight₁_le_affineAbsLogHeight (Y.col a) l
      _ ≤ logSize B.side + ε + J := (height_le fits).2 (by positivity)
      _ ≤ 8 * J := by linarith
  -- The scale is past the threshold, as already `V` is.
  have threshold : heightThreshold n (q + d) X q * Λ ≤ J := by grw [B.le_error, large, le_J]
  -- The key inequality asks that `X + 1` times the gap, less the error, be a little over `2 n J`,
  -- which is `4 n² V`. The error takes a tenth of the gap at most, and `9 n² V` is left.
  have le_sq : V / X ≤ n ^ 2 * (V / X) := le_mul_of_one_le_left (by positivity) (by nlinarith)
  have volume := calc (2 * n + 1 / 8) * J
    _ ≤ 9 / 2 * n * J := by gcongr; linarith
    _ = X * (9 * n ^ 2 * (V / X)) := by rw [hJ]; field
    _ ≤ (X + 1) * (10 * n ^ 2 * (V / X) - logSize B.side - ∑ a, t a) := by
        gcongr <;> linarith [basis.sum_le]
  -- As `g = X` has degree one, the number `q + d` bounds both `q deg g` and the degree of `F`. The
  -- root `β = 0` has height zero.
  have frames_le : q * B.toApproximateRootBox.g.natDegree ≤ q + d := by simp
  have β_le (c) : absLogHeight₁ (B.toApproximateRootBox.β c) ≤ 8 * J := by simpa using by positivity
  have side_le : logSize B.side ≤ 2 * J := by linarith
  have key : (q + d : ℕ) * X * absLogHeight (Y.col j) ≤ J :=
    B.toApproximateRootBox.height_col_le_of_gap frames_le basis.det_ne β_le Y_le
      basis.short.toApproximateRootBox (hd := le_add_self) eight_le t_le (hγ := by positivity) gap
      threshold side_le volume
  -- Divide by `X`, and use `d ≥ 1`.
  calc _ ≤ (q + d : ℕ) * absLogHeight (Y.col j) := by
        grw [← Nat.succ_le_of_lt finrank_pos, Nat.cast_succ]
        exact absLogHeight_nonneg _
    _ ≤ J / X := (le_div_iff₀ (by positivity)).2 (by linarith)
    _ = 2 * n * (V / X) := mul_div_assoc ..

/-- **The shortest member below a large gap has bounded height.** Under the same hypotheses the
member `j` has height at most `n² η`, where `η ≥ 1` bounds the heights of the forms. This bound
does not involve the sides of the box. -/
theorem absLogHeight_le_of_gap (hη : 1 ≤ η)
    (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) : absLogHeight (Y.col j) ≤ n ^ 2 * η := by
  -- By `absLogHeight_le_of_lt` it is enough that the gap exceed the error and the height, counted
  -- `(q + 1) n` times. In units of `V / X`, the error `(q + 1) ε` is at most `1` and the height
  -- `(q + 1) h` at most `2 n`.
  refine absLogHeight_le_of_lt hη forms_le basis fun i ne ↦ ?_
  have : Nontrivial ι := ⟨i, j, ne⟩
  have two_le : (2 : ℝ) ≤ n := mod_cast Fintype.one_lt_card
  have ε_pos := B.error_pos
  have add_le : ε + q * ε ≤ V / X := add_mul_le_div Fintype.one_lt_card eight_le ε_pos.le large
  have ε_le : ε ≤ V / X := le_of_add_le_of_nonneg_left add_le (by positivity)
  have small : (q + 1) * absLogHeight (Y.col j) ≤ 2 * n * (V / X) :=
    mul_absLogHeight_le_of_gap volume_le basis eight_le large gap ε_le
  have coeff_lt : (2 + n + 2 * n ^ 2 : ℝ) < 10 * n ^ 2 := by nlinarith only [two_le]
  calc _ = t j + (2 * ε + n * (ε + q * ε + (q + 1) * absLogHeight (Y.col j))) := by ring
    _ ≤ t j + (2 * (V / X) + n * (V / X + 2 * n * (V / X))) := by
        grw [small, add_le, ε_le]
    _ = t j + (2 + n + 2 * n ^ 2) * (V / X) := by ring
    _ < t j + 10 * n ^ 2 * (V / X) := by gcongr; exact ε_pos.trans_le ε_le
    _ ≤ t i := gap i ne

end Shortest

/-! ### Exterior powers -/

variable [LinearOrder ι] {B : AdelicBox F ι φ Λ} {Y : Matrix ι ι F} {t : ι → ℝ} {p : ℕ}

local notation "ε" => error B
local notation "N" => Fintype.card (powersetCard ι p)

/-- The error of the compound box, which has `N` variables, is `(N + 1) ^ 2 ε`. -/
theorem error_compound : (B.compound p).error = (N + 1) ^ 2 * ε := by
  unfold error
  ring

omit [Fintype φ] in
/-- The log volume of a compound box is at most `2 ^ n` times that of the box. -/
theorem logSize_compound_le : logSize (B.compound p).side ≤ 2 ^ n * logSize B.side := by
  have nonneg := B.logSize_nonneg
  grw [B.logSize_compound, powersetCard.sum_sum_le le_rfl nonneg, powersetCard.card_le_two_pow,
    Nat.cast_pow, Nat.cast_two]

/-- The wedges of `p` members of a Minkowski basis are a Minkowski basis of the compound box. -/
theorem IsMinkowskiBasis.compound (basis : B.IsMinkowskiBasis Y t) (hp : p ≤ n) :
    (B.compound p).IsMinkowskiBasis (Y.compound p)
      fun I ↦ ∑ i ∈ I.val, t i + log p.factorial := by
  -- Each of the `N` wedges costs `ε` twice: for the sides and lengths, and for `log p!`.
  have one_le := B.one_le
  have ε_pos := B.error_pos
  have sum_le : ∑ i, (placeAverage (B.side · i) + t i) ≤ ε :=
    Finset.sum_add_distrib.trans_le basis.sum_le
  have factorial_le : log p.factorial ≤ ε := by
    grw [log_factorial_le_sq, hp, ← B.two_mul_le_error, ← one_le]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨det_compound_ne_zero basis.det_ne, basis.short.compound, ?_⟩
  calc _ = ∑ I : powersetCard ι p, ∑ i ∈ I.val, (placeAverage (B.side · i) + t i) +
        N * log p.factorial := by simp [B.logSize_compound, Finset.sum_add_distrib, add_assoc]
    _ ≤ N * ε + N * ε := by grw [powersetCard.sum_sum_le sum_le ε_pos.le, factorial_le]
    _ ≤ (N + 1) ^ 2 * ε := by linarith [show 0 ≤ (N ^ 2 + 1) * ε by positivity]
    _ = _ := error_compound.symm

/-! ### The subspace theorem

A compound box has at most `2 ^ n` variables, error at most `(2 ^ n + 1) ^ 2 ε` and log volume at
most `2 ^ n V`. So to apply `absLogHeight_le_of_gap` to it, assume from here on that `V` is large
for these parameters (`large`), and that the gap `γ` is at least `10 (2 ^ n)³ V / X` (`hγ`). The
forms have height at most `η ≥ 1`. -/

variable [HasSmallInterpolants F] (hη : 1 ≤ η)
  (forms_le : ∀ f i, absLogHeight (B.frame f i) ≤ η) (volume_le : logSize B.side ≤ V)
  (basis : B.IsMinkowskiBasis Y t) (eight_le : 8 ≤ X)
  (large : heightThreshold (2 ^ Fintype.card ι) (Fintype.card φ + finrank ℚ F) X
    (Fintype.card φ) * ((2 ^ Fintype.card ι + 1) ^ 2 * B.error) ≤ V)
  (hγ : 10 * (2 ^ Fintype.card ι) ^ 3 * (V / X) ≤ γ)
include hη forms_le volume_le basis eight_le large hγ

/-- **The wedge of the members below a large gap has bounded height.** Let the sum of the log
lengths over a set `K` of `p` indices be below that over any other such set by `γ`. Then the wedge
of the members with indices in `K` has height at most `4 ^ n (n + 1) ^ 2 η`. -/
theorem absLogHeight_compound_le_of_gap {K : powersetCard ι p}
    (gap : ∀ I ≠ K, ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i) :
    absLogHeight ((Y.compound p).col K) ≤ 4 ^ n * (n + 1) ^ 2 * η := by
  -- This wedge is the shortest member, below a large gap, of a Minkowski basis of the compound box.
  have wedges := basis.compound (powersetCard.nonempty_iff.1 ⟨K⟩)
  have ε_pos := B.error_pos
  have V_nonneg := B.logSize_nonneg.trans volume_le
  -- The compound box has log volume at most `2 ^ n V`. Its forms are minors, of height at most
  -- `(n + 1) ^ 2 η`.
  have compound_volume_le : logSize (B.compound p).side ≤ 2 ^ n * V := by
    grw [logSize_compound_le, volume_le]
  have minors_le (f I) : absLogHeight ((B.compound p).frame f I) ≤ (n + 1) ^ 2 * η := by
    rw [frame_compound]
    exact absLogHeight_compound_le hη (forms_le f) I
  have one_le : 1 ≤ (n + 1) ^ 2 * η := one_le_mul_of_one_le_of_one_le (by bound) hη
  have N_le : N ≤ 2 ^ n := powersetCard.card_le_two_pow
  have large' : heightThreshold N (q + d) X q * (B.compound p).error ≤ 2 ^ n * V := by
    grw [error_compound, N_le, N_le, Nat.cast_pow, Nat.cast_two, large,
      ← one_le_pow₀ one_le_two, one_mul]
  have gap_le : 10 * N ^ 2 * (2 ^ n * V / X) ≤ γ := by
    grw [N_le, ← hγ]
    exact le_of_eq (by push_cast; ring)
  calc _ ≤ N ^ 2 * ((n + 1) ^ 2 * η) :=
        absLogHeight_le_of_gap compound_volume_le wedges eight_le large'
          (fun I ne ↦ by linarith [gap I ne]) one_le minors_le
    _ ≤ (2 ^ n : ℕ) ^ 2 * ((n + 1) ^ 2 * η) := by gcongr
    _ = _ := by norm_num [pow_right_comm _ n, mul_assoc]

/-- **Subspace theorem for a box.** Let `x` lie in the adelic box `B`, enlarged at each place `w` by
the factor `exp (μ w)`, and let the mean of `μ` over the places be at most `s + ε`. The members of a
Minkowski basis have a mean log length of about `-logSize / n`; let `s` be below this by at least
`(n + 1 / n) γ` (`room`). Then `x` lies on a hyperplane of height at most `4 ^ n (n + 1) ^ 2 η`. -/
theorem exists_hyperplane [Nonempty ι] {x : ι → F} {μ : Place F → ℝ} {s : ℝ} (fits : B.Fits μ x)
    (finite : μ.HasFiniteSupport) (mean_le : placeAverage μ ≤ s + ε)
    (room : n * (s + n * γ) + γ ≤ -logSize B.side) :
    ∃ z ≠ 0, z ⬝ᵥ x = 0 ∧ absLogHeight z ≤ 4 ^ n * (n + 1) ^ 2 * η := by
  -- There is a gap in the lengths a little above `s`. The members below it span a proper subspace
  -- that contains `x`. The gap is large against the error.
  have ε_pos := B.error_pos
  have ⟨hY, short, sum_le⟩ := basis
  have error_le : 10 * ε ≤ γ := by
    have one_le : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
    have le_div :=
      add_mul_le_div (Nat.le_self_pow Fintype.card_ne_zero 2) eight_le (by positivity) large
    grw [← hγ, ← le_div, ← Nat.cast_nonneg q, ← one_le, ← one_le]
    linarith
  obtain ⟨p, K, low, high, gap⟩ := powersetCard.exists_gap t (show 0 ≤ γ by linarith) s
  -- By Hadamard's inequality some member lies above the gap.
  obtain ⟨i, -, long⟩ : ∃ i ∈ Finset.univ, s + n * γ < t i := by
    refine Finset.exists_lt_of_sum_lt ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    linarith [short.nonneg hY]
  have lt : p < n := K.prop.ge.trans_lt (Finset.card_lt_univ_of_notMem (mt (low i) long.not_ge))
  -- So the members `K` below the gap lie on a hyperplane, of height at most that of their wedge.
  obtain ⟨z, z_ne, orthogonal, z_le⟩ := exists_dotProduct_col_eq_zero hY K lt
  have wedge_le :=
    absLogHeight_compound_le_of_gap hη forms_le volume_le basis eight_le large hγ gap
  refine ⟨z, z_ne, ?_, z_le.trans wedge_le⟩
  -- It contains `x`, since the members above the gap do not occur in `x`.
  have vanish (i) : z ⬝ᵥ Y.col i * cramer Y x i = 0 := by
    by_cases mem : i ∈ K
    · rw [orthogonal i mem, zero_mul]
    · rw [cramer_eq_zero short fits finite (by linarith [high i mem]), mul_zero]
  have eq_zero : z ᵥ* Y ⬝ᵥ cramer Y x = 0 := Finset.sum_eq_zero fun i _ ↦ vanish i
  simpa [← dotProduct_mulVec, mulVec_cramer, hY] using eq_zero

end Subspace.AdelicBox
