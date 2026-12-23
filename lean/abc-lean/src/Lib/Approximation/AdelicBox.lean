import Lib.Height.Linear
import Lib.Height.Northcott
import Lib.NumberField.Adelic.Minkowski
import Lib.NumberField.House.BallSize

/-!
# Adelic boxes and their geometry of numbers

This file provides the geometry of numbers for the theorems of Roth and Schmidt, as used in
`New.Corollaries.Subspace`. Let `F` be a number field. A *box* in `F ^ n` (`AdelicBox`) is given at
each place `w` by `n` inequalities `|L_{w,i} x|_w ≤ exp (side w i)`. The numbers `side w i ≥ 0` are
its *sides*, and the forms `L_{w,i}` are the rows of one of finitely many invertible integral
matrices, its *frames*. Its *log volume* `V` is `∑ i, side w i`, averaged over the places with the
weights used for the absolute height. A vector has *log length* at most `t` if it lies in the box
dilated by `exp t` at the infinite places. The letter `ε` stands for an explicit error term
(`AdelicBox.error`).

If the sides lie in the value groups, some basis has log lengths with sum at most `-V + ε`
(Minkowski's second theorem, `exists_isMinkowskiBasis`). For every basis the sum is at least
`-V - ε` (`IsShort.nonneg`), and a nonzero vector of log length at most `s` has height at most
`V + s + ε` (`height_le`); both facts follow from Cramer's rule and the product formula. Finally, a
point close to given hyperplanes at finitely many places lies in a small dilate of a box
(`FormSystem.exists_box`).

Reference: McFeat, Geometry of numbers in adele spaces, 1971, I §6; Bombieri, Vaaler, On Siegel's
lemma, 1983, Thm 3; Evertse, An improvement of the quantitative subspace theorem, 1996, Lemma 6; cf.
Schmidt, Norm form equations, 1972.
-/

open Module Real Function Matrix Size
open Subring (logHouseBall)

/-- If each of the `n` terms of a dot product has absolute value at most `exp b`, then the dot
product is at most `n exp b` at an infinite place and at most `exp b` at a prime. (`w.arch` is `1`
at the former and `0` at the latter.) -/
theorem NumberField.Place.abs_dotProduct_le {F ι : Type} [Field F] [NumberField F] [Fintype ι]
    (w : Place F) {x y : ι → F} {b : ℝ} (le : ∀ l, w.abs (x l) * w.abs (y l) ≤ exp b) :
    w.abs (x ⬝ᵥ y) ≤ exp (b + w.arch * log (Fintype.card ι)) := by
  grw [exp_add, mul_comm, exp_nat_mul, ← le_exp_log]
  exact w.abs.sum_le_card_pow_arch_mul (exp_nonneg b) fun l _ ↦ (map_mul ..).trans_le (le l)

/-- The Leibniz bound `p x + log p!` for a determinant of size `p ≤ m` with entries of log size
`x ≥ 1` is at most `(m + 1) ^ 2 x`. -/
theorem Real.mul_add_log_factorial_le {p m : ℕ} {x : ℝ} (hp : p ≤ m) (one_le : 1 ≤ x) :
    p * x + log p.factorial ≤ (m + 1) ^ 2 * x := by
  grw [log_factorial_le_sq, hp]
  nlinarith [mul_le_mul_of_nonneg_left one_le (sq_nonneg (m : ℝ)), m.cast_nonneg (α := ℝ)]

namespace Subspace

open NumberField

variable {F ι φ : Type} [Field F] [NumberField F] [Fintype ι]

local notation "n" => Fintype.card ι

/-- The sum over `i` of the averages of `side w i` over the places `w`, with the weights
`[F_w : ℚ_p] / [F : ℚ]` (`placeAverage`). For the sides of a box this is its *log volume* `V`: the
normalised logarithm of its adelic volume, if constants and the determinants of the frames are
ignored. It is also applied to the proximities of a point to hyperplanes (`FormSystem.proximity`),
and is then called the *total proximity*. -/
noncomputable abbrev logSize (side : Place F → ι → ℝ) : ℝ := ∑ i, placeAverage (side · i)

variable [DecidableEq ι] {Λ η s : ℝ}

variable (F ι φ Λ) in
/-- An adelic box in `F ^ ι`: at each place `w` the parallelepiped `|Lᵢ x|_w ≤ exp (side w i)`,
where the forms `Lᵢ` are the rows of one of a family of invertible integral matrices, the *frames*,
indexed by `φ`. Over `ℚ`, with the identity as only frame and sides `0` at the primes, its points
are the integer vectors in a rectangular box. The number `Λ` is a common logarithmic bound for the
entries of the frames, the degree and root discriminant of `F`, and the primes at which a side is
not `0`. -/
structure AdelicBox where
  /-- The frames. The rows of `A c` are the coefficients of the forms of the frame `c`. -/
  A : φ → Matrix ι ι (𝓞 F)
  /-- The index of the frame whose forms are used at a place. -/
  chart : Place F → φ
  /-- The *sides*: the logarithm of the bound on the `i`-th linear form at a place. -/
  side : Place F → ι → ℝ
  /-- Each frame is invertible over `F`. -/
  det_ne : ∀ c, ((A c).map (algebraMap _ F)).det ≠ 0
  /-- All conjugates of the entries of `A c` have absolute value at most `exp Λ`. -/
  A_mem : ∀ c i l, A c i l ∈ logHouseBall ⊤ Λ
  /-- The sides are nonnegative, so that the log volume bounds the average of each side. -/
  side_nonneg : ∀ w i, 0 ≤ side w i
  /-- `8 (1 + log d) + log |D| / d ≤ Λ`, for the degree `d` and the discriminant `D` of `F`. -/
  field_le : logDegreeRootDiscr F ≤ Λ
  /-- The sides are `0` at the primes outside a finite set `T` with `∑ log N(v) ≤ [F : ℚ] Λ`. -/
  primes_le : ∃ T, T.Finite ∧ truncatedCount T ≤ Λ ∧ ∀ v ∉ T, side (.finite v) = 0

namespace AdelicBox

variable (B : AdelicBox F ι φ Λ) {Y : Matrix ι ι F} {t : ι → ℝ} {μ : Place F → ℝ} {x y : ι → F}

/-- The frame `c` as a matrix over `F`. -/
def frame (c : φ) : Matrix ι ι F := (B.A c).map (algebraMap _ F)

/-- The vector `x` lies in the box dilated by `exp (μ w)` at each place `w`. -/
def Fits (μ : Place F → ℝ) (x : ι → F) : Prop :=
  ∀ w i, w.abs ((B.frame (B.chart w) *ᵥ x) i) ≤ exp (B.side w i + μ w)

/-- Each column `a` of `Y` is a *short vector* of *log length* at most `t a`: it lies in the box
dilated by `exp (t a)` at the infinite places and not dilated at the primes. (`w.arch` is `1` at the
former and `0` at the latter.) The `t a` may have either sign; they play the role of the logarithms
of the successive minima. -/
def IsShort (t : ι → ℝ) (Y : Matrix ι ι F) : Prop := ∀ a, B.Fits (·.arch * t a) (Y.col a)

include B in
theorem one_le : 1 ≤ Λ := (one_le_logDegreeRootDiscr F).trans B.field_le

include B in
theorem bound_nonneg : 0 ≤ Λ := zero_le_one.trans B.one_le

@[fun_prop] theorem hasFiniteSupport_side (i : ι) : (B.side · i).HasFiniteSupport := by
  -- At the primes the sides vanish outside a finite set `T`.
  obtain ⟨T, finite, -, outside : ∀ v ∉ T, B.side (.finite v) = 0⟩ := B.primes_le
  rw [Place.hasFiniteSupport_iff_comp_finite]
  exact finite.subset (support_subset_iff'.2 fun v hv ↦ by simp [outside v hv])

theorem logSize_nonneg : 0 ≤ logSize B.side :=
  Finset.sum_nonneg fun i _ ↦ placeAverage_nonneg (B.side_nonneg · i)

/-- An entry of a frame has absolute value at most `exp Λ` at an infinite place and at most `1` at a
prime. -/
theorem abs_frame_le (w : Place F) (c i l) : w.abs (B.frame c i l) ≤ exp (w.arch * Λ) :=
  abs_le_of_mem_logHouseBall (B.A_mem c i l) w

theorem det_frame_ne_zero (c : φ) : (B.frame c).det ≠ 0 := B.det_ne c

/-- A minor of a frame, of size `p ≤ n`, has absolute value at most `exp ((n + 1) ^ 2 Λ)` at an
infinite place and at most `1` at a prime. -/
theorem abs_det_submatrix_le {κ : Type} [Fintype κ] [DecidableEq κ] (le : Fintype.card κ ≤ n)
    (w : Place F) (c : φ) (r s : κ → ι) :
    w.abs ((B.frame c).submatrix r s).det ≤ exp (w.arch * ((n + 1) ^ 2 * Λ)) :=
  calc _ ≤ exp (w.arch * (Fintype.card κ * Λ + log (Fintype.card κ).factorial)) := by
        -- This is the Leibniz bound, for entries of size at most `exp (w.arch * Λ)`.
        simpa [mul_add, mul_left_comm] using
          w.abs.det_le_exp (a := fun _ ↦ w.arch * Λ) (b := 0) (by simp [B.abs_frame_le])
    _ ≤ _ := by grw [mul_add_log_factorial_le le B.one_le]

variable [Fintype φ]

local notation "q" => Fintype.card φ

/-- The *error* `ε = (q + 2) (n + 1) ^ 2 Λ` of a box with `q` frames in `n` variables: the additive
constant in the estimates below. The term `(n + 1) ^ 2 Λ` bounds the logarithm of the determinant of
a frame (`abs_det_submatrix_le`); an estimate contains it at most once for each frame and twice
more. This `ε` is at least `1` and is not the small exponent in the subspace theorem. -/
def error (_ : AdelicBox F ι φ Λ) : ℝ := (q + 2) * (n + 1) ^ 2 * Λ

local notation "ε" => error B

/-- The error is at least `2 (n + 1) ^ 2 Λ`, whatever the number of frames. -/
theorem two_mul_le_error : 2 * (n + 1) ^ 2 * Λ ≤ ε := by
  grw [error, ← (q).cast_nonneg, zero_add]
  exact B.bound_nonneg

/-- The error is at least `Λ + log n`, the logarithmic bound for the sum of the absolute values of
the coefficients of a form at an infinite place. -/
theorem add_log_le_error : Λ + log n ≤ ε := by
  grw [log_le_self (n).cast_nonneg, ← B.two_mul_le_error]
  nlinarith [mul_le_mul_of_nonneg_left B.one_le (n).cast_nonneg, sq_nonneg (n : ℝ), B.one_le]

theorem le_error : Λ ≤ ε := le_mul_of_one_le_left (by positivity [B.one_le]) (by bound)

theorem error_pos : 0 < ε := by linarith [B.one_le, B.le_error]

variable (Y t) in
/-- The columns of `Y` are a basis as in Minkowski's second theorem (`exists_isMinkowskiBasis`):
they have log lengths at most `t i`, and `V + ∑ t i ≤ ε` for the log volume `V` and the error
`ε`. -/
structure IsMinkowskiBasis : Prop where
  /-- The columns are a basis. -/
  det_ne : Y.det ≠ 0
  /-- Column `i` lies in the box dilated by `exp (t i)` at the infinite places. -/
  short : B.IsShort t Y
  /-- The product of the dilations and the volume is at most `exp ε`. -/
  sum_le : logSize B.side + ∑ i, t i ≤ ε

/-- A bound for the determinants in Cramer's rule. Let the columns of `Y` have log lengths at most
`t a`, and let `x` lie in the box dilated by `exp μ`. Let `cramer Y x i` be the determinant of `Y`
with column `i` replaced by `x`. At a place `w` its absolute value is at most
`exp (∑ k, side w k + μ w + δ w)`, times `exp (∑_{a ≠ i} t a)` if `w` is infinite. Here `δ ≥ 0` has
finite support, depends on the box alone, and has average at most `ε - n Λ`. The margin `n Λ` is
needed in `height_le`, where `Y` is the standard basis. -/
theorem exists_abs_cramer_le : ∃ δ : Place F → ℝ, δ.HasFiniteSupport ∧ (∀ w, 0 ≤ δ w) ∧
    placeAverage δ + n * Λ ≤ ε ∧ ∀ {Y t μ x}, B.IsShort t Y → B.Fits μ x → ∀ (w : Place F) i,
      w.abs (cramer Y x i) ≤ exp (∑ k, B.side w k + w.arch * (∑ a, t a - t i) + μ w + δ w) := by
  -- As `det (A Y) = det A det Y` for a frame `A`, the loss is `1 / det A`, a number of small
  -- height.
  let D (c : φ) := (B.frame c).det⁻¹
  have one_le := B.one_le
  refine ⟨fun w ↦ log⁺ (⨆ c, w.abs (D c)) + w.arch * log (n).factorial, by fun_prop,
    fun w ↦ add_nonneg posLog_nonneg (by positivity), ?mean, fun {Y t μ x} short fits w i ↦ ?bound⟩
  case mean =>
    have D_le (c) : absLogHeight₁ (D c) ≤ (n + 1) ^ 2 * Λ :=
      calc _ = absLogHeight₁ (B.frame c).det := absLogHeight₁_inv _
        _ ≤ _ := (absLogHeight₁_le_placeAverage (fun w ↦ by positivity)
          (B.abs_det_submatrix_le le_rfl · c id id)).trans_eq (placeAverage_arch_mul _)
    calc _ = affineAbsLogHeight D + (n * Λ + log (n).factorial) := by
          rw [placeAverage_add, placeAverage_arch_mul, affineAbsLogHeight_eq_placeAverage]
          ring
      _ ≤ q * ((n + 1) ^ 2 * Λ) + (n + 1) ^ 2 * Λ := by
          grw [affineAbsLogHeight_le_mul le_rfl D_le, mul_add_log_factorial_le le_rfl one_le]
      _ ≤ (q + 2) * (n + 1) ^ 2 * Λ := by nlinarith
  case bound =>
    let A := B.frame (B.chart w)
    have entry_le (k a) : w.abs ((A * Y.updateCol i x) k a) ≤
        exp (B.side w k + update (w.arch * t ·) i (μ w) a) := by
      obtain rfl | ne := eq_or_ne a i
      · simpa [Matrix.mul_apply] using! fits w k
      · simpa [Matrix.mul_apply, ne] using! short a w k
    calc _ = w.abs (A * Y.updateCol i x).det * w.abs (D (B.chart w)) := by
          rw [← map_mul, det_mul, mul_comm A.det, mul_inv_cancel_right₀ (B.det_frame_ne_zero _)]
          rfl
      _ ≤ exp (∑ k, B.side w k + ∑ a, update (w.arch * t ·) i (μ w) a +
            w.arch * log (n).factorial) * exp (log⁺ (⨆ c, w.abs (D c))) := by
          grw [w.abs.det_le_exp entry_le, w.abs_le_exp_posLog_iSup D]
      _ = _ := by
          -- In the sum over the columns `μ w` has replaced the term `i`.
          simp [← exp_add, Finset.sum_update_of_mem, ← Finset.mul_sum]
          ring

variable {B}

/-- A short vector has coordinate zero along a long member of a basis. Precisely, let the columns of
`Y` have log lengths at most `t a`, and let `x` lie in the box dilated by `exp μ`, with `μ` of
finite support. If `t i` exceeds the average of `μ` over the places by more than `V + ∑ t + ε`, for
the log volume `V`, then `cramer Y x i = 0`. -/
theorem cramer_eq_zero (short : B.IsShort t Y) (fits : B.Fits μ x) (finite : μ.HasFiniteSupport)
    {i : ι} (lt : placeAverage μ + (logSize B.side + ∑ a, t a + ε) < t i) : cramer Y x i = 0 := by
  -- Otherwise the product formula applies to this determinant.
  obtain ⟨δ, δ_finite, -, mean_le, cramer_le⟩ := B.exists_abs_cramer_le
  by_contra ne
  have nonneg := placeAverage_nonneg_of_abs_le ne (cramer_le short fits · i)
  rw [placeAverage_add, placeAverage_add, placeAverage_add, placeAverage_sum,
    placeAverage_arch_mul] at nonneg
  linarith [show 0 ≤ n * Λ by positivity [B.one_le]]

/-- An inequality of Hadamard type: if the columns of an invertible matrix of size `n ≥ 1` have log
lengths at most `t a`, then `∑ t ≥ -V - ε`, for the log volume `V` and the error `ε` of the box. -/
theorem IsShort.nonneg [Nonempty ι] (short : B.IsShort t Y) (hY : Y.det ≠ 0) :
    0 ≤ logSize B.side + ∑ a, t a + ε := by
  -- Otherwise `cramer_eq_zero` applies to the column `i` itself, for which `μ` has average `t i`.
  -- But replacing this column by itself leaves `det Y ≠ 0`.
  obtain ⟨i⟩ := ‹Nonempty ι›
  by_contra! neg
  apply hY
  calc Y.det = cramer Y (Y.col i) i := congrArg det (Y.updateCol_eq_self i).symm
    _ = 0 := cramer_eq_zero short (short i) (by fun_prop) (by simpa using neg)

/-- The log volume `V` of a box bounds the heights of its points. Let `y` have log length at most
`s`. If `y ≠ 0`, then its projective height is at most `V + ε + s`. If `s ≥ 0`, then the same bound
holds for its affine height. -/
theorem height_le (fits : B.Fits (·.arch * s) y) :
    (y ≠ 0 → absLogHeight y ≤ logSize B.side + ε + s) ∧
      (0 ≤ s → affineAbsLogHeight y ≤ logSize B.side + ε + s) := by
  -- The unit vectors have log length at most `Λ`. Bound the coordinates of `y` in this basis.
  obtain ⟨δ, δ_finite, δ_nonneg, mean_le, cramer_le⟩ := B.exists_abs_cramer_le
  have one_le := B.one_le
  have units : B.IsShort (fun _ ↦ Λ) 1 := fun a w i ↦ by
    grw [← B.side_nonneg]
    simpa [← Matrix.mul_apply, mulVec, dotProduct] using B.abs_frame_le w _ i a
  let β (w : Place F) := ∑ i, B.side w i + w.arch * (n * Λ) + w.arch * s + δ w
  have local_le (w : Place F) (l) : w.abs (y l) ≤ exp (β w) := by
    have le := cramer_le units fits w l
    grw [sub_le_self _ (by positivity)] at le
    simpa using le
  have average_le : placeAverage β ≤ logSize B.side + ε + s := by
    rw [placeAverage_add, placeAverage_add, placeAverage_add, placeAverage_sum,
      placeAverage_arch_mul, placeAverage_arch_mul]
    linarith
  refine ⟨fun ne ↦ (absLogHeight_le_placeAverage ne local_le).trans average_le, fun nonneg ↦ ?_⟩
  have β_nonneg (w) : 0 ≤ β w := by positivity [δ_nonneg w, Fintype.sum_nonneg (B.side_nonneg w)]
  grw [affineAbsLogHeight_le_placeAverage β_nonneg local_le, average_le]

/-- **Minkowski's second theorem**, the upper bound, for a box whose sides lie in the value groups
(at a prime `w`, each side is `log |a|_w` for some `a ≠ 0`). The columns of some invertible `Y` have
log lengths at most `t a` with `V + ∑ t ≤ ε`, for the log volume `V` and the error `ε`. -/
theorem exists_isMinkowskiBasis (side_mem : ∀ w i, B.side w i ∈ w.valueGroup) :
    ∃ Y t, B.IsMinkowskiBasis Y t := by
  -- The box is the unit ball of a norm `N`, whose covolume is `|det A| / exp (∑ side)`.
  let N : AdelicNorm F (ι → F) ι :=
    { forms w := (B.frame (B.chart w)).toLin'
      side := B.side
      injective _ := mulVec_injective_of_det_ne_zero (B.det_frame_ne_zero _)
      finite_range := (Set.finite_range _).subset <|
        Set.range_comp_subset_range B.chart fun c ↦ (B.frame c).toLin'
      hasFiniteSupport_side := .pi B.hasFiniteSupport_side
      side_mem }
  have one_le := B.one_le
  obtain ⟨y, t, short, minkowski : ∑ a, t a ≤ N.height ⊤ + (n + 1) ^ 2 * logDegreeRootDiscr F⟩ :=
    N.exists_basis_isShort_sum_le_height (ι := ι) (by simp)
  have finite := hasFiniteSupport_log_abs_apply (fun c ↦ (B.frame c).det) B.chart
  have log_le (w : Place F) : log (w.abs (B.frame (B.chart w)).det) ≤ w.arch * ((n + 1) ^ 2 * Λ) :=
    (log_le_iff_le_exp (w.abs.pos (B.det_ne _))).2 (B.abs_det_submatrix_le le_rfl w _ id id)
  have volume := calc N.height ⊤
    _ = placeAverage fun w ↦ log (w.abs (B.frame (B.chart w)).det) - ∑ i, B.side w i := by
        simp [AdelicNorm.height_top_eq, N]
    _ ≤ (n + 1) ^ 2 * Λ - logSize B.side := by
        grw [placeAverage_sub, placeAverage_sum, placeAverage_mono log_le, placeAverage_arch_mul]
  refine ⟨(Pi.basisFun F ι).toMatrix y, t, ((Pi.basisFun F ι).isUnit_det y).ne_zero,
    fun a ↦ N.isShort_iff.1 (short a), ?_⟩
  -- The log volume cancels. Minkowski's theorem and the determinants each lose `(n + 1) ^ 2 Λ`.
  calc logSize B.side + ∑ a, t a ≤ 2 * (n + 1) ^ 2 * Λ := by
        grw [minkowski, volume, B.field_le]
        linarith
    _ ≤ ε := B.two_mul_le_error

end AdelicBox

/-! ### The box of a point -/

variable (F ι φ) in
/-- The linear forms and places in Schmidt's subspace theorem: a finite set `S` of places of `F`
and, at each place `w`, independent linear forms `L_{w,i}`, as many as there are variables. The
theorem concerns the points `x` for which `∏_{w ∈ S} ∏_i |L_{w,i} x|_w / ‖x‖_w` is small. The forms
at `w` are the rows of one of a family of matrices, the *frames*, indexed by `φ`. -/
structure FormSystem where
  /-- The rows of `frame c` are the coefficients of the forms of the frame `c`. -/
  frame : φ → Matrix ι ι F
  /-- The forms of each frame are linearly independent. -/
  independent : ∀ c, LinearIndependent F (frame c)
  /-- The finite set `S` of places at which the forms are to be small. -/
  places : Finset (Place F)
  /-- The index of the frame that is used at a place, in `places` or not. -/
  chart : Place F → φ

namespace FormSystem

variable (S : FormSystem F ι φ) (x : ι → F)

/-- The value `L_{w,i}(x)` of the `i`-th form chosen at the place `w`. -/
noncomputable abbrev value (w : Place F) (i : ι) : F := S.frame (S.chart w) i ⬝ᵥ x

open Classical in
/-- The *proximity* `(log ‖x‖_w - log |L_{w,i}(x)|_w)⁺` of `x` to the hyperplane `L_{w,i} = 0` (its
local Weil function) at a place `w` of the system, and `0` at the other places. Here `‖x‖_w` is the
maximum norm. The sum over `i` of the averages over the places (`logSize`) is the *total proximity*.
As `log 0 = 0` in Mathlib, the value is `log⁺ ‖x‖_w`, not infinity, if the form vanishes at `x`. -/
noncomputable def proximity (w : Place F) (i : ι) : ℝ :=
  if w ∈ S.places then (log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)))⁺ else 0

omit [DecidableEq ι] in
theorem le_proximity {w : Place F} (hw : w ∈ S.places) (i : ι) :
    log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)) ≤ S.proximity x w i :=
  (le_posPart _).trans_eq (ite_eq_left hw).symm

omit [DecidableEq ι] in
@[fun_prop] theorem hasFiniteSupport_proximity (i : ι) : (S.proximity x · i).HasFiniteSupport :=
  S.places.finite_toSet.subset fun _ ↦ not_imp_comm.1 fun off ↦ ite_eq_right off

variable (height_le : ∀ c i, affineAbsLogHeight (S.frame c i) ≤ η)
  (data_le : η + logDegreeRootDiscr F ≤ Λ)
include height_le data_le

omit [DecidableEq ι] in
/-- Clearing the denominators of a form. Let the forms have affine height at most `η`, and let
`η + 8 (1 + log d) + log |D| / d ≤ Λ`, for the degree `d` and the discriminant `D` of `F`. Then for
each form there is a nonzero algebraic integer `c` such that `c` times the form has integral
coefficients `a l`, and all conjugates of `c` and of the `a l` have absolute value at most
`exp Λ`. -/
theorem exists_integral_form (f i) : ∃ c ∈ logHouseBall (F := F) ⊤ Λ, (c : F) ≠ 0 ∧
    ∃ a : ι → 𝓞 F, (∀ l, a l ∈ logHouseBall ⊤ Λ) ∧ ∀ l, (a l : F) = c * S.frame f i l := by
  -- Clear the denominators of the tuple `(1 : coefficients)`. The index `none` is the entry `1`, so
  -- `c` itself is integral.
  obtain ⟨c, c_ne, mem⟩ :=
    exists_mul_mem_logHouseBall ((add_le_add_left (height_le f i) _).trans data_le)
  obtain ⟨c, c_mem, rfl⟩ := mul_one c ▸ mem none
  choose a a_mem a_eq using fun l ↦ mem (some l)
  exact ⟨c, c_mem, c_ne, a, a_mem, a_eq⟩

/-- A point close to the hyperplanes of `S` lies in a small dilate of a box. Let the forms of `S`
have affine height at most `η ≥ 0`. Let `Λ` be at least `η + logDegreeRootDiscr F`, and at least
`∑ log N(v) / [F : ℚ]` over the primes `v` among the places of `S`. Let `Π` be the total proximity
of `x` (see `proximity`). Then there is a box, with the bound `Λ`, that has log volume `(n - 1) Π`,
forms of projective height at most `η` and sides in the value groups. The point `x` lies in this box
dilated by `exp (μ w)` at each place `w`, where `μ` has finite support and average at most
`h(x) - Π + ε`. Here `h` is the projective height and `ε` the error of the box. -/
theorem exists_box [Fintype φ] (hη : 0 ≤ η)
    (primes_le : truncatedCount {v | .finite v ∈ S.places} ≤ Λ) :
    ∃ (B : AdelicBox F ι φ Λ) (μ : Place F → ℝ), (∀ f i, absLogHeight (B.frame f i) ≤ η) ∧
      (∀ w i, B.side w i ∈ w.valueGroup) ∧
      logSize B.side = (n - 1) * logSize (S.proximity x) ∧ B.Fits μ x ∧ μ.HasFiniteSupport ∧
      placeAverage μ ≤ absLogHeight x - logSize (S.proximity x) + B.error := by
  -- Take as forms the given ones times their denominators, and as `i`-th side the
  -- sum of the proximities to the other hyperplanes.
  -- With `P` the sum of all proximities at a place, `|L_{w,i} x|` is at most about
  -- `‖x‖ exp (side - P)`.
  choose c c_mem c_ne A A_mem A_eq using S.exists_integral_form height_le data_le
  have frame_eq (f) : (of (A f)).map (algebraMap _ F) = of fun i l ↦ c f i * S.frame f i l :=
    Matrix.ext (A_eq f)
  let P (w : Place F) := ∑ i, S.proximity x w i
  have nonneg (w i) : 0 ≤ S.proximity x w i := by simp [proximity, ite_nonneg]
  let B : AdelicBox F ι φ Λ :=
    { A f := of (A f)
      chart := S.chart
      side w i := P w - S.proximity x w i
      det_ne f := by
        rw [frame_eq, det_mul_column]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ ↦ c_ne f i) <| IsUnit.ne_zero <|
          (isUnit_iff_isUnit_det _).1 (linearIndependent_row_iff_isUnit.1 (S.independent f))
      A_mem
      side_nonneg w i := sub_nonneg.2 (Finset.single_le_sum (fun i _ ↦ nonneg w i) (by simp))
      field_le := (le_add_of_nonneg_left (by positivity)).trans data_le
      primes_le := ⟨_, S.places.finite_toSet.preimage fun _ _ _ _ ↦ Place.finite.inj, primes_le,
        by simp +contextual [P, proximity, funext_iff]⟩ }
  refine ⟨B, fun w ↦ log (⨆ l, w.abs (x l)) - P w + w.arch * (Λ + log n),
    fun f i ↦ ?frames, fun w i ↦ ?mem, ?volume, fun w i ↦ ?fits, by fun_prop, ?mean⟩
  case frames =>
    rw [AdelicBox.frame, frame_eq]
    calc _ = absLogHeight (S.frame f i) := absLogHeight_const_mul _ (c_ne f i)
      _ ≤ η := (absLogHeight_le_affineAbsLogHeight _).trans (height_le f i)
  case mem =>
    have mem (i) : S.proximity x w i ∈ w.valueGroup := by
      simp [proximity, posPart_def, max_def, ite_mem, sub_mem, w.log_iSup_abs_mem, w.log_abs_mem]
    exact sub_mem (sum_mem fun i _ ↦ mem i) (mem i)
  case volume =>
    have mean_eq (i) : placeAverage (B.side · i) =
        logSize (S.proximity x) - placeAverage (S.proximity x · i) := by
      rw [placeAverage_sub, placeAverage_sum]
    simp [logSize, mean_eq, sub_mul]
  case fits =>
    change w.abs ((B.frame (S.chart w) *ᵥ x) i) ≤ exp (P w - S.proximity x w i + _)
    obtain eq | eq : S.proximity x w i = 0 ∨
        S.proximity x w i = log (⨆ l, w.abs (x l)) - log (w.abs (S.value x w i)) := by
      grind [proximity, posPart_def]
    · -- This is the trivial bound.
      calc _ ≤ exp (w.arch * Λ + log (⨆ l, w.abs (x l)) + w.arch * log n) :=
            w.abs_dotProduct_le fun l ↦ by grw [B.abs_frame_le, w.abs_le_exp_log_iSup x l, exp_add]
        _ = _ := by rw [eq]; ring_nf
    · -- The form has been multiplied by its denominator.
      calc _ = w.abs (c (S.chart w) i) * w.abs (S.value x w i) := by
            rw [← map_mul, AdelicBox.frame, frame_eq]
            exact congrArg _ (smul_dotProduct (c _ i : F) (S.frame _ i) x)
        _ ≤ exp (w.arch * (Λ + log n)) * exp (log (w.abs (S.value x w i))) := by
            grw [abs_le_of_mem_logHouseBall (c_mem ..), ← le_exp_log,
              ← log_natCast_nonneg, add_zero]
        _ = _ := by rw [eq, ← exp_add]; ring_nf
  case mean =>
    grw [placeAverage_add, placeAverage_sub, placeAverage_sum, placeAverage_arch_mul,
      absLogHeight_eq_placeAverage, B.add_log_le_error]

end FormSystem

end Subspace
