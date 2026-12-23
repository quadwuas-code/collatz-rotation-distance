import Mathlib

/-!
# CAT(0) cones

**The folder** belongs to the *Basics* of the overview. Steps 3 to 8 treat real filtrations like
random variables in `L²`. Filtrations can be scaled by `t ≥ 0`, added and paired, but there is no
subtraction, the sum is not associative and the pairing is only superadditive. The folder shows how
much of Hilbert space geometry survives, from axioms alone. Read `Basic` (the main file: axioms and
inequalities), `Associativity` (when sums associate), `Opposite` (substitutes for `-v`),
`Projection` and `Gradient` (nearest points, subcones, Riesz representation), `FiniteSum`,
`Embedding` (contractions, isometric embeddings and their adjoints) and `Ultralimit`. `Flat` can
wait until it is cited.

**This file** defines complete CAT(0) spaces that are Euclidean cones (`CatZeroCone`). Such a space
has an apex `0`, multiples `t • x` for `t ≥ 0`, an inner product given by the law of cosines, and a
sum `x ∔ y`, twice the midpoint of `x` and `y`. The example in use is that of filtrations
(`Lib.ValuedLattice.RealFiltration.Sum`): flags with a real number, the jump, on each graded piece.
Two flags in a finite-dimensional space have a common adapted basis; if the jumps in it are `aᵢ` and
`bᵢ`, then `⟪x, y⟫ = ∑ aᵢ bᵢ` and `x ∔ y` has the jumps `aᵢ + bᵢ`. Three flags need not have one.

The main axiom is `⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫` (`inner_add_inner_le`). Main results:
Reshetnyak's inequality, which is Cauchy–Schwarz for the formal differences `x - x'` and `y - y'`
(`inner_sub_sub_add_le_dist_mul_dist`); the CAT(0) comparison inequality for the geodesics
`a • x ∔ b • y`, `a + b = 1` (`dist_combination_sq_le`). The method is to *expand* a formal
expression by bilinearity. Thus `‖s - x - y‖²` expands to
`‖s‖² + ‖x‖² + ‖y‖² + 2⟪x, y⟫ - 2⟪s, x⟫ - 2⟪s, y⟫`, and this number is at least `d(s, x ∔ y)²`.

Reference: Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999, I.5.6, II.1, II.3.14;
Berg–Nikolaev, Quasilinearization and curvature of Aleksandrov spaces, 2008; Reshetnyak 1968.
-/

open Set Filter Topology NNReal RealInnerProductSpace

/-- If `a, b ≥ 0` and `2 t c ≤ (t a) ^ 2 + b ^ 2` for all `t ≥ 0`, then `c ≤ a b`. This is the
choice `t = b / a` in the proof of the Cauchy–Schwarz inequality. -/
theorem Real.le_mul_of_forall_two_mul_le_sq_add_sq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ (t * a) ^ 2 + b ^ 2) : c ≤ a * b := by
  -- Enlarge `a` and `b` to positive numbers `a'` and `b'`, and take `t = b' / a'`.
  refine le_mul_of_forall_lt₀ fun a' ha' b' hb' => ?_
  obtain ⟨_, _⟩ : 0 < a' ∧ 0 < b' := ⟨ha.trans_lt ha', hb.trans_lt hb'⟩
  have optimal : 2 * (b' / a' * c) ≤ (b' / a' * a') ^ 2 + b' ^ 2 := calc
    _ ≤ (b' / a' * a) ^ 2 + b ^ 2 := le ⟨b' / a', by positivity⟩
    _ ≤ _ := by gcongr
  field_simp at optimal
  linarith

/-- If `2 t c ≤ t ^ 2 μ` for all `t ≥ 0`, then `c ≤ 0`: the first-order condition at `t = 0`. -/
theorem Real.nonpos_of_forall_two_mul_le_sq_mul {c μ : ℝ}
    (le : ∀ t : ℝ≥0, 2 * (t * c) ≤ t ^ 2 * μ) : c ≤ 0 := by
  by_contra! pos
  obtain ⟨t, t_pos, small : μ * t < c⟩ := exists_pos_mul_lt pos μ
  have quadratic : 2 * (t * c) ≤ t ^ 2 * μ := le ⟨t, t_pos.le⟩
  nlinarith [mul_pos t_pos pos]

/-- The notation `x ∔ y` for the sum in a cone. -/
class ConeAdd (X : Type*) where
  /-- The sum `x ∔ y`. In a CAT(0) cone it is twice the midpoint of `x` and `y`. -/
  coneAdd : X → X → X

@[inherit_doc] scoped[CatZeroCone] infixl:65 " ∔ " => ConeAdd.coneAdd

open scoped CatZeroCone

/-- A *CAT(0) cone* is a Hadamard space (a complete CAT(0) space, that is, a complete metric space
in which any two points have a midpoint with the CN inequality of Bruhat and Tits) that is a
Euclidean cone with apex `0`. It is described here by its multiples `t • x` for `t ≥ 0`, its inner
product, and its sum `x ∔ y`, which is twice the midpoint `m` of `x` and `y`. The last two axioms
together say the same as the CN inequality `d(w, m)² ≤ (d(w, x)² + d(w, y)²) / 2 - d(x, y)² / 4`
(`dist_combination_sq_le`; conversely take `w = 0`, and `w = t z` with `t → ∞`). In a real Hilbert
space the sum is vector addition and both are equalities. The axioms below are the definition; the
converse is not proved in Lean.

A small example with curvature is the *tripod*, three rays glued at `0` with the path metric. Its
unit points have `⟪eᵢ, eⱼ⟫ = -1` and `eᵢ ∔ eⱼ = 0` for `i ≠ j`. So `⟪e₃, e₁⟫ + ⟪e₃, e₂⟫ = -2` is
less than `⟪e₃, e₁ ∔ e₂⟫ = 0`, and `(e₁ ∔ e₂) ∔ e₃ = e₃` differs from `e₁ ∔ (e₂ ∔ e₃) = e₁`. Up to
scale it is the cone of the filtrations of `𝔽₂²` with the jumps `a ≥ 0` on a line and `-a` on the
quotient. In general, the filtrations of a finite-dimensional space whose jumps have sum zero form
the Euclidean cone over its spherical Tits building. -/
class CatZeroCone (X : Type*) extends
    MetricSpace X, CompleteSpace X, Zero X, SMul ℝ≥0 X, Inner ℝ X, ConeAdd X where
  /-- The law of cosines at the apex: the inner product in terms of distances. -/
  inner_eq : ∀ x y : X, ⟪x, y⟫ = (dist x 0 ^ 2 + dist y 0 ^ 2 - dist x y ^ 2) / 2
  /-- The inner product is homogeneous for nonnegative scalars. The laws of an action follow. -/
  inner_smul_left : ∀ (a : ℝ≥0) (x y : X), ⟪a • x, y⟫ = a * ⟪x, y⟫
  /-- **The inner product with any point is superadditive.** The inequality can be strict, as on
  the tripod. For `‖z‖ = 1` the function `-⟪z, ·⟫` is the Busemann function `lim (d(·, t z) - t)` of
  the ray through `z`, and this is its convexity. -/
  inner_add_inner_le : ∀ z x y : X, ⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫
  /-- The sum is not longer than that of vectors; equality follows (`norm_coneAdd_sq`). -/
  inner_coneAdd_self_le : ∀ x y : X, ⟪x ∔ y, x ∔ y⟫ ≤ ⟪x, x⟫ + ⟪y, y⟫ + 2 * ⟪x, y⟫

attribute [instance 100] CatZeroCone.toMetricSpace CatZeroCone.toCompleteSpace CatZeroCone.toInner

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X]

/-! ### The norm and the inner product -/

/-- The norm is the distance to the apex. -/
instance (priority := 100) toNorm : Norm X := ⟨fun x => dist x 0⟩

theorem norm_def (x : X) : ‖x‖ = dist x 0 := rfl

theorem norm_nonneg (x : X) : 0 ≤ ‖x‖ := dist_nonneg

@[simp] theorem norm_zero : ‖(0 : X)‖ = 0 := dist_self _

@[simp] theorem norm_eq_zero {x : X} : ‖x‖ = 0 ↔ x = 0 := dist_eq_zero

/-- The polarisation identity: the inner product in terms of distances. -/
theorem inner_def (x y : X) : ⟪x, y⟫ = (‖x‖ ^ 2 + ‖y‖ ^ 2 - dist x y ^ 2) / 2 := inner_eq x y

theorem inner_comm (x y : X) : ⟪x, y⟫ = ⟪y, x⟫ := by
  simp only [inner_def, dist_comm, add_comm]

@[simp] theorem inner_zero_left (x : X) : ⟪(0 : X), x⟫ = 0 := by
  simp [inner_def, norm_def, dist_comm]

@[simp] theorem inner_zero_right (x : X) : ⟪x, (0 : X)⟫ = 0 := by
  rw [inner_comm, inner_zero_left]

theorem inner_self (x : X) : ⟪x, x⟫ = ‖x‖ ^ 2 := by
  simp [inner_def]

/-- The law of cosines, in terms of norms. -/
theorem dist_sq_eq (x y : X) : dist x y ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
  rw [inner_def]
  ring

/-- The expansion of the squared distance is nonnegative. -/
theorem two_mul_inner_le (x y : X) : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  linarith [dist_sq_eq x y, sq_nonneg (dist x y)]

/-- Two points are equal if the expansion `‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫` of their squared distance
is at most zero. -/
theorem eq_of_norm_sq_add_norm_sq_le_two_mul_inner {x y : X} (h : ‖x‖ ^ 2 + ‖y‖ ^ 2 ≤ 2 * ⟪x, y⟫) :
    x = y := by
  have dist_sq_nonpos : dist x y ^ 2 ≤ 0 := by linarith [dist_sq_eq x y]
  simpa using dist_sq_nonpos

/-- Two points are equal if the inner product of each with itself is at most that with the other. -/
theorem eq_of_inner_self_le {x y : X} (hx : ⟪x, x⟫ ≤ ⟪x, y⟫) (hy : ⟪y, y⟫ ≤ ⟪y, x⟫) : x = y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
    linarith [inner_self x, inner_self y, inner_comm x y]

/-- Two points of norm at most `c` whose inner product is at least `c ^ 2` are equal. -/
theorem eq_of_norm_le_of_sq_le_inner {x y : X} {c : ℝ} (hx : ‖x‖ ≤ c) (hy : ‖y‖ ≤ c)
    (full : c ^ 2 ≤ ⟪x, y⟫) : x = y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
    linarith [pow_le_pow_left₀ (norm_nonneg x) hx 2, pow_le_pow_left₀ (norm_nonneg y) hy 2]

/-- A point is determined by its inner products. -/
theorem ext_inner_right {x y : X} (h : ∀ z, ⟪x, z⟫ = ⟪y, z⟫) : x = y :=
  eq_of_inner_self_le (by rw [h, inner_comm]) (by rw [← h, inner_comm])

/-- Scaling is an action that takes `0 • x` and `a • 0` to the apex: in each law both sides have the
same inner products. -/
instance (priority := 100) : MulActionWithZero ℝ≥0 X where
  one_smul _ := ext_inner_right (by simp [inner_smul_left])
  mul_smul _ _ _ := ext_inner_right (by simp [inner_smul_left, mul_assoc])
  zero_smul _ := ext_inner_right (by simp [inner_smul_left])
  smul_zero _ := ext_inner_right (by simp [inner_smul_left])

theorem inner_smul_right (a : ℝ≥0) (x y : X) : ⟪x, a • y⟫ = a * ⟪x, y⟫ := by
  rw [inner_comm, inner_smul_left, inner_comm]

theorem inner_smul_smul (a b : ℝ≥0) (x y : X) : ⟪a • x, b • y⟫ = a * b * ⟪x, y⟫ := by
  rw [inner_smul_left, inner_smul_right, mul_assoc]

/-- Scaling by `a ≥ 0` multiplies distances by `a`. -/
theorem dist_smul_smul (a : ℝ≥0) (x y : X) : dist (a • x) (a • y) = a * dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), mul_pow]
  simp only [dist_sq_eq, ← inner_self, inner_smul_smul]
  ring

theorem lipschitzWith_smul (a : ℝ≥0) : LipschitzWith a (a • · : X → X) :=
  .of_dist_le_mul fun x y => (dist_smul_smul a x y).le

theorem norm_smul (a : ℝ≥0) (x : X) : ‖a • x‖ = a * ‖x‖ := by
  simpa only [norm_def, smul_zero] using dist_smul_smul a x 0

/-- Scaling is Lipschitz in the point and in the scalar, so it is jointly continuous. -/
instance : IsBoundedSMul ℝ≥0 X where
  dist_smul_pair' a x y := by simp [dist_smul_smul, NNReal.dist_eq]
  dist_pair_smul' a b x := le_of_eq <| by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), dist_sq_eq, inner_smul_smul, inner_self, norm_smul,
      norm_smul, mul_pow (dist a b), NNReal.dist_eq, sq_abs, norm_def]
    ring

@[fun_prop] theorem _root_.Continuous.coneNorm {α : Type*} [TopologicalSpace α] {u : α → X}
    (hu : Continuous u) : Continuous fun a => ‖u a‖ :=
  hu.dist continuous_const

@[fun_prop] theorem _root_.Continuous.coneInner {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => ⟪u a, v a⟫ := by
  simp only [inner_def]
  fun_prop

/-- The inner products of two convergent families converge to the inner product of the limits. -/
theorem _root_.Filter.Tendsto.coneInner {α : Type*} {l : Filter α} {u v : α → X} {x y : X}
    (hu : Tendsto u l (𝓝 x)) (hv : Tendsto v l (𝓝 y)) :
    Tendsto (fun i => ⟪u i, v i⟫) l (𝓝 ⟪x, y⟫) :=
  ((continuous_fst.coneInner continuous_snd).tendsto (x, y)).comp (hu.prodMk_nhds hv)

section Action

variable {G : Type*} [Monoid G] [MulAction G X] [SMulCommClass G ℝ≥0 X]

/-- An action that commutes with scaling fixes the apex. -/
theorem group_smul_zero (g : G) : g • (0 : X) = 0 := by
  simpa only [zero_smul] using smul_comm g (0 : ℝ≥0) (0 : X)

/-- An isometric action that commutes with scaling preserves norms. -/
theorem norm_group_smul [IsIsometricSMul G X] (g : G) (x : X) : ‖g • x‖ = ‖x‖ := by
  simpa only [norm_def, group_smul_zero] using dist_smul g x 0

theorem inner_group_smul [IsIsometricSMul G X] (g : G) (x y : X) : ⟪g • x, g • y⟫ = ⟪x, y⟫ := by
  simp only [inner_def, norm_group_smul, dist_smul]

end Action

/-! ### The sum -/

/-- The inner product of two sums is at least the sum of the four inner products of their terms. -/
theorem le_inner_coneAdd_coneAdd (x y x' y' : X) :
    ⟪x, x'⟫ + ⟪x, y'⟫ + (⟪y, x'⟫ + ⟪y, y'⟫) ≤ ⟪x ∔ y, x' ∔ y'⟫ := by
  grw [inner_add_inner_le, inner_add_inner_le, inner_comm x, inner_comm y, inner_add_inner_le,
    inner_comm]

/-- The squared norm of a sum is given by the same formula as for vectors. -/
theorem norm_coneAdd_sq (x y : X) : ‖x ∔ y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫ := by
  simp only [← inner_self]
  linarith [inner_coneAdd_self_le x y, le_inner_coneAdd_coneAdd x y x y, inner_comm x y]

/-- Superadditivity of `⟪z, ·⟫` on `x` and `y` is an equality for `z = x`. -/
theorem inner_self_coneAdd (x y : X) : ⟪x, x ∔ y⟫ = ‖x‖ ^ 2 + ⟪x, y⟫ := by
  -- The inequalities for `z = x`, `y` and `x ∔ y` add up to the formula for `‖x ∔ y‖ ^ 2`.
  have at_x := inner_add_inner_le x x y
  have at_y := inner_add_inner_le y x y
  have at_sum := inner_add_inner_le (x ∔ y) x y
  simp only [inner_self, norm_coneAdd_sq, inner_comm (x ∔ y), inner_comm y x] at at_x at_y at_sum
  linarith

/-- A point `s` equals `x ∔ y` if the expansion of `‖s - x - y‖ ^ 2` by bilinearity is at most zero,
since this expansion is an upper bound for `dist s (x ∔ y) ^ 2`. -/
theorem eq_coneAdd_of_norm_sq_add_le_inner {s x y : X}
    (le : ‖s‖ ^ 2 + (‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * ⟪x, y⟫) ≤ 2 * (⟪s, x⟫ + ⟪s, y⟫)) : s = x ∔ y :=
  eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by grw [norm_coneAdd_sq, le, inner_add_inner_le])

theorem coneAdd_comm (x y : X) : x ∔ y = y ∔ x := eq_of_norm_sq_add_norm_sq_le_two_mul_inner <| by
  grw [← le_inner_coneAdd_coneAdd, norm_coneAdd_sq, norm_coneAdd_sq, inner_self, inner_self]
  linarith

/-- Superadditivity of `⟪z, ·⟫` on `x` and `y` is an equality for `z = x ∔ y`. -/
theorem norm_coneAdd_sq_eq_inner_add_inner (x y : X) :
    ‖x ∔ y‖ ^ 2 = ⟪x ∔ y, x⟫ + ⟪x ∔ y, y⟫ := by
  rw [norm_coneAdd_sq, inner_comm _ x, inner_self_coneAdd, coneAdd_comm, inner_comm (y ∔ x),
    inner_self_coneAdd, inner_comm y]
  ring

/-- **Recognising a sum.** If `⟪z, s⟫ = ⟪z, x⟫ + ⟪z, y⟫` for each of `z = s`, `z = x` and `z = y`,
then `s = x ∔ y`. -/
theorem eq_coneAdd_of_inner_eq_add {s x y : X} (at_s : ⟪s, s⟫ = ⟪s, x⟫ + ⟪s, y⟫)
    (at_x : ⟪x, s⟫ = ⟪x, x⟫ + ⟪x, y⟫) (at_y : ⟪y, s⟫ = ⟪y, x⟫ + ⟪y, y⟫) : s = x ∔ y := by
  refine eq_coneAdd_of_norm_sq_add_le_inner ?_
  simp only [← inner_self]
  linarith [inner_comm s x, inner_comm s y, inner_comm x y]

/-- Scaling distributes over the sum. -/
theorem smul_coneAdd (a : ℝ≥0) (x y : X) :
    a • (x ∔ y) = a • x ∔ a • y := eq_coneAdd_of_norm_sq_add_le_inner <| by
  simp only [norm_smul, inner_smul_smul, ← mul_add, ← norm_coneAdd_sq_eq_inner_add_inner, mul_pow,
    norm_coneAdd_sq]
  exact le_of_eq (by ring)

/-- Multiples of one point add as their coefficients do. -/
theorem smul_coneAdd_smul (a b : ℝ≥0) (x : X) : a • x ∔ b • x = (a + b) • x :=
  .symm <| eq_coneAdd_of_norm_sq_add_le_inner <| by
    simp only [norm_smul, inner_smul_smul, inner_self, NNReal.coe_add]
    exact le_of_eq (by ring)

@[simp] theorem coneAdd_zero (x : X) : x ∔ 0 = x := by
  simpa using smul_coneAdd_smul 1 0 x

@[simp] theorem zero_coneAdd (x : X) : 0 ∔ x = x := by
  rw [coneAdd_comm, coneAdd_zero]

/-- The squared distance between `x ∔ y` and `x' ∔ y'` is at most the expansion of
`‖(x - x') + (y - y')‖ ^ 2` by bilinearity; the last bracket expands `⟪x - x', y - y'⟫`. -/
theorem dist_coneAdd_coneAdd_sq_le_add (x y x' y' : X) : dist (x ∔ y) (x' ∔ y') ^ 2 ≤
    dist x x' ^ 2 + dist y y' ^ 2 + 2 * (⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫) := by
  simp only [dist_sq_eq, norm_coneAdd_sq]
  linarith [le_inner_coneAdd_coneAdd x y x' y', inner_comm y x']

/-- Adding the same point to two points does not increase their distance. -/
theorem dist_coneAdd_right_le (x y z : X) : dist (x ∔ z) (y ∔ z) ≤ dist x y :=
  le_of_sq_le_sq (by simpa using dist_coneAdd_coneAdd_sq_le_add x z y z) dist_nonneg

/-- The distance between two sums is at most the sum of the distances between their terms. -/
theorem dist_coneAdd_coneAdd_le (x y x' y' : X) :
    dist (x ∔ y) (x' ∔ y') ≤ dist x x' + dist y y' := by
  grw [dist_triangle _ (x' ∔ y), dist_coneAdd_right_le, coneAdd_comm x', coneAdd_comm x',
    dist_coneAdd_right_le]

/-- The triangle inequality for the sum. -/
theorem norm_coneAdd_le (x y : X) : ‖x ∔ y‖ ≤ ‖x‖ + ‖y‖ := by
  simpa only [norm_def, coneAdd_zero] using dist_coneAdd_coneAdd_le x y 0 0

@[fun_prop] theorem _root_.Continuous.coneAdd {α : Type*} [TopologicalSpace α] {u v : α → X}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun a => u a ∔ v a :=
  continuous_iff_continuousAt.2 fun a => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_coneAdd_coneAdd_le ..)
      (Continuous.tendsto' (by fun_prop) a 0 (by simp))

/-- **Reshetnyak's inequality**: the inner product of the formal differences `x - x'` and `y - y'`,
multiplied out, is at most `dist x x' * dist y y'`. -/
theorem inner_sub_sub_add_le_dist_mul_dist (x x' y y' : X) :
    ⟪x, y⟫ - ⟪x', y⟫ - ⟪x, y'⟫ + ⟪x', y'⟫ ≤ dist x x' * dist y y' := by
  -- Scale the first difference and expand the square of the difference of the two.
  refine Real.le_mul_of_forall_two_mul_le_sq_add_sq dist_nonneg dist_nonneg fun t => ?_
  have expansion := (sq_nonneg _).trans (dist_coneAdd_coneAdd_sq_le_add (t • x) y' (t • x') y)
  simp only [dist_smul_smul, inner_smul_left, dist_comm y'] at expansion
  linarith

/-- The function `⟪x, ·⟫` is `‖x‖`-Lipschitz, in one-sided form. -/
theorem inner_sub_inner_le (x y y' : X) : ⟪x, y⟫ - ⟪x, y'⟫ ≤ ‖x‖ * dist y y' := by
  simpa [norm_def] using inner_sub_sub_add_le_dist_mul_dist x 0 y y'

/-- Moving a point by at most `ε` increases its inner product with `u` by at most `ε * ‖u‖`. -/
theorem inner_le_inner_add_of_dist_le {x y : X} {ε : ℝ} (h : dist x y ≤ ε) (u : X) :
    ⟪y, u⟫ ≤ ⟪x, u⟫ + ε * ‖u‖ := by
  have lipschitz := inner_sub_inner_le u y x
  rw [inner_comm u, inner_comm u, dist_comm] at lipschitz
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg u)]

/-- The Cauchy–Schwarz inequality. -/
theorem inner_le_norm_mul_norm (x y : X) : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := by
  simpa [norm_def] using inner_sub_inner_le x y 0

/-! ### Near equality in the Cauchy–Schwarz inequality

One point is compared with a large multiple `t` of another, by the law of cosines. The error tends
to zero with `1 / t`. -/

/-- Stability of the case of equality in Cauchy–Schwarz. If `y` and `x / t` have norm at most `ρ`,
with `t > 0`, then `⟪y, x⟫ ≤ t ρ²`, with equality only for `x = t • y`. If `⟪y, x⟫` falls short of
this bound by at most `e`, then `d(y, x / t)² ≤ 2 e / t`. So for a bounded error `e` and large `t`,
`x / t` is near `y`. -/
theorem dist_inv_smul_sq_le {x y : X} {t : ℝ≥0} (pos : 0 < t) {ρ e : ℝ} (hy : ‖y‖ ≤ ρ)
    (hx : ‖t⁻¹ • x‖ ≤ ρ) (le : t * ρ ^ 2 - e ≤ ⟪y, x⟫) : dist y (t⁻¹ • x) ^ 2 ≤ 2 * e / t := by
  grw [dist_sq_eq, inner_smul_right, hy, hx, ← le]
  · exact le_of_eq (by push_cast; field)
  all_goals exact norm_nonneg _

/-! ### Convex combinations -/

/-- **The CAT(0) comparison inequality.** For `a + b = 1`, the distance from `z` to `a • x ∔ b • y`
is at most the corresponding distance in a plane triangle with the same side lengths as
`z, x, y`. -/
theorem dist_combination_sq_le {a b : ℝ≥0} (hab : a + b = 1) (z x y : X) :
    dist z (a • x ∔ b • y) ^ 2 ≤ a * dist z x ^ 2 + b * dist z y ^ 2 - a * b * dist x y ^ 2 := by
  have superadditive := inner_add_inner_le z (a • x) (b • y)
  simp only [dist_sq_eq, norm_coneAdd_sq, norm_smul, inner_smul_smul, inner_smul_right _ z,
    show (a : ℝ) = 1 - b from eq_sub_of_add_eq (mod_cast hab)] at superadditive ⊢
  linarith

/-- A set is (geodesically) convex if, with any two points `x` and `y`, it contains the points
`a • x ∔ b • y`, `a + b = 1`, of the geodesic between them. -/
def IsConvex (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ a b : ℝ≥0, a + b = 1 → a • x ∔ b • y ∈ K

end CatZeroCone
