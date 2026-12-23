import Lib.CatZero.Associativity
import Lib.CatZero.Projection

/-!
# Subcones and gradients on a CAT(0) cone

This file gives the substitute for the Riesz representation theorem in a CAT(0) cone `X`; it is how
nearest points and Harder–Narasimhan filtrations are characterised in steps 5 (Digits) and 6 (Lift).
A *gradient* of a real function `f` on a subset `K` is a point `b ∈ K` with `f z ≤ ⟪b, z⟫` for all
`z ∈ K` and `f b = ‖b‖²`. The word is from Alexandrov geometry, where `X` is a tangent cone and `f`
the differential of a concave function; so here the base point is the apex.

If `f - f'` is `δ`-Lipschitz, gradients of `f` and `f'` are within `δ` of each other
(`IsGradientOn.dist_le_of_lipschitz_sub`): evaluate the bound for each function at the gradient of
the other. So a gradient is unique. Main result (`IsSubcone.isGradientOn_gradientOn`): a continuous,
homogeneous and superadditive function with `f ≤ C ‖·‖` has a gradient on every *subcone* `K`, a
closed set that contains the apex and is stable under scaling and `∔` (`IsSubcone`). It is the point
of `K` where `‖·‖² - 2 f` is least.

Uses: the nearest point of an embedded cone is the gradient of `⟪x, ·⟫` (`Lib.CatZero.Embedding`),
and a gradient of `⟪x, ·⟫ - f` is the proximal point of `f` at `x`.
The Harder–Narasimhan filtration is the gradient (`gradientOn`) of the parabolic degree on the
filtrations of finite degree; it is shown to exist directly, in
`New.Foundations.Sections.HarderNarasimhan`.

Reference: Alexander, Kapovitch, Petrunin, Alexandrov geometry (arXiv 1903.08539), 2019, 11.4.1,
11.4.7; cf. Cornut, On Harder-Narasimhan filtrations and their compatibility with tensor products,
2018; Bačák, Old and new challenges in Hadamard spaces (arXiv 1807.01355), 2018, §3.5.
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {K : Set X} {f f' : X → ℝ} {b b' : X}

/-! ### Subcones -/

/-- A *subcone* is a closed subset that contains the apex and is stable under nonnegative multiples
and `∔`. In a Hilbert space this is a nonempty closed convex cone. A subcone is again a CAT(0) cone
(`IsSubcone.catZeroCone`); an example is formed by the families of filtrations that depend only on
a given random variable. -/
structure IsSubcone (K : Set X) : Prop where
  isClosed : IsClosed K
  zero_mem : (0 : X) ∈ K
  smul_mem : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K
  coneAdd_mem : ∀ x ∈ K, ∀ y ∈ K, x ∔ y ∈ K

/-- A subcone is a CAT(0) cone, with the restricted distance, scaling, inner product and sum. -/
@[reducible] def IsSubcone.catZeroCone (h : IsSubcone K) : CatZeroCone K where
  toCompleteSpace := h.isClosed.completeSpace_coe
  zero := ⟨0, h.zero_mem⟩
  smul c x := ⟨c • x.1, h.smul_mem c _ x.2⟩
  inner x y := ⟪x.1, y.1⟫
  coneAdd x y := ⟨x.1 ∔ y.1, h.coneAdd_mem _ x.2 _ y.2⟩
  inner_eq x y := inner_def x.1 y.1
  inner_smul_left a x y := inner_smul_left a x.1 y.1
  inner_add_inner_le z x y := inner_add_inner_le z.1 x.1 y.1
  inner_coneAdd_self_le x y := inner_coneAdd_self_le x.1 y.1

theorem IsSubcone.isConvex (h : IsSubcone K) : IsConvex K := fun x hx y hy a b _ =>
  h.coneAdd_mem _ (h.smul_mem a x hx) _ (h.smul_mem b y hy)

theorem isSubcone_univ : IsSubcone (univ : Set X) := by constructor <;> simp

theorem IsSubcone.inter {L : Set X} (h : IsSubcone K) (h' : IsSubcone L) : IsSubcone (K ∩ L) where
  isClosed := h.isClosed.inter h'.isClosed
  zero_mem := ⟨h.zero_mem, h'.zero_mem⟩
  smul_mem a x hx := ⟨h.smul_mem a x hx.1, h'.smul_mem a x hx.2⟩
  coneAdd_mem x hx y hy := ⟨h.coneAdd_mem x hx.1 y hy.1, h'.coneAdd_mem x hx.2 y hy.2⟩

/-! ### Gradients -/

/-- The point `b ∈ K` is the *gradient* of `f` on `K`: the function `⟪b, ·⟫` bounds `f` above on
`K`, with equality at `b`. For a continuous linear form on a Hilbert space, this is the vector given
by the Riesz representation theorem. For `f = ⟪x, ·⟫` on a closed convex cone `K` in a Hilbert space
it is the projection of `x` to `K`, and the bound can be strict: for `x = -1` and the half-line
`K = [0, ∞)` in `ℝ` the gradient is `0`. -/
structure IsGradientOn (K : Set X) (f : X → ℝ) (b : X) : Prop where
  /-- The gradient lies in `K`. -/
  mem : b ∈ K
  /-- The inner product with the gradient bounds `f` above on `K`. -/
  le_inner : ∀ z ∈ K, f z ≤ ⟪b, z⟫
  /-- The bound is attained at the gradient itself; the reverse inequality is `le_inner` at `b`. -/
  norm_sq_le : ‖b‖ ^ 2 ≤ f b

namespace IsGradientOn

variable (hb : IsGradientOn K f b)
include hb

/-- The value of a function at its gradient is the squared norm of the gradient. -/
theorem apply_self_eq_norm_sq : f b = ‖b‖ ^ 2 :=
  ((hb.le_inner b hb.mem).trans_eq (inner_self b)).antisymm hb.norm_sq_le

/-- Let `b` and `b'` be gradients of `f` and `f'` on `K`, and `δ ≥ 0`. If `f - f'` increases from
`b'` to `b` by at most `δ * dist b b'`, for instance if it is `δ`-Lipschitz, then
`dist b b' ≤ δ`. -/
theorem dist_le_of_lipschitz_sub (hb' : IsGradientOn K f' b') {δ : ℝ}
    (lipschitz : f b - f' b - (f b' - f' b') ≤ δ * dist b b') (hδ : 0 ≤ δ) : dist b b' ≤ δ := by
  -- Evaluate the bound for each function at the gradient of the other.
  have sq_le : dist b b' ^ 2 ≤ δ * dist b b' := by
    linarith [dist_sq_eq b b', hb.norm_sq_le, hb'.norm_sq_le, hb.le_inner b' hb'.mem,
      hb'.le_inner b hb.mem, inner_comm b b']
  nlinarith only [sq_le, hδ]

/-- If `f b ≤ C ‖b‖` with `C ≥ 0`, the gradient has norm at most `C`. -/
theorem norm_le {C : ℝ} (le : f b ≤ C * ‖b‖) (nonneg : 0 ≤ C) : ‖b‖ ≤ C := by
  -- Cancel `‖b‖` in `‖b‖ ^ 2 ≤ C ‖b‖`.
  nlinarith only [hb.norm_sq_le.trans le, nonneg]

/-- **Recognising the gradient.** A point `z ∈ K` with `‖z‖² ≤ f z` that is no shorter than the
gradient is the gradient. -/
theorem eq_of_norm_le {z : X} (mem : z ∈ K) (short : ‖b‖ ≤ ‖z‖) (full : ‖z‖ ^ 2 ≤ f z) :
    b = z :=
  eq_of_norm_le_of_sq_le_inner short le_rfl (full.trans (hb.le_inner z mem))

/-- A function has at most one gradient on `K`. -/
theorem unique (hb' : IsGradientOn K f b') : b' = b :=
  dist_le_zero.1 (hb'.dist_le_of_lipschitz_sub hb (by simp) le_rfl)

end IsGradientOn

variable (K f) in
/-- The gradient of `f` on `K` if there is one (`IsGradientOn.gradientOn_eq`), and an arbitrary
point otherwise. -/
noncomputable def gradientOn : X := Classical.epsilon (IsGradientOn K f)

/-- A gradient of `f` on `K` is the chosen one. -/
theorem IsGradientOn.gradientOn_eq (hb : IsGradientOn K f b) : gradientOn K f = b :=
  hb.unique (Classical.epsilon_spec ⟨b, hb⟩)

/-- **Existence of gradients** (Riesz). Let `f` be continuous, homogeneous for scalars `t ≥ 0`,
superadditive for `∔`, and at most `C * ‖·‖` for some `C`. Then `f` has a gradient on every subcone
`K`, so `gradientOn K f` is that gradient. -/
theorem IsSubcone.isGradientOn_gradientOn (hK : IsSubcone K) (continuous : Continuous f) {C : ℝ}
    (bound : ∀ x, f x ≤ C * ‖x‖) (smul : ∀ (t : ℝ≥0) x, f (t • x) = t * f x)
    (add : ∀ x y, f x + f y ≤ f (x ∔ y)) : IsGradientOn K f (gradientOn K f) := by
  -- The function `φ = ‖·‖ ^ 2 - 2 f` is strongly convex and at least `-C ^ 2`.
  let φ (x : X) := ‖x‖ ^ 2 - 2 * f x
  have bounded : -C ^ 2 ∈ lowerBounds (φ '' K) := forall_mem_image.2 fun x _ => by
    linarith [bound x, two_mul_le_add_sq C ‖x‖]
  have strong (x y) (s t : ℝ≥0) (sum : s + t = 1) :
      φ (s • x ∔ t • y) ≤ s * φ x + t * φ y - s * t * dist x y ^ 2 := by
    simp only [φ, norm_def, dist_comm _ (0 : X)]
    grw [dist_combination_sq_le sum, ← add, smul, smul]
    exact le_of_eq (by ring)
  obtain ⟨b, mem, least⟩ : ∃ b ∈ K, ∀ y ∈ K, φ b + dist b y ^ 2 ≤ φ y :=
    hK.isConvex.exists_add_dist_sq_le hK.isClosed ⟨0, hK.zero_mem⟩ (by fun_prop) ⟨_, bounded⟩ strong
  -- Compare its minimum at `b` with the values at `b ∔ z` and at the apex.
  refine Classical.epsilon_spec ⟨b, mem, fun z hz => ?_, ?_⟩
  · have grows : φ b + ‖z‖ ^ 2 ≤ φ (b ∔ z) :=
      dist_self_coneAdd b z ▸ least _ (hK.coneAdd_mem b mem z hz)
    linarith [norm_coneAdd_sq b z, add b z]
  · have grows : φ b + ‖b‖ ^ 2 ≤ φ 0 := least 0 hK.zero_mem
    have zero : φ 0 = 0 := by simpa [φ] using smul 0 0
    linarith

end CatZeroCone
