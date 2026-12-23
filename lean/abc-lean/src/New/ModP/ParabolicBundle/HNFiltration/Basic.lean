import Lib.CatZero.Basic
import New.ModP.ParabolicBundle.ParabolicDegree

/-!
# The Harder–Narasimhan filtration for real weights

This is the main file of `New.ModP.ParabolicBundle`, a tool of step 5 of the overview (Digits); the
plan is in `LimitBundleFiltration`. It defines the Harder–Narasimhan (HN) filtration `h` of `O ⊗ W`
on `ℙ¹` with real parabolic weights. `K` is any infinite field and `W` (`M` in the code) a rank
module. A *weight* `z v`, placed at the marked point `ν v`, is a whole filtration of `W`, or a limit
of such in a cone `X` (`WeightCone`). For integer weights one has the filtration by slopes, with the
slopes as jumps, and `h` is a rescaled limit of these; see `hnFiltration`. Over `𝔽̄_p` integer
weights give `h` the fibres of their own filtration by slopes
(`fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration`).

The *parabolic degree* of a limit bundle filtration `ξ` is the sum of its local terms at the `ν v`
minus the degree of its quotients. The product `⟪h, ξ⟫` is that of filtrations at the generic point
of `ℙ¹`, in the limit, and `const y` is the filtration with all fibres `y`. Main theorem
(`isGradientOn_hnFiltration`; known in finite length: Cornut 2018, Prop. 6): each `ξ` of finite
degree has parabolic degree at most `⟪h, ξ⟫`, with equality at `h`. Choosing `ξ` well gives the laws
below: `h` is Lipschitz in the weights, and constant for one or two marked points or balanced
weights. Read next `Frobenius` (over `𝔽̄_p` integer weights suffice), `FullContact` (the fibres
determine `h`) and `Perturbation` (moving one weight).
-/

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit MetricLatticeHom
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

open WeightCone LimitBundleFiltration
open RealFiltration (IsIntegralApproximation)

variable {K : Type} [Field K] [Infinite K] {M : RankModule K} {X : Type*} [CatZeroCone X]
  [WeightCone K M X] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The Harder–Narasimhan filtration of the trivial bundle `O ⊗ W` on `ℙ¹` with real parabolic
weights `z v` at distinct points `ν v`: the gradient of the parabolic degree, as for integer
weights. It is a limit of that case (`exists_isGradientOn_parabolicDegree`). The cone `X` of the
`z v` comes with real numbers `q_k → ∞` (`scale`). Take any integer weights `z_k` with
`z_k / q_k → z`, such as `⌊q_k z⌋`, divide their Harder–Narasimhan filtrations by `q_k`, and take
the ultralimit over `k`.

The fibre `h(s) = h.fibre s` at a point `s` of `ℙ¹` lies in `X`, so that it can serve as a weight
again. In the main case, where `X` consists of the filtrations of `W` over `𝔽̄_p`, it is just the
limit `h.limitFibre s` of the rescaled fibres (`limitFibre_hnFiltration`).

If the weights have a common basis, the result is the constant `z v₁ ∔ z v₂ ∔ ⋯`. For an example
that is not constant, over `𝔽̄_p`, put the jump `1` on three distinct lines of `K²` at `0, 1, ∞`.
The subbundle `L ≅ O(-1)` through the three lines has the parabolic slope `3 - 1 = 2`, and the
quotient has the slope `1`. The fibre at `s` has the jump `2` on `L(s)` and `1` on the quotient
(`fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration`). As `dim W = 1` in a rank module, a line
of `K²` has the dimension `1 / 2`, so `‖h‖² = (2² + 1²) / 2 = 5 / 2`. -/
noncomputable def hnFiltration (ν : ι ↪ OnePoint K) (z : ι → X) : LimitBundleFiltration X :=
  gradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z)

variable (ν : ι ↪ OnePoint K) (z z' : ι → X) (s : OnePoint K)

/-- **The variational principle.** The limit bundle filtration `h = hnFiltration ν z` has finite
degree, every `ξ` of finite degree has parabolic degree at most `⟪h, ξ⟫`, and equality holds at
`ξ = h`. These properties determine `h` (`IsGradientOn.unique`); we say that `h` is the *gradient*
of the parabolic degree. Before the limit, for integer weights and `ξ` with the jump `1` on one
subbundle and `0` on the quotient, this is the classical bound for the degree of a subbundle by the
slopes that `h` induces on it. -/
theorem isGradientOn_hnFiltration :
    IsGradientOn {ξ | ξ.HasFiniteDegree} (parabolicDegree ν z) (hnFiltration ν z) := by
  choose w R model using fun v => exists_isIntegralApproximation (z v)
  obtain ⟨η, -, gradient⟩ := exists_isGradientOn_parabolicDegree ν model
  rwa [hnFiltration, gradient.gradientOn_eq]

/-! ### Integral approximations, subcones and covers -/

variable {z} in
/-- **The filtration is a limit of those for integer weights.** For every integral approximation of
the weights `z`, the fibres at `s` of the Harder–Narasimhan filtrations are an integral
approximation of the limit fibre of `hnFiltration ν z`. -/
theorem isIntegralApproximation_limitFibre {w : ι → ℕ → M.Filtration} {R : ι → ℕ → ℕ}
    (h : ∀ v, IsIntegralApproximation (scale X) (toUltralimit (z v)) (w v) (R v)) :
    IsIntegralApproximation (scale X) ((hnFiltration ν z).limitFibre s)
      (fun k => (harderNarasimhanFiltration ν (w · k)).fibre s) (∑ v, R v ·) := by
  obtain ⟨η, approximation, gradient⟩ := exists_isGradientOn_parabolicDegree ν h
  rw [hnFiltration, gradient.gradientOn_eq]
  exact approximation.map (Subbundle.fibre s)

section Subcone

variable {Y : Type*} [CatZeroCone Y] {j : Y → X} (hj : IsConeEmbedding j) (y : ι → Y)

/-- Let a cone `Y` be embedded by `j` in a cone of weights `X`, and so be a cone of weights
(`WeightCone.comap`). The weights `y` and `j ∘ y` give the same parabolic degree, so the same
Harder–Narasimhan filtration. -/
theorem hnFiltration_comap : letI := comap hj
    hnFiltration ν y = hnFiltration ν (j <| y ·) := by
  unfold hnFiltration parabolicDegree localParabolicDegree
  rfl

/-- **A Harder–Narasimhan fibre that lies in a subcone is the fibre computed there.** Compute the
fibre at `s` of the Harder–Narasimhan filtration for weights `y v ∈ Y` in the larger cone `X`. If it
is a point `w` of `Y`, then `w` is also the fibre computed in `Y`. -/
theorem fibre_hnFiltration_comap {w : Y} (eq : j w = (hnFiltration ν (j <| y ·)).fibre s) :
    letI := comap hj
    (hnFiltration ν y).fibre s = w := by
  -- The point `w` is nearest to the limit of the fibres among the points of `X`, hence among those
  -- of `Y`.
  let := comap hj
  refine ((isConeEmbedding_toUltralimit Y).eq_nearest_of_dist_le ?_).symm
  rw [hnFiltration_comap ν hj]
  exact (congrArg (dist _ <| toUltralimit ·) eq).trans_le
    ((isConeEmbedding_toUltralimit X).dist_apply_nearest_le ..)

end Subcone

section Naturality

variable {ν} {φ : RationalMap K} {ν' : κ ↪ OnePoint K} {j : κ → ι} {m : κ → ℕ}
  (cover : φ.HasFibres ν' ν j m) (f : M.Hom M) {g : X → X}
  (induced : ∀ u, toUltralimit (g u) = f.subspaceHom.mapUltralimit (toUltralimit u))

include cover induced in
/-- **Naturality of the limit fibres.** Let the points `ν' w`, with multiplicities `m w`, be the
preimages under the rational map `φ` of the marked points, `ν' w` lying over `ν (j w)`
(`HasFibres`). Let the map `g` of the cone of weights be induced by a map `f` of the rank module to
itself. The weights `m w • g (z (j w))` at the `ν' w` have at `s` the limit fibre `deg φ` times the
image of that for `z` at `φ s`. -/
theorem limitFibre_hnFiltration_naturality :
    (hnFiltration ν' fun w => (m w : ℝ≥0) • g (z (j w))).limitFibre s =
      (φ.degree : ℝ≥0) • f.subspaceHom.mapUltralimit ((hnFiltration ν z).limitFibre (φ s)) := by
  -- Let `x` be an integral approximation of `z`. The multiples of its images approximate the new
  -- weights.
  choose x R model using fun v => exists_isIntegralApproximation (z v)
  have weights (w) : IsIntegralApproximation (scale X) (toUltralimit ((m w : ℝ≥0) • g (z (j w))))
      (fun k => (m w : ℝ≥0) • (x (j w) k).map f.subspaceHom) (m w * R (j w) ·) := by
    rw [(isConeEmbedding_toUltralimit X).map_smul, induced]
    exact ((model (j w)).map _).natCast_smul (m w)
  -- So both sides are approximated by fibres for integer weights, and for these the law is known.
  have left := isIntegralApproximation_limitFibre ν' s weights
  have right :=
    ((isIntegralApproximation_limitFibre ν (φ s) model).map f.subspaceHom).natCast_smul φ.degree
  exact left.represents.unique right.represents fun k => by
    rw [fibre_harderNarasimhanFiltration_naturality (model · |>.hasIntegerJumps k) s f cover]

include cover in
/-- **Pull-back along a cover.** The weights `m w • z (j w)` at the preimages `ν' w` of the marked
points have at `s` the fibre `deg φ` times that for `z` at `φ s`. Example: for `φ t = t²` in
characteristic not `2`, a weight at `0` is doubled and a weight at `1` is placed at `1` and at
`-1`. -/
theorem fibre_hnFiltration_pullback : (hnFiltration ν' fun w => (m w : ℝ≥0) • z (j w)).fibre s =
    (φ.degree : ℝ≥0) • (hnFiltration ν z).fibre (φ s) := by
  -- Take the identity of the module, which induces the identity on limits.
  have same (ξ : Ultrapower M.Filtration) : (1 : M.Hom M).subspaceHom.mapUltralimit ξ = ξ :=
    (represents_mapUltralimit _ ξ.represents_out).unique ξ.represents_out fun _ => rfl
  have limit : (hnFiltration ν' fun w => (m w : ℝ≥0) • z (j w)).limitFibre s =
      (φ.degree : ℝ≥0) • (hnFiltration ν z).limitFibre (φ s) := by
    rw [limitFibre_hnFiltration_naturality z s cover 1 (g := (·)) (by simp [same]), same]
  -- The fibre is the point of `X` nearest to the limit fibre, which commutes with multiples.
  rw [fibre, fibre, limit, IsConeEmbedding.nearest_smul]

include induced in
/-- **Maps of modules.** Let the map `g` of the cone of weights be induced by a map `f` of the rank
module to itself. If the limit of the fibres at `s` lies in the cone, the fibre for the images of
the weights is the image of the fibre. -/
theorem fibre_hnFiltration_map
    (converges : (hnFiltration ν z).limitFibre s = toUltralimit ((hnFiltration ν z).fibre s)) :
    (hnFiltration ν (g <| z ·)).fibre s = g ((hnFiltration ν z).fibre s) := by
  -- Use naturality for the identity map of `ℙ¹`, whose degree and multiplicities are `1`.
  classical
  have identity : (RationalMap.mobius 1).HasFibres ν ν id 1 :=
    RationalMap.hasFibres_mobius 1 fun _ => one_smul ..
  have limit : (hnFiltration ν (g <| z ·)).limitFibre s =
      f.subspaceHom.mapUltralimit ((hnFiltration ν z).limitFibre s) := by
    simpa using limitFibre_hnFiltration_naturality z s identity f induced
  -- The right side is the image of the fibre, a point of the cone.
  rw [converges, ← induced] at limit
  exact fibre_eq_of_limitFibre_eq limit

end Naturality

/-- If the Möbius map `γ` takes the marked points `ν'` to the marked points `ν`, the fibre at `s`
for `ν'` is the fibre at `γ • s` for `ν`. -/
theorem fibre_hnFiltration_mobius [DecidableEq K] (γ : GL (Fin 2) K) {ν' : ι ↪ OnePoint K}
    (hν : ∀ v, γ • ν' v = ν v) :
    (hnFiltration ν' z).fibre s = (hnFiltration ν z).fibre (γ • s) := by
  simpa using! fibre_hnFiltration_pullback z s (RationalMap.hasFibres_mobius γ hν)

/-! ### Consequences of the variational principle -/

/-- **Lipschitz bound.** The distance of the filtrations of `z` and `z'` is at most the sum of the
distances of the weights. Apply the variational principle of each filtration to the other. -/
theorem dist_hnFiltration_le :
    dist (hnFiltration ν z) (hnFiltration ν z') ≤ ∑ v, dist (z v) (z' v) := by
  refine (isGradientOn_hnFiltration ν z).dist_le_of_lipschitz_sub (isGradientOn_hnFiltration ν z')
    ?_ (by positivity)
  -- The degrees cancel, and the local term at `ν v` changes by a `dist (z v) (z' v)`-Lipschitz
  -- function.
  simp only [parabolicDegree, sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact Finset.sum_le_sum fun v _ => localParabolicDegree_sub_sub_le ..

/-- The Lipschitz bound `dist_hnFiltration_le` holds for the fibres at each point. -/
theorem dist_fibre_hnFiltration_le :
    dist ((hnFiltration ν z).fibre s) ((hnFiltration ν z').fibre s) ≤ ∑ v, dist (z v) (z' v) :=
  (dist_fibre_le _ _ s).trans (dist_hnFiltration_le ν z z')

@[fun_prop] theorem continuous_hnFiltration : Continuous fun z : ι → X => hnFiltration ν z := by
  refine (LipschitzWith.of_dist_le_mul (K := Fintype.card ι) fun z z' => ?_).continuous
  grw [dist_hnFiltration_le, dist_le_pi_dist z z']
  simp

/-- The inequality of the variational principle, for `ξ` of finite degree. -/
theorem parabolicDegree_le_inner_hnFiltration {ξ : LimitBundleFiltration X}
    (hξ : ξ.HasFiniteDegree) :
    parabolicDegree ν z ξ ≤ ⟪ξ, hnFiltration ν z⟫ :=
  ((isGradientOn_hnFiltration ν z).le_inner ξ hξ).trans_eq (inner_comm ..)

/-- The variational principle for `ξ = const u`: `∑ ⟪z v, u⟫ ≤ ⟪h, const u⟫`. -/
theorem sum_inner_le_inner_hnFiltration (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪hnFiltration ν z, const u⟫ := by
  rw [← parabolicDegree_const ν]
  exact (isGradientOn_hnFiltration ν z).le_inner _ (hasFiniteDegree_const _)

/-- The inner products of the weights with `u` add up to at most that of any fibre with `u`. -/
theorem sum_inner_le_inner_fibre_hnFiltration (u : X) :
    ∑ v, ⟪z v, u⟫ ≤ ⟪(hnFiltration ν z).fibre s, u⟫ :=
  (sum_inner_le_inner_hnFiltration ν z u).trans (inner_const_le_inner_fibre _ s u)

/-- The variational principle for the weights `z v ∔ y v`, with (C3) at each marked point: the inner
product of `ξ` with their filtration is at least the parabolic degree of `ξ` for the `z v` plus
`∑ ⟪ξ, const (y v)⟫`, where `const y` has all fibres `y`. -/
theorem parabolicDegree_add_sum_inner_le {ξ : LimitBundleFiltration X} (hξ : ξ.HasFiniteDegree)
    (y : ι → X) : parabolicDegree ν z ξ + ∑ v, ⟪ξ, const (y v)⟫ ≤
      ⟪ξ, hnFiltration ν fun v => z v ∔ y v⟫ := by
  grw [← parabolicDegree_le_inner_hnFiltration ν _ hξ, parabolicDegree, parabolicDegree,
    sub_add_eq_add_sub, ← Finset.sum_add_distrib, localParabolicDegree_add_inner_le]

variable {ν z z'} in
/-- **Steepest gain.** Let the weights `z'` be within `c ‖ξ‖` of `z` in all, and let the parabolic
degree of `ξ` rise by `c ‖ξ‖²` from `z` to `z'`, the most that this distance allows. If `ζ` has
finite degree, then its parabolic degree for `z` plus `c ⟪ξ, ζ⟫` is at most its inner product with
the filtration of `z'`. The reason is that the parabolic degree of `ζ` rises by at least `c ⟪ξ, ζ⟫`,
as if the move from `z` to `z'` were the vector `c ξ`. -/
theorem parabolicDegree_add_mul_inner_le {c : ℝ≥0} {ξ ζ : LimitBundleFiltration X}
    (near : ∑ v, dist (z' v) (z v) ≤ c * ‖ξ‖)
    (rises : c * ‖ξ‖ ^ 2 ≤ parabolicDegree ν z' ξ - parabolicDegree ν z ξ)
    (finite : ζ.HasFiniteDegree) :
    parabolicDegree ν z ζ + c * ⟪ξ, ζ⟫ ≤ ⟪ζ, hnFiltration ν z'⟫ := by
  -- The degrees cancel, so the rise is a homogeneous and Lipschitz function of the filtration.
  let rise (η) := ∑ v, (localParabolicDegree (ν v) (z' v) η - localParabolicDegree (ν v) (z v) η)
  have rise_eq (η) : parabolicDegree ν z' η - parabolicDegree ν z η = rise η := by
    simp [rise, parabolicDegree]
  have lipschitz (t : ℝ≥0) := calc rise ξ - t * rise ζ
    _ = rise ξ - rise (t • ζ) := by
        simp only [rise, localParabolicDegree_smul_right, Finset.mul_sum, mul_sub]
    _ ≤ dist ξ (t • ζ) * (c * ‖ξ‖) := by
        grw [← Finset.sum_sub_distrib, localParabolicDegree_sub_sub_le, ← Finset.sum_mul, near,
          mul_comm]
  have steepest : c * ⟪ξ, ζ⟫ ≤ rise ζ :=
    mul_inner_le_of_lipschitz ζ c.coe_nonneg lipschitz (rises.trans_eq (rise_eq ξ))
  linarith [rise_eq ζ, parabolicDegree_le_inner_hnFiltration ν z' finite]

/-- **The second-order bound.** Let `h` be the filtration of the weights `z`, and put weights `y w`
at further marked points. Then the squared norm of the filtration becomes at most
`‖h‖ ^ 2 + 2 c + δ ^ 2`, like that of a sum `h + u`. Here `δ`, the sum of the norms of the `y w`,
takes the place of `‖u‖`, and `c`, the sum of the local parabolic degrees of `h` for the `y w`, that
of `⟪u, h⟫`. It is used to bound `c` from below. -/
theorem norm_hnFiltration_sumElim_sq_le (ν : ι ⊕ κ ↪ OnePoint K) (z : ι → X) (y : κ → X) :
    letI h := hnFiltration (.trans .inl ν) z
    ‖hnFiltration ν (Sum.elim z y)‖ ^ 2 ≤
      ‖h‖ ^ 2 + 2 * ∑ w, localParabolicDegree (ν (.inr w)) (y w) h + (∑ w, ‖y w‖) ^ 2 := by
  -- The new weights add `c ξ` to the parabolic degree, a Lipschitz function of `ξ`. Test the new
  -- filtration `h'` with the variational principles for both weights.
  set h := hnFiltration (.trans .inl ν) z
  set h' := hnFiltration ν (Sum.elim z y)
  let c (ξ) := ∑ w, localParabolicDegree (ν (.inr w)) (y w) ξ
  have gradient := isGradientOn_hnFiltration ν (Sum.elim z y)
  have new : ‖h'‖ ^ 2 ≤ ⟪h', h⟫ + c h' := by
    grw [gradient.norm_sq_le, ← parabolicDegree_le_inner_hnFiltration _ z gradient.mem]
    simp [c, h', parabolicDegree, sub_add_eq_add_sub]
  have lipschitz : c h' - c h ≤ (∑ w, ‖y w‖) * dist h' h := by
    grw [← Finset.sum_sub_distrib, localParabolicDegree_sub_le_norm_mul_dist, Finset.sum_mul]
  linarith [two_mul_le_add_sq (∑ w, ‖y w‖) (dist h' h), dist_sq_eq h' h]

/-- The norm and the degree of the filtration `h` are bounded together:
`‖h‖² + 2 deg h ≤ (∑ ‖z v‖)²`. -/
theorem norm_hnFiltration_sq_add_two_mul_degree_le :
    ‖hnFiltration ν z‖ ^ 2 + 2 * (hnFiltration ν z).degree ≤ (∑ v, ‖z v‖) ^ 2 := by
  -- The parabolic degree of `h` is `‖h‖ ^ 2`, and each local term is at most `‖z v‖ ‖h‖`.
  set h := hnFiltration ν z
  have attained : ‖h‖ ^ 2 ≤ (∑ v, ‖z v‖) * ‖h‖ - h.degree := by
    grw [(isGradientOn_hnFiltration ν z).norm_sq_le, parabolicDegree,
      localParabolicDegree_le_norm_mul_norm, Finset.sum_mul]
  linarith [two_mul_le_add_sq (∑ v, ‖z v‖) ‖h‖]

/-- The norm of the filtration is at most the sum of the norms of the weights. -/
theorem norm_hnFiltration_le : ‖hnFiltration ν z‖ ≤ ∑ v, ‖z v‖ := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun _ _ => dist_nonneg)
  linarith [norm_hnFiltration_sq_add_two_mul_degree_le ν z, (hnFiltration ν z).degree_nonneg]

/-- The same bound holds for the fibres at each point. -/
theorem norm_fibre_hnFiltration_le : ‖(hnFiltration ν z).fibre s‖ ≤ ∑ v, ‖z v‖ :=
  (norm_fibre_le ..).trans (norm_hnFiltration_le ν z)

/-- Marked points that carry the zero filtration may be dropped, and the marked points may be
relabelled. -/
theorem hnFiltration_comp_of_eq_zero (e : κ ↪ ι) (zero : ∀ v ∉ Set.range e, z v = 0) :
    hnFiltration (e.trans ν) (fun k => z (e k)) = hnFiltration ν z := by
  -- Both are the gradient of one function.
  have same : parabolicDegree (e.trans ν) (fun k => z (e k)) = parabolicDegree ν z :=
    funext fun ξ => congrArg (· - ξ.degree) <| Fintype.sum_of_injective e e.injective _ _
      (fun v off => by rw [zero v off, localParabolicDegree_zero_left]) fun _ => rfl
  rw [hnFiltration, same, hnFiltration]

/-- Let the Möbius map `γ` take the marked points `ν'` to the marked points `ν`, renumbered by `e`.
Then the fibre at `s` for `ν'` and the renumbered weights is the fibre at `γ • s` for `ν`. -/
theorem fibre_hnFiltration_mobius_equiv [DecidableEq K] (γ : GL (Fin 2) K) {ν' : κ ↪ OnePoint K}
    (e : κ ≃ ι) (hν : ∀ w, γ • ν' w = ν (e w)) :
    (hnFiltration ν' (z <| e ·)).fibre s = (hnFiltration ν z).fibre (γ • s) := calc
  _ = (hnFiltration (e.toEmbedding.trans ν) (z <| e ·)).fibre (γ • s) :=
      fibre_hnFiltration_mobius _ _ s γ hν
  _ = _ := congrArg (·.fibre (γ • s)) (hnFiltration_comp_of_eq_zero ν z e.toEmbedding (by simp))

/-- If an affine map `u ↦ a u + b` permutes the marked points by `e`, then permuting the weights by
`e` moves the fibres by this map. -/
theorem fibre_hnFiltration_comp_equiv {a : K} (ne : a ≠ 0) (b : K) (e : ι ≃ ι)
    (nodes : ∀ v, (ν v).map (a * · + b) = ν (e v)) (u : K) :
    (hnFiltration ν (z <| e ·)).fibre u = (hnFiltration ν z).fibre (a * u + b : K) := by
  classical
  let γ : GL (Fin 2) K := .mkOfDetNeZero !![a, b; 0, 1] (by simpa)
  have affine (s : OnePoint K) : γ • s = s.map (a * · + b) := by
    cases s <;> simp [γ, OnePoint.smul_some_eq_ite, OnePoint.smul_infty_eq_ite]
  rw [fibre_hnFiltration_mobius_equiv ν z _ γ e fun v => (affine _).trans (nodes v), affine]
  rfl

/-! ### Shifting the weights

Adding multiples of one filtration `n` to the weights adds a multiple of `n` to the result, if the
inner product of `n` with the result is the sum of its inner products with the weights. -/

section Shift

variable {z} {n : X}

/-- **Shift.** If equality holds in `sum_inner_le_inner_fibre_hnFiltration` for `n` (`tight`), as it
does when `n` has a single jump `c` and `X` also contains the single jump `-c`, then adding
`a v • n` at each marked point adds `(∑ a v) • n` to the fibre. The fibre moves by at most the norm
of that term, and its inner product with `n` grows by the full amount. -/
theorem fibre_hnFiltration_coneAdd_smul_of_inner_le
    (tight : ⟪(hnFiltration ν z).fibre s, n⟫ ≤ ∑ v, ⟪z v, n⟫) (a : ι → ℝ≥0) :
    (hnFiltration ν fun v => z v ∔ a v • n).fibre s = (hnFiltration ν z).fibre s ∔ (∑ v, a v) • n :=
  eq_coneAdd_sum_smul rfl (dist_fibre_hnFiltration_le ..) tight
    (sum_inner_le_inner_fibre_hnFiltration ..)

/-- **Shifting a constant filtration.** Let the filtration of `z` be `const m`, and let equality
hold in `sum_inner_le_inner_hnFiltration` for `n` (`tight`). Then adding `a v • n` at each marked
point gives the constant filtration `m ∔ (∑ a v) • n`. -/
theorem hnFiltration_coneAdd_smul_eq_const {m : X} (constant : hnFiltration ν z = const m)
    (tight : ⟪m, n⟫ ≤ ∑ v, ⟪z v, n⟫) (a : ι → ℝ≥0) :
    hnFiltration ν (fun v => z v ∔ a v • n) = const (m ∔ (∑ v, a v) • n) := by
  -- The filtration moves by at most `∑ a v ‖n‖` (Lipschitz bound), and its inner product with
  -- `const n` grows by the full amount. So `(∑ a v) • const n` is added to it.
  rw [← inner_const_const, ← constant] at tight
  rw [const_coneAdd, const_smul, ← constant]
  exact eq_coneAdd_sum_smul (norm_eq := norm_const n) (dist_le := dist_hnFiltration_le ..)
    (before := tight) (after := sum_inner_le_inner_hnFiltration ν _ n)

end Shift

/-! ### Constant filtrations -/

variable {z} in
/-- **Recognising a constant.** If the filtration is no longer than `m` and `‖m‖² ≤ ∑ ⟪z v, m⟫`, it
is `const m`, as this sum is the parabolic degree of `const m`. -/
theorem hnFiltration_eq_const {m : X} (short : ‖hnFiltration ν z‖ ≤ ‖m‖)
    (sees : ‖m‖ ^ 2 ≤ ∑ v, ⟪z v, m⟫) : hnFiltration ν z = const m :=
  (isGradientOn_hnFiltration ν z).eq_of_norm_le (hasFiniteDegree_const m) (by rwa [norm_const])
    (by rwa [norm_const, parabolicDegree_const])

/-- The weights `a v • x` have the constant filtration `(∑ a v) • x`. -/
theorem hnFiltration_smul_eq_const_sum_smul (a : ι → ℝ≥0) (x : X) :
    hnFiltration ν (a · • x) = const ((∑ v, a v) • x) := by
  refine hnFiltration_eq_const ν ?_ ?_
  · simpa [CatZeroCone.norm_smul, Finset.sum_mul] using norm_hnFiltration_le ν (a · • x)
  · simp [← inner_self, CatZeroCone.inner_smul_left, Finset.sum_mul]

/-- **One marked point.** The filtration is the constant with the given weight. -/
theorem hnFiltration_punit (ν : Unit ↪ OnePoint K) (z : Unit → X) :
    hnFiltration ν z = const (z ()) := by
  simpa using hnFiltration_smul_eq_const_sum_smul ν 1 (z ())

/-- The variational principle for one marked point: if `ξ` has finite degree, its local parabolic
degree for `x` at `s` exceeds `⟪ξ, const x⟫` by at most the degree of `ξ`. -/
theorem LimitBundleFiltration.HasFiniteDegree.localParabolicDegree_le {ξ : LimitBundleFiltration X}
    (h : ξ.HasFiniteDegree) (s) (x : X) :
    localParabolicDegree s x ξ ≤ ⟪ξ, const x⟫ + ξ.degree := by
  simpa [parabolicDegree, hnFiltration_punit] using!
    parabolicDegree_le_inner_hnFiltration (.punit s) (fun _ : Unit => x) h

/-- Weights that are combinations `p v • x ∔ q v • y` of two points have a constant filtration,
their sum: shift the multiples of `x`. (Two flags have a common basis.) -/
theorem hnFiltration_smul_coneAdd_smul (p q : ι → ℝ≥0) (x y : X) :
    hnFiltration ν (fun v => p v • x ∔ q v • y) = const ((∑ v, p v) • x ∔ (∑ v, q v) • y) :=
  hnFiltration_coneAdd_smul_eq_const ν (hnFiltration_smul_eq_const_sum_smul ν p x)
    (by simp [CatZeroCone.inner_smul_left, Finset.sum_mul]) q

/-- With the weight `w` at one marked point and the same weight `u` at the `N` others, every fibre
is `w ∔ N u`. -/
theorem fibre_hnFiltration_elim_const {ν : OnePoint ι ↪ OnePoint K} {w u : X} :
    (hnFiltration ν (·.elim w fun _ => u)).fibre s = w ∔ (Fintype.card ι : ℝ≥0) • u := by
  -- These weights are the combinations `1 • w ∔ 0 • u` and `0 • w ∔ 1 • u`.
  have constant (ν : Option ι ↪ OnePoint K) :
      hnFiltration ν (·.elim w fun _ => u) = const (w ∔ (Fintype.card ι : ℝ≥0) • u) := by
    convert hnFiltration_smul_coneAdd_smul ν (·.elim 1 0) (·.elim 0 1) w u with (_ | _) <;> simp
  exact (congrArg (fibre · s) (constant ν)).trans (fibre_const ..)

/-- The fibre lies in the ball about the weight `w` at one marked point whose radius is the sum of
the norms of the other weights `z i`. -/
theorem dist_fibre_hnFiltration_elim_le (ν : Option ι ↪ OnePoint K) (w : X) :
    dist ((hnFiltration ν (·.elim w z)).fibre s) w ≤ ∑ i, ‖z i‖ := by
  -- If the other weights are `0`, the fibre is `w`. Each moves the fibre by at most its norm.
  have alone : (hnFiltration ν (·.elim w fun _ => 0)).fibre s = w := by
    simpa using! fibre_hnFiltration_elim_const (ν := ν) (w := w) (u := 0) s
  simpa [alone, ← CatZeroCone.norm_def] using
    dist_fibre_hnFiltration_le ν (·.elim w z) (·.elim w fun _ => 0) s

variable {ν z z'} in
/-- **Removing a summand of the filtration.** Let the weights `z'` have the filtration `c ξ ∔ n`
with `n` constant. Let `z` be within `c ‖ξ‖` of `z'`, and let the parabolic degree of `ξ` fall by
`c ‖ξ‖²` from `z'` to `z`, the most possible. If `‖n‖² ≤ ∑ ⟪z v, n⟫`, the filtration of `z` is
`n`. -/
theorem hnFiltration_eq_const_of_le_sub {c : ℝ≥0} {ξ : LimitBundleFiltration X} {n : X}
    (added : hnFiltration ν z' = c • ξ ∔ const n) (near : ∑ v, dist (z' v) (z v) ≤ c * ‖ξ‖)
    (falls : c * ‖ξ‖ ^ 2 ≤ parabolicDegree ν z' ξ - parabolicDegree ν z ξ)
    (sees : ‖n‖ ^ 2 ≤ ∑ v, ⟪z v, n⟫) : hnFiltration ν z = const n := by
  -- The squared norm of the filtration `h` of `z` is its parabolic degree, so the following shows
  -- `‖h‖ ≤ ‖n‖`. The first step is the steepest gain from `z` to `z'`.
  have gradient := isGradientOn_hnFiltration ν z
  set h := hnFiltration ν z
  refine hnFiltration_eq_const ν (gradient.norm_le ?_ dist_nonneg) sees
  calc parabolicDegree ν z h
    _ ≤ ⟪h, c • ξ ∔ const n⟫ - ⟪h, c • ξ⟫ := by
        rw [← added, CatZeroCone.inner_smul_right, inner_comm h ξ, le_sub_iff_add_le]
        exact parabolicDegree_add_mul_inner_le near falls gradient.mem
    _ ≤ ‖n‖ * ‖h‖ := by grw [inner_sub_inner_le, dist_comm, dist_self_coneAdd, norm_const, mul_comm]

variable {z} in
/-- **Undoing a shift.** Add `a v • n` at each marked point, and let the filtration become
`const (m ∔ (∑ a v) • n)`. If `‖m‖² ≤ ∑ ⟪z v, m⟫`, the filtration of `z` is `const m`. This stands
in for subtracting `n`, which a cone does not allow; the inequality is necessary, by the variational
principle at `const m`. -/
theorem hnFiltration_eq_const_of_coneAdd_smul {a : ι → ℝ≥0} {m n : X}
    (added : hnFiltration ν (fun v => z v ∔ a v • n) = const (m ∔ (∑ v, a v) • n))
    (sees : ‖m‖ ^ 2 ≤ ∑ v, ⟪z v, m⟫) : hnFiltration ν z = const m := by
  -- Remove the summand `(∑ a v) • const n`. The weights move by `a v ‖n‖`, and the parabolic degree
  -- of `const n` changes by at least `a v ‖n‖²` at each marked point.
  refine hnFiltration_eq_const_of_le_sub (c := ∑ v, a v) (ξ := const n)
    (by rw [added, const_coneAdd, const_smul, coneAdd_comm]) ?near ?falls sees
  case near =>
    simp [dist_comm _ (z _), dist_self_coneAdd, CatZeroCone.norm_smul, norm_const, Finset.sum_mul]
  case falls =>
    simp only [parabolicDegree_const, norm_const, inner_comm _ n]
    grw [← inner_add_inner_le]
    simp [CatZeroCone.inner_smul_right, inner_self, Finset.sum_add_distrib, Finset.sum_mul]

/-- **Two marked points.** The filtration is the constant with the sum of the weights: both are
combinations of `z 0` and `z 1`. -/
theorem hnFiltration_fin_two (ν : Fin 2 ↪ OnePoint K) (z : Fin 2 → X) :
    hnFiltration ν z = const (z 0 ∔ z 1) := by
  convert hnFiltration_smul_coneAdd_smul ν ![1, 0] ![0, 1] (z 0) (z 1) using 2 <;>
    simp [funext_iff]

/-- **One marked point against the others.** Let `h` be the filtration for a weight `w = z none` at
one marked point and weights `z a` at `N` others, and put `m a = w ∔ N • z a`. Then
`N ‖h‖² + ∑ d(h(ν a), m a)² ≤ ∑ ‖m a‖²`. So `‖h‖²` is at most the average of the `‖m a‖²` if
`N > 0`, and if equality holds, the fibre at `ν a` is `m a` for each `a`. This happens if all `z a`
are equal, and also for the jump `1` on three distinct lines of `K²` over `𝔽̄_p`, where `N = 2` and
all these squared norms are `(2² + 1²) / 2`, as a line has the dimension `1 / 2` when `dim W = 1`.
`New.ModP.Saturation.Basic` takes translates of one family for the `z a`. -/
theorem card_mul_norm_sq_add_sum_dist_sq_le (ν : Option ι ↪ OnePoint K) (z : Option ι → X) :
    letI m (a : ι) := z none ∔ (Fintype.card ι : ℝ≥0) • z a
    Fintype.card ι * ‖hnFiltration ν z‖ ^ 2 +
      ∑ a : ι, dist ((hnFiltration ν z).fibre (ν a)) (m a) ^ 2 ≤ ∑ a, ‖m a‖ ^ 2 := by
  -- The average of the inner products `⟪h(ν a), m a⟫` is at least `‖h‖²`, and the fibres are no
  -- longer than `h`. Then expand the squared distances.
  have gradient := isGradientOn_hnFiltration ν z
  set h := hnFiltration ν z
  set N := Fintype.card ι
  let c := ⟪h, const (z none)⟫
  let b (a : ι) := localParabolicDegree (ν a) (z a) h
  have le_sum_inner := calc (N * ‖h‖ ^ 2 : ℝ)
    -- The squared norm is the parabolic degree. By the variational principle for one marked point,
    -- the term at `ν none` less the degree is at most `c`.
    _ ≤ N * (c + ∑ a, b a) := by
        grw [gradient.norm_sq_le, parabolicDegree, Fintype.sum_option,
          gradient.mem.localParabolicDegree_le (ν none), add_sub_right_comm, add_sub_cancel_right]
    _ = ∑ a, (c + N * b a) := by simp [N, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    -- Both `c` and `b a` are bounded by inner products with the fibre at `ν a`.
    _ ≤ ∑ a : ι, ⟪h.fibre (ν a), z none ∔ (N : ℝ≥0) • z a⟫ := Finset.sum_le_sum fun a _ => by
        grw [← inner_add_inner_le, CatZeroCone.inner_smul_right, NNReal.coe_natCast,
          ← localParabolicDegree_le_inner_fibre (ν a) (z a), ← inner_const_le_inner_fibre]
  have short : ∑ a : ι, ‖h.fibre (ν a)‖ ^ 2 ≤ N * ‖h‖ ^ 2 := by
    grw [norm_fibre_le] <;> simp [N, CatZeroCone.norm_nonneg]
  simp only [dist_sq_eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

/-- **Balanced weights.** Let the weight at one marked point plus `N` times the weight at any of the
`N > 0` others be the same point `m`. Then the filtration is `const m`, as if each `z a` were
`(m - z none) / N`, although the `z a` need not have a common basis. `New.ModP.Saturation.Basic`
uses this for families that absorb translates. -/
theorem hnFiltration_eq_const_of_balanced [Nonempty ι] (ν : Option ι ↪ OnePoint K)
    {z : Option ι → X} {m : X}
    (balanced : ∀ a : ι, z none ∔ (Fintype.card ι : ℝ≥0) • z a = m) :
    hnFiltration ν z = const m := by
  -- The filtration is no longer than `m`.
  have short : ‖hnFiltration ν z‖ ^ 2 ≤ ‖m‖ ^ 2 := by
    simpa [balanced, Fintype.card_pos] using
      (le_add_of_nonneg_right (by positivity)).trans (card_mul_norm_sq_add_sum_dist_sq_le ν z)
  -- The inner products of the weights with `m` add up to `‖m‖²`.
  have rest (a : ι) : ⟪z a, m⟫ = (‖m‖ ^ 2 - ⟪z none, m⟫) / Fintype.card ι := by
    simp [← balanced a, norm_coneAdd_sq_eq_inner_add_inner, CatZeroCone.inner_smul_left,
      inner_comm]
  exact hnFiltration_eq_const ν (le_of_sq_le_sq short dist_nonneg) (by simp [rest, field])

/-! ### Mean Harder–Narasimhan filtrations

These average several weights into one limit bundle filtration. `FullContact` uses them to recover a
Harder–Narasimhan filtration from its fibres. -/

section Mean

variable [Nonempty ι] (x : ι → X) {t : ℝ≥0}

/-- The *mean Harder–Narasimhan filtration* of weights `x i` at `m` points `ν i`: put `t • x i` at
`ν i`, and divide the Harder–Narasimhan filtration by `m t`, the sum of the factors. If all `x i`
equal `x` and `t ≠ 0`, it is `const x`. It serves as an interpolation of the `x i`: a
Harder–Narasimhan filtration over `𝔽̄_p` is a limit of means of its own fibres
(`tendsto_meanHNFiltration`). -/
noncomputable def meanHNFiltration (ν : ι ↪ OnePoint K) (t : ℝ≥0) : LimitBundleFiltration X :=
  (Fintype.card ι * t)⁻¹ • hnFiltration ν fun i => t • x i

variable {x ν} {o : X} {r : ℝ} (ne : t ≠ 0)
include ne

/-- If all `x i` are within `r` of `o`, the mean filtration is within `r` of `const o`. -/
theorem dist_meanHNFiltration_const_le (le : ∀ i, dist (x i) o ≤ r) :
    dist (meanHNFiltration x ν t) (const o) ≤ r := by
  -- Equal weights have a constant filtration, and the filtration is Lipschitz in the weights.
  have constant : meanHNFiltration (fun _ => o) ν t = const o := by
    simp [meanHNFiltration, hnFiltration_smul_eq_const_sum_smul, ← const_smul, smul_smul, ne,
      -mul_inv_rev]
  have weights (i) : dist (t • x i) (t • o) ≤ t * r := by grw [dist_smul_smul, le]
  rw [← constant, meanHNFiltration, meanHNFiltration, dist_smul_smul]
  grw [dist_hnFiltration_le, weights]
  simp [field]

/-- The norm of the mean filtration is at most the largest norm of the `x i`. -/
theorem norm_meanHNFiltration_le (ν : ι ↪ OnePoint K) (le : ∀ i, ‖x i‖ ≤ r) :
    ‖meanHNFiltration x ν t‖ ≤ r := by
  simpa only [LimitBundleFiltration.const_zero, CatZeroCone.norm_def] using
    dist_meanHNFiltration_const_le (o := 0) ne le

/-- If all `⟪x i, o⟫` are at least `r`, so is the inner product of the mean filtration with
`const o`. -/
theorem le_inner_meanHNFiltration (le : ∀ i, r ≤ ⟪x i, o⟫) :
    r ≤ ⟪meanHNFiltration x ν t, const o⟫ := by
  have weights (i) : t * r ≤ ⟪t • x i, o⟫ := by grw [CatZeroCone.inner_smul_left, ← le]
  rw [meanHNFiltration, CatZeroCone.inner_smul_left]
  grw [← sum_inner_le_inner_hnFiltration, ← weights]
  simp [field]

/-- **A short near-maximiser is near the mean.** Let `t ≠ 0`, let `ξ` have finite degree, and let
`ξ` and all `x i` have norm at most `r`. Then the parabolic degree of `ξ` for the `m` weights
`t • x i` is at most `m t r²`, up to the degree of `ξ`. If it is at least `m t r² - e`, then
`d(ξ, η)² ≤ 2 e / (m t)` for the mean filtration `η`. -/
theorem dist_meanHNFiltration_sq_le {ξ : LimitBundleFiltration X} {e : ℝ}
    (finite : ξ.HasFiniteDegree) (short : ‖ξ‖ ≤ r) (le : ∀ i, ‖x i‖ ≤ r)
    (large : (Fintype.card ι * t : ℝ≥0) * r ^ 2 - e ≤ parabolicDegree ν (t • x ·) ξ) :
    dist ξ (meanHNFiltration x ν t) ^ 2 ≤ 2 * e / (Fintype.card ι * t : ℝ≥0) :=
  dist_inv_smul_sq_le (by positivity) short (norm_meanHNFiltration_le ne ν le)
    (large.trans (parabolicDegree_le_inner_hnFiltration ν _ finite))

/-- **The parabolic degree of a mean for further weights.** Let `η` be the mean filtration, with the
factor `t ≠ 0`, of `m` weights `x i` of norm at least `r`. Let `h` be the filtration of the
`t • x i` together with weights `z w` at further points. If `∑ t ‖x i‖² + b ≤ r ‖h‖`, then the
parabolic degree of `η` for the weights `z w` alone is at least `b - (∑ ‖z w‖)² / (m t)`. So what
the `z w` add to `r ‖h‖` is a lower bound for this parabolic degree, up to an error that is small
for large `m t`. -/
theorem le_parabolicDegree_meanHNFiltration {ν : ι ⊕ κ ↪ OnePoint K} {z : κ → X} {b : ℝ}
    (least : ∀ i, r ≤ ‖x i‖)
    (long : ∑ i, t * ‖x i‖ ^ 2 + b ≤ r * ‖hnFiltration ν (Sum.elim (t • x ·) z)‖) :
    b - (∑ w, ‖z w‖) ^ 2 / (Fintype.card ι * t) ≤
      parabolicDegree (.trans .inr ν) z (meanHNFiltration x (.trans .inl ν) t) := by
  -- Let `g` be the filtration of the weights `y i = t x i` alone, and `S` the sum of their norms.
  -- Then `‖g‖ ≤ S`, while `‖h‖²` exceeds `S²` by `2 M b`, where `M = m t`. By the second-order
  -- bound the sum `γ` of the local terms of `g` for the `z w` accounts for the difference.
  set y := (t • x ·)
  set h := hnFiltration ν (Sum.elim y z)
  have gradient := isGradientOn_hnFiltration (.trans .inl ν) y
  set g := hnFiltration (.trans .inl ν) y
  let M := Fintype.card ι * t
  let S := ∑ i, t * ‖x i‖
  let γ := ∑ w, localParabolicDegree (ν (.inr w)) (z w) g
  have total := calc M * r
    _ = ∑ _ : ι, t * r := by simp [M, mul_assoc]
    _ ≤ S := Finset.sum_le_sum fun i _ => by grw [least i]
  have exceeds := calc S ^ 2 + M * b
    _ ≤ M * (∑ i, t * ‖x i‖ ^ 2 + b) := by
        -- This is the Cauchy–Schwarz inequality.
        grw [sq_sum_le_card_mul_sum_sq]
        simp [M, mul_pow, ← Finset.mul_sum, sq (t : ℝ), mul_assoc, mul_add]
    _ ≤ S * ‖h‖ := by
        grw [long, ← mul_assoc, total]
        exact CatZeroCone.norm_nonneg _
    _ ≤ (S ^ 2 + ‖h‖ ^ 2) / 2 := by linarith [two_mul_le_add_sq S ‖h‖]
  have added : ‖h‖ ^ 2 ≤ ‖g‖ ^ 2 + 2 * γ + (∑ w, ‖z w‖) ^ 2 :=
    norm_hnFiltration_sumElim_sq_le ν y z
  have attained : ‖g‖ ^ 2 + 2 * g.degree ≤ S ^ 2 := by
    simpa only [y, CatZeroCone.norm_smul] using
      norm_hnFiltration_sq_add_two_mul_degree_le (.trans .inl ν) y
  -- Sum `added`, `attained` and twice `exceeds`: the squares of `S`, `‖h‖` and `‖g‖` cancel.
  calc b - (∑ w, ‖z w‖) ^ 2 / M
    _ = M⁻¹ * (M * b - (∑ w, ‖z w‖) ^ 2) := by simp [M, field]
    _ ≤ M⁻¹ * (γ - g.degree) := by
        gcongr _ * ?_
        linarith [sq_nonneg (∑ w, ‖z w‖)]
    _ ≤ parabolicDegree (.trans .inr ν) z (M⁻¹ • g) := by
        -- The local terms are homogeneous, and the degree of `M⁻¹ • g` is at most `M⁻¹ deg g`.
        grw [parabolicDegree, (gradient.mem.degreeLE.smul M⁻¹).degree_le]
        simp [localParabolicDegree_smul_right, ← Finset.mul_sum, mul_sub, γ]

end Mean

/-! ### Fibres in a unit -/

section Scale

variable (h : ℝ≥0) (ν : ι ↪ OnePoint K) (z z' : ι → X) (s : OnePoint K)

/-- The Harder–Narasimhan fibre *in the unit* `h`: multiply the weights by `h`, take the fibre at
`s`, and divide by `h`. The unit matters, as over `𝔽̄_p` the fibre is not homogeneous in the
weights: the jump `1` on three distinct lines of a plane gives `𝒪(2) ⊕ 𝒪(1)`, and the jump `2` gives
`𝒪(3) ⊕ 𝒪(3)` if `p ≠ 2`. Off the marked points, fibres in the cone of step 6 reduce to limits of
fibres in the units `k!`. -/
noncomputable abbrev hnFibreInUnit : X := h⁻¹ • (hnFiltration ν (h • z ·)).fibre s

variable [NeZero h]

/-- In every unit the fibre moves by at most the sum of the moves of the weights. -/
theorem dist_hnFibreInUnit_le :
    dist (hnFibreInUnit h ν z s) (hnFibreInUnit h ν z' s) ≤ ∑ i, dist (z i) (z' i) := by
  grw [dist_smul_smul, dist_fibre_hnFiltration_le]
  simp [dist_smul_smul, ← Finset.mul_sum, NeZero.ne]

/-- In every unit the fibre is no longer than the weights together. -/
theorem norm_hnFibreInUnit_le : ‖hnFibreInUnit h ν z s‖ ≤ ∑ i, ‖z i‖ := by
  grw [CatZeroCone.norm_smul, norm_fibre_hnFiltration_le]
  simp [CatZeroCone.norm_smul, ← Finset.mul_sum, NeZero.ne]

variable {h ν z s} {n : X}

/-- In every unit the inner product of the fibre with a point is at least the sum of those of the
weights. -/
theorem sum_inner_le_inner_hnFibreInUnit : ∑ i, ⟪z i, n⟫ ≤ ⟪hnFibreInUnit h ν z s, n⟫ := by
  grw [CatZeroCone.inner_smul_left, ← sum_inner_le_inner_fibre_hnFiltration]
  simp [CatZeroCone.inner_smul_left, ← Finset.mul_sum, NeZero.ne]

/-- **Shift, in every unit.** If equality holds in `sum_inner_le_inner_hnFibreInUnit`, adding
`a i • n` at each marked point adds `(∑ a i) • n` to the fibre. -/
theorem hnFibreInUnit_coneAdd_smul (tight : ⟪hnFibreInUnit h ν z s, n⟫ ≤ ∑ i, ⟪z i, n⟫)
    (a : ι → ℝ≥0) :
    hnFibreInUnit h ν (fun i => z i ∔ a i • n) s = hnFibreInUnit h ν z s ∔ (∑ i, a i) • n :=
  eq_coneAdd_sum_smul rfl (dist_hnFibreInUnit_le ..) tight sum_inner_le_inner_hnFibreInUnit

/-- If the weights `h • z i` have the constant Harder–Narasimhan filtration `h • n`, then the fibre
in the unit `h` is `n`. -/
theorem hnFibreInUnit_eq_of_eq_const (const : hnFiltration ν (h • z ·) = .const (h • n)) :
    hnFibreInUnit h ν z s = n := by
  rw [hnFibreInUnit, const, LimitBundleFiltration.fibre_const, inv_smul_smul₀ (NeZero.ne h)]

end Scale

end ParabolicBundle
