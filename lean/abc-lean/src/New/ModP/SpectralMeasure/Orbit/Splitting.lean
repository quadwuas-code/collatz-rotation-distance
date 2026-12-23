import New.Foundations.Filtration.Split
import New.ModP.ParabolicBundle.HNFiltration.FullContact
import Lib.Polynomial.ProjectiveLine.StandardNodes
import New.ModP.Plane.Superadditivity

/-!
# The orbit of a filtration under a splitting

The folder `Orbit` (step 5 of the overview, Digits) makes the Witt vectors `W(K)`, `K` the algebraic
closure of `𝔽_p`, act on the characters of `ℤ / p ^ n`, so that substitutions such as `X ↦ [t] X`
move digit filtrations (`OsculatingCurve`, `WittVanishing.JetDuality`). No linear map is given that
could be the Teichmüller scalar `[t]`. So the torus `Kˣ` of a grading is rebuilt from
Harder–Narasimhan (HN) filtrations on `ℙ¹`, and for the degrees `p ^ n w` it turns out to be
`diag([t] ^ wᵢ)`. Read this file, `Characters`, `Subspaces` (with a glossary), `Lines`, `Diagonal`
and `Scalars` (main theorem `exists_isTeichmullerAction`); `LinearTorus` needs only this file.

Let `W`, the module of `M`, be a `K`-space whose subspaces have a real dimension. A grading of `W`
is a `Splitting` `n`: the filtration `n.up` by the degree and `n.down` by minus the degree. The
*orbit map* `n_t y` (`orbitMap`) is the fibre at `t` of the HN filtration `η` of `O ⊗ W` for the
parabolic weights `n.down, y, n.up` at `0, 1, ∞`. On `K²` with the degrees `0, 1` it takes the
weight `1` on the line of slope `c` to that on the line of slope `t c`. Always `‖η‖ ≤ ‖y‖`, with
equality if and only if `n_1 y = y`; then `y` *has an orbit* (`HasOrbit`).

Main result (`HasOrbit.orbitMap_orbitMap`): if `y` has an orbit and `N = k • n` has the degrees
multiplied by `k ∈ ℕ`, so that `N_s` plays `n_{s ^ k}`, then `N_s n_t y = n_{t s ^ k} y`. Indeed,
the HN filtration for `N` and `n_t y` is the pull-back of `η` along `u ↦ t u ^ k`. Also, orbits
under commuting gradings add (`HasOrbit.coneAdd_of_commute`).
-/

open Set Filter RankModule CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]}

local notation "K" => 𝔽̄_[p]

/-- The inner product of a point with a fibre is always at least the sum of its inner products with
the weights `x, y, z` (`sum_inner_le_inner_fibre_hnFiltration`). Let equality hold for a sum
`m ∔ n`, for example for `0`, and let the products with each weight add on this sum (`Splits`). Then
adding `n` to `x` adds it to the fibre. -/
theorem ParabolicBundle.fibre_hnFiltration_triple_coneAdd {X : Type*} [CatZeroCone X]
    [WeightCone K M X] {ν : Fin 3 ↪ OnePoint K} {x y z m n : X} {s}
    (splits : ∀ v, Splits m n (![x, y, z] v))
    (tight : ⟪(hnFiltration ν ![x, y, z]).fibre s, m ∔ n⟫ = ∑ v, ⟪![x, y, z] v, m ∔ n⟫) :
    (hnFiltration ν ![x ∔ n, y, z]).fibre s = (hnFiltration ν ![x, y, z]).fibre s ∔ n := by
  -- The fibre `f` sees at least as much of `m` as the weights `w v` do, so no more of `n`.
  set w := ![x, y, z]
  set f := (hnFiltration ν w).fibre s
  have less := calc ∑ v, ⟪w v, m⟫ + ⟪f, n⟫
    _ ≤ ⟪f, m ∔ n⟫ := by grw [sum_inner_le_inner_fibre_hnFiltration, inner_add_inner_le]
    _ = ∑ v, ⟪w v, m⟫ + ∑ v, ⟪w v, n⟫ := by simp only [tight, splits, Finset.sum_add_distrib]
  have data : ![x ∔ n, y, z] = fun v => w v ∔ (![1, 0, 0] v : ℝ≥0) • n := by
    simp [w, funext_iff, Fin.forall_fin_succ]
  simp [data, f, fibre_hnFiltration_coneAdd_smul_of_inner_le _ _ (le_of_add_le_add_left less),
    Fin.sum_univ_three]

/-- Without the middle weight the filtration is the constant `x ∔ z`. -/
theorem ParabolicBundle.hnFiltration_triple_zero {X : Type*} [CatZeroCone X] [WeightCone K M X]
    (ν : Fin 3 ↪ OnePoint K) (x z : X) : hnFiltration ν ![x, 0, z] = .const (x ∔ z) := by
  -- The three weights are combinations of `x` and `z`.
  convert hnFiltration_smul_coneAdd_smul ν ![1, 0, 0] ![0, 0, 1] x z using 2 <;>
    simp [funext_iff, Fin.forall_fin_succ, Fin.sum_univ_three]

/-- All but finitely many points of the projective line are units of `K`. -/
theorem OnePoint.eventually_eq_units : ∀ᶠ s : OnePoint K in cofinite, ∃ t : Kˣ, s = (t : K) := by
  filter_upwards
    [eventually_cofinite_ne OnePoint.infty, eventually_cofinite_ne ((0 : K) : OnePoint K)]
    with s ne_infty ne
  obtain ⟨s, rfl⟩ := OnePoint.ne_infty_iff_exists.1 ne_infty
  exact ⟨.mk0 s (by grind), rfl⟩

/-! ### Tools: three marked points, with a splitting at the ends

This section holds tools; a reader may start at `orbitMap` below. The *local parabolic degree*
`con(s, z)` (`localParabolicDegree s z ξ`) is the term, at most `⟪z, ξ(s)⟫`, that a weight `z` at
the point `s` adds to the parabolic degree of a filtration `ξ` of the bundle.
-/

namespace RealFiltration.Splitting

open LimitBundleFiltration

-- `M.Sub Unit` is the lattice of the subspaces of `W`, and `n`, `n'` are two splittings, each a
-- pair of filtrations of `W` with sum `0`.
variable {ν : Fin 3 ↪ OnePoint 𝔽̄_[p]} {n n' : Splitting (M.Sub Unit)} {x y y' : M.Filtration}

/-- If `n` splits `x`, the inner products of `x` with the two ends cancel. -/
theorem sum_inner_of_splits (h : n.Splits x) : ∑ v, ⟪![n.down, y, n.up] v, x⟫ = ⟪x, y⟫ := by
  simp [Fin.sum_univ_three, inner_comm _ x, h.inner_eq_neg n.isOpposite]

section Triple

-- The Harder–Narasimhan filtration for the weights `n.down, y, n.up` at `ν 0, ν 1, ν 2`.
local notation "η" => hnFiltration ν ![n.down, y, n.up]

variable (ν n y) in
/-- Let `η` be the Harder–Narasimhan filtration for the weights `n.down, y, n.up` at three points.
Its parabolic degree, the sum of the three local terms less the degree, is at least `‖η‖ ^ 2`. -/
theorem norm_sq_add_degree_le : ‖η‖ ^ 2 + (η).degree ≤ localParabolicDegree (ν 0) n.down η +
    localParabolicDegree (ν 1) y η + localParabolicDegree (ν 2) n.up η := by
  simpa [parabolicDegree, Fin.sum_univ_three, le_sub_iff_add_le] using
    (isGradientOn_hnFiltration ν ![n.down, y, n.up]).norm_sq_le

/-- Let `η` be the Harder–Narasimhan filtration for the weights `n.down, y, n.up` at
`ν 0, ν 1, ν 2`. Its local parabolic degree for the weight `y` at `ν 1` is at least `‖η‖ ^ 2`. -/
theorem norm_sq_le_localParabolicDegree_triple : ‖η‖ ^ 2 ≤ localParabolicDegree (ν 1) y η := by
  -- The two ends alone have the filtration `0`, so they add at most the degree. Subtract this from
  -- the bound for all three terms.
  have ends : localParabolicDegree (ν 0) n.down η + localParabolicDegree (ν 2) n.up η ≤
      (η).degree := by
    simpa [parabolicDegree, Fin.sum_univ_three, localParabolicDegree_zero_left,
      hnFiltration_triple_zero, show n.down ∔ n.up = 0 from n.isOpposite.symm,
      LimitBundleFiltration.const_zero] using
      parabolicDegree_le_inner_hnFiltration ν ![n.down, 0, n.up] (isGradientOn_hnFiltration ..).mem
  linarith [norm_sq_add_degree_le ν n y]

/-- If `η` has the fibre `y` at `ν 1`, its degree is at most the sum of its local parabolic degrees
for `n.down` at `ν 0` and for `n.up` at `ν 2`. -/
theorem degreeLE_add_localParabolicDegree (fixed : (η).fibre (ν 1) = y) :
    (η).DegreeLE (localParabolicDegree (ν 0) n.down η + localParabolicDegree (ν 2) n.up η) := by
  -- The middle term is at most `‖y‖ ‖η‖ = ‖η‖ ^ 2`.
  have middle : localParabolicDegree (ν 1) y η ≤ ‖η‖ ^ 2 := by
    grw [localParabolicDegree_le_norm_mul_norm, ← norm_fibre_hnFiltration _ _ (ν 1), fixed, sq]
  exact (isGradientOn_hnFiltration ..).mem.degreeLE.mono (by linarith [norm_sq_add_degree_le ν n y])

/-- **Torus-orbit bound.** Let `η` be the Harder–Narasimhan filtration for `n.down, y, n.up` at
`ν 0, ν 1, ν 2`, and let it have the fibre `y` at `ν 1`; it imitates the closure of the orbit of `y`
under the torus of the grading `n`. Let `x` be a filtration by graded subspaces (`Splits`). Then the
local parabolic degree of `η` for the weight `x` at `ν 0` is at least `⟪x ∔ n.up, y⟫ - ⟪n.up, y⟫`.

In finite dimension the orbit tends at `0` to the graded filtration `y₀` of `y` with respect to
`n.up`, and `⟪x ∔ T n.up, y⟫ - T ⟪n.up, y⟫` increases with `T` to `⟪x, y₀⟫`; the bound is the value
at `T = 1`. Example: in `K² = W₀ ⊕ W₁` let `x`, `n.up`, `y` be the weight `1` on `W₀`, `W₁` and a
third line. Then `x ∔ n.up` is the constant `1`, and the bound is the dimension of a line. It is
attained, as `η` passes through `W₀` at `0`. -/
theorem le_localParabolicDegree_triple (fixed : (η).fibre (ν 1) = y) (hx : n.Splits x) :
    ⟪x ∔ n.up, y⟫ - ⟪n.up, y⟫ ≤ localParabolicDegree (ν 0) x η := by
  -- Write `x = n.down ∔ (x ∔ n.up)`. The local degree for `n.down` is at least `-⟪n.up, y⟫`.
  have first : -⟪n.up, y⟫ ≤ localParabolicDegree (ν 0) n.down η := by
    have seen : ⟪η, .const n.up⟫ ≤ ⟪n.up, y⟫ := by
      grw [inner_const_le_inner_fibre _ (ν 1), fixed, CatZeroCone.inner_comm]
    have finite : (η).HasFiniteDegree := (isGradientOn_hnFiltration ..).mem
    linarith [finite.localParabolicDegree_le (ν 2) n.up,
      (degreeLE_add_localParabolicDegree fixed).degree_le]
  -- Test `η` with the constant `x ∔ n.up`, whose inner products with the two ends cancel.
  have graded : n.Splits (x ∔ n.up) := hx.coneAdd n.isOpposite (splits_left ..)
  have split : ⟪x ∔ n.up, y⟫ ≤ ⟪η, .const (x ∔ n.up)⟫ :=
    (sum_inner_of_splits graded).ge.trans (sum_inner_le_inner_hnFiltration ..)
  calc _ ≤ localParabolicDegree (ν 0) n.down η + ⟪η, .const (x ∔ n.up)⟫ := by linarith
    _ ≤ localParabolicDegree (ν 0) (n.down ∔ (x ∔ n.up)) η := localParabolicDegree_add_inner_le ..
    _ = localParabolicDegree (ν 0) x η := by
      rw [coneAdd_comm n.down, hx.coneAdd_coneAdd_eq_self n.isOpposite]

end Triple

/-! ### Orbit maps -/

variable (n y) in
/-- The Harder–Narasimhan filtration for the weights `n.down, y, n.up` at `0, 1, ∞`, a limit of
filtrations of the trivial bundle by subbundles. Its fibre at a unit `t` is `n_t y` (`orbitMap`), so
it plays the closure of the orbit of `y`. -/
noncomputable abbrev orbitHNFiltration : LimitBundleFiltration M.Filtration :=
  hnFiltration (zeroOneInfty K) ![n.down, y, n.up]

variable (n) in
/-- The orbit map `n_t`: the fibre at `t` of the Harder–Narasimhan filtration for the weights
`n.down, y, n.up` at `0, 1, ∞`. It imitates the action on filtrations of the torus element that
multiplies the piece of degree `a` of a grading by `t ^ a`.

Example: let `W = W₀ ⊕ W₁ = K²` have the degrees `0, 1`. Then `n.up` is the weight `1` on `W₁`, the
line of slope `∞`, and `n.down` is the weight `1` on `W₀`, the line of slope `0`, less the constant
`1`. Let `y` be the weight `1` on the line of slope `c ≠ 0`. The subbundle `O(-1)` spanned by
`(1, c X)` passes through all three lines. So, the constant aside, its parabolic degree `3 - 1`
exceeds the mean slope `3 / 2`, and `n_t y` is its fibre, the line of slope `t c`. -/
noncomputable def orbitMap (t : Kˣ) (y : M.Filtration) : M.Filtration :=
  (n.orbitHNFiltration y).fibre (t : K)

variable (n y) in
/-- `y` has an orbit under the splitting `n` if `n_1 y = y`. Then all `n_t y` have the norm of `y`,
and `t ↦ n_t y` behaves as an orbit of `Kˣ` through `y`. This holds in the example of `orbitMap`. It
fails there for the degrees `0, 1 / 2`, which are too small to pay for the degree of `O(-1)`: the
bundle is semistable, and `n_t y` is the constant `1 / 2`. -/
def HasOrbit : Prop := n.orbitMap 1 y = y

/-! ### The norm of an orbit -/

/-- The orbit maps do not lengthen a filtration: the local parabolic degree at `1` lies between
`‖η‖ ^ 2` and `‖y‖ ‖η‖`. -/
theorem norm_orbitHNFiltration_le : ‖n.orbitHNFiltration y‖ ≤ ‖y‖ := by
  have between : ‖n.orbitHNFiltration y‖ ^ 2 ≤ ‖y‖ * ‖n.orbitHNFiltration y‖ :=
    norm_sq_le_localParabolicDegree_triple.trans (localParabolicDegree_le_norm_mul_norm ..)
  nlinarith [CatZeroCone.norm_nonneg y]

/-- A filtration has an orbit if the orbit map at `1` does not shorten it. For then the local
parabolic degree at `1` is as large as the norms allow, so the fibre there is `y`. -/
theorem hasOrbit_of_norm_sq_le (le : ‖y‖ ^ 2 ≤ ‖n.orbitMap 1 y‖ ^ 2) : n.HasOrbit y :=
  fibre_eq_of_le_localParabolicDegree norm_orbitHNFiltration_le <|
    calc ‖y‖ ^ 2
      _ ≤ ‖n.orbitHNFiltration y‖ ^ 2 := by rwa [orbitMap, norm_fibre_hnFiltration] at le
      _ ≤ _ := norm_sq_le_localParabolicDegree_triple

/-! ### The fixed points of the orbit maps -/

/-- The orbit maps fix `y` if `⟪y, n.up⟫ + ⟪y, n.down⟫ = 0` (`Splits`), as for a filtration by
homogeneous subspaces. -/
theorem orbitMap_eq_of_splits (h : n.Splits y) (t : Kˣ) : n.orbitMap t y = y := by
  -- The orbit is the constant `y`, as the products of `y` with the two ends cancel.
  have constant : n.orbitHNFiltration y = .const y :=
    hnFiltration_eq_const _ norm_orbitHNFiltration_le (by rw [sum_inner_of_splits h, inner_self])
  rw [orbitMap, constant, fibre_const]

/-- If all orbit maps of a splitting fix `y`, the splitting splits `y`: a flag that a torus fixes
has graded steps. -/
theorem splits_of_forall_orbitMap_eq (fixed : ∀ t, n.orbitMap t y = y) : n.Splits y := by
  -- Almost all fibres of the orbit are `y`. So it is the constant `y`, which is the filtration for
  -- the single weight `y`.
  have constant : n.orbitHNFiltration y = .const y := by
    refine (hnFiltration_eq_of_eventually ?_).trans (hnFiltration_punit (.punit ∞) fun _ => y)
    filter_upwards [eventually_eq_units] with _ ⟨t, eq⟩
    rw [eq, ← orbitMap, fixed, hnFiltration_punit, fibre_const]
  -- The sum of the local degrees at the two ends bounds its degree, so it is nonnegative.
  have ends : 0 ≤ ⟪y, n.down⟫ + ⟪y, n.up⟫ := by
    simpa [constant, localParabolicDegree_const, inner_comm _ y] using
      (degreeLE_add_localParabolicDegree (ν := zeroOneInfty K) (fixed 1)).nonneg
  exact n.isOpposite.splits_of_nonneg (by linarith)

/-! ### A change of coordinate -/

/-- **Torus-orbit bound at any point.** The bound `le_localParabolicDegree_triple` at a point `γ 0`
of `ℙ¹`, for `OsculatingCurve`. Let `η` be the filtration with the fibres `n_t y`. Suppose that
after the change of coordinate by a Möbius map `γ` it is the orbit of `y'` under a second splitting
`n'`: `n'_1 y' = y'`, and `n'_s y' = n_t y` whenever `s, t` are units and `γ s = t`. Let `x` have
graded steps for `n'` (`Splits`). Then the weight `x` at `γ 0` adds at least
`⟪x ∔ n'.up, y'⟫ - ⟪n'.up, y'⟫` to the parabolic degree of `η`. -/
theorem HasOrbit.inner_sub_inner_le_localParabolicDegree [DecidableEq K] (h : n'.HasOrbit y')
    (γ : GL (Fin 2) K)
    (same : ∀ s t : Kˣ, γ • ((s : K) : OnePoint K) = (t : K) → n'.orbitMap s y' = n.orbitMap t y)
    (hx : n'.Splits x) :
    ⟪x ∔ n'.up, y'⟫ - ⟪n'.up, y'⟫ ≤
      localParabolicDegree (γ • ((0 : K) : OnePoint K)) x (n.orbitHNFiltration y) := by
  -- Move the marked points by `γ` and compare almost all fibres.
  let ν := (zeroOneInfty K).trans (MulAction.toPerm γ : Equiv.Perm (OnePoint K)).toEmbedding
  let z := ![n'.down, y', n'.up]
  have moved (s : Kˣ) : n'.orbitMap s y' = (hnFiltration ν z).fibre (γ • ((s : K) : OnePoint K)) :=
    fibre_hnFiltration_mobius ν z _ γ fun _ => rfl
  have bundle : n.orbitHNFiltration y = hnFiltration ν z := by
    refine hnFiltration_eq_of_eventually ?_
    filter_upwards [eventually_eq_units,
      (MulAction.injective γ⁻¹).tendsto_cofinite.eventually eventually_eq_units]
    rintro _ ⟨t, rfl⟩ ⟨s, eq⟩
    have image : γ • ((s : K) : OnePoint K) = (t : K) := (inv_smul_eq_iff.1 eq).symm
    calc _ = n'.orbitMap s y' := (same s t image).symm
      _ = _ := by rw [moved, image]
  have fixed : (hnFiltration ν z).fibre (ν 1) = y' := (moved 1).symm.trans h
  exact bundle ▸ le_localParabolicDegree_triple fixed hx

/-! ### Sums and multiples of splittings -/

/-- The splitting `c • n` has the degrees of `n` multiplied by `c`. -/
noncomputable instance : MulAction ℝ≥0 (Splitting (M.Sub Unit)) where
  smul c n := ⟨c • n.up, c • n.down, n.isOpposite.smul c⟩
  one_smul _ := Splitting.ext (one_smul ..) (one_smul ..)
  mul_smul _ _ _ := Splitting.ext (mul_smul ..) (mul_smul ..)

@[simp] theorem smul_up (c : ℝ≥0) : (c • n).up = c • n.up := rfl

@[simp] theorem smul_down (c : ℝ≥0) : (c • n).down = c • n.down := rfl

/-- The orbit maps commute with adding a constant `b`, and they do not change if a constant `c` is
added to the values of the splitting. -/
theorem orbitMap_shift (t : Kˣ) (b c : ℝ) :
    (n.shift c).orbitMap t (y.shift b) = (n.orbitMap t y).shift b := by
  -- The three weights are moved by `-c, b, c`, so the fibre is moved by the sum `b`.
  have weights : ![(n.shift c).down, y.shift b, (n.shift c).up] =
      fun v => (![n.down, y, n.up] v).shift (![-c, b, c] v) :=
    funext fun | 0 | 1 | 2 => rfl
  rw [orbitMap, orbitHNFiltration, weights, fibre_hnFiltration_shift]
  simp [orbitMap, Fin.sum_univ_three]

namespace HasOrbit

variable (h : n.HasOrbit y)
include h

/-- **Orbits under commuting splittings give an orbit under their sum**, as the product of two
commuting one-parameter subgroups is one. Let `n, n'` be splittings, pairs of filtrations of sum `0`
like those of a grading, and let both filtrations of `n'` be compatible with the grading `n`
(`Splits`). Let `N` have as filtrations the sums `∔` of those of `n` and `n'`, which adds the
degrees of the two gradings. If the orbit maps `n_1` and `n'_1` at `1` fix `y` (`HasOrbit`), then so
does `N_1`. -/
theorem coneAdd_of_commute (h' : n'.HasOrbit y) (splits_up : n.Splits n'.up)
    (splits_down : n.Splits n'.down) {N : Splitting (M.Sub Unit)}
    (up : N.up = n.up ∔ n'.up) (down : N.down = n.down ∔ n'.down) : N.HasOrbit y := by
  -- Use superadditivity for `n'` and `n` at the middle point, with the common weight `y`. The ends
  -- add up to those of `N`. Their four inner products cancel in pairs, as `n` splits the ends of
  -- `n'`.
  classical
  let ν := zeroOneInfty K
  let z (m : Splitting (M.Sub Unit)) := ![m.down, y, m.up]
  let cross := ⟪n'.down, n.down⟫ + ⟪n'.down, n.up⟫ + (⟪n'.up, n.down⟫ + ⟪n'.up, n.up⟫)
  have cancel : cross = 0 := by
    simp [cross, splits_up.inner_eq_neg n.isOpposite, splits_down.inner_eq_neg n.isOpposite]
  apply hasOrbit_of_norm_sq_le
  calc ‖y‖ ^ 2
    _ = ‖n'.orbitMap 1 y‖ ^ 2 + ‖n.orbitMap 1 y‖ ^ 2 + 2 * cross - ‖y‖ ^ 2 := by
      rw [h, h', cancel]
      ring
    _ ≤ ‖N.orbitMap 1 y‖ ^ 2 := by
      simpa [Finset.sum_filter, Fin.sum_univ_three, z] using!
        (norm_fibre_hnFiltration_sq_superadditive (ν := ν) (s := ν 1) (z n') (z n) (z N)
          (by simp [z]) (by simp [Fin.forall_fin_succ, z, up, down, coneAdd_comm])).1

/-- **Full contact.** If `y` has an orbit (`HasOrbit`), the filtration `η` swept out by it touches
its own fibres as closely as possible. Place the fibre of `η` at a unit `t` as a parabolic weight at
`t`. The local parabolic degree, the term of `t` in the parabolic degree of `η`, is at least
`‖η‖ ^ 2`; by Cauchy–Schwarz this is also an upper bound. -/
theorem norm_sq_le_localParabolicDegree (t : Kˣ) :
    ‖n.orbitHNFiltration y‖ ^ 2 ≤ localParabolicDegree (t : K) (n.orbitMap t y)
      (n.orbitHNFiltration y) := by
  obtain rfl | ne := eq_or_ne t 1
  · -- At the marked point `1` the fibre is `y`.
    rw [show n.orbitMap 1 y = y from h]
    exact norm_sq_le_localParabolicDegree_triple
  · -- Another unit is not marked, and only two marked points are finite. So full contact holds
    -- with the factor `1`.
    have off : ((t : K) : OnePoint K) ∉ Set.range (zeroOneInfty K) := by simp [coe_zeroOneInfty, ne]
    have finite : {v | zeroOneInfty K v ≠ ∞} = {0, 1} := by
      simp [Set.ext_iff, Fin.forall_fin_succ, coe_zeroOneInfty]
    have budget : (1 : ℝ≥0) * {v | zeroOneInfty K v ≠ ∞}.ncard ≤ 1 + 1 := by norm_num [finite]
    have full : (1 : ℝ≥0) * ‖n.orbitHNFiltration y‖ ^ 2 ≤
        localParabolicDegree (t : K) ((1 : ℝ≥0) • n.orbitMap t y) (n.orbitHNFiltration y) :=
      mul_norm_sq_le_localParabolicDegree ![n.down, y, n.up] off budget
    simpa using full

open Polynomial in
/-- **The orbit maps compose like a torus.** Write `n_t` for `n.orbitMap t`, and let `n_1 y = y`.
Let `N = k • n` have all degrees multiplied by `k ∈ ℕ`. Then `N_s (n_t y) = n_{t s ^ k} y`. -/
theorem orbitMap_orbitMap (k : ℕ) (s t : Kˣ) :
    ((k : ℝ≥0) • n).orbitMap s (n.orbitMap t y) = n.orbitMap (t * s ^ k) y := by
  obtain rfl | _ := eq_zero_or_neZero k
  · -- Both filtrations of `0 • n` are zero.
    simpa using orbitMap_eq_of_splits (by simp [Splitting.Splits, CatZeroCone.Splits]) s
  -- The map `φ u = t u ^ k` takes `0, 1, ∞` to `0, t, ∞` with the multiplicities `k, 1, k`.
  obtain ⟨φ, degree_eq, at_infty, maps, multiplicity⟩ :=
    RationalMap.exists_of_eval_ne_zero (N := C t.1 * X ^ k) (D := 1) (by simp) k.pos_of_neZero
      (by simp)
  have value (u : K) : φ u = (t * u ^ k : K) := (maps ..).2 (by simp)
  let m := ![k, 1, k]
  have ramified : ∀ v, m v ≤ φ.multiplicity (zeroOneInfty K v) (![.some 0, .some t, ∞] v) := by
    simp [m, Fin.forall_fin_succ, coe_zeroOneInfty, multiplicity, at_infty, value,
      ← RationalMap.apply_eq_iff_one_le_multiplicity]
  -- Pull the filtration `η` of the orbit of `y` back along `φ`. The terms of the two ends pay for
  -- the degree, and `η` has full contact with `y'` at `t`.
  let N := (k : ℝ≥0) • n
  let η := n.orbitHNFiltration y
  let ξ := η.pullback φ
  set y' := n.orbitMap t y
  have tight : η.DegreeLE (localParabolicDegree (0 : K) n.down η + localParabolicDegree ∞ n.up η) :=
    degreeLE_add_localParabolicDegree h
  have finite : η.HasFiniteDegree := ⟨_, tight⟩
  have weights : (fun v => (m v : ℝ≥0) • ![n.down, y', n.up] v) = ![N.down, y', N.up] := by
    simp [m, N, funext_iff, Fin.forall_fin_succ]
  have full := calc ‖ξ‖ ^ 2
    _ ≤ localParabolicDegree (t : K) y' η := norm_pullback η φ ▸ h.norm_sq_le_localParabolicDegree t
    _ ≤ parabolicDegree (zeroOneInfty K) ![N.down, y', N.up] ξ := by
        -- The bound is `k con₀ + con_t + k con_∞ - k deg η`, with the local terms of `η`, and
        -- `deg η ≤ con₀ + con_∞`.
        grw [← weights, ← finite.sum_sub_le_parabolicDegree_pullback _ ramified, tight.degree_le]
        simp [m, Fin.sum_univ_three, degree_eq, mul_add]
  -- So the pull-back is the orbit of `y'` under `N`, which is no longer.
  have norm_eq : ‖y'‖ = ‖ξ‖ := (norm_fibre_hnFiltration ..).trans (norm_pullback ..).symm
  have same : N.orbitHNFiltration y' = ξ :=
    (isGradientOn_hnFiltration ..).eq_of_norm_le (finite.pullback φ)
      (norm_orbitHNFiltration_le.trans_eq norm_eq) full
  calc (N.orbitHNFiltration y').fibre (s : K) = ξ.fibre (s : K) := by rw [same]
    _ = η.fibre (t * s ^ k : Kˣ) := by simp [ξ, fibre_pullback, value]

end HasOrbit

end RealFiltration.Splitting
