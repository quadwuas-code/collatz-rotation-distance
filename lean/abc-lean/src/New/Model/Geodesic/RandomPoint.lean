import New.Seed.Tensor.Duality

/-!
# Random points and geodesics

This file adds points so that any two given points are joined by a geodesic; step 2 (plan in
`Geodesic.Main`) needs geodesics for convexity, polar coordinates and midpoints. A functional `F`
gives a value to each tensor over `K` with legs at points of a set `P`. Here `K` is any ring with an
absolute value and a seminorm (`ValuedSeminormedRing`), such as a ring of integers. Moving each
leg `v` of `a` to `y v` gives the tensor `a.push y`, of value `F.comap y a = F (a.push y)`. The
`2 × 2` identity matrix with legs at `p`, `q` (a wire) has the value `2 ^ F.dist p q`.

A random point `X` is a simple function (measurable, with finitely many values) of a number `ω`
drawn uniformly from `[0, 1)`, with values in `P`. A tensor `a` with legs at random points has at
each `ω` an outcome `a ω`: the leg at `X` goes to `X ω`. Main results: `F` extends from the
constants to a functional `G` on random points with `log (G a)` at most the mean of `log (F (a ω))`
(`exists_isMeanExtension`, for `Convexity`); so `G.dist X Y` is at most the mean of
`F.dist (X ω) (Y ω)`. The points `along p q r`, equal to `q` for `ω < r` and else to `p`, form a
geodesic from `p` to `q` (`isBetween_along` and `dist_along_le`, for `NormedPlane.Existence` and
`ValuedPoints.ExactMetric`). The extension comes from a theorem of Hahn–Banach type
(`exists_comp_eq` in `New.Seed.Tensor.Duality`): `F` extends under prescribed upper bounds, if these
contain the bounds that `F` obeys, imply some bound for each tensor, and imply none below the value
of `F` for a tensor on `P` (`le_exp_of_rel_meanLogBounds`, by `IsAsympRestriction.of_outcomes`,
which also serves `ValuedPoints.Segments`).

Reference: Wigderson, Zuiddam, Asymptotic spectra: theory, applications and extensions, draft Oct
2023, Thm 4.16 (extension of points); geodesic wire metric: Claude, VP≠VNP over every field, Nov
2026.
-/

open Filter MeasureTheory Real

namespace Tensor

variable {K : Type} [ValuedSeminormedRing K] {P : Type}

open scoped Pointwise in
/-- From mean bounds on a set `W` of functions `Ω → P` back to bounds on `P`, for a probability
measure `μ` on `Ω`. A bound is a pair of a tensor and a proposed bound for its log value.
`IsAsympRestriction δ {(s, x)} C` says that the bounds in `C` imply the bound `x` for `s`, where a
linear form `φ` is allowed a factor of about `‖φ‖ ^ δ`; for `δ = 0` this is `≼`. Think of `diag p`
as the constant function `p` and of `ev ω` as evaluation at `ω`, which takes it back to `p`
(`undo`). Let each member `(b, z)` of `B` have `z` as the mean of a function `y`, such that the
pairs of `b` evaluated at `ω` and `y ω`, its *outcomes*, are finitely many members of `C` (`read`).
If `B` implies the bound `x` for `s` placed at the constant functions, then `C` implies it for `s`,
with the same `δ`. -/
theorem IsAsympRestriction.of_outcomes {W Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {diag : P → W} {ev : Ω → W → P} {s : TensorClass K P} {x δ B C}
    (h : IsAsympRestriction δ {(.push diag s, x)} B) (undo : ∀ ω, ev ω ∘ diag = id)
    (read : ∀ q ∈ B, ∃ y, Integrable y μ ∧ ∫ ω, y ω ∂μ = q.2 ∧
      (∀ ω, (q.1.push (ev ω), y ω) ∈ C) ∧ (Set.range fun ω => (q.1.push (ev ω), y ω)).Finite) :
    IsAsympRestriction δ {(s, x)} C := by
  -- A finite part `Z` of `B` suffices. Each `ev ω` takes the placed tensor to `s`, so each product
  -- of members `q l` of `Z` may be evaluated at an `ω` of its own.
  obtain ⟨Z, subset, hZ, h⟩ := h.exists_finite
  choose! y integrable eq mem finite using fun q (hq : q ∈ Z) => read q (subset hq)
  let outcomes := ⋃ q ∈ Z, Set.range fun ω => (q.1.push (ev ω), y q ω)
  -- By `reposition` we need, for each product of `k` members, an `ω` at which it is a product of
  -- `k` outcomes with no larger bound.
  suffices placed : ∀ k : ℕ, ∀ b ∈ k • Z, ∃ ω, ∃ z ≤ b.2, (b.1.push (ev ω), z) ∈ k • outcomes by
    have approximated : IsAsympRestriction δ {(s.push id, x)} outcomes :=
      h.reposition (hZ.biUnion finite) fun k b hb =>
        have ⟨ω, evaluated⟩ := placed k b hb
        ⟨ev ω, undo ω, evaluated⟩
    have valid : outcomes ⊆ C := Set.iUnion₂_subset fun q hq => Set.range_subset_iff.2 (mem q hq)
    simpa using approximated.mono valid
  intro k b hb
  obtain ⟨q, hq, rfl⟩ := Set.mem_nsmul_iff_sum.1 hb
  -- The sum of the bounds of the outcomes has the mean `∑ (q l).2`; take `ω` where it is no larger.
  obtain ⟨ω, le⟩ : ∃ ω, ∑ l, y (q l) ω ≤ (∑ l, q l).2 := by
    have each (l) (_ : l ∈ Finset.univ) : Integrable (y (q l)) μ := integrable _ (hq l)
    simpa [integral_finsetSum _ each, eq, hq, Prod.snd_sum] using
      exists_le_integral (integrable_finsetSum _ each)
  -- The product of the outcomes at `ω` is the product of the members, evaluated at `ω`.
  have product : ∑ l, ((q l).1.push (ev ω), y (q l) ω) ∈ k • outcomes :=
    Set.mem_nsmul_iff_sum.2 ⟨_, fun l => Set.mem_biUnion (hq l) ⟨ω, rfl⟩, rfl⟩
  exact ⟨ω, _, le, by simpa [← prod_mk_sum, Prod.fst_sum] using product⟩

/-- A random point of `P`: a measurable function on `[0, 1)` with finitely many values in `P`, to
be read at a number drawn uniformly. -/
abbrev RandomPoint (P : Type) : Type := SimpleFunc (Set.Ico (0 : ℝ) 1) P

attribute [local instance] Measure.Subtype.measureSpace

namespace RandomPoint

instance : IsProbabilityMeasure (volume : Measure (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp [Measure.Subtype.volume_univ measurableSet_Ico.nullMeasurableSet]⟩

/-- The point `p` of `P` as a constant random point. -/
def of (p : P) : RandomPoint P := .const _ p

@[simp] theorem of_apply (p : P) (ω) : of p ω = p := rfl

/-- The random point that is `b` on `[0, r)` and `a` on `[r, 1)`, so `b` with probability `r` for
`0 ≤ r ≤ 1`. -/
noncomputable def along (a b : P) (r : ℝ) : RandomPoint P :=
  .piecewise {ω | ω.1 < r} (by measurability) (of b) (of a)

theorem along_apply (a b : P) (r ω) : along a b r ω = if ω.1 < r then b else a := by
  simp [along, Set.piecewise]

@[simp] theorem along_zero (a b : P) : along a b 0 = of a :=
  SimpleFunc.ext fun ⟨_, nonneg, _⟩ => by simp [along_apply, nonneg]

@[simp] theorem along_one (a b : P) : along a b 1 = of b :=
  SimpleFunc.ext fun ⟨_, _, lt_one⟩ => by simp [along_apply, lt_one]

@[simp] theorem along_self (a : P) (r) : along a a r = of a := SimpleFunc.piecewise_same ..

/-- A random number is integrable; its mean is `∫ ω, x ω`. -/
@[simp] theorem integrable (x : RandomPoint ℝ) : Integrable x := x.integrable_of_isFiniteMeasure

/-- The random number `along s t r`, which is `t` on `[0, r)` and `s` on `[r, 1)`, has the mean
`(1 - r) s + r t` for the uniform distribution on `[0, 1)`. -/
theorem integral_along (s t : ℝ) {r} (hr : r ∈ Set.Icc 0 1) :
    ∫ ω, along s t r ω = (1 - r) * s + r * t := by
  -- The event `A` that `ω < r` has the probability `r`. Integrate over `A` and its complement.
  classical
  let A : Set (Set.Ico (0 : ℝ) 1) := (↑) ⁻¹' Set.Iio r
  have hA : MeasurableSet A := by measurability
  have chance : volume.real A = r := by
    simp [A, measureReal_def, volume_preimage_coe, Set.inter_comm, hr.1, hr.2]
  calc _ = (∫ _ in A, t) + ∫ _ in Aᶜ, s :=
        integral_piecewise hA integrableOn_const integrableOn_const
    _ = _ := by simp [chance, probReal_compl_eq_one_sub hA, add_comm]

end RandomPoint

namespace Functional

open RandomPoint

variable {F : Functional K P} {r u w : ℝ}

/-! ### Extension to random points -/

variable (F) in
/-- `G` extends `F` from the constants to all random points, and is at most the geometric mean of
the values of `F` at the outcomes. -/
structure IsMeanExtension (G : Functional K (RandomPoint P)) : Prop where
  /-- At constant random points `G` is `F`. -/
  comap_eq : G.comap of = F
  /-- If `exp (x ω)` bounds the value `F.comap (· ω) a` of `a` with each leg `X` placed at `X ω`,
  the exponential of the mean of `x` bounds the value for `G`. -/
  le_exp_mean (a) (x : RandomPoint ℝ) : (∀ ω, F.comap (· ω) a ≤ exp (x ω)) → G a ≤ exp (∫ ω, x ω)

/-- Let the legs of the tensor `a` lie at random points `X`, and move each leg from `X` to `X ω`.
There are finitely many outcomes, as `a` has finitely many legs. -/
theorem _root_.Tensor.TensorClass.finite_range_push (a : TensorClass K (RandomPoint P)) :
    (Set.range fun ω => a.push (· ω)).Finite := by
  -- The outcome depends only on the places `X ω` of the finitely many legs `X ∈ Q`.
  obtain ⟨Q, T, rfl⟩ := a.exists_finset_push_classOf_eq
  have places : (Set.range fun ω (X : Q) => X.1 ω).Finite :=
    (Set.Finite.pi' fun X : Q => X.1.finite_range).subset (by grind)
  simpa only [TensorClass.push_push, ← Set.range_comp, Function.comp_def] using
    places.image (TensorClass.push · (classOf T.partitions T.weight))

variable (F) in
/-- The bounds that an extension `G` of `F` to random points has to obey: if the random number `x`
bounds the logarithm of the value of the tensor `a` at each outcome, then the pair of `a` and the
mean of `x` is a member, read as `G a ≤ exp (∫ ω, x ω)`. -/
def meanLogBounds : AddSubmonoid (TensorClass K (RandomPoint P) × ℝ) where
  carrier :=
    {q | ∃ x : RandomPoint ℝ, ∫ ω, x ω = q.2 ∧ ∀ ω, (q.1.push (· ω), x ω) ∈ F.logBounds}
  zero_mem' := ⟨0, by simp⟩
  add_mem'
    | ⟨x, eq, le⟩, ⟨y, eq', le'⟩ => ⟨x + y, by simp [integral_add, eq, eq'], fun ω => by
      simpa using add_mem (le ω) (le' ω)⟩

/-- If the mean bounds imply the bound `x` for a tensor `b` on `P`, placed at constant random
points, then `F b ≤ exp x`, as their outcomes are bounds that `F` obeys. -/
theorem le_exp_of_rel_meanLogBounds {b : TensorClass K P} {x}
    (cost : (b.push of, x) ≼ F.meanLogBounds) : F b ≤ exp x := by
  suffices rel : (b, x) ≼ F.logBounds from (F.isAsympMonotone.le_exp rel fun _ bound => bound :)
  -- Evaluate random points at `ω`, which undoes `of`. A mean bound `(a, ∫ y)` is then the mean
  -- of the bounds `(a.push (· ω), y ω)` for `F`, and these are finitely many.
  refine cost.of_outcomes volume (ev := fun ω X => X ω) (fun _ => rfl)
    fun ⟨a, _⟩ ⟨y, mean, bound⟩ => ⟨y, y.integrable, mean, bound, ?_⟩
  exact (a.finite_range_push.prod y.finite_range).subset (Set.range_pair_subset ..)

variable (F) in
/-- **Extension to random points.** Every functional `F` on `P` extends to a functional on the
random points whose value on a tensor is at most the geometric mean over `ω` of the values of `F`
with each leg `X` placed at `X ω`, in the sense of `IsMeanExtension`. -/
theorem exists_isMeanExtension : ∃ G, F.IsMeanExtension G := by
  -- Extend `F` under the mean bounds by `exists_comp_eq`, the Hahn–Banach theorem for functionals.
  -- Its hypotheses: each tensor has some bound (`finite`), the bounds of `F` are mean bounds
  -- (`old`), and no smaller bound is implied on `P` (`least`). The first two use constant bounds.
  have const {a x} (h : ∀ ω, F.comap (· ω) a ≤ exp x) : (a, x) ∈ F.meanLogBounds :=
    ⟨of x, by simp, h⟩
  have finite (a : TensorClass K (RandomPoint P)) : ∃ x, (a, x) ≼ F.meanLogBounds := by
    -- There are finitely many outcomes, so their values have an upper bound `b`.
    obtain ⟨b, upper⟩ : BddAbove (F '' Set.range fun ω => a.push (· ω)) :=
      (a.finite_range_push.image F).bddAbove
    have le (ω) : F.comap (· ω) a ≤ b := upper ⟨_, ⟨ω, rfl⟩, rfl⟩
    exact ⟨log b, isAsympRestriction_of_mem (const fun ω => (le ω).trans (le_exp_log b))⟩
  have old (q) (le : q ∈ F.logBounds) : (.push of q.1, q.2) ∈ F.meanLogBounds :=
    const (by simpa [Function.comp_def])
  have least (b x) : (.push of b, x) ≼ F.meanLogBounds → F b ≤ exp x := le_exp_of_rel_meanLogBounds
  obtain ⟨G, obeys, keeps⟩ : ∃ G : Functional K (RandomPoint P),
      F.meanLogBounds ≤ G.logBounds ∧ ∀ b, G (b.push of) = F b :=
    F.exists_comp_eq finite (TensorClass.push of) old least
  exact ⟨G, {
    comap_eq := DFunLike.ext _ _ keeps
    le_exp_mean a x h := obeys (x := (a, _)) ⟨x, rfl, h⟩ }⟩

/-! ### Values and distances of the extension

`F.IsBetween r p c q` says that `dist p c = r * dist p q` and `dist c q = (1 - r) * dist p q`. -/

namespace IsMeanExtension

variable {G : Functional K (RandomPoint P)} (hG : F.IsMeanExtension G)
include hG

/-- At constant random points `G` has the distances of `F`. -/
theorem dist_of (a b : P) : G.dist (of a) (of b) = F.dist a b := by rw [← hG.comap_eq, dist_comap]

/-- The distance of two random points is at most the mean of the distances of their outcomes. -/
theorem dist_le_mean {X Y} {x : RandomPoint ℝ} (h : ∀ ω, F.dist (X ω) (Y ω) ≤ x ω) :
    G.dist X Y ≤ ∫ ω, x ω := by
  have bound : G (.wire K X Y) ≤ exp (∫ ω, (log 2 • x) ω) :=
    hG.le_exp_mean _ _ (by simpa [mul_comm (log 2), log_pos] using h)
  simpa [integral_mul_const, mul_comm (log 2), log_pos] using bound

/-- Let each leg `v` of the tensor `x` be at `c v` with probability `r` and else at `a v`, all at
the same time. If `s` and `t` bound the logarithms of the values at the placements `a` and `c`,
their mean `(1 - r) s + r t` is such a bound. -/
theorem comap_along_le (hr : r ∈ Set.Icc 0 1) {V : Type} {a c : V → P} {x s t}
    (ha : F.comap a x ≤ exp s) (hc : F.comap c x ≤ exp t) :
    G.comap (fun v => along (a v) (c v) r) x ≤ exp ((1 - r) * s + r * t) := by
  rw [← integral_along s t hr]
  refine hG.le_exp_mean (.push _ x) _ fun ω => ?_
  by_cases ω.1 < r <;> simp [along_apply, Function.comp_def, *]

/-- Two points on paths from `q`, at the fraction `u` of the way to `a` and at the fraction `w` of
the way to `b`, are no further apart than twice the distance of `a` and `b` plus the difference of
the ways gone. So the path `along q b` has at most the speed `dist q b`. -/
theorem dist_along_le (hu : u ∈ Set.Icc 0 1) (hw : w ∈ Set.Icc 0 1) (q a b : P) :
    G.dist (along q a u) (along q b w) ≤ 2 * F.dist a b + |w * F.dist q b - u * F.dist q a| := by
  wlog le : u ≤ w generalizing u w a b
  · rw [G.dist_comm, F.dist_comm a, abs_sub_comm]
    exact this hw hu b a (le_of_not_ge le)
  -- The outcomes are `a`, `b` for `ω < u`, then `q`, `b` for `ω < w`, and else `q`, `q`.
  calc _ ≤ ∫ ω, (along 0 (F.dist a b - F.dist q b) u + along 0 (F.dist q b) w) ω := by
        refine hG.dist_le_mean fun ω => ?_
        simp only [add_apply, along_apply]
        grind [dist_self]
    _ = u * (F.dist a b - F.dist q b) + w * F.dist q b := by
        simp [integral_add, integral_along, hu, hw]
    _ ≤ _ := by
        -- Use `dist q a - dist q b ≤ dist a b` and `u ≤ 1`.
        grw [← le_abs_self]
        nlinarith [F.dist_triangle q b a, F.dist_comm a b, F.dist_nonneg a b, hu.1, hu.2]

/-- **Geodesics.** The random point `along a b r` divides the distance from `a` to `b` in the ratio
`r : 1 - r`. -/
theorem isBetween_along (hr : r ∈ Set.Icc 0 1) (a b : P) :
    G.IsBetween r (of a) (along a b r) (of b) := by
  -- Upper bounds for the two parts suffice, by the triangle inequality.
  have left : G.dist (of a) (along a b r) ≤ r * F.dist a b := by
    simpa [abs_of_nonneg, hr.1, F.dist_nonneg] using hG.dist_along_le (u := 0) (by simp) hr a b b
  have right : G.dist (along a b r) (of b) ≤ (1 - r) * F.dist a b := by
    simpa [← one_sub_mul, abs_of_nonneg, hr.2, F.dist_nonneg] using
      hG.dist_along_le (w := 1) hr (by simp) a b b
  have triangle := G.dist_triangle (of a) (along a b r) (of b)
  constructor <;> rw [hG.dist_of] at * <;> linarith

end IsMeanExtension

end Functional

end Tensor

