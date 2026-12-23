import Lib.Height.House
import Lib.NumberField.Discriminant.Basic

/-!
# Adelic norms

This is the first file on the geometry of numbers over a number field `K`, which supplies the short
tangent vectors in the proof of Vojta's inequality and the lattice points in the subspace theorem.
It continues in `Volume`, `Duality` (transference), `Minkowski` (the main theorem, Siegel's lemma)
and `Quotient` (slope inequalities).

An adelic norm `N` on a vector space `V` over `K` (`AdelicNorm`) gives at each place `w` the norm
`N w x = maxᵢ |ℓᵢ x|_w / exp sᵢ`. The linear forms `ℓᵢ`, called the *defining forms*, and the real
numbers `sᵢ`, the *sides*, depend on `w`. So each unit ball is a box `|ℓᵢ x|_w ≤ exp sᵢ`, and the
boxes at the primes define a lattice over the ring of integers. The simplest example is the maximum
norm on `Kⁿ` (`supNorm`). A vector has *log length* at most `t` (`IsShort`) if its norm is at most
`1` at each prime and `exp t` at each infinite place. Two other measures are averages over the
places, with the weights `[K_w : ℚ_p] / [K : ℚ]` (`placeAverage`): the *height* of a linear form,
which is the average of its log operator norms (`IsFormOfHeightLE`), and the mean log distance of a
vector from a subspace (`MeanLogDistLE`). By the product formula, a form of small height vanishes at
every vector that is close enough to its kernel (`IsFormOfHeightLE.add_nonneg`).

In the language of Arakelov theory, `(V, N)` is an adelic vector bundle in the sense of Gaudron, all
of whose unit balls are boxes, and degrees are divided by `[K : ℚ]`. For `φ ≠ 0` on `U`,
`IsFormOfHeightLE U s φ` says that the line `K φ` in the dual of `U` has degree at least `-s`. For
`x ∉ U`, `MeanLogDistLE U t x` gives the line through `x` in `V / U` a degree of at least `-t`.
Quotient and dual norms are not defined; these two predicates take their place.

Reference: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps global, 2008, Déf 3.1-3.2;
Bombieri, Vaaler, On Siegel's lemma, 1983.
-/

open Module Real Function Filter IsDedekindDomain

/-- A function that is constant outside a finite set takes finitely many values. -/
theorem Filter.Eventually.finite_range {α β : Type*} {f : α → β} {b : β}
    (eq : ∀ᶠ a in cofinite, f a = b) :
    (Set.range f).Finite :=
  ((Set.Finite.image f eq).insert b).subset
    (Set.range_subset_iff.2 fun a ↦ or_iff_not_imp_left.2 (⟨a, ·, rfl⟩))

namespace NumberField

variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-! ### Bounds at all places -/

section Radii

variable {r : Place K → ℝ}

/-- If a nonzero number has absolute value at most `exp (r w)` at each place `w`, then the average
of `r` over the places is nonnegative, by the product formula. -/
theorem placeAverage_nonneg_of_abs_le {c : K} (hc : c ≠ 0) (le : ∀ w, w.abs c ≤ exp (r w))
    (hr : r.HasFiniteSupport := by fun_prop) : 0 ≤ placeAverage r :=
  (placeAverage_log_abs c).ge.trans <|
    placeAverage_mono fun w ↦ (log_le_iff_le_exp (w.abs.pos hc)).2 (le w)

/-- Let `r` be zero at almost all places and lie in the logarithmic value group at each. Then at the
primes `v` it is `n v` times `-log |π|`, for `π` a uniformiser, with integers `n v` that are almost
all zero. -/
theorem exists_forall_eq_mul_valueGroupStep (hr : r.HasFiniteSupport)
    (mem : ∀ w, r w ∈ w.valueGroup) :
    ∃ n : HeightOneSpectrum (𝓞 K) → ℤ, n.HasFiniteSupport ∧
      ∀ v, r (.finite v) = n v * (Place.finite v).valueGroupStep := by
  choose n hn using fun v ↦ AddSubgroup.mem_zmultiples_iff.1 (mem (.finite v))
  refine ⟨n, (Place.hasFiniteSupport_iff_comp_finite.1 hr).subset fun v ↦ ?_, by simp [← hn]⟩
  simp [← hn, (Place.valueGroupStep_finite_pos v).ne']

end Radii

/-! ### Norms -/

variable (K V ι) in
/-- An adelic norm on a vector space `V` over a number field: at each place `w`, the defining forms
`forms w · i` with the bounds `exp (side w i)`. The unit ball at `w` is the box on which each of
these forms is at most its bound in absolute value. The simplest example is the maximum norm on
`Kⁿ`, with all sides `0`. On `K` itself, the single form `x` with the sides `log |𝔞|_v` at the
primes `v` has the fractional ideal `𝔞` as its lattice. -/
structure AdelicNorm where
  /-- The defining forms at a place, as one linear map to `ι → K`. -/
  forms : Place K → V →ₗ[K] ι → K
  /-- The sides: the logarithm of the bound for each defining form at each place. -/
  side : Place K → ι → ℝ
  /-- At each place the forms have no common zero but `0`. -/
  injective : ∀ w, Injective (forms w)
  /-- Only finitely many families of forms occur over all places. -/
  finite_range : (Set.range forms).Finite
  /-- At almost all places all bounds are `1`. -/
  hasFiniteSupport_side : HasFiniteSupport side
  /-- At a prime the bounds are absolute values of scalars; at an infinite place this is no
  condition. -/
  side_mem : ∀ w i, side w i ∈ w.valueGroup

namespace AdelicNorm

variable [Finite ι] (N : AdelicNorm K V ι)

/-- The norm at the place `w`, written `N w`. Its value at `x` is the largest of the absolute values
of the defining forms at `x`, each divided by its bound. -/
@[coe] noncomputable def localNorm (w : Place K) : AddGroupNorm V where
  toFun x := ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i)
  map_zero' := by simp
  neg' := by simp
  add_le' x y := by
    cases isEmpty_or_nonempty ι
    · simp
    refine ciSup_le fun i ↦ ?_
    grw [← Finite.le_ciSup _ i, ← Finite.le_ciSup _ i, map_add, Pi.add_apply, w.abs.add_le, mul_add]
  eq_zero_of_map_eq_zero' x zero := N.injective w <| funext fun i ↦ by
    simpa using nonpos_of_mul_nonpos_right ((Finite.le_ciSup _ i).trans zero.le) (exp_pos _)

noncomputable instance : CoeFun (AdelicNorm K V ι) fun _ ↦ Place K → AddGroupNorm V := ⟨localNorm⟩

theorem apply_eq (w : Place K) (x : V) : N w x = ⨆ i, exp (-N.side w i) * w.abs (N.forms w x i) :=
  rfl

/-- The norm at each place is absolutely homogeneous. -/
theorem smul_eq (w : Place K) (c : K) (x : V) : N w (c • x) = w.abs c * N w x := by
  simp [apply_eq, mul_iSup_of_nonneg (w.abs.nonneg c), mul_left_comm]

/-- The pullback of an adelic norm along an injective linear map `f`: the norm of `x` is that of
`f x`. -/
def comap (f : W →ₗ[K] V) (hf : Injective f) : AdelicNorm K W ι :=
  { N with
    forms w := N.forms w ∘ₗ f
    injective w := (N.injective w).comp hf
    finite_range := by simpa only [← Set.range_comp'] using N.finite_range.image (· ∘ₗ f) }

/-- The restriction of a norm to a subspace. -/
abbrev restrict (U : Submodule K V) : AdelicNorm K U ι := N.comap U.subtype U.injective_subtype

@[simp] theorem comap_apply {f : W →ₗ[K] V} (hf : Injective f) (w : Place K) (x : W) :
    N.comap f hf w x = N w (f x) := rfl

/-- The vector `x` has log length at most `t`: its norm is at most `1` at every prime, where
`w.arch = 0`, and at most `exp t` at every infinite place, where `w.arch = 1`. For the maximum norm
this says that the coordinates are algebraic integers whose conjugates are at most `exp t` in
absolute value. -/
def IsShort (t : ℝ) (x : V) : Prop := ∀ w, N w x ≤ exp (w.arch * t)

/-- The linear form `φ` is a *form of height at most `s`* on the subspace `U` (on the whole space
for `U = ⊤`): its log operator norms there average at most `s` over the places. That is,
`|φ x| ≤ exp (β w) * N w x` on `U`, for some `β` of finite support and average at most `s`.

Unlike `IsShort`, this bounds only an average, so by the product formula it is unchanged when `φ` is
multiplied by a nonzero scalar. The number `s` may be negative. For the maximum norm on `Kⁿ` a
coordinate has height `0`, and the height of a nonzero form is the projective height of its
coefficients, up to `log n`. -/
def IsFormOfHeightLE (U : Submodule K V) (s : ℝ) (φ : Dual K V) : Prop :=
  ∃ β, HasFiniteSupport β ∧ placeAverage β ≤ s ∧ ∀ w, ∀ x ∈ U, w.abs (φ x) ≤ exp (β w) * N w x

/-- The mean log distance of `x` from the subspace `U` is at most `t`: at each place `w` some vector
of `x + U` has norm at most `exp (μ w)`, for some `μ` of finite support and average at most `t`. It
bounds the height of `x` in the quotient `V / U`. For the maximum norm, `U = ⊥` and `x ≠ 0` it says
that the projective height of `x` is at most `t`. -/
def MeanLogDistLE (U : Submodule K V) (t : ℝ) (x : V) : Prop :=
  ∃ μ, HasFiniteSupport μ ∧ placeAverage μ ≤ t ∧ ∀ w, ∃ z ∈ U, N w (x + z) ≤ exp (μ w)

section

variable {N} {U U' : Submodule K V} {s t : ℝ} {x : V} {β : Place K → ℝ}
  {κ : Type*} [Finite κ] {N' : AdelicNorm K W κ}

theorem IsShort.mono (hx : N.IsShort s x) (hst : s ≤ t) : N.IsShort t x :=
  fun w ↦ (hx w).trans (by gcongr)

/-- A bound for the height of a form holds on each smaller subspace. -/
theorem IsFormOfHeightLE.mono {φ : Dual K V} (short : N.IsFormOfHeightLE U' s φ) (le : U ≤ U') :
    N.IsFormOfHeightLE U s φ :=
  have ⟨β, finite, average, bounded⟩ := short
  ⟨β, finite, average, fun w x hx ↦ bounded w x (le hx)⟩

/-- A linear map `p` that increases no norm pulls a form on the image of `U` back to a form of
no larger height. -/
theorem IsFormOfHeightLE.comp {p : V →ₗ[K] W} {φ : Dual K W}
    (short : N'.IsFormOfHeightLE (U.map p) s φ) (contracts : ∀ w x, N' w (p x) ≤ N w x) :
    N.IsFormOfHeightLE U s (φ ∘ₗ p) :=
  have ⟨β, finite, average, bounded⟩ := short
  ⟨β, finite, average, fun w x hx ↦ (bounded w _ (Submodule.mem_map_of_mem hx)).trans
    (mul_le_mul_of_nonneg_left (contracts w x) (exp_nonneg _))⟩

/-- Dividing a form by a nonzero scalar `c` keeps its height: the log operator norms change by
`log |c|_w`, which has average zero by the product formula. -/
theorem IsFormOfHeightLE.of_eq_div {φ ψ : Dual K V} {c : K} (short : N.IsFormOfHeightLE U s φ)
    (hc : c ≠ 0) (eq : ∀ x ∈ U, ψ x = φ x / c) : N.IsFormOfHeightLE U s ψ := by
  obtain ⟨β, finite, average, bounded⟩ := short
  refine ⟨fun w ↦ β w - log (w.abs c), by fun_prop,
    by rwa [placeAverage_sub, placeAverage_log_abs, sub_zero], fun w x hx ↦ ?_⟩
  grw [eq x hx, map_div₀, bounded w x hx, exp_sub, exp_log (w.abs.pos hc), div_mul_eq_mul_div]

/-- A vector of `U` satisfies every bound for the mean log distance from `U`, also a negative one:
its distances are `0`, so their logarithms are `-∞`. -/
theorem meanLogDistLE_of_mem (hx : x ∈ U) : N.MeanLogDistLE U t x :=
  ⟨(·.arch * t), by fun_prop, by simp, fun _ ↦ ⟨_, neg_mem hx, by simp [exp_nonneg]⟩⟩

/-- The log length of a vector bounds its mean log distance from any subspace. -/
theorem IsShort.meanLogDistLE (hx : N.IsShort t x) : N.MeanLogDistLE U t x :=
  ⟨(·.arch * t), by fun_prop, by simp, fun w ↦ ⟨0, zero_mem _, by simpa using hx w⟩⟩

namespace MeanLogDistLE

variable (h : N.MeanLogDistLE U s x)
include h

theorem mono (hst : s ≤ t) (le : U ≤ U' := by rfl) : N.MeanLogDistLE U' t x :=
  h.imp fun _ ⟨finite, average, near⟩ ↦ ⟨finite, average.trans hst,
    fun w ↦ (near w).imp fun _ ↦ .imp_left (@le _)⟩

/-- Comparison of distances in two spaces. For each `z ∈ U` and each place `w` let `y` be within
`exp (β w) * N w (x + z)` of `T`; for example, `y` is the image of `x` under a map that is bounded
on the quotients. If the mean log distance of `x` from `U` is at most `s`, then that of `y` from `T`
is at most `placeAverage β + s`. -/
theorem of_le_exp_mul {T : Submodule K W} {y : W} (hβ : HasFiniteSupport β)
    (bounded : ∀ w, ∀ z ∈ U, ∃ z' ∈ T, N' w (y + z') ≤ exp (β w) * N w (x + z)) :
    N'.MeanLogDistLE T (placeAverage β + s) y := by
  obtain ⟨μ, _, average, near⟩ := h
  refine ⟨fun w ↦ β w + μ w, by fun_prop, by grw [placeAverage_add, average], fun w ↦ ?_⟩
  obtain ⟨z, hz, norm_le⟩ := near w
  obtain ⟨z', hz', le⟩ := bounded w z hz
  exact ⟨z', hz', by grw [le, norm_le, exp_add]⟩

/-- **Bounded maps.** Let `U ≤ H`, and let the linear map `p` send `U` into `T`. At each place `w`
let each `p y + T`, `y ∈ H`, have a member of norm at most `exp (β w) * N w y`, so that the map
`H → W / T` has norm at most `exp (β w)`. If the mean log distance of `x ∈ H` from `U` is at most
`s`, then that of `p x` from `T` is at most `placeAverage β + s`. -/
theorem map {p : V →ₗ[K] W} {H : Submodule K V} {T : Submodule K W} (hx : x ∈ H) (le : U ≤ H)
    (maps : U ≤ T.comap p) (hβ : HasFiniteSupport β)
    (bounded : ∀ w, ∀ y ∈ H, ∃ z ∈ T, N' w (p y + z) ≤ exp (β w) * N w y) :
    N'.MeanLogDistLE T (placeAverage β + s) (p x) := by
  -- If `x + u` is short, for `u ∈ U`, then `p x + p u` is near `T`.
  refine h.of_le_exp_mul hβ fun w u hu ↦ ?_
  obtain ⟨z, hz, image_le⟩ := bounded w (x + u) (add_mem hx (le hu))
  exact ⟨p u + z, add_mem (maps hu) hz, by simpa [add_assoc] using image_le⟩

end MeanLogDistLE

/-- Let `φ` have height at most `s` on `U`, and let `x ∈ U` have mean log distance at most `t` from
the kernel of `φ` on `U`. If `φ x ≠ 0`, then `s + t ≥ 0`, by the product formula. -/
theorem IsFormOfHeightLE.add_nonneg {φ : Dual K V} (short : N.IsFormOfHeightLE U s φ)
    (near : N.MeanLogDistLE (U ⊓ φ.ker) t x) (hx : x ∈ U) (ne : φ x ≠ 0) : 0 ≤ s + t := by
  -- The form has one value at all `x + z` with `z` in the kernel. At each place take a short one.
  obtain ⟨β, _, β_le, bounded⟩ := short
  obtain ⟨μ, _, μ_le, near⟩ := near
  have value_le (w : Place K) : w.abs (φ x) ≤ exp (β w + μ w) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    calc w.abs (φ x) = w.abs (φ (x + z)) := by simp [φ.mem_ker.1 hz.2]
      _ ≤ exp (β w + μ w) := by grw [bounded w _ (add_mem hx hz.1), norm_le, exp_add]
  grw [placeAverage_nonneg_of_abs_le ne value_le, placeAverage_add, β_le, μ_le]

end

variable {w : Place K} {x : V} {r t : ℝ}

/-- The norm of `x` is at most `r ≥ 0` if and only if each defining form at `x` is at most `r` times
its bound. -/
theorem le_iff (hr : 0 ≤ r := by positivity) :
    N w x ≤ r ↔ ∀ i, w.abs (N.forms w x i) ≤ exp (N.side w i) * r := by
  simp only [← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
  exact ⟨fun le i ↦ (Finite.le_ciSup _ i).trans le, (Real.iSup_le · hr)⟩

/-- Each defining form at `x` is at most its bound times the norm of `x`. -/
theorem abs_forms_le (i : ι) : w.abs (N.forms w x i) ≤ exp (N.side w i) * N w x :=
  N.le_iff.1 le_rfl i

/-- A vector has log length at most `t` if and only if each defining form at it is at most its bound
at the primes, and at most `exp t` times its bound at the infinite places. -/
theorem isShort_iff : N.IsShort t x ↔ ∀ w i, w.abs (N.forms w x i) ≤
    exp (N.side w i + w.arch * t) := by
  simp only [IsShort, N.le_iff (exp_nonneg _), exp_add]

/-- A positive norm is attained by one of the defining forms. -/
theorem exists_forms_eq (pos : 0 < N w x) :
    ∃ i, N.forms w x i ≠ 0 ∧ exp (-N.side w i) * w.abs (N.forms w x i) = N w x := by
  cases isEmpty_or_nonempty ι
  · simp [apply_eq] at pos
  obtain ⟨i, eq : _ = N w x⟩ :=
    exists_eq_ciSup_of_finite (f := fun i ↦ exp (-N.side w i) * w.abs (N.forms w x i))
  exact ⟨i, fun zero ↦ by simp [← eq, zero] at pos, eq⟩

variable (w) in
/-- At a prime the norm of a nonzero vector is an absolute value of a scalar. -/
theorem log_mem_valueGroup (hx : x ≠ 0) : log (N w x) ∈ w.valueGroup := by
  obtain ⟨i, ne, eq⟩ := N.exists_forms_eq (map_pos_of_ne_zero (N w) hx)
  simp [← eq, ne, log_mul, add_mem, N.side_mem]

/-- The logarithm of the norm of a vector is zero at almost all places. -/
@[fun_prop] theorem hasFiniteSupport_log (x : V) : HasFiniteSupport fun w ↦ log (N w x) := by
  -- Where all sides are zero, the norm is the largest `|φ x i|`, for one of finitely many `φ`.
  have sides : ∀ᶠ w in cofinite, N.side w = 0 := N.hasFiniteSupport_side
  have values : ∀ᶠ w : Place K in cofinite, ∀ φ ∈ Set.range N.forms, log (⨆ i, w.abs (φ x i)) = 0 :=
    N.finite_range.eventually_all.2 fun φ _ ↦ Place.hasFiniteSupport_log_iSup_abs (φ x)
  show ∀ᶠ w in cofinite, log (N w x) = 0
  filter_upwards [sides, values] with w side_eq value_eq
  simpa [apply_eq, side_eq] using value_eq _ ⟨w, rfl⟩

/-- The mean log norm of a vector bounds its mean log distance from any subspace. -/
theorem meanLogDistLE_log {U : Submodule K V} :
    N.MeanLogDistLE U (placeAverage fun w ↦ log (N w x)) x :=
  ⟨_, by fun_prop, le_rfl, fun w ↦ ⟨0, zero_mem _, by grw [add_zero, ← le_exp_log]⟩⟩

/-! ### The maximum norm -/

variable (K ι) in
/-- The maximum norm on `ι → K`: at each place, the largest absolute value of a coordinate. -/
def supNorm : AdelicNorm K (ι → K) ι where
  forms _ := .id
  side := 0
  injective _ := injective_id
  finite_range := Set.finite_range_const
  hasFiniteSupport_side := by simp [HasFiniteSupport]
  side_mem _ _ := zero_mem _

theorem supNorm_apply_le_iff (w) {x : ι → K} (hr : 0 ≤ r := by positivity) :
    supNorm K ι w x ≤ r ↔ ∀ i, w.abs (x i) ≤ r := by
  simp [le_iff _ hr, supNorm]

/-- For the maximum norm, the mean log distance of a vector from any subspace is at most its
height. -/
theorem meanLogDistLE_absLogHeight {x : ι → K} {U : Submodule K (ι → K)} :
    (supNorm K ι).MeanLogDistLE U (absLogHeight x) x := by
  simpa [supNorm, apply_eq, absLogHeight_eq_placeAverage] using
    (supNorm K ι).meanLogDistLE_log (x := x)

end AdelicNorm

end NumberField

