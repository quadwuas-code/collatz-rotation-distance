import New.Lift.DigitPoint.Sheets

/-!
# Polygons, periods and Frobenius orbits of digit profiles

This file holds the combinatorics of weight functions for the estimates at one fixed prime `p` in
step 7 of the overview; no number field appears. A *digit profile* (`DigitProfile`) is a decreasing
sequence `a 0 μ ≥ a 1 μ ≥ ⋯ ≥ 0` of weights of the digits of a random integer at the spectral
parameter `μ > 0`; a `Profile` is one bounded measurable function of `μ`. The digits are taken in a
large prime base, not in base `p`. A family has one digit profile `a k` for each *sheet* `k ∈ σ`
(later: a conjugate of an algebraic integer). A *period* is an interval `(t, p t]`; its measure
`log p` for `dμ / μ` is the entropy of a residue modulo `p`.

A *polygon* (`polygon`) is a family given by its drops from digit to digit; the *stairs*
`(n - j) μ` (`stairs`) drop by `μ`. A family `a` below the stairs on one period interlaces with a
family `c ≥ a - μ` below the stairs on one digit less (`exists_interlaced_le_stairs`). For a pair
`(V, U)` uniform modulo a high power of `p` the sums of digit points `ζ a (V - p U) ∔ ζ c U`
and `ζ a V ∔ ζ c U` then have the same local pairings at `p` (the *shear*, `FullNorm.Shear`).
For a permutation `φ` of the sheets, the map `T(k, μ) = (φ k, μ / p)` joins the
two arguments of the term `f_k(p μ) f_(φ k)(μ)` of `p` in the explicit formula. Each orbit of `T`
meets each period once, so a function on the first period extends to the second
(`orbitExtension`). A *period stack* (`periodStack`) puts the weight one on some lowest digits
over `(t, p t]` and `(p t, p² t]`. Main results: times such a function, the stacks of `r + 1` and
`r` digits interlace (`interlaced_smul_periodStack`) and differ only on one period
(`exists_period_of_smul_periodStack_ne`).

The profiles with values `0` and `1`, as regions of pairs (digit `j`, parameter `μ`):
* `window n lo hi`: the rectangle `j < n`, `lo < μ ≤ hi`;
* `ofCount g`: the region `j < g μ` under a function `g` to `ℕ`. If `g` counts `r` periods
  (`IsPeriodSum`), it records a uniform residue mod `p ^ r` after reduction at a prime over `p`;
* `periodStack`: the case of two adjacent periods, each taken some number of times;
* `windowStack` (in `New.Zeta`): the case of many shifted intervals of one ratio, a trapezoid.
-/

open Set ModP ModP.DigitProfile MeasureTheory
open scoped NNReal

noncomputable section

namespace FiltrationCone

variable {σ : Type} {a c : σ → DigitProfile} {k : σ} {i j n p : ℕ} {q t μ : ℝ}

/-! ### Polygons and stairs -/

theorem eq_zero_of_isSupportedIn (inside : ∀ k, (a k).IsSupportedIn (window 0 t q)) : a = 0 := by
  ext k
  simp [(inside k).apply_eq_zero_of_le]

/-- Let the profiles `a` vanish off the digits `0, …, n` and off `(t, q]`. Subtract the weight
`γ = a n` of the digit `n` from all these digits; the rest `c` lives on one digit less. This gives
inductions on the number of digits. -/
theorem exists_eq_add_smul_window (inside : ∀ k, (a k).IsSupportedIn (window (n + 1) t q)) :
    ∃ (c : _) (γ : σ → Profile),
      (∀ k, (c k).IsSupportedIn (window n t q)) ∧ a = c + γ • fun _ => window (n + 1) t q := by
  -- Take for `c k j` the excess `a k j - a k n` over the weight of the digit `n`, cut off at `0`.
  refine ⟨fun k => (a k).excessOver (a k n), (a · n), fun k => ?_, ?_⟩
  · -- An excess occurs only at digits `j < n`, as weights decrease, and only where `a k j μ ≠ 0`.
    refine isSupportedIn_window_iff.2 fun j μ ne => ?_
    have lt : a k n μ < a k j μ := by simpa [tsub_eq_zero_iff_le] using ne
    have low : j < n := lt_of_not_ge fun le => lt.not_ge ((a k).antitone le μ)
    exact ⟨low, ((inside k).mem_box lt.ne_zero).2⟩
  · ext k j μ : 3
    show a k j μ = (a k j μ - a k n μ) + a k n μ * window (n + 1) t q j μ
    rw [window_apply]
    split_ifs with mem
    · -- In the window, `a k n μ ≤ a k j μ`.
      rw [mul_one, tsub_add_cancel_of_le ((a k).antitone (j.le_of_lt_succ mem.1) μ)]
    · -- Off the window, `a k j μ = 0`.
      have zero : a k j μ = 0 := by_contra fun ne => mem ((inside k).mem_box ne)
      simp [zero]

/-- The *polygon* on `n` digits over `(t, q]` with the *slopes* `γ l`: put the weight `γ l` on the
digits `0, …, l`, and add. The digit `j` gets `∑_{j ≤ l < n} γ l`, so the weight falls by `γ l` from
the digit `l` to the next. For decreasing slopes it is a convex function of the digit, like a Newton
polygon. Example: the slopes `2, 0, 1` give the weights `3, 1, 1`. -/
def polygon (γ : ℕ → σ → Profile) (n : ℕ) (t q : ℝ) : σ → DigitProfile :=
  ∑ l ∈ .range n, γ l • fun _ => window (l + 1) t q

/-- A weight on the digits of a window grows with its values on the interval. -/
theorem smul_window_mono {γ δ : σ → Profile} (le : ∀ k, ∀ μ ∈ Ioc t q, γ k μ ≤ δ k μ) :
    γ • (fun _ : σ => window n t q) ≤ δ • fun _ => window n t q := fun k => le_def.2 fun j μ => by
  simp +contextual [window_apply, apply_ite, le, -mem_Ioc]

section Polygon

variable {γ δ : ℕ → σ → Profile}

/-- A polygon grows with the values of its slopes on the interval. -/
theorem polygon_mono (le : ∀ l k, ∀ μ ∈ Ioc t q, γ l k μ ≤ δ l k μ) :
    polygon γ n t q ≤ polygon δ n t q :=
  Finset.sum_le_sum fun l _ => smul_window_mono (le l)

theorem polygon_apply :
    polygon γ n t q k j μ = if μ ∈ Ioc t q then ∑ l ∈ .Ico j n, γ l k μ else 0 := by
  have from_j : {l ∈ Finset.range n | j ≤ l} = .Ico j n := by grind
  by_cases mem : μ ∈ Ioc t q <;>
    simp [polygon, window_apply, mem, ← Finset.sum_filter, from_j, -mem_Ioc]

theorem isSupportedIn_polygon (k) : (polygon γ n t q k).IsSupportedIn (window n t q) :=
  isSupportedIn_sum (fun _ mem _ => isSupportedIn_smul_window (Finset.mem_range.1 mem) _) k

end Polygon

/-- The *stairs*: on each sheet the digit `j < n` has the weight `(n - j) μ` at the parameters
`μ ∈ (t, p t]`, and all other weights vanish (`stairs_apply`). This is the polygon with all slopes
`μ`. Use: for a prime `p` and weights below the stairs, the local pairings at `p` of the digit point
of a random integer that is uniform modulo `p ^ n` depend only on this residue, if the sheets have a
Frobenius permutation (`samePairing_add_smul`). Picture: the digits `j` at `μ` of two integers
with one residue agree `p`-adically to the depth `(n - j) μ`. -/
def stairs (p n : ℕ) (t : ℝ) : σ → DigitProfile :=
  polygon (fun _ _ => .ramp (p * t).toNNReal) n t (p * t)

theorem stairs_apply :
    stairs p n t k j μ = if μ ∈ Ioc t (p * t) then (n - j : ℕ) * μ.toNNReal else 0 := by
  simp +contextual [stairs, polygon_apply, Profile.ramp, Real.toNNReal_mono]

theorem isSupportedIn_of_le_stairs (le : a ≤ stairs p n t) (k) :
    (a k).IsSupportedIn (window n t (p * t)) :=
  (isSupportedIn_polygon k).of_le (le k)

/-- A weight `γ ≤ μ` on one more digit leads from weights below the stairs to weights below the next
stairs. -/
theorem add_smul_window_le_stairs {γ : σ → Profile} (below : c ≤ stairs p n t)
    (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) :
    c + γ • (fun _ => window (n + 1) t (p * t)) ≤ stairs p (n + 1) t := by
  -- The next stairs add the weight `e μ = min μ q` on the same digits, and `γ ≤ e` over `(t, q]`.
  let q := p * t
  let e := Profile.ramp q.toNNReal
  have slope (k μ) (mem : μ ∈ Ioc t q) : γ k μ ≤ e μ :=
    (NNReal.le_toNNReal_of_coe_le (le k μ mem.1)).trans (le_min le_rfl (Real.toNNReal_mono mem.2))
  rw [stairs, polygon, Finset.sum_range_succ]
  exact add_le_add below (smul_window_mono slope)

/-- A polygon with slopes at most `μ` lies below the stairs. -/
theorem polygon_le_stairs {γ : ℕ → σ → Profile} (le : ∀ l k, ∀ μ > t, γ l k μ ≤ μ) :
    polygon γ n t (p * t) ≤ stairs p n t := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Finset.sum_range_succ ..).trans_le (add_smul_window_le_stairs ih (le n))

/-- **One step down the stairs.** Weights `a` below the stairs on `n + 1` digits interlace with
weights `c ≥ a - μ` below the stairs on `n` digits. -/
theorem exists_interlaced_le_stairs (le : a ≤ stairs p (n + 1) t) : ∃ c ≤ stairs p n t,
    (∀ k, Interlaced (a k) (c k)) ∧ ∀ k j μ, a k j μ ≤ c k j μ + μ.toNNReal := by
  -- Take the minimum of `a` and the lower stairs `e`, for which `a (j + 1) ≤ e j` and `a ≤ e + μ`.
  let e : σ → DigitProfile := stairs p n t
  have shift (k j μ) : a k (j + 1) μ ≤ e k j μ := by simpa [e, stairs_apply] using le k (j + 1) μ
  have step (k j μ) : a k j μ ≤ e k j μ + μ.toNNReal := by
    grw [le_def.1 (le k), stairs_apply, stairs_apply]
    split_ifs
    · grw [show n + 1 - j ≤ n - j + 1 by omega, Nat.cast_succ, add_one_mul]
    · simp
  have interlaced (k) : Interlaced (a k) (a k ⊓ e k) :=
    { le j μ := min_le_left ..
      succ_le j μ := le_min ((a k).antitone j.le_succ μ) (shift k j μ) }
  have gap (k j μ) : a k j μ ≤ min (a k j μ) (e k j μ) + μ.toNNReal := by
    simp [← min_add_add_right, step]
  exact ⟨a ⊓ e, fun k j μ => min_le_right .., interlaced, gap⟩

/-! ### Periods -/

/-- The `i`-th *period* `(q ^ i t, q ^ (i + 1) t]` above `t`, for a real ratio `q`; in use `q` is
the fixed prime `p`. -/
abbrev period (q t : ℝ) (i : ℕ) : Set ℝ := Ioc (q ^ i * t) (q * (q ^ i * t))

section Prime

variable (p) [Fact p.Prime]

theorem one_lt_cast_prime : (1 : ℝ) < p := mod_cast (Fact.out : p.Prime).one_lt

theorem cast_prime_pow_pos (j : ℕ) : (0 : ℝ) < p ^ j := by positivity [one_lt_cast_prime p]

end Prime

/-! ### Orbits -/

/-- A permutation `φ` of the sheets gives the map `T(k, μ) = (φ k, μ / p)` on the disjoint union of
half lines; for the conjugates of an algebraic integer `φ` is multiplication by a Frobenius element
over `p` (`SplittingHoms.IsFrobenius`). It takes the period `(p t, p² t]` to `(t, p t]`. This is the
function that equals `γ` on `(t, p t]` and `γ ∘ T` on `(p t, p² t]`, so that it has
the same value at the two points of an orbit. -/
def orbitExtension (φ : Equiv.Perm σ) (p : ℕ) (t : ℝ) : (σ → Profile) →ₗ[ℝ≥0] σ → Profile where
  toFun γ k := ⟨fun μ => if μ ≤ p * t then γ k μ else γ (φ k) (μ / p),
    .ite measurableSet_Iic (by fun_prop) (by fun_prop),
    ((γ k).2.2.union ((γ (φ k)).2.2.mono (range_comp_subset_range (· / (p : ℝ)) _))).mono
      range_ite_subset⟩
  map_add' _ _ := funext fun _ => Profile.ext fun _ => (ite_add_ite ..).symm
  map_smul' _ _ := funext fun _ => Profile.ext fun _ => (mul_ite ..).symm

theorem orbitExtension_apply (φ : Equiv.Perm σ) (γ : σ → Profile) :
    orbitExtension φ p t γ k μ = if μ ≤ p * t then γ k μ else γ (φ k) (μ / p) := rfl

@[simp] theorem orbitExtension_one (φ : Equiv.Perm σ) : orbitExtension φ p t 1 = 1 := by
  ext
  simp [orbitExtension_apply]

/-- The bound `γ ≤ μ` passes to the extension, as `μ` grows up the orbits. -/
theorem orbitExtension_le_self [Fact p.Prime] {φ : Equiv.Perm σ} {γ : σ → Profile} (ht : 0 < t)
    (le : ∀ k, ∀ μ > t, γ k μ ≤ μ) (lt : t < μ) : orbitExtension φ p t γ k μ ≤ μ := by
  have one_lt := one_lt_cast_prime p
  rw [orbitExtension_apply]
  split_ifs with low
  · exact le k μ lt
  · calc γ (φ k) (μ / p) ≤ μ / p := le _ _ ((lt_div_iff₀' (by positivity)).2 (not_le.1 low))
      _ ≤ μ := div_le_self (ht.trans lt).le one_lt.le

/-! ### Stacks -/

/-- The *period stack* of `r` digits above `t`: the weight one on the lowest `min n r` digits over
`(t, p t]` and on the lowest `r - min n r` digits over `(p t, p² t]`, and zero elsewhere. So `n`
caps the first period. Example: `n = 2`, `r = 3` give the digits `0`, `1` on `(t, p t]`
and the digit `0` on `(p t, p² t]`. For a prime `p` and `t > 0` the integral for `dμ / μ`, summed
over the digits, is `r log p`. If a random `V ∈ ℤ` on finitely many sites has a uniform residue
modulo `p ^ r`, its digit point and the information point (`info`, of squared norm the entropy) of
this residue have the same reduction at a prime over `p` (`Residue.Main`). -/
def periodStack (p : ℕ) (t : ℝ) (n r : ℕ) : DigitProfile :=
  ofCount (∑ j ∈ .range r, (period p t (if j < n then 0 else 1)).indicator 1) (by measurability)

variable {γ : σ → Profile} {r : ℕ}

local notation "θ" => periodStack p t n
local notation "𝛉" r:max => fun _ : σ => periodStack p t n r

theorem interlaced_periodStack : Interlaced (θ (r + 1)) (θ r) :=
  interlaced_ofCount fun μ => by simpa [Finset.sum_range_succ] using! indicator_le_self _ 1 μ

/-- The stack of `n` digits fills the first period. -/
theorem periodStack_self : θ n = window n t (p * t) := by
  simp +contextual [periodStack, window_eq_ofCount, period, Finset.sum_congr rfl]

theorem monotone_smul_periodStack : Monotone fun r => γ • 𝛉 r :=
  monotone_nat_of_le_succ fun _ _ j μ => mul_le_mul_right (interlaced_periodStack.le j μ) _

/-- The multiples of the stacks of `r + 1` and `r` digits interlace, also after adding any profiles
`w` to both. -/
theorem interlaced_smul_periodStack {w} (k) :
    Interlaced ((γ • 𝛉 (r + 1) + w) k) ((γ • 𝛉 r + w) k) :=
  ⟨add_le_add_left (monotone_smul_periodStack r.le_succ k) _, fun j μ => add_le_add
    (mul_le_mul_right (interlaced_periodStack.succ_le j μ) _) ((w k).antitone j.le_succ μ)⟩

variable (n p t γ) in
/-- Put the period stacks of `r + 1` and of `r` digits on every sheet (`𝛉 r` is the constant family
`periodStack p t n r`), multiply them by `orbitExtension φ p t γ`, and add any digit profiles `w` to
both. There is one `i` such that the two families differ at a sheet `k` and parameter `μ` only if
`μ ∈ (p ^ i t, p ^ (i + 1) t]` and `γ` is nonzero at the point `((φ ^ i) k, μ / p ^ i)`. -/
theorem exists_period_of_smul_periodStack_ne (φ : Equiv.Perm σ) (r w) : ∃ i : ℕ, ∀ k j μ,
    (orbitExtension φ p t γ • 𝛉 (r + 1) + w) k j μ ≠ (orbitExtension φ p t γ • 𝛉 r + w) k j μ →
      μ ∈ period p t i ∧ γ ((φ ^ i) k) (μ / p ^ i) ≠ 0 := by
  -- The new digit lies over the first period if `r < n`, and over the second one if not.
  let i := if r < n then 0 else 1
  refine ⟨i, fun k j μ ne => ?_⟩
  -- Where the two sides differ, the stacks differ and their common factor is not zero.
  obtain ⟨differ, weight⟩ : θ (r + 1) j μ ≠ θ r j μ ∧ orbitExtension φ p t γ k μ ≠ 0 := by
    simpa using ne
  have mem : μ ∈ period p t i := by
    contrapose differ with off
    simp [periodStack, ofCount_apply, Finset.sum_range_succ, i, off, -mem_Ioc]
  refine ⟨mem, ?_⟩
  by_cases low : r < n
  · -- On the first period the factor is `γ k μ`.
    have first : μ ≤ p * t := by simpa [i, low] using mem.2
    simpa [orbitExtension_apply, i, low, first] using weight
  · -- On the second period it is `γ (φ k) (μ / p)`.
    have second : ¬μ ≤ p * t := by simpa [i, low] using mem.1
    simpa [orbitExtension_apply, i, low, second] using weight

variable [Fact p.Prime]

/-- A stack of `r` digits describes a residue modulo `p ^ r` (`IsPeriodSum`). -/
theorem isPeriodSum_periodStack (ht : 0 < t) (r) : IsPeriodSum p r (θ r) := by
  simpa [periodStack] using
    IsPeriodSum.mk (.range r) Fact.out fun _ => mul_pos (cast_prime_pow_pos p _) ht

/-- The stack of `2 n` digits fills both periods. -/
theorem periodStack_add_self (ht : 0 < t) : θ (n + n) = window n t (p * (p * t)) := by
  have le {x : ℝ} (pos : 0 < x) : x ≤ p * x := le_mul_of_one_le_left pos.le (one_lt_cast_prime p).le
  simp +contextual [window_eq_ofCount, ← Ioc_union_Ioc_eq_Ioc (le ht) (le (ht.trans_le (le ht))),
    indicator_union_of_disjoint, periodStack, Finset.sum_range_add, Finset.sum_congr rfl,
    period, ← Pi.add_def]

end FiltrationCone

