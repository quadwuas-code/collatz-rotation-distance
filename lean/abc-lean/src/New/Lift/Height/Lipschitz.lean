import Lib.ValuedLattice.RealFiltration.LimitLattice
import New.Lift.FiltrationCone.CenteredPoints
import New.ModP.Family.Entropy
import New.Lift.Height.Limit
import New.Lift.FibreHeight.Main

/-!
# A Lipschitz height on the filtration cone

This main file of `New.Lift.Height` (step 6, *Lift*) makes from the Arakelov height of limits of
definable filtrations a height on the whole filtration cone `A` over a number field `F`, with the
laws that take the place of the product formula. Only special points `ξ` have a *witness* `(ξ, c)`
(`Height.Limit`). So put `H Λ x = inf (c + Λ d(ξ, x))` over witnesses (`lipschitzHeight Λ x`), the
largest `Λ`-Lipschitz function below their heights. Digit points are not shown to be such `ξ`, only
to be near some. The letter `Λ` is always a Lipschitz constant here. As `H Λ x ≤ Λ ‖x‖`, a bound has
content only for large `Λ`: step 7 states its bounds for all `Λ` (`NearHeightLE`), and step 8 fixes
one in `DigitHeight.HeightScales`. The height `H` is nonnegative, homogeneous, subadditive for `∔`,
and zero on information points `𝓘(Z)` (`lipschitzHeight_info`).

Let `T` be the fall of heights when the lattices at finitely many primes are moved, a `G`-Lipschitz
function (`IsLocalSum G T`). For `Λ ≥ G` the moved lattices have a height of their own, the envelope
`H Λ x T = inf (c - T ξ + Λ d(ξ, x))`, which is subadditive too; `H Λ x` is the case `T = 0`.
The two are compared by `H Λ x - T x ≤ H (Λ + G) x T ≤ H (Λ + 2 G) x - T x`. So subadditivity gives
the main result, the *product formula* (`IsLocalSum.lipschitzHeight_coneAdd_sub_le`)
`H Λ (x ∔ y) + (T x + T y - T (x ∔ y)) ≤ H (Λ + 2 G) x + H (Λ + 2 G) y`: local gains are bounded by
heights. Picture: for two lines `x`, `y` in `ℚ²` that agree modulo `n`, move the lattices along `y`
at the primes of `n`; the gain is `log n` times the rank of a line, the factor that heights of lines
carry too, and `n ≤ |det| ≤ ‖x‖ ‖y‖` for primitive vectors.

Two laws come from finite filtrations, pass to witnesses and then to the points near them:
submodularity for `⊓`, `⊔`, which bounds a local gain in the same way, at the cost of a larger `Λ`
(`lipschitzHeight_inf_add_sup_le`), and the
*pencil law for discs* (`lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs`, for round discs
`lipschitzHeight_fibre_hnFiltration_le`): the height of a Harder–Narasimhan fibre on `ℙ¹` at an
integer of `F` is at most the sum of the heights of the parabolic weights, placed at other integers
and `∞`, plus capacity terms. Its case of two points gives
subadditivity: the fibre of `t x`, `t y` is `t (x ∔ y)`, heights are linear in `t` and capacity
terms quadratic, so these vanish as `t → 0`. So the height is convex, and the projection
`condProj Z` does not raise it if `T` is invariant under the local permutations that fix `Z`
(`lipschitzHeight_condProj_le`); hence independent summands of a digit point may be dropped if
the rest has full norm
(`lipschitzHeight_le_of_independent`, in `Height.DigitPoints`). The pencil law at a fraction
is in `WittVanishing.DigitHeight.FarPencilLaw`. Used by `DigitHeight.DivisorPairing` and
`New.Zeta.LocalGain`.

The way from the product formula for numbers. Step 3 uses its half for integers `a ≠ 0`,
`∑ ord_𝔭 a log N𝔭 / [F : ℚ] ≤ log (house a)` (`WeightedValuedPoints.ofPrimes`). In step 4 this gives
a bound of Hadamard type (`hadamardBound`), so a height `η` with the law `η_infKer_add_le`; from
`η` come a
degree of subspaces with `deg S ≤ C` (`bddAbove_boxDeg`), the slope inequality
`deg S + deg U ≤ deg (S ∩ t⁻¹ U) + deg (t S + U)` for integral `t` that respect the given boxes and
lattices (`slope_inequality`), and `capacity_bound`. These give the laws of this file, and so the
index inequality of step 7 and Liouville's inequality for filtrations of step 8. Upper bounds for
`H` start from fixed definable filtrations, which have height zero (`lipschitzHeight_ofConst`), and
move by these laws.

## Glossary

For digit points, full norm and the letters of the part see `FullNorm.Main`, which also lists what
the later parts take from `Lift`.

* *definable filtration*: finitely many steps, built from the steps of the model by sums, images and
  kernels; the analogue of a rational point.
* *definable approximation* of `ξ`, of *range* `R` (`IsDefinableApproximation`): definable
  filtrations `w k` with integer jumps in `[-k! * R, k! * R]` such that `w k / k!` tends to `ξ`.
* *witness* (`heightWitnesses`): a point `ξ` and a number `c` such that almost all terms of some
  definable approximation of `ξ` have height at most `c (k!) ^ 2`.
* *sum of local terms* (`IsLocalSum G T`): `T = ∑ w 𝔭 β_𝔭(·, x 𝔭)`, of *norm* `∑ w 𝔭 ‖x 𝔭‖ ≤ G`.
* *truncation* at `R` (`truncate`): the jumps outside `[-R, R]` are moved to the nearer end.
* *local permutation* (`LocalPerm`): a permutation of the sample space that involves finitely many
  coordinates; these act on `A` by isometries.
* *conditional projection* (`condProj Z`): the nearest point among those fixed by all local
  permutations that fix the random variable `Z`; it imitates `𝔼[· | Z]`.
* *information point* `𝓘(Z)` (`info`): a point whose squared norm is the entropy of `Z`.
-/

open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset
open ValuedModule (IsDefinableFrom)
open scoped NNReal RealInnerProductSpace House

noncomputable section

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {c c' : ℝ} {Λ Λ' G : ℝ≥0}
  {T : A → ℝ} {x y ξ : A} {ι : Type} [Fintype ι] {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F}
  {ν : ι ↪ OnePoint F} (integral : ∀ v, ν v = (b v).map (algebraMap _ F))
  (off : ↑(s : F) ∉ Set.range ν)

/-- There is a witness: the apex with the bound zero. -/
instance : Nonempty (heightWitnesses A) := ⟨_, zero_mem_heightWitnesses⟩

variable (Λ x) in
/-- The height `H Λ x` of an arbitrary point: the infimum of `c + Λ d(ξ, x)` over the witnesses
`(ξ, c)`, the limits `ξ` of definable filtrations with bounds `c` for their heights
(`heightWitnesses`). It is the Pasch–Hausdorff envelope of these bounds, the largest `Λ`-Lipschitz
function below them. The value `H Λ x T` has the bounds `c - T ξ` in place of `c`. It is defined for
any function `T`, and is the height for moved lattices when `T` is a sum of local terms of norm at
most `Λ` (`IsLocalSum`), as the laws assume. By default `T = 0`: no lattice is moved. -/
def lipschitzHeight (T : A → ℝ := 0) : ℝ :=
  ⨅ q : heightWitnesses A, q.1.2 - T q.1.1 + Λ * dist q.1.1 x

local notation "H" => @lipschitzHeight _ _ _ _

/-! ### The envelope -/

/-- The terms of the infimum are at least `-T x`, as the bounds `c` of witnesses are nonnegative. -/
theorem IsLocalSum.neg_le_of_mem (hT : IsLocalSum Λ T) (mem : (ξ, c) ∈ heightWitnesses A) :
    -T x ≤ c - T ξ + Λ * dist ξ x := by
  linarith [nonneg_of_mem_heightWitnesses mem, hT.lipschitzWith.le_add_mul ξ x]

/-- **The height is nonnegative**, as the bounds `c` of witnesses are. The arithmetic is that
degrees of subspaces are bounded above (`bddAbove_boxDeg`). -/
theorem lipschitzHeight_nonneg : 0 ≤ H Λ x :=
  le_ciInf fun q => by simpa using IsLocalSum.neg_le_of_mem (T := 0) inferInstance q.2

/-- If `(ξ, c)` is a witness, then `H Λ x T ≤ c - T ξ + Λ d(ξ, x)`. -/
theorem lipschitzHeight_le [hT : IsLocalSum Λ T] (mem : (ξ, c) ∈ heightWitnesses A) :
    H Λ x T ≤ c - T ξ + Λ * dist ξ x :=
  ciInf_le ⟨-T x, Set.forall_mem_range.2 fun q => hT.neg_le_of_mem q.2⟩
    (⟨_, mem⟩ : heightWitnesses A)

/-- If `(ξ, c)` is a witness, then `H Λ ξ T ≤ c - T ξ`. -/
theorem lipschitzHeight_le_of_mem [IsLocalSum Λ T] (mem : (ξ, c) ∈ heightWitnesses A) :
    H Λ ξ T ≤ c - T ξ := by
  simpa using lipschitzHeight_le (x := ξ) mem

/-- The apex of the cone has height zero. -/
theorem lipschitzHeight_zero [hT : IsLocalSum Λ T] : H Λ (0 : A) T = 0 := by
  have zero : T 0 = 0 := by simpa using hT.map_smul 0 0
  refine le_antisymm ?_ (le_ciInf fun q => ?_)
  · simpa [zero] using lipschitzHeight_le_of_mem (T := T) zero_mem_heightWitnesses
  · simpa [zero] using hT.neg_le_of_mem (x := 0) q.2

/-- The height is `Λ`-Lipschitz. -/
theorem lipschitzHeight_le_add_dist [IsLocalSum Λ T] : H Λ x T ≤ H Λ y T + Λ * dist x y :=
  le_ciInf_add fun q => by
    grw [lipschitzHeight_le q.2, dist_triangle_right _ x y, mul_add, add_assoc]

@[fun_prop]
theorem continuous_lipschitzHeight [IsLocalSum Λ T] : Continuous fun x : A => H Λ x T :=
  (LipschitzWith.of_le_add_mul Λ fun x y =>
    lipschitzHeight_le_add_dist (x := x) (y := y) (T := T)).continuous

/-- A lower bound for a multiple of the height may be tested on witnesses. -/
theorem le_mul_lipschitzHeight {t : ℝ≥0}
    (le : ∀ ξ c, (ξ, c) ∈ heightWitnesses A → c' ≤ t * (c - T ξ + Λ * dist ξ x)) :
    c' ≤ t * H Λ x T :=
  (le_ciInf fun q => le _ _ q.2).trans_eq (Real.mul_iInf_of_nonneg t.coe_nonneg _).symm

/-- The height is homogeneous of degree one. -/
theorem lipschitzHeight_smul [hT : IsLocalSum Λ T] (t : ℝ≥0) : H Λ (t • x) T = t * H Λ x T := by
  -- Scaling by `t` multiplies the height by at most `t`. For the converse, scale back by `t⁻¹`.
  have le (t : ℝ≥0) (x : A) : H Λ (t • x) T ≤ t * H Λ x T :=
    le_mul_lipschitzHeight fun ξ c mem => by
      grw [lipschitzHeight_le (smul_mem_heightWitnesses mem t), dist_smul_smul, hT.map_smul]
      exact le_of_eq (by ring)
  obtain rfl | pos := eq_zero_or_pos t
  · simp [lipschitzHeight_zero]
  refine (le t x).antisymm ?_
  calc t * H Λ x T = t * H Λ (t⁻¹ • t • x) T := by rw [inv_smul_smul₀ pos.ne']
    _ ≤ t * (t⁻¹ * H Λ (t • x) T) := by grw [le t⁻¹]
    _ = H Λ (t • x) T := by simp [pos.ne']

/-- A local permutation of the sample space that keeps `T` does not raise the height. -/
theorem lipschitzHeight_localPerm_smul_le [IsLocalSum Λ T] {g : LocalPerm}
    (invariant : ∀ ξ, T (g • ξ) = T ξ) : H Λ (g • x) T ≤ H Λ x T :=
  le_ciInf fun q => by
    grw [lipschitzHeight_le (localPerm_smul_mem_heightWitnesses q.2 g), dist_smul, invariant]

/-! ### Changing the lattices or the Lipschitz constant -/

/-- Moving the lattices lowers the height by at most `T`, if the Lipschitz constant is raised by a
bound `G` for the norm of `T`. -/
theorem IsLocalSum.sub_le_lipschitzHeight (hT : IsLocalSum G T) : H Λ x - T x ≤ H (Λ + G) x T :=
  le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => by
    grw [lipschitzHeight_le mem]
    push_cast [Pi.zero_apply]
    linarith [hT.lipschitzWith.le_add_mul ξ x]

/-- Moving the lattices back raises the height by at least `T`, if the Lipschitz constant is raised
by `G` once more. -/
theorem IsLocalSum.lipschitzHeight_le_sub (hT : IsLocalSum G T) :
    H (Λ + G) x T ≤ H (Λ + 2 * G) x - T x :=
  le_sub_iff_add_le.2 <| le_ciInf fun ⟨⟨ξ, c⟩, mem⟩ => by
    grw [lipschitzHeight_le mem]
    push_cast [Pi.zero_apply, dist_comm ξ]
    linarith [hT.lipschitzWith.le_add_mul x ξ]

/-- Multiplying the Lipschitz constant by at most `t ≥ 1` multiplies the height by at most `t`. -/
theorem lipschitzHeight_le_mul {t : ℝ≥0} (one_le : 1 ≤ t) (le : Λ' ≤ t * Λ) :
    H Λ' x ≤ t * H Λ x := le_mul_lipschitzHeight fun ξ c mem => by
  grw [lipschitzHeight_le mem, le]
  simpa [mul_add, mul_assoc] using
    le_mul_of_one_le_left (nonneg_of_mem_heightWitnesses mem) one_le

/-- The height grows with the Lipschitz constant. -/
theorem lipschitzHeight_mono (le : Λ ≤ Λ') : H Λ x ≤ H Λ' x := by
  simpa using lipschitzHeight_le_mul le_rfl (by simpa)

/-- The height is midpoint concave in the Lipschitz constant, as an infimum of affine functions of
it. -/
theorem lipschitzHeight_add_le_two_mul {Λ₁ Λ₂ : ℝ≥0} (mean : (Λ₁ + Λ₂ : ℝ) = 2 * Λ) :
    H Λ₁ x + H Λ₂ x ≤ 2 * H Λ x := le_mul_lipschitzHeight (t := 2) fun ξ c mem => by
  grw [lipschitzHeight_le mem, lipschitzHeight_le mem]
  push_cast
  linear_combination dist ξ x * mean

/-! ### From finite filtrations to witnesses, and from these to all points -/

/-- **The height is lower semicontinuous**: a number below `H Λ ξ` is below the heights, divided by
`(k!) ^ 2`, of almost all terms of any definable approximation of `ξ`. -/
theorem IsDefinableApproximation.eventually_lt_height {R w}
    (h : IsDefinableApproximation R ξ w) (lt : c < H Λ ξ) :
    ∀ᶠ k in hyperfilter ℕ, c < A.height (w k) / k.factorial ^ 2 := by
  -- Otherwise almost all heights are at most `c`, as the filter is an ultrafilter.
  by_contra! low
  exact lt.not_ge ((lipschitzHeight_le_of_mem ⟨R, w, h, low⟩).trans_eq (sub_zero c))

/-- **A law passes to the limit.** Let the heights of an approximation of `ξ` be at most
`∑ a i k + g k`, where `a i k ≤ e i (k!) ^ 2` for almost all `k` and `g k / (k!) ^ 2` tends to
`c`. Then `H Λ ξ T ≤ ∑ e i + c - T ξ`. -/
theorem IsDefinableApproximation.lipschitzHeight_le_sum_add [IsLocalSum Λ T] {R w}
    (h : IsDefinableApproximation R ξ w) {a : ι → ℕ → ℝ} {e : ι → ℝ} {g : ℕ → ℝ}
    (low : ∀ i, ∀ᶠ k in hyperfilter ℕ, a i k / k.factorial ^ 2 ≤ e i)
    (law : ∀ k, A.height (w k) ≤ ∑ i, a i k + g k)
    (limit : Tendsto (fun k => g k / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 c)) :
    H Λ ξ T ≤ ∑ i, e i + c - T ξ := by
  -- Each `c' > ∑ e i + c` makes `(ξ, c')` a witness.
  refine le_sub_iff_add_le.2 <| le_of_forall_gt_imp_ge_of_dense fun c' lt =>
    le_sub_iff_add_le.1 (lipschitzHeight_le_of_mem ⟨R, w, h, ?_⟩)
  filter_upwards [(limit.const_add _).eventually_le_const lt, eventually_all.2 low] with k le low
  grw [law, add_div, sum_div, low, le]

/-- If `H Λ x < c'`, then `c + Λ d(ξ, x) < c'` for a witness `(ξ, c)` with `‖ξ‖ ≤ 2 ‖x‖`. So such
witnesses are enough to compute the height when no lattice is moved (`T = 0`). -/
theorem exists_mem_heightWitnesses_of_lt (lt : H Λ x < c') :
    ∃ ξ c, (ξ, c) ∈ heightWitnesses A ∧ ‖ξ‖ ≤ 2 * ‖x‖ ∧ c + Λ * dist ξ x < c' := by
  -- A witness that is farther from `x` than the apex is replaced by the apex.
  obtain ⟨⟨⟨ξ, c⟩, mem⟩, witness⟩ := exists_lt_of_ciInf_lt lt
  rw [Pi.zero_apply, sub_zero] at witness
  obtain near | far := le_total (dist ξ x) (dist 0 x)
  · refine ⟨ξ, c, mem, ?_, witness⟩
    grw [norm_def, dist_triangle _ x, near, dist_comm, ← norm_def, two_mul]
  · refine ⟨0, 0, zero_mem_heightWitnesses, by simp [CatZeroCone.norm_nonneg], ?_⟩
    grw [far, nonneg_of_mem_heightWitnesses mem]
    exact witness

/-- An inequality `c ≤ ∑ H Λ (x i) + c'` for a sum of heights may be tested on all families of
witnesses `(ξ i, e i)` with `‖ξ i‖ ≤ 2 ‖x i‖`. -/
theorem le_sum_lipschitzHeight_add {x : ι → A}
    (le : ∀ (ξ : ι → A) (e : ι → ℝ), (∀ i, (ξ i, e i) ∈ heightWitnesses A) →
      (∀ i, ‖ξ i‖ ≤ 2 * ‖x i‖) → c ≤ ∑ i, (e i + Λ * dist (ξ i) (x i)) + c') :
    c ≤ ∑ i, H Λ (x i) + c' := by
  -- Take witnesses that are best up to `ε`.
  have near (ε) (pos : ε > 0) : c ≤ ∑ i, (H Λ (x i) + ε) + c' := by
    choose ξ e mem short lt using fun i =>
      exists_mem_heightWitnesses_of_lt (lt_add_of_pos_right (H Λ (x i)) pos)
    grw [le ξ e mem short, lt]
  simpa only [add_zero] using le_apply_zero near

/-- If `H Λ x ≤ c` for every Lipschitz constant `Λ`, then `(x, c)` is a limit of witnesses, the
pairs of a limit of definable filtrations and a bound for its height. So a law between continuous
functions passes from witnesses to `(x, c)`. -/
theorem mem_closure_heightWitnesses (le : ∀ Λ, H Λ x ≤ c) :
    (x, c) ∈ closure (heightWitnesses A) := by
  -- For a large constant `Λ` a witness `(ξ, e)` is near `x`. Raise `e` to `c + ε`.
  refine (mem_closure_iff_nhds_basis Metric.nhds_basis_closedBall).2 fun ε pos => ?_
  obtain ⟨Λ, large⟩ : ∃ Λ : ℕ, c + ε ≤ Λ * ε := by simpa using Archimedean.arch (c + ε) pos
  have lt : H Λ x < c + ε := (le Λ).trans_lt (by simpa)
  obtain ⟨ξ, e, mem, -, witness : e + Λ * dist ξ x < c + ε⟩ := exists_mem_heightWitnesses_of_lt lt
  have nonneg : 0 ≤ e := nonneg_of_mem_heightWitnesses mem
  have near : dist ξ x < ε := lt_of_mul_lt_mul_left (by linarith) Λ.cast_nonneg
  have low : e < c + ε := witness.trans_le' (le_add_of_nonneg_right (by positivity))
  have raised : (ξ, c + ε) ∈ heightWitnesses A :=
    let ⟨R, w, approx, le⟩ := mem
    ⟨R, w, approx, le.mono fun _ => low.le.trans'⟩
  exact ⟨_, raised, max_le near.le (by simp [abs_of_pos pos])⟩

/-! ### The pencil law for discs -/

/-- An error `E (C + log E)` with `E = e k!` vanishes against `(k!) ^ 2`. -/
theorem tendsto_mul_add_log_div_factorial_sq (e C : ℝ) :
    Tendsto (fun k : ℕ => e * k.factorial * (C + Real.log (e * k.factorial)) / k.factorial ^ 2)
      (hyperfilter ℕ) (𝓝 0) := by
  -- With `t = k!` the quotient is `e (C + log (e t)) / t`, and `C + log (e t) = o(t)`.
  have eq (k : ℕ) : e * k.factorial * (C + Real.log (e * k.factorial)) / k.factorial ^ 2 =
      e * ((C + Real.log (e * k.factorial)) / k.factorial) := by
    field [NeZero.ne]
  have small : (fun t => C + Real.log (e * t)) =o[atTop] id :=
    (Asymptotics.isLittleO_const_id_atTop C).add
      ((Real.isBigO_log_const_mul_log_atTop e).trans_isLittleO Real.isLittleO_log_id_atTop)
  simpa only [eq, mul_zero] using!
    (small.tendsto_div_nhds_zero.const_mul e).comp tendsto_factorial_hyperfilter

include integral in
/-- **The pencil law for discs**: the height of a Harder–Narasimhan fibre is at most the sum of the
heights of the parabolic weights, plus capacity terms. Let `(z v, c v)`, `v ∈ ι`, be witnesses,
limits of definable filtrations with bounds for their heights (`heightWitnesses`), and let `T` be
the fall of heights when finitely many lattices are moved (`IsLocalSum`).
Place the `z v` as weights at the points `ν v = b v` of `𝓞 F ∪ {∞}` (`integral`), and let `h` be the
fibre of their Harder–Narasimhan filtration at another integer `s`. Then
`H Λ h T ≤ ∑ (c v - T (z v) - log (r v) ‖z v‖² / 2) - log (r none) ‖h‖² / 2`.

Here `r v` and `r none` are the radii of discs about `b v` and `s`, measured in parameters given
by integral power series (`PoleDiscs`). Each centre has a rational function `ψ` with a simple pole
there and at most simple poles at the others; `|ψ|` is at most the inverse of the radius at that
centre on all boundary circles, in all complex embeddings. Small round discs serve
(`PoleDiscs.nonempty_of_injective`). -/
theorem lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs [hT : IsLocalSum Λ T]
    {r : Option ι → ℝ≥0} (discs : PoleDiscs (Option.elim · (.some s) b) r) {z : ι → A} {c : ι → ℝ}
    (hz : ∀ v, (z v, c v) ∈ heightWitnesses A) :
    letI h := (hnFiltration ν z).fibre (s : F)
    H Λ h T ≤ ∑ v : ι, (c v - T (z v) - Real.log (r v) / 2 * ‖z v‖ ^ 2) -
      Real.log (r none) / 2 * ‖h‖ ^ 2 := by
  -- Apply the law for filtrations with integer jumps to approximations, divide it by `(k!) ^ 2` and
  -- pass to the limit. In that law the squared norms arise as principal parts are spanned by the
  -- `ψ ^ j`, of size `r ^ (-j)`, and `∑_{j < ρ} j` is about `ρ² / 2` for a jump `ρ`.
  -- The centres of the discs are distinct, so `s` is not marked.
  have off : ↑(s : F) ∉ Set.range ν := fun ⟨v, eq⟩ => Option.some_ne_none v <| discs.injective <|
    Option.map_injective RingOfIntegers.coe_injective ((integral v).symm.trans eq)
  -- Approximations `w v` of the weights `z v` give approximations `y` of the fibre `h`.
  choose R w approx low using hz
  set h := (hnFiltration ν z).fibre (s : F)
  let y (k) := (harderNarasimhanFiltration ν (w · k)).fibre (s : F)
  have fibres : IsDefinableApproximation _ h y := .fibre_hnFiltration off approx
  obtain ⟨I, x, pairings⟩ := hT.exists_tendsto
  obtain ⟨C, le⟩ :=
    discs.exists_height_fibre_harderNarasimhanFiltration_le A.toAdelicModel integral off
  -- Each disc gives a term: a pairing, which stands for `T`, plus a multiple of a squared norm.
  -- Divided by `(k!) ^ 2` it tends to the same term `Φ` for the limit.
  let term (a : ℝ) (u : ℕ → A.M.Filtration) (k) := A.lattices.pair I (u k) (x k) + a * ‖u k‖ ^ 2
  let Φ (a : ℝ) (ξ) := T ξ + a * ‖ξ‖ ^ 2
  have at_disc (a) {R ξ u} (hu : IsDefinableApproximation R ξ u) :
      Tendsto (fun k => term a u k / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 (Φ a ξ)) := by
    simpa only [term, add_div, mul_div_assoc] using
      (pairings hu).add (hu.tendsto_norm_sq.const_mul a)
  -- Besides heights the law has these terms and an error `E (C + log E)`, where `E = e k!`. Call
  -- their sum `g`.
  let γ (v) := Real.log (r v) / 2
  let e : ℝ := Fintype.card (Option ι) * ∑ v, (R v : ℝ)
  let g (k : ℕ) := term (-γ none) y k - ∑ v : ι, term (γ v) (w v) k +
    e * k.factorial * (C + Real.log (e * k.factorial))
  have law (k) : A.height (y k) ≤ ∑ v, A.height (w v k) + g k := by
    -- This is `le` at the flags `w v k`, of range `k! * R v`, with the pairings moved to the right.
    have bound := le (approx · |>.hasIntegerJumps k) (approx · |>.stepsIn k) I (x k)
    have range : Fintype.card (Option ι) * (∑ v, k.factorial * R v :) = e * k.factorial := by
      simp only [e, ← mul_sum]
      push_cast
      ring
    simp only [range, sum_sub_distrib] at bound
    simp only [g, term, γ, y, sum_add_distrib]
    linarith
  -- Divided by `(k!) ^ 2`, the terms converge and the error vanishes.
  have limit : Tendsto (fun k => g k / k.factorial ^ 2) (hyperfilter ℕ)
      (𝓝 (Φ (-γ none) h - ∑ v : ι, Φ (γ v) (z v))) := by
    simpa only [g, add_div, sub_div, sum_div, add_zero] using
      ((at_disc (-γ none) fibres).sub
        (tendsto_finsetSum _ fun (v : ι) _ => at_disc (γ v) (approx v))).add
        (tendsto_mul_add_log_div_factorial_sq e C)
  calc H Λ h T
    _ ≤ ∑ v, c v + (Φ (-γ none) h - ∑ v : ι, Φ (γ v) (z v)) - T h :=
      fibres.lipschitzHeight_le_sum_add low law limit
    _ = ∑ v : ι, (c v - T (z v) - γ v * ‖z v‖ ^ 2) - γ none * ‖h‖ ^ 2 := by
      simp only [Φ, sum_add_distrib, sum_sub_distrib]
      ring

include integral in
/-- The height of a Harder–Narasimhan fibre, for weights `z v` whose heights are at most `c v` for
every Lipschitz constant. Place the `z v` at points `b v` of `𝓞 F ∪ {∞}`, and take discs of radii
`r` about these points and another integer `s` (`PoleDiscs`). Then the fibre `h` at `s` has
`H Λ h ≤ ∑ (c v - log (r v) ‖z v‖² / 2) - log (r none) ‖h‖² / 2`, as for witnesses. -/
theorem lipschitzHeight_fibre_hnFiltration_le_of_forall_le {r : Option ι → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r) {z : ι → A} {c : ι → ℝ}
    (hz : ∀ v M, H M (z v) ≤ c v) :
    letI h := (hnFiltration ν z).fibre (s : F)
    H Λ h ≤ ∑ v : ι, (c v - Real.log (r v) / 2 * ‖z v‖ ^ 2) - Real.log (r none) / 2 * ‖h‖ ^ 2 := by
  -- Both sides are continuous in the weights with their bounds, `q`, which are limits of witnesses.
  let Φ (q : ι → A × ℝ) := (hnFiltration ν (q · |>.1)).fibre (s : F)
  let f (q) := ∑ v : ι, ((q v).2 - Real.log (r v) / 2 * dist (q v).1 0 ^ 2) -
    Real.log (r none) / 2 * dist (Φ q) 0 ^ 2
  have witnesses (q) (hq : q ∈ Set.univ.pi fun _ => heightWitnesses A) : H Λ (Φ q) ≤ f q := by
    simpa [f, norm_def] using lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (T := 0)
      integral discs (hq · trivial)
  exact le_on_closure witnesses (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (by fun_prop)) (x := fun v => (z v, c v))
    (mem_closure_pi.2 fun v _ => mem_closure_heightWitnesses (hz v))

include integral off in
/-- **The height of a Harder–Narasimhan fibre of arbitrary points** (the pencil law for round
discs). Let the marked points `b v`, at most `n`, be integers or `∞`, let the integer `s` be none of
them, and let all these integers have house at most `N ≥ 1`. Place weights `z v` with
`∑ ‖z v‖ ≤ r` at the `b v`. Then the height of the fibre at `s` of their Harder–Narasimhan
filtration exceeds the sum of their heights by at most
`4 (n + 1)² log (2 N) r²`. Round discs of radius at least `(2 N) ^ -(n + 1)²` are used, and the
`z v` are replaced by limits of definable filtrations up to twice as long, whence the `4`. -/
theorem lipschitzHeight_fibre_hnFiltration_le {N : ℝ≥0} (one_le : 1 ≤ N)
    (le : ∀ v : Option ι, ‖(v.elim (.some s) b).elim 0 id‖₊ ≤ N) {z : ι → A} {n r : ℝ}
    (few : Fintype.card ι ≤ n) (total : ∑ v, ‖z v‖ ≤ r) :
    H Λ ((hnFiltration ν z).fibre (s : F)) ≤
      ∑ v, H Λ (z v) + 4 * (n + 1) ^ 2 * Real.log (2 * N) * r ^ 2 := by
  -- Take small round discs, of radius `1 / σ`.
  have injective : Function.Injective (Option.elim · (.some s) b) := by
    -- Over `F` the marked points are distinct, and `s` is none of them.
    refine .of_comp (f := OnePoint.map (algebraMap _ F)) (Option.injective_iff.2 ?_)
    simpa [Function.comp_def, ← integral] using And.intro ν.injective off
  obtain ⟨discs⟩ := PoleDiscs.nonempty_of_injective injective one_le le
  set σ := (2 * N) ^ Fintype.card (Option ι) ^ 2
  have log_nonneg : 0 ≤ Real.log (2 * N) :=
    Real.log_nonneg (one_le_mul_of_one_le_of_one_le one_le_two one_le)
  have log_le : Real.log σ ≤ (n + 1) ^ 2 * Real.log (2 * N) := by
    grw [← few]
    simp [σ]
  -- Apply the law for discs to witnesses `ξ v`. Their fibre `h` is no longer than they are
  -- together.
  refine le_sum_lipschitzHeight_add fun ξ c mem short => ?_
  set h := (hnFiltration ν ξ).fibre (s : F)
  have law : H Λ h ≤ ∑ v, c v + Real.log σ / 2 * (∑ v, ‖ξ v‖ ^ 2 + ‖h‖ ^ 2) := by
    simpa [sum_add_distrib, add_assoc, neg_div, mul_add, mul_sum] using
      lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (T := 0) integral discs mem
  have fibre_le : ‖h‖ ≤ ∑ v, ‖ξ v‖ := norm_fibre_hnFiltration_le ..
  have bounded : ∑ v, ‖ξ v‖ ≤ 2 * r := by grw [short, ← mul_sum, total]
  have norms : ∑ v, ‖ξ v‖ ^ 2 + ‖h‖ ^ 2 ≤ 2 * (2 * r) ^ 2 := by
    grw [sum_sq_le_sq_sum_of_nonneg fun _ _ => CatZeroCone.norm_nonneg _, fibre_le, ← two_mul,
      bounded]
    · exact (CatZeroCone.norm_nonneg h).trans fibre_le
    · exact CatZeroCone.norm_nonneg h
  -- The fibre moves by at most the sum of the distances from the `ξ v` to the `z v`.
  calc H Λ ((hnFiltration ν z).fibre (s : F))
    _ ≤ H Λ h + Λ * ∑ v, dist (ξ v) (z v) := by
      grw [lipschitzHeight_le_add_dist (y := h), dist_comm, dist_fibre_hnFiltration_le]
    _ ≤ ∑ v, c v + (n + 1) ^ 2 * Real.log (2 * N) / 2 * (2 * (2 * r) ^ 2) +
        Λ * ∑ v, dist (ξ v) (z v) := by grw [law, log_le, norms]
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum]
      ring

/-! ### Subadditivity and the product formula -/

/-- **The height is subadditive**, for the given lattices and for moved ones. -/
theorem lipschitzHeight_coneAdd_le [hT : IsLocalSum Λ T] : H Λ (x ∔ y) T ≤ H Λ x T + H Λ y T := by
  -- The sum is `1`-Lipschitz in each term, so it is enough to treat witnesses `ξ`, `η`.
  refine le_ciInf_add_ciInf fun ⟨⟨ξ, c⟩, hξ⟩ ⟨⟨η, c'⟩, hη⟩ => ?_
  suffices H Λ (ξ ∔ η) T ≤ c - T ξ + (c' - T η) by
    grw [lipschitzHeight_le_add_dist (y := ξ ∔ η), this, dist_comm, dist_coneAdd_coneAdd_le]
    linarith
  -- The sum of `t ξ` and `t η` is the fibre at `1` for these weights at `0` and `∞`. In the pencil
  -- law the capacity terms are quadratic in `t`, and the others linear. Divide by `t` and let
  -- `t → 0`.
  obtain ⟨r, ⟨discs⟩⟩ :
      ∃ r, Nonempty (PoleDiscs (K := F) (Option.elim · (.some 1) ![.some 0, .infty]) r) :=
    ⟨_, PoleDiscs.nonempty_of_injective (by simp [Function.Injective, Option.forall]) le_rfl
      (by simp [Option.forall, house])⟩
  let E := Real.log (r (some 0)) * ‖ξ‖ ^ 2 + Real.log (r (some 1)) * ‖η‖ ^ 2 +
    Real.log (r none) * ‖ξ ∔ η‖ ^ 2
  have pencil (t : ℝ≥0) :
      t * H Λ (ξ ∔ η) T ≤ t * (c - T ξ + (c' - T η)) - E / 2 * t ^ 2 := by
    have law := lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs (Λ := Λ) (T := T)
      (ν := ⟨![.some 0, .infty], by simp⟩) (by simp) discs (z := ![t • ξ, t • η])
      (c := ![t * c, t * c']) (by simp [smul_mem_heightWitnesses, hξ, hη])
    simp [hnFiltration_fin_two, ← smul_coneAdd, lipschitzHeight_smul, hT.map_smul,
      CatZeroCone.norm_smul] at law
    linear_combination law
  have divided (t) (pos : t > 0) : H Λ (ξ ∔ η) T ≤ c - T ξ + (c' - T η) - E / 2 * t := by
    lift t to ℝ≥0 using pos.le
    exact le_of_mul_le_mul_left (by linear_combination pencil t) pos
  simpa using le_apply_zero divided

/-- The height of a finite sum is at most the sum of the heights. -/
theorem lipschitzHeight_coneSum_le [IsLocalSum Λ T] {κ : Type} (I : Finset κ) (z : κ → A) :
    H Λ (coneSum I z) T ≤ ∑ i ∈ I, H Λ (z i) T :=
  coneSum_induction_on (P := fun t u => H Λ u T ≤ ∑ i ∈ t, H Λ (z i) T) _ lipschitzHeight_zero.le
    fun _ _ _ _ _ ih => by grw [lipschitzHeight_coneAdd_le, ih, sum_cons]

/-- **The product formula**: the height less the local terms `T` is subadditive, with a Lipschitz
constant larger by `2 G` on the right. So the local gain `T x + T y - T (x ∔ y)` is at most the sum
of the heights of `x` and `y`. -/
theorem IsLocalSum.lipschitzHeight_coneAdd_sub_le (hT : IsLocalSum G T) :
    H Λ (x ∔ y) - T (x ∔ y) ≤ H (Λ + 2 * G) x - T x + (H (Λ + 2 * G) y - T y) := by
  grw [hT.sub_le_lipschitzHeight, lipschitzHeight_coneAdd_le, hT.lipschitzHeight_le_sub,
    hT.lipschitzHeight_le_sub]

/-- **Conditioning does not raise the height.** Let `T` be invariant under the local permutations
that fix the random variable `Z`. Then the point nearest to `y` among those fixed by all these
permutations (`condProj`, like a conditional expectation) has at most the height of `y`. -/
theorem lipschitzHeight_condProj_le [IsLocalSum Λ T] {Z : SampleSpace → α} (y : A)
    (invariant : ∀ g : LocalPerm, g • Z = Z → ∀ ξ, T (g • ξ) = T ξ := by simp) :
    H Λ (condProj Z y) T ≤ H Λ y T := by
  -- The points of height at most `H Λ y T` form a closed convex set, stable under the stabilizer of
  -- `Z`. So it contains the projection of `y`.
  have convex : IsConvex {ζ | H Λ ζ T ≤ H Λ y T} :=
    fun ζ (hζ : H Λ ζ T ≤ _) ζ' (hζ' : H Λ ζ' T ≤ _) a b hab =>
      calc H Λ (a • ζ ∔ b • ζ') T
        _ ≤ a * H Λ y T + b * H Λ y T := by
          grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, lipschitzHeight_smul, hζ, hζ']
        _ = H Λ y T := by rw [← add_mul, ← NNReal.coe_add, hab, NNReal.coe_one, one_mul]
  exact condProj_mem convex (isClosed_le continuous_lipschitzHeight continuous_const)
    (fun g hg ζ hζ => (lipschitzHeight_localPerm_smul_le (invariant g hg)).trans hζ)
    (le_refl (H Λ y T))

/-! ### Submodularity -/

/-- Submodularity for witnesses: let `ξ`, `η` be limits of flags defined over `F`, of Arakelov
heights at most `c`, `c'` in the limit (`heightWitnesses`). Then the heights of their intersection
and of their sum, for any Lipschitz constants, and the gain `T ξ + T η - T (ξ ⊔ η) - T (ξ ⊓ η)`
(`submodularGap`) add up to at most `c + c'`. Here `T` is the fall of heights when the lattices at
finitely many primes are moved (`IsLocalSum`). -/
theorem lipschitzHeight_inf_add_sup_le_of_mem [hT : IsLocalSum G T] {η : A}
    (hξ : (ξ, c) ∈ heightWitnesses A) (hη : (η, c') ∈ heightWitnesses A) :
    H Λ (ξ ⊓ η) + H Λ' (ξ ⊔ η) + submodularGap T ξ η ≤ c + c' := by
  -- Take approximations `w`, `w'` with a common range `R`.
  obtain ⟨R₁, w, hw, low⟩ := hξ
  obtain ⟨R₂, w', hw', low'⟩ := hη
  obtain ⟨R, le, le'⟩ := exists_ge_ge R₁ R₂
  replace hw := hw.mono le
  replace hw' := hw'.mono le'
  -- The function `T` is the limit of pairings with filtrations `x k`. For `w k`, `w' k` the heights
  -- of join and meet and the gap of this pairing add up to at most the two heights plus
  -- `2 * k! * R` (`height_sup_add_height_inf_le`). Divide this law by `(k!) ^ 2`.
  obtain ⟨s, x, pairings⟩ := hT.exists_tendsto
  let ht (k : ℕ) (u : A.M.Filtration) := A.height u / k.factorial ^ 2
  let gap (k) := submodularGap (A.lattices.pair s · (x k)) (w k) (w' k) / k.factorial ^ 2
  have law (k) : ht k (w k ⊔ w' k) + ht k (w k ⊓ w' k) + gap k ≤
      ht k (w k) + ht k (w' k) + 2 * R / k.factorial := by
    simp only [ht, gap, ← add_div]
    grw [A.height_sup_add_height_inf_le (hw.hasIntegerJumps k) (hw'.hasIntegerJumps k)
      (hw.stepsIn k) (hw'.stepsIn k)]
    simp [field]
  -- The four pairings in the gap tend to the values of `T` at `ξ`, `η`, `ξ ⊔ η` and `ξ ⊓ η`, and
  -- the error vanishes.
  have gaps : Tendsto gap (hyperfilter ℕ) (𝓝 (submodularGap T ξ η)) := by
    simpa only [← add_div, ← sub_div] using! (((pairings hw).add (pairings hw')).sub
      (pairings (hw.sup hw'))).sub (pairings (hw.inf hw'))
  have error : Tendsto (fun k : ℕ => (2 * R / k.factorial : ℝ)) (hyperfilter ℕ) (𝓝 0) :=
    tendsto_factorial_hyperfilter.const_div_atTop _
  -- Let `a`, `a'` be below the heights of `ξ ⊓ η` and `ξ ⊔ η`. By lower semicontinuity they are
  -- below those of almost all meets and joins.
  refine le_sub_iff_add_le.1 (add_le_of_forall_lt fun a lt a' lt' => ?_)
  have almost_all : ∀ᶠ k in hyperfilter ℕ,
      a + a' + gap k ≤ c + c' + 2 * R / k.factorial := by
    filter_upwards [(hw.inf hw').eventually_lt_height lt, (hw.sup hw').eventually_lt_height lt',
      low, low'] with k meet join low low'
    linarith [law k]
  have limit : a + a' + submodularGap T ξ η ≤ c + c' + 0 :=
    le_of_tendsto_of_tendsto (gaps.const_add _) (error.const_add _) almost_all
  linarith

variable (Λ Λ' G T) in
/-- **Submodularity**, the product formula for intersections `⊓` and sums `⊔` of flags. Let `T` be
the fall of heights when the lattices at finitely many primes are moved, a `G`-Lipschitz function
(`IsLocalSum`). The heights `H Λ (x ⊓ y)` and `H Λ' (x ⊔ y)` and the gain
`T x + T y - T (x ⊔ y) - T (x ⊓ y)` (`submodularGap`) add up to at most the heights of `x` and `y`
for the constant `Λ + Λ' + 3 G`, as the gain is `3 G`-Lipschitz in each variable. -/
theorem lipschitzHeight_inf_add_sup_le [hT : IsLocalSum G T] :
    H Λ (x ⊓ y) + H Λ' (x ⊔ y) + submodularGap T x y ≤
      H (Λ + Λ' + 3 * G) x + H (Λ + Λ' + 3 * G) y := by
  -- Pass from witnesses `ξ`, `η` to `x`, `y`. The meet and the join move by at most `D`.
  refine le_ciInf_add_ciInf fun ⟨⟨ξ, c⟩, hξ⟩ ⟨⟨η, c'⟩, hη⟩ => ?_
  let D := dist ξ x + dist η y
  have meet : dist (ξ ⊓ η) (x ⊓ y) ≤ D := IsSortingLattice.dist_inf_le ..
  have join : dist (ξ ⊔ η) (x ⊔ y) ≤ D := IsSortingLattice.dist_sup_le ..
  -- As `T` is `G`-Lipschitz, `T x + T y`, `T (x ⊔ y)` and `T (x ⊓ y)` each move by at most `G D`.
  have gain : submodularGap T x y ≤ submodularGap T ξ η + 3 * G * D := by
    have le := hT.lipschitzWith.le_add_mul
    unfold submodularGap
    grw [le x ξ, le y η, le (ξ ⊔ η) (x ⊔ y), le (ξ ⊓ η) (x ⊓ y), meet, join]
    simp only [dist_comm x, dist_comm y]
    linarith
  grw [lipschitzHeight_le_add_dist (y := ξ ⊓ η), lipschitzHeight_le_add_dist (Λ := Λ') (y := ξ ⊔ η),
    dist_comm (x ⊓ y), dist_comm (x ⊔ y), meet, join, gain]
  push_cast [Pi.zero_apply]
  linarith [lipschitzHeight_inf_add_sup_le_of_mem (hT := hT) (Λ := Λ) (Λ' := Λ') hξ hη]

/-- The height of a meet is at most the sum of the heights. -/
theorem lipschitzHeight_inf_le : H Λ (x ⊓ y) ≤ H Λ x + H Λ y :=
  (le_add_of_nonneg_right lipschitzHeight_nonneg).trans <| by
    simpa [submodularGap] using lipschitzHeight_inf_add_sup_le Λ 0 0 0

/-- The height of a join is at most the sum of the heights. -/
theorem lipschitzHeight_sup_le : H Λ (x ⊔ y) ≤ H Λ x + H Λ y :=
  (le_add_of_nonneg_left lipschitzHeight_nonneg).trans <| by
    simpa [submodularGap] using lipschitzHeight_inf_add_sup_le 0 Λ 0 0

/-! ### Points of height zero -/

/-- The limit of a constant sequence of filtrations with definable steps has height zero: the height
of a fixed definable filtration, divided by `k!`, tends to zero. -/
theorem lipschitzHeight_ofConst {y : A.M.Filtration}
    (steps : y.StepsIn {U | IsDefinableFrom A.steps U}) : H Λ (ofConst _ y) = 0 := by
  -- The height is continuous in `y`, so let `y` be bounded with finitely many steps.
  refine Set.EqOn.closure ?_
    (continuous_lipschitzHeight.comp isConeEmbedding_ofConst.isometry.continuous) continuous_zero
    (steps.mem_closure .top .bot)
  intro y ⟨finite, steps, R, bounded⟩
  -- Approximate the limit by `w k = k! • y`. The height of `w k` is `k!` times that of `y`.
  let w k := (Nat.factorial k : ℝ≥0) • y
  have heights : Tendsto (fun k => A.height (w k) / k.factorial ^ 2) (hyperfilter ℕ) (𝓝 0) := by
    simpa [w, A.height_smul, sq, mul_div_mul_left, NeZero.ne] using
      tendsto_factorial_hyperfilter.const_div_atTop _
  -- So the limit is its own witness, with every bound `ε > 0`.
  have witness ε (pos : 0 < ε) : (ofConst _ y, ε) ∈ heightWitnesses A :=
    mem_heightWitnesses_of_represents (y := w) (by simpa [w, NeZero.ne] using .const y)
      (fun _ => finite.smul _) (fun _ => bounded.smul _) (fun _ => steps.smul .top .bot _)
      (heights.eventually_le_const pos)
  exact lipschitzHeight_nonneg.antisymm' <| le_of_forall_gt_imp_ge_of_dense fun ε pos =>
    (lipschitzHeight_le_of_mem (witness ε pos)).trans_eq (sub_zero ε)

/-- Moving all jumps by `c` adds a constant, so it does not raise the height. -/
theorem lipschitzHeight_shift_le (c : ℝ) : H Λ (x.shift c) ≤ H Λ x :=
  lipschitzHeight_coneAdd_le.trans_eq <| add_eq_left.2 <|
    lipschitzHeight_ofConst (.shift (by exact RealFiltration.stepsIn_zero .top .bot) c)

/-- The given filtrations have height zero in the limit, as their steps are definable. -/
theorem lipschitzHeight_point (u : PartitionProfile) : H Λ (EntropyCone.point A u) = 0 :=
  lipschitzHeight_ofConst fun a => .of_mem ⟨(u, a), rfl⟩

/-- **Information points have height zero**: for a random variable `Z`, the point `𝓘(Z)` is a
conditional projection of a given filtration. -/
theorem lipschitzHeight_info (Z : SampleSpace → α) : H Λ (info A Z) = 0 :=
  lipschitzHeight_nonneg.antisymm' <|
    (lipschitzHeight_condProj_le _).trans_eq (lipschitzHeight_point _)

/-- The point `𝓘⁻(Z)` that serves as `-𝓘(Z)` is a given filtration, so it has height zero. -/
theorem lipschitzHeight_oppositeInfo (Z : SampleSpace → α) : H Λ (oppositeInfo A Z) = 0 :=
  lipschitzHeight_point _

/-- **Removing information is free.** A summand `θ 𝓘(E)` beside a centered point that depends only
on the uniform `E` may be removed without raising the height: add `θ` times the point opposite to
`𝓘(E)`. -/
theorem lipschitzHeight_le_coneAdd_smul_info {E : SampleSpace → α} [IsCentered x] (hE : Uniform E)
    (hx : DependsOnVar x E) (θ : ℝ≥0) : H Λ x ≤ H Λ (x ∔ θ • info A E) := by
  calc H Λ x = H Λ (x ∔ θ • info A E ∔ θ • oppositeInfo A E) := by
        rw [hE.coneAdd_smul_info_coneAdd_smul_oppositeInfo hx]
    _ ≤ H Λ (x ∔ θ • info A E) := by
        grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, lipschitzHeight_oppositeInfo]
        simp

end FiltrationCone

