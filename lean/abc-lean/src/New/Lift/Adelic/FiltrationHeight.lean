import New.Model.Adelic.LocalPairing
import New.Foundations.Filtration.QuotientVolume

/-!
# Heights of definable filtrations

The part `Lift` (step 6 of the overview) carries the filtrations by weighted digits, which exist
only modulo primes, to a number field `F`, where they have a height. This folder holds what is
needed of single filtrations, before limits are taken. Read `FiltrationHeight` (the height and its
submodularity) and `GoodReduction`, which has the main theorem:
Harder–Narasimhan filtrations on `ℙ¹` nearly commute with reduction at large primes.

Let `A` be an adelic model over `F` (`AdelicModel`): a module `W = A.M` whose subspaces have a real
dimension, `dim W = 1`; `A.M.Sub ι` holds those of `W ^ ι`, so `A.M.Sub Unit` those of `W`. A
filtration `y` has *steps* `y_a` that decrease from `W` to `0` as the real `a` grows, like events
`{X ≥ a}`; the `a` where they drop are the *jumps*. A subspace is *definable* if it is built from
steps of the given filtrations `A.filtration x` by direct sums, images and preimages under matrices
over `F`. Subspaces have an Arakelov-type degree `deg = boxDeg 0`, bounded above, and `y` has the
height `ht y = -∫ deg y_a da`, where `deg W` is subtracted for `a ≤ 0` (`AdelicModel.height`, in
`Model.Adelic.Degree.SlopeInequality`). A
filtration is *definable* if it has finitely many steps, all definable; it is the analogue of a
rational point. The indicator of a subspace `S`, with the steps `W` for `a ≤ 0`, `S` for `0 < a ≤ 1`
and `0` for `a > 1`, has the height `-deg S`.

Main result (`height_sup_add_height_inf_le`): for definable `y`, `y'` with integer jumps in
`[-ρ, ρ]`, `ht (y ⊔ y') + ht (y ⊓ y') ≤ ht y + ht y' + 2 ρ`, and the same for the height less local
terms at finitely many primes. Joins and meets are taken step by step, so this is the sum of `2 ρ`
inequalities for subspaces. In `Height.Lipschitz` the loss `2 ρ` vanishes against the scale.
-/

open Discrete RealFiltration
open ValuedModule (IsDefinableFrom)
open scoped NNReal

namespace AdelicModel

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)

@[simp] theorem height_zero : A.height 0 = 0 := by simp [height, lovasz_zero]

/-- Multiplying the jumps by `t ≥ 0` multiplies the height by `t`. -/
theorem height_smul (t : ℝ≥0) (y : A.M.Filtration) : A.height (t • y) = t * A.height y := by
  rw [height, height, lovasz_smul, mul_neg]

/-- A local permutation (`LocalPerm`: a permutation of the sample space that changes finitely many
coordinates; it acts on the subspaces of `W`) keeps the height. -/
theorem height_localPerm_smul (g : LocalPerm) (y : A.M.Filtration) :
    A.height (g • y) = A.height y := by
  have same (a) : A.boxDeg 0 ((g • y).step a) = A.boxDeg 0 (y.step a) := A.boxDeg_action g
  simp only [height, lovasz, same]

open Finset in
/-- There is a constant `C`, depending only on `A`, as follows. Let the jumps of `y` be integers in
`[-ρ, ρ]`, and move those outside `[-R, R]` to the nearer end (`truncate`), for a natural number
`R`. This raises the height by at most `C (ρ + R)`. For `R = 0` the truncation is the filtration
`0`, of height `0`, so `ht y ≥ -C ρ`. -/
theorem exists_height_truncate_le : ∃ C, ∀ {y : A.M.Filtration} {ρ}, y.HasIntegerJumps ρ →
    ∀ R : ℕ, A.height (y.truncate R) ≤ A.height y + C * (ρ + R) := by
  -- Some steps are replaced by `⊤` or `⊥`, whose degrees are within `D` of the largest.
  let χ : A.M.Sub Unit → ℝ := A.boxDeg 0
  obtain ⟨C, le⟩ : ∃ C, ∀ S, χ S ≤ C := A.bddAbove_boxDeg.imp fun _ => Set.forall_mem_range.1
  let D := C + |χ ⊤|
  refine ⟨2 * D, fun {y ρ} hy R => ?_⟩
  have near (a) : χ (y.step a) ≤ χ ((y.truncate R).step a) + D := by
    grind [step_truncate, boxDeg_bot, le ⊥, le (y.step a)]
  -- Both heights are sums over `2 (ρ + R)` steps.
  have cut : (y.truncate R).HasIntegerJumps (ρ + R) := (hy.truncate R).mono le_add_self
  have integrals : lovasz χ y ≤ lovasz χ (y.truncate R) + 2 * D * (ρ + R) := by
    grw [(hy.mono le_self_add).lovasz_eq_sum (R := ρ + R) A.boxDeg_bot,
      cut.lovasz_eq_sum A.boxDeg_bot, sum_le_sum fun j _ => near _]
    simp [sum_add_distrib]
    linarith
  unfold height
  linarith

variable {A} {y y' : A.M.Filtration}

/-! ### Submodularity -/

open Finset in
/-- **Height less local terms is nearly submodular.** Let `y`, `y'` have definable steps and integer
jumps in `[-ρ, ρ]`. For `s = ∅` the statement is `ht (y ⊔ y') + ht (y ⊓ y') ≤ ht y + ht y' + 2 ρ`.
In general `s` is a finite set of primes of `F` and `x 𝔭` a filtration of `W` for each prime. At
`𝔭 ∈ s`, with uniformizer `π`, replace the lattice `o` of the model by `∑_a π ^ (-a) (o ∩ (x 𝔭)_a)`.
This lowers the height of a filtration `w` by `b w = A.lattices.pair s w x`. Then the inequality
holds for `ht - b`; the statement collects the four values of `b` in `submodularGap`. The picture
for one prime and `W = F²`: if `w` is the indicator of the line through `(1, 0)` and `x 𝔭` is `c`
times that of the line through `(1, π ^ m)`, for natural numbers `c` and `m`, then
`b w = min c m / 2 · log N𝔭 / [F : ℚ]`. The `2 ρ` is the number of steps times the error `1`
of the inequality for subspaces (`slope_inequality_row` for the row `(1)`). -/
theorem height_sup_add_height_inf_le {ρ : ℕ} (hy : y.HasIntegerJumps ρ)
    (hy' : y'.HasIntegerJumps ρ) (steps : y.StepsIn {U | IsDefinableFrom A.steps U})
    (steps' : y'.StepsIn {U | IsDefinableFrom A.steps U}) (s x) :
    A.height (y ⊔ y') + A.height (y ⊓ y') + submodularGap (A.lattices.pair s · x) y y' ≤
      A.height y + A.height y' + 2 * ρ := by
  -- Up to a constant, `b - height` is the sum `S` over the steps of the degree `χ` for the changed
  -- lattices, and `χ` is supermodular up to `1`.
  let χ : A.M.Sub Unit → ℝ := A.adelicDeg s 0 x
  let S (w : A.M.Filtration) := ∑ j ∈ range (2 * ρ), χ (w.step (ρ - j))
  have eq_sum {w} (hw : HasIntegerJumps w ρ) :
      A.lattices.pair s w x - A.height w = S w - ρ * χ ⊤ :=
    (A.pair_sub_height hw.isFinite x).trans (hw.lovasz_eq_sum (by simp))
  have sum_le : S y + S y' ≤ S (y ⊓ y') + S (y ⊔ y') + 2 * ρ := by
    have le (a) : χ (y.step a) + χ (y'.step a) ≤ χ ((y ⊓ y').step a) + χ ((y ⊔ y').step a) + 1 := by
      simpa using! A.slope_inequality_row (steps a) (steps' a) (l := 0) (r := 1) (b := 0)
        (by simp [NumberField.house]) fun 𝔭 (_ : 𝔭 ∈ s) => (A.lattices 𝔭).mem_reesHom_self
    simpa [S, sum_add_distrib] using sum_le_sum fun j (_ : j ∈ range (2 * ρ)) => le (ρ - j)
  unfold submodularGap
  linarith [eq_sum hy, eq_sum hy', eq_sum (hy.sup hy'), eq_sum (hy.inf hy')]

end AdelicModel

