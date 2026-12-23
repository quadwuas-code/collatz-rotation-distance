import New.Lift.Pencil.Reduction

/-!
# Lower bounds for parabolic degrees, and their reduction at a prime

This file shows which lower bounds for parabolic degrees on `ℙ¹` stay true after reduction at a
prime `v` over `p` of a number field `F`. Points of the *filtration cone* `A` (`FiltrationCone`) are
limits of weighted flags in a space `W` over `F`, with an inner product `⟪·, ·⟫`. A *limit bundle
filtration* `ξ` is a limit of filtrations of `𝒪 ⊗ W` on `ℙ¹` by subbundles, with fibres `ξ(s) ∈ A`
and a degree `deg ξ ≥ 0`, to which a step `𝒪(-d)` contributes `d`. A point `y ∈ A`, placed at `s` as
a parabolic weight, adds the *local parabolic degree* `con(s, y, ξ) ≤ ⟪ξ(s), y⟫`. A *condition*
`(s, y, b)` asks for `b ≤ con(s, y, ξ)`, and `ξ` *meets* a set of them with the degree bound `d` if
`∑ b - d ≤ ∑ con - deg ξ` at distinct points (`MeetsConditions`). A bar denotes reduction at `v`.

Main result (`MeetsConditions.le_localParabolicDegree`): given suitable conditions at `∞` and at
`0, …, p - 1`, each condition at an integer `s` has `b ≤ con(s̄, ȳ, ξ̄)` up to an error. The idea is
a count of Stepanov type, of the zeros and the pole of `T ^ p - T`.
If `d ≤ deg ξ̄` there is no error, and no
auxiliary condition is needed: `b ≤ con(s, y, ξ) ≤ con(s̄, ȳ, ξ̄)` (`le_of_le_degree_red`,
`localParabolicDegree_le_red`). `CheapestLifts` and `FullNorm.Curve` construct such `ξ`;
`Residue.OneDigit`, `FullNorm.Shear` and `Zeta.FixedPrime.Swap` apply the results.
-/

open FiltrationCone CatZeroCone NumberField Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {C : Type} [Fintype C]
  {c : C → ℝ} {z : C → A} {t : ℝ≥0} {b : ℝ} {u : 𝓞 F}

/-- The natural numbers are distinct points of `𝓞 F ∪ {∞}`. -/
theorem FiltrationCone.natCast_injective :
    Function.Injective fun k : ℕ => ((k : 𝓞 F) : OnePoint (𝓞 F)) :=
  OnePoint.coe_injective.comp Nat.cast_injective

namespace ParabolicBundle.LimitBundleFiltration

/-- Let `Test` be a set of conditions `(s, y, b)`: a point `s` of `𝓞 F ∪ {∞}`, a parabolic weight
`y` at `s` and a real number `b`. The limit bundle filtration `ζ` *meets* them with the degree bound
`d` if it has finite degree and, for finitely many of them at distinct points, its parabolic degree
`∑ con - deg ζ` is at least `∑ b - d`. This holds if `deg ζ ≤ d` and
`b ≤ con(s, y, ζ)` for each condition. Unlike these separate bounds, it passes to the reduction at a
prime, for points with distinct residues (`parabolicDegree_le_redBundleFiltration`). -/
structure MeetsConditions (ζ : LimitBundleFiltration A)
    (Test : OnePoint (𝓞 F) → A → ℝ → Prop) (d : ℝ) : Prop where
  finite : ζ.HasFiniteDegree
  /-- For conditions `(s w, z w, c w)` at distinct points, the parabolic degree of `ζ` for the
  weights `z w` is at least `∑ c w - d`. -/
  sum_sub_le : ∀ ⦃C : Type⦄ [Fintype C] {s : C → OnePoint (𝓞 F)} {z : C → A} {c : C → ℝ},
    (∀ w, Test (s w) (z w) (c w)) → ∀ apart : s.Injective,
      ∑ w, c w - d ≤ parabolicDegree (markedPointEmbedding apart) z ζ

namespace MeetsConditions

variable {Test : OnePoint (𝓞 F) → A → ℝ → Prop} {d : ℝ} {ξ : LimitBundleFiltration A} {x y : A}
  (meets : ξ.MeetsConditions Test d)
include meets

/-- If `ξ` meets conditions with the degree bound `d`, then `deg ξ ≤ d`: take the empty family. -/
theorem degree_le : ξ.degree ≤ d := by
  simpa [parabolicDegree] using
    meets.sum_sub_le (s := Empty.elim) (z := nofun) (c := nofun) nofun nofun

/-- For a single condition `(s, y, b)` one has `b - d ≤ con(s, y, ξ) - deg ξ`. -/
theorem sub_le {s} (test : Test s y b) :
    b - d ≤ localParabolicDegree (s.map (algebraMap _ F)) y ξ - ξ.degree := by
  simpa [parabolicDegree, -tsub_le_iff_right] using!
    meets.sum_sub_le (fun _ : Unit => test) (Function.injective_of_subsingleton _)

/-! ### Reduction at a fixed prime

Now `v` is a prime of `F` over `p`, a bar denotes reduction at `v` (`v.red`, `v.toResidue`), and
`const y` is the limit bundle filtration by constant subbundles given by the point `y`. -/

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

/-- Reduction does not raise the degree: take no weights. -/
theorem degreeLE_red_degree : (v.redBundleFiltration ξ).DegreeLE ξ.degree := by
  simpa [degreeLE_iff, parabolicDegree] using
    v.parabolicDegree_le_redBundleFiltration meets.finite (s := Empty.elim) nofun Empty.elim

/-- If `ξ` meets conditions with the degree bound `d`, its reduction has degree at most `d`. -/
theorem degreeLE_red : (v.redBundleFiltration ξ).DegreeLE d :=
  (meets.degreeLE_red_degree v).mono meets.degree_le

/-- Let `ξ` meet the conditions `Test` with the degree bound `d`, and let `ξ'` be its reduction.
Take a condition `(∞, y, b)` and conditions `(s w, z w, c w)` at integers with distinct residues.
Then `b + ∑ c w - d ≤ ⟪ξ', const ȳ⟫ + ∑ con(s̄ w, z̄ w, ξ')`. The degree of `ξ'` does not occur, as
`con(∞, ȳ, ξ') ≤ ⟪ξ', const ȳ⟫ + deg ξ'`. -/
theorem add_sum_sub_le_of_condition_infty (hub : Test .infty y b)
    {s : C → 𝓞 F} (tests : ∀ w, Test (s w) (z w) (c w))
    (apart : Function.Injective fun w => v.toResidue (s w)) : letI ξ' := v.redBundleFiltration ξ
    b + ∑ w, c w - d ≤ ⟪ξ', const (v.red y)⟫ +
      ∑ w, localParabolicDegree (v.toResidue (s w)) (v.red (z w)) ξ' := by
  -- The parabolic degree for all these weights does not drop under reduction.
  set ξ' := v.redBundleFiltration ξ
  let node : Option C → OnePoint (𝓞 F) := Option.map s
  have all : ∀ w, Test (node w) (w.elim y z) (w.elim b c) := Option.rec hub tests
  have all_apart : Function.Injective fun w => (node w).map v.toResidue := by
    simpa only [node, OnePoint.map, Option.map_map] using! Option.map_injective apart
  obtain ⟨finite, kept⟩ := v.parabolicDegree_le_redBundleFiltration meets.finite all_apart _
  have degree : b + ∑ w, c w - d ≤ localParabolicDegree .infty (v.red y) ξ' +
      ∑ w, localParabolicDegree (v.toResidue (s w)) (v.red (z w)) ξ' - ξ'.degree := by
    simpa only [parabolicDegree, Fintype.sum_option] using!
      (meets.sum_sub_le all (.of_comp all_apart)).trans kept
  -- The local term at infinity is at most the inner product plus the degree.
  linarith [finite.localParabolicDegree_le .infty (v.red y)]

variable {v} in
/-- **Conditions remain true after reduction, up to an error.** Let `ξ` meet the conditions `Test`
with the degree bound `d`, and let `ξ'` be its reduction. Then every
condition `(u, x, b)` at an integer `u` has `b ≤ con(ū, x̄, ξ') + t' (d - d') / (t' - t)`, provided
that `t < t'` and `p + 1` auxiliary conditions reach what the fibres of `ξ'` allow:
* `(∞, p t y, p t c + d')` is a condition (`hub`), which gains the part `d'` of the degree bound;
* `(w, t' z w, t' c')` is a condition for `w = 0, …, p - 1` (`linear`);
* `⟪f, z̄ w⟫ + ⟪f, ȳ⟫ ≤ c' + c` for all `w` and all fibres `f` of `ξ'` (`cap`).

This is a count of Stepanov type: the pole of order `p` of `T ^ p - T` at `∞` balances its `p`
zeros. In `Residue.OneDigit`, `y` and `z w` are the points `info` (of squared norm the entropy) of
residue classes of random integers `U` and `V + w U`, and `cap` is `inner_red_info_add_le`. -/
theorem le_localParabolicDegree {c c' d' : ℝ} {t' : ℝ≥0} (lt : t < t')
    (hub : Test .infty ((v.p * t) • y) (v.p * t * c + d'))
    {z : Fin v.p → A}
    (linear : ∀ w : Fin v.p, Test (w : 𝓞 F) (t' • z w) (t' * c'))
    (cap : ∀ w s, letI f := (v.redBundleFiltration ξ).fibre s
      ⟪f, v.red (z w)⟫ + ⟪f, v.red y⟫ ≤ c' + c) (test : Test u x b) :
    b ≤ localParabolicDegree (v.toResidue u) (v.red x) (v.redBundleFiltration ξ) +
      t' * (d - d') / (t' - t) := by
  -- Put `g = ⟪ξ', const ȳ⟫`. The term at `∞` is at most `p t g + deg ξ'`, the term at each `w`
  -- at most `t' (c' + c - g)`. For `d = d'`, `p t c + p t' c' ≤ p t g + p t' (c' + c - g)` gives
  -- `g ≤ c`, so the weight at `∞` cannot make up for a deficit at `u`.
  let p := v.p
  set ξ' := v.redBundleFiltration ξ
  let g := ⟪ξ', const (v.red y)⟫
  have product : ⟪ξ', const (v.red ((p * t) • y))⟫ = p * t * g := by
    simp [g, v.red_smul, const_smul, CatZeroCone.inner_smul_right]
  have loses (w s) : localParabolicDegree s (v.red (t' • z w)) ξ' ≤ t' * (c' + c - g) := by
    have seen : g ≤ ⟪ξ'.fibre s, v.red y⟫ := inner_const_le_inner_fibre ..
    grw [localParabolicDegree_le_inner_fibre, IsDedekindDomain.HeightOneSpectrum.red_smul,
      CatZeroCone.inner_smul_right, ← cap w s, seen, add_sub_cancel_right]
  have balance : p * t * c + d' + p • (t' * c') - d ≤ p * t * g + p • (t' * (c' + c - g)) := by
    have apart : Function.Injective fun w : Fin p => v.toResidue w := fun w w' eq =>
      Fin.ext (CharP.natCast_injOn_Iio _ p w.2 w'.2 (by simpa only [map_natCast] using eq))
    grw [← Fin.sum_const, ← Fin.sum_const, ← sum_le_sum fun w _ => loses w _, ← product]
    exact meets.add_sum_sub_le_of_condition_infty v hub linear apart
  have excess : p * (g - c) * (t' - t) ≤ d - d' := by linear_combination balance
  -- Beside `p t y` at infinity, the term of `x` falls short of `b` by at most
  -- `p t (g - c) + d - d'`.
  set con := localParabolicDegree (v.toResidue u) (v.red x) ξ'
  have single : p * t * c + d' + b - d ≤ p * t * g + con := by
    simpa [← product, -tsub_le_iff_right] using! meets.add_sum_sub_le_of_condition_infty v hub
      (fun _ : Unit => test) (Function.injective_of_subsingleton _)
  have pos : (0 : ℝ) < t' - t := by simpa
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  linear_combination (t' - t : ℝ) * single + (t : ℝ) * excess

/-! ### Good reduction

Let `ξ` meet the conditions with the degree bound `d`, and let its reduction `ξ'` have degree at
least `d`. Then both degrees equal `d`, and bounds for parabolic degrees become bounds for local
terms. -/

variable {v} (good : d ≤ (v.redBundleFiltration ξ).degree) {s : OnePoint (𝓞 F)}
include good

/-- At good reduction each condition `(s, x, b)` holds by itself: `b ≤ con(s, x, ξ)`. -/
theorem le_of_le_degree_red (test : Test s x b) :
    b ≤ localParabolicDegree (s.map (algebraMap _ F)) x ξ := by
  linarith [meets.sub_le test, (meets.degreeLE_red_degree v).degree_le]

/-- Good reduction does not lower local parabolic degrees: `con(s, y, ξ) ≤ con(s̄, ȳ, ξ')`. -/
theorem localParabolicDegree_le_red : localParabolicDegree (s.map (algebraMap _ F)) y ξ ≤
    localParabolicDegree (s.map v.toResidue) (v.red y) (v.redBundleFiltration ξ) := by
  -- The parabolic degree `∑ con - deg` does not drop under reduction. Take the family of the one
  -- weight `y` at `s`, and use `deg ξ ≤ d ≤ deg ξ'`.
  set ξ' := v.redBundleFiltration ξ
  have kept : ∑ _ : Unit, localParabolicDegree (s.map (algebraMap _ F)) y ξ - ξ.degree ≤
      ∑ _ : Unit, localParabolicDegree (s.map v.toResidue) (v.red y) ξ' - ξ'.degree :=
    (v.parabolicDegree_le_redBundleFiltration meets.finite (s := fun _ => s)
      (Function.injective_of_subsingleton _) fun _ => y).2
  rw [Fintype.sum_unique, Fintype.sum_unique] at kept
  linarith [meets.degree_le, good]

end ParabolicBundle.LimitBundleFiltration.MeetsConditions
