import New.Lift.Adelic.FiltrationHeight
import New.Lift.FibreHeight.Poles

/-!
# The height of a Harder–Narasimhan fibre

This is the main file of `FibreHeight`, for steps 6(b) and 7 of the overview; the plan is in
`Poles`. Let `W` be the module of an adelic model over a number field `F`. The height `ht` of a
filtration is minus the integral of the arithmetic degrees of its steps (less that of `W` at levels
`≤ 0`), and `‖z‖²` is the mean of the squared jumps, weighted by dimension. Filtrations `z v` of `W`
with integer jumps in `[-R v, R v]` at marked points make `W ⊗ 𝒪` on `ℙ¹` a parabolic bundle. The
fibre at another point `s` of its Harder–Narasimhan filtration is again a filtration `y` of `W`
(`BundleFiltration.fibre`).

Main result (`PoleDiscs.exists_height_fibre_harderNarasimhanFiltration_le`). Let the `z v` be
definable, the marked points integers of `F` or `∞`, and `s` an integer. Take discs of radii `r`
about the marked points and `s`, parametrised by integral series in `X`, and rational functions
`ψ v` with a simple pole at the point `v` and at most simple poles at the others. On each disc let
the `X ψ` be integral series, with bounds on the coefficients that give `|ψ v| ≤ 1 / r v` on the rim
(`PoleDiscs`). Then `ht y ≤ ∑ (ht (z v) - log (r v) ‖z v‖² / 2) - log (r s) ‖y‖² / 2 + O(ρ log ρ)`
with `ρ = ∑ R v`; the lattices may be moved at finitely many primes. It is the capacity bound
`AdelicModel.capacity_bound` in a basis of principal parts with poles of order at most `ρ`. No
limit is taken here: `Height.Lipschitz` multiplies the jumps by a scale that tends to infinity, and
the error vanishes against `ρ²` (`lipschitzHeight_fibre_hnFiltration_le_of_poleDiscs`).
-/

open NumberField ParabolicBundle ValuedModule RankModule Finset
open scoped NNReal

variable {F : Type} [Field F] [NumberField F]

/-- **The height of a Harder–Narasimhan fibre.** Let `A` be an adelic model over `F`, with the
module `W = A.M`. Mark points `b v`, integers or `∞`; `ν v` is `b v` as a point over `F`
(`integral`), and `s` is an integer that is not marked (`off`). Take discs of radii `r` about these
points (`discs`), indexed by `Option ι` with `none` for `s`. Put filtrations `z v` of `W` with
integer jumps in `[-R v, R v]` and definable steps at the marked points, and let `y` be the fibre at
`s` of their Harder–Narasimhan filtration. Then
`ht y ≤ ∑ (ht (z v) - log (r v) ‖z v‖² / 2) - log (r none) ‖y‖² / 2 + E (C + log E)`,
where `E` is the number of discs times `∑ R v` and `C` does not depend on `z`, `R`, `I`, `η`.
For `I = ∅`, `ht` is the height. In general `I` is a finite set of primes
and `η 𝔭` a filtration of `W`; at `𝔭 ∈ I` replace the lattice `o` by `∑_a π ^ (-a) (o ∩ (η 𝔭)_a)`,
which for `η 𝔭 = c 1_S` with `c ∈ ℕ` is `o + π ^ (-c) (o ∩ S)`. Then `ht u` is the height less
`GlobalLattices.pair I u η`, the sum of the local pairings of `u` with the `η 𝔭` times
`log N𝔭 / [F : ℚ]`. This form gives the product formula of `Height.Lipschitz`. -/
theorem PoleDiscs.exists_height_fibre_harderNarasimhanFiltration_le {ι : Type} [Fintype ι]
    {b : ι → OnePoint (𝓞 F)} {s : 𝓞 F} {r : Option ι → ℝ≥0}
    (discs : PoleDiscs (Option.elim · (.some s) b) r) (A : AdelicModel F) {ν : ι ↪ OnePoint F}
    (integral : ∀ v, ν v = (b v).map (algebraMap _ F)) (off : ↑(s : F) ∉ Set.range ν) :
    ∃ C : ℝ, ∀ {z : ι → A.M.Filtration} {R : ι → ℕ},
      (∀ v, (z v).HasIntegerJumps (R v)) →
      (∀ v, (z v).StepsIn {U | IsDefinableFrom A.steps U}) → ∀ I η,
      letI y := (harderNarasimhanFiltration ν z).fibre (s : F)
      letI ht (u) := A.height u - A.lattices.pair I u η
      letI E : ℝ := Fintype.card (Option ι) * (∑ v, R v :)
      ht y ≤ ∑ v : ι, (ht (z v) - Real.log (r v) / 2 * ‖z v‖ ^ 2) -
        Real.log (r none) / 2 * ‖y‖ ^ 2 + E * (C + Real.log E) := by
  -- Apply the capacity bound in the basis of principal parts. Its terms `ρ ^ 2 log r / 2` cancel
  -- against the log sizes of the basis.
  obtain ⟨a, small⟩ := discs.exists_isSmallOnDisc
  let n := Fintype.card (Option ι)
  refine ⟨a + 3, fun {z R} jumps stepsIn I η => ?_⟩
  -- Allow poles of order `ρ` at all `n` points, and add up the log sizes `w k`.
  set ρ := ∑ v, R v
  set y := (harderNarasimhanFiltration ν z).fibre (s : F)
  let γ (v) := Real.log (r v)
  let w (k : Option ι × Fin ρ) := a - (k.2 + 1 / 2) * γ k.1
  -- The orders `j + 1 / 2` of the poles at one point add up to `ρ ^ 2 / 2`.
  have orders (m : ℕ) : ∑ j : Fin m, (j + 1 / 2 : ℝ) = m ^ 2 / 2 := by
    induction m <;> simp_all [Fin.sum_univ_castSucc]
    ring
  have sizes : ∑ k, w k = n * (ρ * a) - ρ ^ 2 / 2 * (γ none + ∑ v : ι, γ v) := by
    simp only [w, Fintype.sum_prod_type, sum_sub_distrib, ← sum_mul, orders]
    simp [n, ← mul_sum, mul_add]
  -- The principal parts are a basis, small on the discs about the marked points and about `s`.
  obtain ⟨B, inverse⟩ := discs.exists_inverse_coeffMatrix ρ
  have jump_le (v) : R v ≤ ρ := single_le_sum_of_canonicallyOrdered (mem_univ v)
  have rank_eq : n * ρ = ∑ _ : ι, ρ + ρ := by simp [n, add_mul]
  have small_marked (v : ι) : ∃ g, IsSmallOnDisc (discs.principalPart ρ) (ν v) (r v)
      (w · + (ρ - 1 / 2) * γ v) g :=
    integral v ▸ small ρ v
  obtain ⟨g, small_centre⟩ : ∃ g, IsSmallOnDisc (discs.principalPart ρ) (s : F) (r none)
      (w · + (ρ - 1 / 2) * γ none) g :=
    small ρ none
  let β (u : A.M.Filtration) (c) := A.lattices.pair I (u.shift c) η
  have capacity : A.height y - β y ρ ≤
      ∑ v : ι, (A.height (z v) - β (z v) (R v) - γ v / 2 * (‖z v‖ ^ 2 - ρ ^ 2)) -
        γ none / 2 * (‖y‖ ^ 2 - ρ ^ 2) + ∑ k, w k + ↑(n * ρ) * (3 + Real.log ↑(n * ρ)) := by
    refine A.capacity_bound discs.isSection_principalPart (card := by simp) inverse jumps stepsIn
      jump_le rank_eq small_marked off (d := 0) (capacity := by simp [γ]) small_centre ?_
    -- As `s` is an integer, values have the lattices of coordinates, with no gain: `d = 0`.
    intro _ _ _ i _
    simp [(η i).shift_zero, (A.lattices i).mem_reesHom_self]
  -- The translations cancel: each adds a multiple of one number, and the `R v` add up to `ρ`.
  have shifts : ∑ v, β (z v) (R v) - β y ρ =
      ∑ v, A.lattices.pair I (z v) η - A.lattices.pair I y η := by
    simp [β, ρ, A.lattices.pair_shift, sum_add_distrib, ← sum_mul]
  -- Expand the sums over `v`: the terms `ρ ^ 2 γ / 2` cancel against the sizes.
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← sum_div, sizes, Nat.cast_mul, γ, n]
    at capacity ⊢
  linear_combination capacity - shifts
