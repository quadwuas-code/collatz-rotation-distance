import New.Model.Gaussian.Rank.DilationSlope

/-!
# Tail bounds for dilation slopes

This file proves two probability estimates for step 3 (Gaussian model), which give the filtrations
of the model thin tails and keep them nonzero. Rows and columns of matrices over a commutative ring
`O` carry labels `(x, β)`: a profile `x`, which stands for a centred Gaussian `X` of variance `Q`,
and a real shift. On a row of ones a Gaussian rank (`GaussianRank`) plays `E maxⱼ exp (Xⱼ + βⱼ)`. On
the row `(1 1)` with labels `(x, β)`, `(0, h)` its dilation slope at a small scale `δ`
(`dilationSlope`) plays `E max (X + β, h)` (`pairLogVolume`), whose slope in `h` is `P (X + β < h)`.

Main results, used in `ProductFormula.MeanSlope`: a bound of Chernoff's type (`pairLogVolume_le`),
and for `Q = 12` a lower bound that plays one for `P (X < -1)` (`le_pairLogVolume_sub`). For the
second put `Y = max (X + 1, -5)`. Raising `h` from `-5` to `0` raises the rank at the scale `δ` by
`E max (1, e ^ (δ Y)) - E e ^ (δ Y) = E (1 - e ^ (δ Y))⁺`, and this is at most `5 δ P (X < -1)`. As
`δ (1 - e ^ Y)⁺ ≤ (1 - e ^ (δ Y))⁺` (`pairLogVolume_sub_le_of_small_scale`), a lower bound at the
scale one suffices. There it is Cramér's change of measure (`laplace_add_le_rankAllOnes_add`): a row
labelled `(x, d)` weights expectations by `exp (d - X)`, which favours negative `X`.
-/

open Real Discrete Set Matrix
open scoped NNReal

noncomputable section

namespace Gaussian.GaussianRank

variable {O κ κ' ι ι' : Type} [CommRing O] [Fintype κ] [Fintype κ'] [Fintype ι] [Fintype ι']
    (N : GaussianRank O) (b : κ → Label) (a : ι → Label)

/-- The rank under `N` of the matrix with all entries one, as a function of its row labels `b` and
column labels `a`; a label is a pair of a profile and a real shift. Picture: a column labelled
`(x, β)` is the random variable `e ^ (X + β)`, with `X` the Gaussian variable of `x`, and for the
single row labelled `(0, 0)` the rank is the expectation of the largest of the columns. -/
abbrev rankAllOnes : ℝ := N.rank b a (.of fun _ _ => 1)

variable {b a} in
/-- If each label of `b'` lies below one of `b` (the same profile, at most the shift) and each of
`a'` below one of `a`, then `b'`, `a'` give at most the rank of `b`, `a`. -/
theorem rankAllOnes_mono {b' : κ' → _} {a' : ι' → _} (rows : ∀ k', ∃ k, b' k' ≤ b k)
    (columns : ∀ i', ∃ i, a' i' ≤ a i) : N.rankAllOnes b' a' ≤ N.rankAllOnes b a := by
  choose e rows using rows
  choose f columns using columns
  exact N.rank_submatrix_le b a _ e f rows columns

/-- One row or column with the label `(0, 0)`. -/
local notation "o" => (0 : Unit → Label)

/-- The slope of the row `(1 1)` with the labels `p` and `(0, r)`, in terms of its rank. -/
theorem pairLogVolume_dilationSlope (δ p r) : (N.dilationSlope δ).pairLogVolume p r =
    (N.rankAllOnes o (δ • Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)) - 1) / δ := by
  have row : (1 : Matrix Unit Unit O).bordered = .of fun _ _ => 1 := by simp [← Matrix.ext_iff]
  simp [ValuedModule.LogVolume.pairLogVolume, dilationSlope, row]

/-- **Small scales.** Take the row `(1 1)` whose columns have the labels `p` and `(0, r)`, and raise
the shift `r` from `h ≤ 0` to `0`. The slope `(N(δ) - 1) / δ` (`dilationSlope`) rises at a scale
`0 < δ ≤ 1` by at least as much as at the scale one; `N(δ)` is the rank after the labels are
multiplied by `δ`. Let `Y` be the larger of `h` and the random variable that `p` names. Then the
claim is the mean of the inequality `(1 - e ^ Y)⁺ ≤ (1 - e ^ (δ Y))⁺ / δ`. -/
theorem pairLogVolume_sub_le_of_small_scale (p) {h : ℝ} (nonpos : h ≤ 0) {δ} (hδ : δ ∈ Ioc 0 1) :
    let M (δ) := (N.dilationSlope δ).pairLogVolume p
    M 1 0 - M 1 h ≤ M δ 0 - M δ h := by
  -- Let `A r` be the labels, and `R a` the rank of the columns `a` together with the columns
  -- `δ A h`.
  let A (r : ℝ) := Sum.elim (fun _ : Unit => p) fun _ : Unit => (0, r)
  let R (a : Unit → _) := N.rankAllOnes o (Sum.elim a (δ • A h))
  have submodular : N.rankAllOnes o (δ • A h) + N.rankAllOnes o (A 0) ≤ R (fun _ => p) + R o := by
    convert N.add_rank_fromCols_le (ι := Unit) o _ o (.of 1) (δ • A h) (.of 1) _ <;>
      simp [← Matrix.ext_iff]
  have convex : R (fun _ => p) ≤ (1 - δ) * N.rankAllOnes o (A 0) + δ * N.rankAllOnes o (A h) := by
    refine (N.rank_smul_le hδ.2 ..).trans ?_
    gcongr
    · simpa using hδ.2
    all_goals exact N.rankAllOnes_mono (by simp) (by simp [A, Prod.le_def])
  have raised : R o ≤ N.rankAllOnes o (δ • A 0) := N.rankAllOnes_mono (by simp)
    (by simp [A, Prod.le_def, smul_nonpos_of_nonneg_of_nonpos zero_le nonpos])
  simp only [pairLogVolume_dilationSlope, ← sub_div, one_smul, NNReal.coe_one, div_one]
  rw [le_div_iff₀' (mod_cast hδ.1)]
  linarith

variable (g : LocalPerm)

/-- One row or column whose label has the coefficients and the shift `p` in the frame of `g`. -/
local notation "⟦" p "⟧" => fun _ : Unit => frame g p

/-- **A bound of Chernoff's type**, `E max (Y, r) ≤ E e ^ Y + e ^ r - 1`, for the slope at a scale
`0 < δ ≤ 1`: the upper bound of `dilationSlope_mem_Icc` on the row `(1 1)`. -/
theorem pairLogVolume_le (y r) {δ} (hδ : δ ∈ Ioc 0 1) :
    (N.dilationSlope δ).pairLogVolume (frame g y) r ≤ laplace y + (exp r - 1) := by
  let c : Unit ⊕ Unit → _ := Sum.elim (fun _ => y) fun _ => (0, r)
  calc _ = N.dilationSlope δ _ (frames (fun _ => g) c) := congrArg _ (by simp [c, funext_iff])
    _ ≤ ∑ k, laplace (c k) - Fintype.card Unit :=
        (N.dilationSlope_mem_Icc _ c (bordered_mulVec_surjective 1) hδ).2
    _ = _ := by simp [c, add_sub_assoc]

/-- **Change of measure.** For real `Y` and `c = e ^ d` one has
`e ^ Y + 2 c e ^ (-Y / 2) ≤ max (e ^ Y) 1 + 2 c + c ^ 2 e ^ (-Y)`. This is the mean of that
inequality for the Gaussian variable `Y` with the coefficients and the shift `y`: `laplace (s • y)`
is `E e ^ (s Y)`, and the rank of the row `(1 1)` with the column labels `y` and `0` plays
`E max (e ^ Y) 1`. So this rank exceeds `E e ^ Y` if `E e ^ (-Y / 2) > 1` (take `c` small). -/
theorem laplace_add_le_rankAllOnes_add (y) (d : ℝ) :
    laplace y + 2 * (exp d * laplace (-((1 / 2 : ℝ) • y))) ≤
      N.rankAllOnes o (Sum.elim ⟦y⟧ o) + 2 * exp d + exp (2 * d) * laplace (-y) := by
  -- A column labelled `y` has the weight `e ^ Y`, and a row labelled `r` has `c e ^ (-Y)`. The rank
  -- `E s t` of the entry `1` with the labels `s r` and `t y` is the mean of the product of weights.
  let r := (y.1, d - y.2)
  let E (s t : ℝ) := N.rank ⟦s • r⟧ ⟦t • y⟧ 1
  have entry (s t) : E s t = exp (s * d) * laplace ((t - s) • y) := by
    simp [E, N.rank_frame_one, r, laplace, ← sub_smul, ← exp_add]
    ring
  -- Take a `2 × 2` matrix of ones. Move its second row from `0` to `2 r` and, at the same time, its
  -- second column from `0` to `y`. The rank is convex along the way.
  let z (θ : ℝ) : (Unit ⊕ Unit → _) × (Unit ⊕ Unit → _) :=
    (Sum.elim 0 fun _ => (2 * θ) • r, Sum.elim (fun _ => y) fun _ => θ • y)
  let R (θ) := N.rankAllOnes (frame g ∘ (z θ).1) (frame g ∘ (z θ).2)
  have convex : R (1 / 2) ≤ 1 / 2 * R 0 + 1 / 2 * R 1 := by
    have mean : z (1 / 2) = (1 / 2 : ℝ) • z 0 + (1 / 2 : ℝ) • z 1 := by
      norm_num [z, funext_iff, ← add_smul, smul_smul]
    simp only [R, mean]
    exact (N.convexOn_prod (fun _ => g) (fun _ => g) _).2 trivial trivial one_half_pos.le
      one_half_pos.le (add_halves 1)
  have start : R 0 ≤ N.rankAllOnes o (Sum.elim ⟦y⟧ o) :=
    N.rankAllOnes_mono (by simp [z]) (by simp [z])
  -- Halfway the matrix is triangular but for its lower left entry.
  have middle : E 0 1 + E 1 (1 / 2) ≤ R (1 / 2) + E 1 1 := by
    convert N.add_le_rank_fromBlocks_add _ _ _ _ _ _ (.of 1) _ <;>
      simp [z, funext_iff, ← Matrix.ext_iff]
  -- At the end both columns have the label `y`, so the matrix is made from the identity on its
  -- rows.
  have last : R 1 ≤ E 0 1 + E 2 1 := by
    simpa [R, E, z, N.rank_frame_one] using! N.rank_const_le g (z 1).1 y _
  -- The entries `E 0 1`, `E 1 (1 / 2)`, `E 1 1` and `E 2 1` are the four means of the claim.
  norm_num [entry, show laplace 0 = exp 0 from laplace_zero 0] at middle last
  linarith

/-- **Lower tail bound: a Gaussian variable is often negative.** Let `M h` be the dilation slope, at
a scale `0 < δ ≤ 1`, of the row `(1 1)` with the labels `(x, 1)` and `(0, h)` (`pairLogVolume`),
where `x` has the coefficients `ξ`. It imitates `E max (X + 1, h)` for the variable `X` of `x`,
whose derivative is `P (X + 1 < h)`, so `M 0 - M (-5)` stands for a number at most `5 P (X < -1)`.
If `X` has variance twelve, then `M 0 - M (-5) ≥ exp (-5)`. The numerals are one choice that works:
for `Y = X + 1` one has `E e ^ Y = e⁷`, `E e ^ (-Y / 2) = e` and `E e ^ (-Y) = e⁵`, and the change
of measure is used with `c = e⁻⁵`. -/
theorem le_pairLogVolume_sub {ξ} (variance : siteVariance ξ = 12) {δ : ℝ≥0} (hδ : δ ∈ Ioc 0 1) :
    let M (h) := (N.dilationSlope δ).pairLogVolume (frame g (ξ, 1)) h
    exp (-5) ≤ M 0 - M (-5) := by
  -- It is enough to compare the slopes `M₁ h` at the scale one, where `M₁ h + 1` is the rank.
  intro M
  let M₁ := (N.dilationSlope 1).pairLogVolume (frame g (ξ, 1))
  have rank : N.rankAllOnes o (Sum.elim ⟦(ξ, 1)⟧ o) = M₁ 0 + 1 := by
    simp [M₁, pairLogVolume_dilationSlope, Pi.zero_def, Prod.zero_eq_mk]
  have high : exp 7 + 2 * exp (-4) ≤ M₁ 0 + 1 + 2 * exp (-5) + exp (-5) := by
    convert rank ▸ N.laplace_add_le_rankAllOnes_add g (ξ, 1) (-5) using 2 <;>
      norm_num [laplace, variance, ← exp_add]
  have low : M₁ (-5) ≤ exp 7 + (exp (-5) - 1) := by
    convert N.pairLogVolume_le g (ξ, 1) (-5) (right_mem_Ioc.2 one_pos)
    norm_num [laplace, variance]
  calc exp (-5) ≤ 2 * exp (-4) - 4 * exp (-5) := by
        -- Here `e > 5 / 2` is used.
        grw [show (-4 : ℝ) = 1 + -5 by norm_num, exp_add, ← exp_one_gt_d9]
        linarith [exp_pos (-5)]
    _ ≤ M₁ 0 - M₁ (-5) := by linarith
    _ ≤ M 0 - M (-5) := N.pairLogVolume_sub_le_of_small_scale _ (by norm_num) hδ

end Gaussian.GaussianRank
