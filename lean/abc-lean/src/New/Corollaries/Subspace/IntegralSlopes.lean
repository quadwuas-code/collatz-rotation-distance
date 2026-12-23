import New.WittVanishing.Main
import New.Corollaries.Subspace.AuxiliaryPolynomial

/-!
# High order on a line makes its slopes integral

This file proves what takes the place of Roth's lemma in the effective theorems of Roth and Schmidt
(overview and glossary in `AuxiliaryParameters`). Let `K` be algebraically closed of large
characteristic `p`, and `v` a real valuation of a `K`-algebra `S`, trivial on `K`; call `a ∈ S`
integral if `v a ≤ 1`. Let `Q ≠ 0` be a polynomial over `K` in the first `m + 1` coordinates of `N`
Witt vectors, all of whose terms have nearly the same degree in each vector (`IsBalanced`). Let `V`
be an `N × N` matrix over `W(S)` with bounded entries and a determinant that is not small; it is
the basis `Y` of `BoxInequality`, not the log volume. The *slopes* of its column `j` are the
quotients `V i j / V o j` by a fixed invertible entry, whose inverse is bounded too.

Main result (`slope_le_one`): substitute `V Z` in `Q`; if the terms of low degree in the `Z a`,
`a ≠ j` (the *light* terms, made exact below) have very small coefficients at `v`, then the first
Witt coordinate of each slope is integral. Idea: `Q` nearly vanishes to high order on the line of
the column (`hasOrderAt_smul_col`). Take a point `y` over `K` with `Q(y) ≠ 0` and `y o` a unit, and
the point `z` of the line with `z o = y o`; then `z i` is `y o` times the slope `i`. Move the other
`N - 2` entries of `z` to those of `y`. Each move lowers the order by at most the degree `B p ^ m`
of `Q` in that entry, so an order `((N - 2) B + 1) p ^ m` on the line leaves `p ^ m` on the `i`-th
axis through `y`. This suffices to eliminate the higher Witt coordinates. A nonzero polynomial over
`K` in one variable is left that is small at `z i`; at a non-integral element it would not be small.
The last lemma clears denominators in `Q(G Z)`. Both are used in `BoxInequality`, to bound
the height of the shortest vector of a basis (the *key inequality*).
-/

open MvPolynomial WittJet WittVector Matrix WittVanishing LogTangent Valuation

namespace Subspace

variable {p : ℕ} [Fact p.Prime] {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype ι]
  [DecidableEq ι] {v : Valuation S NNReal} [v.IsTrivialOn K]

local notation "N" => Fintype.card ι

/-! ### The line of the shortest column of a basis

A Witt vector has *size* at most `c` if its `k`-th coordinate has value at most `exp (p ^ k c)` for
`k ≤ m` (`WittSizeLE`), and `v.ball K c` consists of the elements of value at most `exp c`.
`v.HasOrderAt z t s Q` says that the Taylor coefficients of `Q` at `z` of order below `t` have value
at most `exp s`. Degrees and orders count the `k`-th coordinate of a Witt vector `p ^ k` times.

The parameters `par` give `m = lastCoord`, the greatest degree `B = degreeUnit`, its power
`D = chartDegree` and the margin `δ = 1 / (X + 1)`. The polynomial `Q(V Z)` is
`frameExpansion 0 V Q`. The standing hypotheses are these.
* `balanced`: each term of `Q` has degree between `(1 - 2 δ) B p ^ m` and `B p ^ m` in each vector.
* `t_le`, `gap`, `hγ`: the columns carry numbers `t a`, their log lengths. That of the column `j` is
  below the others by at least `γ ≥ 0`, and `|t j| ≤ J`.
* `nonneg`, `hV`, `det_large`: the entries of `V` have size at most `h ≥ 0`, and the first
  coordinate of its determinant has value at least `exp (-h)`.
* `tiny`: give `Z a` the weight `t a`, and its `k`-th coordinate the weight `p ^ k t a`. A term of
  `Q(V Z)` is *light* if its weight is at most `(B (∑ t - γ) + γ + 2 δ N B J) p ^ m`
  (`lightCutoff` times `p ^ m`). The light terms have coefficients of value at most
  `exp (-D h p ^ m)`.

For `N = 2` the order on the line is `p ^ m` and the total degree is at most `2 B p ^ m`. This order
is high in the sense that the elimination needs (`JetElimination.Main`): the ratio of degree to
order does not depend on `p`. There is little room for a higher order. A further `B` in the order
adds `B γ` to the cutoff, whose main part `B (∑ t - γ)` becomes `B ∑ t`. But `BoxInequality` needs
this part plus `B` times the log volume to be negative, and `∑ t` plus the log volume is at least
about `0` for a basis. -/

section Line

variable {q X : ℕ} {par : AuxiliaryParameters (Fintype.card ι) q X}
  {Q : JetRing K ι (par.lastCoord + 1)} (balanced : par.IsBalanced p Q)

local notation "m" => AuxiliaryParameters.lastCoord par
local notation "B" => AuxiliaryParameters.degreeUnit par

include balanced

omit [DecidableEq ι] [Fact p.Prime] in
/-- The upper bound of `IsBalanced` in natural numbers: each term of `Q` has degree at most
`B p ^ m` in each Witt vector. -/
theorem AuxiliaryParameters.IsBalanced.le :
    ∀ α ∈ Q.support, ∀ i, multidegree p α i ≤ B * p ^ m :=
  fun α hα i ↦ mod_cast (balanced α hα i).2

omit [DecidableEq ι] [Fact p.Prime] in
/-- Give all Witt vectors the same real weight `ρ`, with `|ρ| ≤ J`, and let `δ = 1 / (X + 1)` be the
margin and `B = degreeUnit` the greatest degree in `IsBalanced`. As every term of `Q` has degree
between `(1 - 2 δ) B p ^ m` and `B p ^ m` in each of the `N` vectors, its weight is at most
`N B (ρ + 2 δ J) p ^ m`, also for negative `ρ`. In `hasOrderAt_smul_col` this bounds the part of the
weight that is lost when `ρ = t j` is subtracted from the weights of all vectors. -/
theorem AuxiliaryParameters.IsBalanced.mem_weightLE {ρ J : ℝ} (hρ : |ρ| ≤ J) :
    Q ∈ weightLE K (coordWeight p _ fun _ ↦ ρ) (N * (B * (ρ + 2 / (X + 1) * J) * p ^ m)) := by
  refine MvPolynomial.mem_weightLE.2 fun α hα ↦ ?_
  have term_le (i) : multidegree p α i • ρ ≤ B * (ρ + 2 / (X + 1) * J) * p ^ m := by
    rw [nsmul_eq_mul]
    nlinarith [abs_le.1 hρ, Set.mem_Icc.1 (balanced α hα i)]
  grw [weight_eq_sum_multidegree_smul, term_le]
  simp

variable {j : ι} {t : ι → ℝ} {γ J : ℝ} (hγ : 0 ≤ γ) (t_le : |t j| ≤ J)
  (gap : ∀ b ≠ j, t j + γ ≤ t b) {V : Matrix ι ι (WittVector p S)}
  {h : ℝ} (nonneg : 0 ≤ h) (hV : ∀ l a, v.WittSizeLE K (par.lastCoord + 1) h (V l a))
  (det_large : Real.exp (-h) ≤ v (V.det.coeff 0))
  (tiny : v.HasSmallTerms K p t (.Iic (par.lightCutoff (∑ a, t a) γ J * p ^ par.lastCoord))
    (-(par.chartDegree * h) * p ^ par.lastCoord) (frameExpansion 0 V Q))

/-- The order of `Q` on the line, in units of `p ^ m`. It exceeds the bound `(N - 2) B` for
the degree of `Q` in all vectors but two. -/
local notation "n" => ((N - 2) * B + 1 : ℕ)

/-- The bound for the degree of the polynomial in one variable that is left when the higher Witt
coordinates are eliminated on an axis. -/
local notation "e" => eliminationDegree (m + 1) (N * B + 1)

include hγ t_le gap nonneg hV det_large tiny

/-- **Order on the line.** If the terms of `Q(V Z)` of small weight have very small coefficients,
then `Q` nearly vanishes to high order on the line of the column of least weight. Precisely, let
`N ≥ 2`, and let all terms of `Q` have degree between `(1 - 2 / (X + 1)) B p ^ m` and `B p ^ m` in
each vector, `B = degreeUnit` (`balanced`).
Let real weights `t a` satisfy `t j + γ ≤ t b` for `b ≠ j`, with
`γ ≥ 0` and `|t j| ≤ J`. Let the entries of `V` have size at most `h ≥ 0` (coordinate `k ≤ m` has
value at most `exp (p ^ k h)`), and the first coordinate of `det V` a value of at least `exp (-h)`.
Let the terms of `Q(V Z)` of weight at most `lightCutoff * p ^ m`, where `Z a` weighs `t a`, have
coefficients of value at most `exp (-D h p ^ m)` (`tiny`); here
`lightCutoff = B (∑ t - γ) + γ + 2 N B J / (X + 1)` and `D = chartDegree = B ^ (2 m + 8)`. Then at
each multiple of the column `j` by a Witt vector `ζ` of size at most `h`, the Taylor coefficients of
`Q` of order below `n p ^ m`, `n = (N - 2) B + 1`, have value at most `exp (-2 (e + 1) h p ^ m)`.
Here `e` bounds the degree of the polynomial that the elimination of the higher Witt coordinates
leaves (`eliminationDegree`); the point has size at most `2 h`, and this is the bound that
`exists_aeval_mem_ball_of_eval_ne_zero` requires there.

In `hasOrderAt_of_light` a term is light if its weight for numbers `ρ a ≥ 0` is at most
`B p ^ m ∑ ρ`. The proof takes `ρ j = 0` and `t a = t j + γ + ρ a` for `a ≠ j`. The terms at the
point that have order below `n p ^ m` and are light for `ρ` come from terms of `Q(V Z)` that are
light for `t`, as `lightCutoff` is the sum of the bounds for the parts `t j`, `γ` and `ρ` (see "The
comparison of exponents" in `AuxiliaryParameters`). -/
theorem hasOrderAt_smul_col [CharP S p] (two_le : 2 ≤ N) {ζ : WittVector p S}
    (hζ : v.WittSizeLE K (m + 1) h ζ) :
    v.HasOrderAt (ζ • V.col j) (n * p ^ m) (-((e + 1) * (h + h)) * p ^ m) Q := by
  -- Count lengths from `t j` on. By the total degree this lowers the weight of a term of
  -- `F = Q(V Z)` by at most `shift`, so the terms of new weight at most `P - shift` are small.
  let F := frameExpansion 0 V Q
  let shift := N * (B * (t j + 2 / (X + 1) * J) * p ^ m)
  set P := par.lightCutoff (∑ a, t a) γ J * p ^ m
  have shift_le : F ∈ weightLE S (coordWeight p _ fun _ ↦ t j) shift :=
    frameExpansion_mem_weightLE (by simp) (by simp) (balanced.mem_weightLE t_le)
  have shifted : v.HasSmallTerms K p (t · - t j) (.Iic (P - shift))
      (-(par.chartDegree * h) * p ^ m) F :=
    tiny.of_mem_weightLE (.Iic _) (by simp) shift_le (by simp [le_sub_iff_add_le])
  -- To expand `Q` at the point is to move `Z j` by `ζ`, which now has no weight. After that raise
  -- the length of the column `j` to `γ`; this gives lengths `ρ + γ` with `ρ ≥ 0`.
  let ξ : ι → WittVector p S := Pi.single j ζ
  let ρ (a) := t a - t j + (if a = j then γ else 0) - γ
  have hξ (l) : v.WittSizeLE K (m + 1) h (ξ l) := by
    obtain rfl | ne := eq_or_ne l j <;> simp [ξ, IsIsobaricBelow.zero, *]
  -- The vector `ξ` vanishes outside `j`.
  have weightless (l) (ne : ξ l ≠ 0) : t l - t j ≤ 0 := by grind
  -- By the gap the other columns have lengths at least `γ`.
  have ρ_nonneg (a) : 0 ≤ ρ a := by
    obtain rfl | ne := eq_or_ne a j <;> simp [ρ, le_sub_iff_add_le', *]
  -- The frame is now the identity matrix, and no length has been lowered.
  have raised (l a) (ne : (1 : Matrix ι ι (WittVector p S)) l a ≠ 0) : t l - t j ≤ ρ a + γ := by
    obtain rfl : l = a := by_contra fun h ↦ ne (Matrix.one_apply_ne h)
    simp [ρ, ite_nonneg, hγ]
  have expand : frameExpansion (ζ • V.col j) V Q = frameExpansion ξ 1 F := by
    simp [F, ξ, frameExpansion_frameExpansion, WittVector.map_id]
  let r := -(par.chartDegree * h) * p ^ m + (N * (B * p ^ m) : ℕ) * h
  have small : v.HasSmallTerms K p (ρ · + γ) (.Iic (P - shift)) r
      (frameExpansion (ζ • V.col j) V Q) := by
    have degree : F ∈ totalWeightLE p S _ (N * (B * p ^ m)) :=
      frameExpansion_mem_totalWeightLE (mem_totalWeightLE_of_multidegree_le balanced.le)
    rw [expand]
    exact hasSmallTerms_frameExpansion shifted (.Iic _) degree nonneg hξ
      (wittSizeLE_one_apply nonneg) weightless raised
  -- These include the terms of order below `n p ^ m` that are light for `ρ`: the weight of such a
  -- term for `ρ + γ` is its weight for `ρ` plus `γ` times its order, so at most `P - shift`.
  have sum_ρ : ∑ a, ρ a = ∑ a, t a - N * (t j + γ) + γ := by
    simp [ρ, Finset.sum_add_distrib]
    ring
  have bound_eq : (B * p ^ m) • ∑ a, ρ a + (n * p ^ m : ℕ) * γ = P - shift := by
    -- In `n` the term `N - 2` is a true difference.
    simp [sum_ρ, P, shift, AuxiliaryParameters.lightCutoff, two_le]
    ring
  have light_small : HasSmallLightTerms v (ζ • V.col j) V ρ (B * p ^ m) (n * p ^ m) r Q := by
    refine hasSmallLightTerms_iff.2 fun I low light ↦ small I ?_
    calc I.weight (coordWeight p _ (ρ · + γ))
      _ = I.weight (coordWeight p _ ρ) + monomialWeight p I * γ := by
        rw [weight_coordWeight_add, weight_coordWeight_const, nsmul_eq_mul]
      _ ≤ P - shift := by grw [light, low, bound_eq]
  -- The light terms decide the order, at a loss for which `chartDegree` leaves room.
  have loss_le : r + (N + 1) * ((N * (B * p ^ m) : ℕ) * ((m + 1) * ((2 * N + 1) * h))) ≤
      -((e + 1) * (h + h)) * p ^ m := by
    have room : 2 * (e + 1) + N * B * (1 + (N + 1) * ((m + 1) * (2 * N + 1))) ≤ par.chartDegree :=
      par.eliminationDegree_add_mul_le
    unfold r
    grw [← room]
    exact le_of_eq (by push_cast; ring)
  exact (hasOrderAt_of_light nonneg balanced.le hV ρ_nonneg light_small det_large).mono loss_le

/-- **The slopes are integral.** If the terms of `Q(V Z)` of small weight have very small
coefficients, then the quotients of the entries of the column of least weight by an invertible one
are integral at `v`. Precisely, let `K` be algebraically closed of characteristic
`p > D = chartDegree = B ^ (2 m + 8)`, and let `Q ≠ 0` have only terms of degree between
`(1 - 2 / (X + 1)) B p ^ m` and `B p ^ m` in each vector, `B = degreeUnit` (`balanced`). Let real
weights `t a` satisfy `t j + γ ≤ t b` for `b ≠ j`, with `γ ≥ 0` and `|t j| ≤ J`. Let the entries of
`V` and the inverse `u` of the entry `V o j` have size at most `h ≥ 0` (coordinate `k ≤ m` has value
at most `exp (p ^ k h)`), and the first coordinate of `det V` a value of at least `exp (-h)`. Let
the terms of `Q(V Z)` of weight at most `lightCutoff * p ^ m`, where `Z a` weighs `t a`, have
coefficients of value at most `exp (-D h p ^ m)` (`tiny`); here
`lightCutoff = B (∑ t - γ) + γ + 2 N B J / (X + 1)`. Then the first coordinate of each slope
`V i j * u` has value at most `1`. In `BoxInequality` a large height of the column would give some
slope a value above `1` at some valuation. -/
theorem slope_le_one [CharP K p] [CharP S p] [IsAlgClosed K] (hp : par.chartDegree < p)
    (ne_zero : Q ≠ 0) {o : ι} {u : WittVector p S} (inverse : V o j * u = 1)
    (hu : v.WittSizeLE K (m + 1) h u) (i : ι) : v ((V i j * u).coeff 0) ≤ 1 := by
  -- Take a constant point `y` with `Q(y) ≠ 0` and `y o` a unit, and the point `z` of the line with
  -- the same coordinate `o`.
  obtain rfl | ne := eq_or_ne o i
  · simp [inverse]
  obtain ⟨y, hy, unit⟩ :
      ∃ y : ι → WittVector p K, WittJet.eval K _ y Q ≠ 0 ∧ (y o).coeff 0 ≠ 0 := by
    simpa using exists_eval_ne_zero (p := p) (mul_ne_zero ne_zero (X_ne_zero ⟨o, 0⟩))
  let ζ := u * WittVector.map (algebraMap K S) (y o)
  let z := ζ • V.col j
  have hζ : v.WittSizeLE K (m + 1) h ζ := by simpa using hu.mul (.const (y o))
  have hz (l) : v.WittSizeLE K (m + 1) (h + h) (z l) := hζ.mul (hV l j)
  -- It lies on the `i`-th axis through `y`, but for the `N - 2` coordinates in `T`. The order of
  -- `Q` at `z` exceeds its degree in these.
  let T : Finset ι := {o, i}ᶜ
  have on_axis (l) (hl : l ∉ T) (off : l ∉ Set.range (Function.Embedding.punit i)) :
      z l = WittVector.map (algebraMap K S) (y l) := by
    obtain rfl : l = o := by simpa [T, show l ≠ i from (off ⟨(), ·.symm⟩)] using hl
    simp [z, ζ, mul_rotate u, mul_assoc, inverse]
  have order : v.HasOrderAt z ((T.card * B + 1) * p ^ m) (-((e + 1) * (h + h)) * p ^ m) Q := by
    rw [Finset.card_compl, Finset.card_pair ne]
    exact hasOrderAt_smul_col balanced hγ t_le gap nonneg hV det_large tiny
      (Fintype.one_lt_card_iff.2 ⟨o, i, ne⟩) hζ
  -- Restrict `Q` to this axis, and eliminate the higher Witt coordinates. This gives a polynomial
  -- `g ≠ 0` over `K` that is so small at `z i` that `z i` has no pole.
  have e_lt : e < p := (par.eliminationDegree_add_mul_le.trans_lt hp).trans_le' (by lia)
  obtain ⟨g, g_ne, -, eliminates⟩ :=
    exists_aeval_mem_ball_of_eval_ne_zero (S := S) hy (.punit i) balanced.le (by simp) e_lt
  have value_mem : aeval (fun _ ↦ (z i).coeff 0) g ∈ v.ball K (-(h + h)) :=
    eliminates v T (by positivity) hz on_axis order
  have integral : v ((z i).coeff 0) ≤ 1 :=
    le_one_of_aeval_mem_ball g_ne ((hz i).coeff_zero_mem (m).succ_pos) value_mem
  simpa [z, ζ, mul_coeff_zero, IsTrivialOn.eq_one _ unit, mul_comm] using integral

end Line

/-! ### For the key inequality: coefficients in a basis

This lemma is independent of the section above; the letter `u` has a new meaning. -/

omit [DecidableEq ι] in
/-- **Clearing denominators.** Let `Q`, a polynomial in the first `m + 1` coordinates of Witt
vectors, have degree at most `r p ^ m` in each vector, `r ≠ 0`, and expand it along the columns of a
matrix `G`, as `Q(G Z) = frameExpansion 0 G Q`. Let `u i ^ r` be a denominator for row `i` of `G`,
in this sense: `u i` has size at most `θ i` (`WittSizeLE`), and `u i ^ r G i a` at most
`r θ i + b a`. Then `λ = ∏ u i ^ ((r + m) r)` is a denominator for the coefficients: if `c` is one
of weight `w`, the variable `Z a` weighing `b a`, and `λ₀` is the first Witt coordinate, then
`v (λ₀ ^ p ^ m c) ≤ exp ((r + m) r (∑ θ) p ^ m + w)`. The first factor is `r + m` and not `r` as the
coordinates of a quotient of Witt vectors have growing denominators, as derivatives do:
`u₀ ^ ((r + m) p ^ j)` clears coordinate `j ≤ m` of `y / u ^ r` (`WittSizeLE.of_pow_mul`). -/
theorem ghostComponent_mul_coeff_frameExpansion_mem [CharP S p] {m r : ℕ} (ne : r ≠ 0)
    {Q : JetRing K ι (m + 1)} (degree_le : ∀ α ∈ Q.support, ∀ i, multidegree p α i ≤ r * p ^ m)
    {u : ι → WittVector p S} {G : Matrix ι ι (WittVector p S)} {θ b : ι → ℝ}
    (hu : ∀ i, v.WittSizeLE K (m + 1) (θ i) (u i))
    (hG : ∀ i a, v.WittSizeLE K (m + 1) (r * θ i + b a) (u i ^ r * G i a)) (I) :
    ghostComponent m (∏ i, u i ^ ((r + m) * r)) * (frameExpansion 0 G Q).coeff I ∈
      v.ball K (((r + m) * r : ℕ) * (∑ i, θ i) * p ^ m + Finsupp.weight (coordWeight p _ b) I) := by
  -- Division by `u i ^ r` costs `c i` for each degree in the `i`-th variable.
  simp only [map_prod, map_pow]
  refine mul_mem_ball_iff.2 fun ne_prod ↦ ?_
  have ne_zero : ∀ i, v ((u i).coeff 0) ≠ 0 := by
    simpa [ghostComponent_eq_pow, Finset.prod_eq_zero_iff, ne, NeZero.ne p] using ne_prod
  let size (i) := Real.log (v ((u i).coeff 0))
  let c (i) := (r + m) * (θ i - size i)
  have nonneg (i) : 0 ≤ c i := mul_nonneg (by positivity) <| sub_nonneg.2 <|
    log_le_of_mem_ball (ne_zero i) ((hu i).coeff_zero_mem m.succ_pos)
  have divided (i a) : v.WittSizeLE K (m + 1) (c i + b a) (G i a) :=
    ((hu i).of_pow_mul le_rfl (ne_zero i) (hG i a)).mono (le_of_eq (by ring))
  have coeff_mem : (frameExpansion 0 G Q).coeff I ∈
      v.ball K ((r * p ^ m) • ∑ i, c i + Finsupp.weight (coordWeight p _ b) I) :=
    coeff_frameExpansion_mem_ball (mem_weightLE_smul_sum_of_multidegree_le degree_le nonneg)
      divided I
  -- The logarithms in this radius add up to that of the value of `λ₀ ^ p ^ m`.
  refine ball_mono (le_of_eq ?_) coeff_mem
  simp [c, size, ghostComponent_eq_pow, Real.log_prod, ne_zero, ← Finset.mul_sum]
  ring

end Subspace

