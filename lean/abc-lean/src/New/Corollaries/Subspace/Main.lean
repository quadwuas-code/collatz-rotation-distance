import Lib.NumberField.Discriminant.Bounds
import New.Corollaries.Subspace.HyperplaneOfGap

/-!
# The effective subspace theorem

This is the main file of the folder (described in `AuxiliaryParameters`): Schmidt's subspace theorem
with an explicit height threshold, from the Witt vanishing theorem by way
of `BoxInequality` and `HyperplaneOfGap`. Let `K` be a number field of degree `d`, and `h` the
height. A `FormSystem` has a finite set of places `w`, and at each a basis `L_{w,i}` of the linear
forms over `K` in `n ≥ 1` variables, of affine heights at most `η`. Put
`V = ∑_w ([K_w : ℚ_w] / d) ∑_i log⁺ (‖x‖_w / |L_{w,i} x|_w)`. If no `L_{w,i} x` is zero, Schmidt's
inequality with the exponent `n + ε`, `ε = 1 / (t + 1)`, implies `V ≥ (n + ε) h(x)`. Main result
(`FormSystem.exists_hyperplane`): let the bases be among at most `R ^ n` given ones. If
`V ≥ (n + ε) h(x)` and `V` is at least `subspaceThreshold n R d t` times
`1 + η + log |disc K| + ∑ log N v / d`, over the primes `v` among the places, then `x` lies on a
hyperplane over `K` of height at most `4 ^ n (n + 1) ^ 2 (1 + η)`. These are finitely many
(Northcott). The threshold is on `V` and not on `h(x)`. As `V ≥ (n + ε) h(x) ≥ h(x)`, a large
height implies it; and in `PowerSum.LowerBound` the height may be small while cancellation in a
sum makes `V` large.

As in `RothRidout`, `x` lies in a box of points. The `i`-th log side at `w` is the sum of the terms
`log⁺` above, the *proximities*, of the other `n - 1` forms (`FormSystem.exists_box`). So all sides
are at least `1`, as the key inequality asks, the log volume is `(n - 1) V`, and `x` has log length
about `h(x) - V`. (In this file `V` is the total proximity, not the log volume.) This is well below
the mean log length `V / n - V` of a Minkowski basis. So `x` lies in the span of the shorter vectors
of that basis, a proper subspace, whose height is bounded by way of the key inequality.
Read by `LinearForms` and `PowerSum.LowerBound`.
-/

open NumberField Module Matrix Real

namespace Subspace

/-- The constant `2 ^ (W ^ (3 n + 37) (t + 1)⁴ l³)` of the effective subspace theorem for `R` linear
forms in `n` variables over a field of degree `d` and the exponent `n + 1 / (t + 1)`. Here
`W = 16 (n + R + 1)`, and `l` is the binary length of `(d + 1) (t + 1)`. -/
def subspaceThreshold (n R d t : ℕ) : ℕ :=
  2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 * (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3)

namespace FormSystem

/-! ### The constant

For `n` variables, `q` frames, degree `d` and exponent `n + 1 / (t + 1)` the proof uses the key
inequality in at most `2 ^ n` variables with the margin `1 / X`, for the number `X` below. It needs
`V` to be at least the threshold `T` for `2 ^ n` variables, times a factor, times the size of the
data. The factor is at most `T`, and `T ^ 2` is at most `subspaceThreshold n R d t`. -/

/-- A number up to `W ^ k M` with `k ≤ W` has binary length at most `W ^ 2 + l ≤ 2 W ^ 2 l`, where
`l` is the binary length of `M`. -/
private theorem lt_two_pow_of_le_pow_mul {m W k M : ℕ} (pos : 0 < W) (hk : k ≤ W)
    (le : m ≤ W ^ k * M) : m < 2 ^ (2 * W ^ 2 * (Nat.log 2 M + 1)) := by
  set l := Nat.log 2 M + 1
  have length_le : W * W + l ≤ 2 * W ^ 2 * l := by
    nlinarith only [pow_pos pos 2, show 0 < l by omega]
  calc m ≤ (2 ^ W) ^ W * M := by grw [le, ← W.lt_two_pow_self, hk]
    _ < (2 ^ W) ^ W * 2 ^ l := by
        gcongr
        exact Nat.lt_pow_succ_log_self one_lt_two M
    _ ≤ _ := by grw [← pow_mul, ← pow_add, length_le]

section Constant

variable {n R d t q X : ℕ} (one_le : 1 ≤ n)
  (hX : X = 10 * (2 ^ n) ^ 3 * n * (n ^ 2 + 1) * (n * (t + 1) + 1))
include one_le hX

private theorem eight_le_invMargin : 8 ≤ X := by
  grw [hX, ← Nat.one_le_two_pow, ← t.zero_le, ← one_le]
  norm_num

/-- A comparison of natural numbers: for `n ≥ 1` and the number `X` of `hX`, the product
`(2 ^ n + 1) ^ 2 (q + 2) (n + 1) ^ 2 · 8 d` is at most the constant `heightThreshold` of the key
inequality (`height_col_le_of_gap`) for `2 ^ n` variables and the margin `1 / X`. In
`exists_hyperplane` the box has `n` variables and `q` frames over a field of degree `d`. Its data
are bounded by `8 d E`, and the product times `E` bounds the loss in Minkowski's theorem
(`AdelicBox.error`) for its exterior powers. -/
private theorem errorRatio_le : (2 ^ n + 1) ^ 2 * ((q + 2) * (n + 1) ^ 2 * (8 * d)) ≤
    heightThreshold (2 ^ n) (q + d) X q := by
  -- Bound the four factors one by one. Then the powers of `2 ^ n` and `n` are factors of `X`, and
  -- the threshold exceeds `X` times the rest.
  have two_le : 2 ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  calc _ ≤ (2 * 2 ^ n) ^ 2 * ((2 ^ n + (q + d)) * (2 * (n ^ 2 + 1)) * (8 * (q + d))) := by
        gcongr ?_ ^ 2 * (?_ * ?_ * ?_) <;> nlinarith
    _ = (q + d) * (1 * (2 ^ n) ^ 2 * 1 * (n ^ 2 + 1) * 1) * (64 * (2 ^ n + (q + d))) := by ring
    _ ≤ (q + d) * X * (64 * (2 ^ n + (q + d))) := by
        -- Compare with the definition of `X` factor by factor.
        rw [hX]
        gcongr <;> omega
    _ ≤ _ := mul_le_heightThreshold two_le (eight_le_invMargin one_le hX) ..

/-- For at most `R ^ n` frames the square of the constant `heightThreshold` of the key inequality is
at most `subspaceThreshold n R d t`. -/
private theorem heightThreshold_sq_le (hq : q ≤ R ^ n) :
    heightThreshold (2 ^ n) (q + d) X q ^ 2 ≤ subspaceThreshold n R d t := by
  -- Both sides are powers of two, so compare the exponents. On the left `z` is a binary length.
  obtain ⟨W, hW⟩ : ∃ W, W = 16 * (n + R + 1) := ⟨_, rfl⟩
  rw [subspaceThreshold, ← hW, heightThreshold, ← pow_mul]
  refine Nat.pow_le_pow_right two_pos ?_
  set l := Nat.log 2 ((d + 1) * (t + 1)) + 1
  set z := (max ((q + d + 1) * 2 ^ n) X).size
  show 2 ^ 48 * (5 * (q + 1) * (2 ^ n) ^ 2) * X ^ 4 * z ^ 3 * 2 ≤
    W ^ (3 * n + 37) * (t + 1) ^ 4 * l ^ 3
  -- Bound all parts of the left side by powers of `W`. Only three facts on `W` are used.
  obtain ⟨_, _, _⟩ : 32 ≤ W ∧ 3 * n + 5 ≤ W ∧ 16 * (R + 1) ≤ W := by omega
  clear hW
  have q_lt : q + 1 ≤ (R + 1) ^ n := hq.trans_lt (Nat.pow_lt_pow_left R.lt_add_one (by omega))
  have X_le : X ≤ (2 ^ n) ^ 3 * W ^ 5 * (t + 1) :=
    calc X ≤ W * (2 ^ n) ^ 3 * W * W ^ 2 * (W * (t + 1)) := by
          rw [hX]
          gcongr <;> nlinarith
      _ = _ := by ring
  -- The two numbers under the logarithm are at most `W ^ k (d + 1) (t + 1)` with `k ≤ W`.
  have frames_lt : (q + d + 1) * 2 ^ n < 2 ^ (2 * W ^ 2 * l) :=
    lt_two_pow_of_le_pow_mul (pos := by omega) (hk := by omega) <|
      calc _ ≤ (q + 1) * (d + 1) * 2 ^ n := by gcongr; nlinarith
        _ ≤ W ^ n * ((d + 1) * (t + 1)) * W ^ n := by
            grw [q_lt, ← t.zero_le]
            gcongr <;> omega
        _ = W ^ (2 * n) * ((d + 1) * (t + 1)) := by ring
  have X_lt : X < 2 ^ (2 * W ^ 2 * l) :=
    lt_two_pow_of_le_pow_mul (k := 3 * n + 5) (pos := by omega) (hk := by omega) <|
      calc X ≤ (W ^ n) ^ 3 * W ^ 5 * ((d + 1) * (t + 1)) := by
            grw [X_le, ← d.zero_le]
            gcongr <;> omega
        _ = _ := by ring
  have z_le : z ≤ 2 * W ^ 2 * l := Nat.size_le.2 (max_lt frames_lt X_lt)
  -- The `n`-th powers fit into `W ^ (3 n)`, the numeral and the other powers of `W` into `W ^ 37`.
  have powers_le : (q + 1) * (2 ^ n) ^ 14 ≤ W ^ (3 * n) :=
    calc _ ≤ (R + 1) ^ n * (2 ^ 14) ^ n := by grw [q_lt, pow_right_comm]
      _ = (16 * (R + 1) * 32 * 32) ^ n := by rw [← mul_pow]; ring_nf
      _ ≤ (W * W * W) ^ n := by gcongr
      _ = W ^ (3 * n) := by ring
  calc _ ≤ 2 ^ 48 * (5 * (q + 1) * (2 ^ n) ^ 2) * ((2 ^ n) ^ 3 * W ^ 5 * (t + 1)) ^ 4 *
          (2 * W ^ 2 * l) ^ 3 * 2 := by grw [z_le, X_le]
    _ = (q + 1) * (2 ^ n) ^ 14 * (5 * 2 ^ 52 * W ^ 26) * ((t + 1) ^ 4 * l ^ 3) := by ring
    _ ≤ W ^ (3 * n) * (W ^ 11 * W ^ 26) * ((t + 1) ^ 4 * l ^ 3) := by
        -- The numeral is at most `32 ^ 11`.
        grw [powers_le, show 5 * 2 ^ 52 ≤ 32 ^ 11 by norm_num]
        gcongr
    _ = _ := by ring

end Constant

/-! ### The theorem -/

-- The class `HasSmallInterpolants`, an input of the Witt vanishing theorem, is no restriction:
-- every number field has an instance. It is an argument only so that `ℚ` can use a shorter proof.
variable {K ι φ : Type} [Field K] [NumberField K] [WittVanishing.HasSmallInterpolants K] [Fintype ι]
  [Nonempty ι] [Fintype φ] (S : FormSystem K ι φ) {R : ℕ} {η : ℝ} {x : ι → K}

local notation "n" => Fintype.card ι
local notation "q" => Fintype.card φ
local notation "d" => finrank ℚ K

/-- **Effective subspace theorem.** Let `n ≥ 1` and `d = [K : ℚ]`. Let `S` have at most `R ^ n`
frames, as it does if they are drawn from `R` forms, and let these have affine heights at most `η`.
Let `V = logSize (S.proximity x)`, the sum over `i` of the mean over the places of
`log⁺ (‖x‖_w / |L_{w,i} x|_w)`, be at least `(n + 1 / (t + 1)) h(x)`; this is Schmidt's exponent
`n + ε` with `ε = 1 / (t + 1)`. Let `V` be at least `subspaceThreshold n R d t` times
`1 + η + log |disc K| + ∑ log N v / d`, the sum over the primes of `S`. Then `y ⬝ x = 0` for some
`y ≠ 0` with `h(y) ≤ 4 ^ n (n + 1) ^ 2 (1 + η)`. A form may vanish at `x`; its
proximity is then read as `log⁺ ‖x‖_w` (`proximity`), and the form itself gives a hyperplane. -/
theorem exists_hyperplane (t : ℕ) (card_le : q ≤ R ^ n)
    (height_le : ∀ c i, affineAbsLogHeight (S.frame c i) ≤ η)
    (large : subspaceThreshold n R d t *
      (1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S.places}) ≤
        logSize (S.proximity x))
    (near : (n + 1 / (t + 1)) * absLogHeight x ≤ logSize (S.proximity x)) :
    ∃ y ≠ 0, y ⬝ᵥ x = 0 ∧ absLogHeight y ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η) := by
  -- The box of `x` has log volume `(n - 1) V`, so the members of a Minkowski basis have a mean log
  -- length of about `V / n - V`. The point `x` has log length about `h(x) - V`, which is less.
  let : LinearOrder ι := .lift' _ (Fintype.equivFin ι).injective
  have hη : 0 ≤ η := (affineAbsLogHeight_nonneg _).trans <|
    height_le (S.chart (.infinite (Classical.arbitrary _))) (Classical.arbitrary _)
  have one_le : (1 : ℝ) ≤ n := mod_cast Fintype.card_pos
  have d_pos : 0 < d := finrank_pos
  -- A multiple `Λ` of the size `E` of the data bounds the constants of the box.
  have discr_nonneg := log_abs_discr_nonneg K
  have places_nonneg := truncatedCount_nonneg (S := {v | .finite v ∈ S.places})
  set E := 1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ S.places} with hE
  set Λ := 8 * d * E with hΛ
  have E_le : E ≤ Λ := le_mul_of_one_le_left (by linarith) (mod_cast by omega)
  have data_le : η + logDegreeRootDiscr K ≤ Λ := by
    -- The second term is at most `8 d (1 + log |disc K|)`, and `η ≤ 8 d η`.
    grw [logDegreeRootDiscr_le_mul, hΛ, hE, ← places_nonneg]
    nlinarith [show (1 : ℝ) ≤ d from mod_cast d_pos]
  -- The box `B` has forms of height at most `η` (`forms_le`) and log volume `(n - 1) V`
  -- (`volume_eq`). It holds `x` after dilations `μ` of mean `h(x) - V`, up to the error of the
  -- box (`fits`, `mean_le`).
  obtain ⟨B, μ, forms_le, side_mem, volume_eq, fits, finite, mean_le⟩ :=
    S.exists_box x height_le data_le hη (by linarith)
  set V := logSize (S.proximity x)
  have V_nonneg : 0 ≤ V := large.trans' (by positivity)
  -- As bounds for the log volume and for the heights of the forms take `n V` and `1 + η`.
  have volume_le : logSize B.side ≤ n * V := by linarith [volume_eq]
  have rows_le (f i) : absLogHeight (B.frame f i) ≤ 1 + η := by linarith [forms_le f i]
  have one_le_add : 1 ≤ 1 + η := by linarith
  obtain ⟨Y, length, basis⟩ := B.exists_isMinkowskiBasis side_mem
  -- The gap `γ` fits `n² + 1` times between `n h(x)` and `V`. Choose the margin `1 / X` to match.
  set γ := V / ((n ^ 2 + 1) * (n * (t + 1) + 1)) with hγ
  have room : n * (absLogHeight x - V + n * γ) + γ ≤ -logSize B.side :=
    calc _ ≤ n * (V / (n + 1 / (t + 1)) - V + n * γ) + γ := by
          grw [← (le_div_iff₀' (by positivity)).2 near]
      _ = -((n - 1) * V) := by rw [hγ]; field
      _ = -logSize B.side := by rw [volume_eq]
  set X := 10 * (2 ^ n) ^ 3 * n * (n ^ 2 + 1) * (n * (t + 1) + 1) with hX
  have gap_eq : 10 * (2 ^ n) ^ 3 * (n * V / X) = γ := by
    rw [hγ, hX]
    push_cast
    field
  -- The bound `n V` for the log volume is large enough for this margin.
  set T := heightThreshold (2 ^ n) (q + d) X q with hT
  have threshold : T * ((2 ^ n + 1) ^ 2 * B.error) ≤ n * V :=
    have ratio_le : (2 ^ n + 1) ^ 2 * B.error ≤ T * E := by
      grw [hT, ← errorRatio_le Fintype.card_pos hX]
      simp [AdelicBox.error, hΛ, mul_assoc]
    calc _ ≤ (T ^ 2 : ℕ) * E := by grw [ratio_le, sq, Nat.cast_mul, mul_assoc]
      _ ≤ subspaceThreshold n R d t * E := by
          grw [heightThreshold_sq_le Fintype.card_pos hX card_le]
      _ ≤ n * V := by grw [large, ← one_le, one_mul]
  -- Apply the subspace theorem for the box `B`, with the length `s = h(x) - V` and the gap `γ`.
  have eight_le : 8 ≤ X := eight_le_invMargin Fintype.card_pos hX
  exact B.exists_hyperplane (s := absLogHeight x - V) one_le_add rows_le volume_le basis eight_le
    (large := threshold) (hγ := gap_eq.le) fits finite mean_le room

end FormSystem

end Subspace
