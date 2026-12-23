import Lib.Height.Absolute
import Lib.NumberField.Presentation.Bezoutian
import New.WittVanishing.CriticalValue.SeparatingPolynomial
import New.WittVanishing.CriticalValue.ShortRelations

/-!
# Small interpolants of critical values

This is the main file of the folder, the arithmetic input to step 6(b) of the overview (the fraction
height bound) for `F ≠ ℚ`. Let `F` be a number field of degree `d`, with a variable `T x` for each
`x ∈ 𝓞 F`, and let `g` be the point `T x = x`. An *interpolant* of `x ∈ 𝓞 F` is a polynomial `P`
such that `P - x` vanishes to order `n` at `g` (`Interpolates`), and `x` is a critical value of
order `n > 0` if it has one over `ℤ` (`IsCriticalValue`). Main result
(`exists_small_interpolant_of_isCriticalValue`): for `r ≥ 1000 n + log d`, in at most `r³` fixed
integers of bounded house every critical value `x` has an interpolant over `ℤ` of degree at most
`r⁴` and `houseNorm` (an `ℓ¹` norm weighted by houses) at most `3 ^ r³ house x` plus a term free of
`x`. The discriminant enters only that term, which is negligible for large `x`, and the bound for
the houses of the fixed integers; the factor on `house x` is an error in the height bound
(`HeightScales.SmallInterpolants`) and is free of it.

Proof: `SeparatingPolynomial` gives an interpolant `p` over `ℚ` of small norm, and `Defs` one `c₀`
over `ℤ` of small degree and unknown norm. The difference `p - c₀` is close in norm to a polynomial
`q` over `ℤ` that vanishes to order `n` (`ShortRelations`), and `c₀ + q` is the interpolant
(`exists_int_interpolant_near_rat_interpolant`). Both `c₀` and `q` need the variables
of `SmallMultiples` and a short `Γ` whose other conjugates vanish at `g`, with coefficients in `𝓞 F`
so that traces are over `ℤ`: the Bezoutian (`exists_bezoutian`). For `F = ℚ(θ)`, `θ` an integer with
minimal polynomial `f`, and one variable it is `f(T) / (T - θ)`. Read by `Interpolant.Subrings`.
-/

open NumberField Module Real Finset MvPolynomial WittVanishing.IntegerVarPolynomial

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

/-- **Rounding from `ℚ` to `ℤ`.** An interpolant over `ℚ` at the point `g` (`Interpolates`) of a
critical value `x` of order `n > 0` (an integer with some interpolant over `ℤ`) is close to one
over `ℤ`, in a few more variables that do not depend on `x`. Let `Y` bound the degree and
discriminant of `F` (`BoundsDegreeDiscr`) and the houses in `S₀`, a set of at most `i` integers.
Let `Γ` be nonzero at `g` while its other conjugates vanish there, and let `Γ ^ n`
be a polynomial over `𝓞 F` in `S₀`, of degree at most `j` and norm at most `Y ^ j`. Let
`[F : ℚ] ≤ 2 ^ l`; let `k` exceed `j` by two or more and exceed the number `i + (l + 3)²` of
variables, and let `K ≥ 8 n k`. Then some `S` of at most `k` integers of house at
most `Y ^ k` serves all interpolants `p` in `S₀` of degree at most `k`: there is one over `ℤ` in
`S`, of degree at most `K` and within `Y ^ (2 k K)` of `p` in the house norm. -/
theorem exists_int_interpolant_near_rat_interpolant {S₀ : Finset (𝓞 F)} {Y : ℝ}
    {Γ : IntegerVarPolynomial F} {i j k K l : ℕ} (large : BoundsDegreeDiscr F Y)
    (hS₀ : FewSmallIntegers S₀ i Y)
    (Γ_short : IsShort (𝓞 F) S₀ Y j (Γ ^ n)) (separates : SeparatesConjugates Γ)
    (value_ne : value Γ ≠ 0) (hn : 0 < n) (hl : finrank ℚ F ≤ 2 ^ l) (level_lt : j + 1 < k)
    (card_lt : i + (l + 3) ^ 2 < k) (le_K : 8 * n * k ≤ K) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S k (Y ^ k) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      ∀ p ∈ ofDegreeLE ℚ S₀ k, p.Interpolates (↑) n x →
        ∃ c ∈ ofDegreeLE ℤ S K, c.Interpolates (↑) n x ∧ houseNorm (p - c) ≤ (Y ^ k) ^ (2 * K) := by
  -- The value `a` of `Γ ^ n` is nonzero and of small house.
  classical
  obtain ⟨a, value_eq⟩ : ∃ a : 𝓞 F, a = value (Γ ^ n) := exists_coe_eq_value Γ_short.mem
  have one_le := large.one_le
  have le_pow : Y ≤ Y ^ k := le_self_pow₀ one_le level_lt.ne_bot
  have large' : BoundsDegreeDiscr F (Y ^ k) := large.mono le_pow
  have ha : a ≠ 0 := fun zero => pow_ne_zero n value_ne (by simpa [zero] using value_eq.symm)
  have a_le : 1 + exp (logDegreeRootDiscr F) * house (a : F) ≤ Y ^ k := by
    grw [value_eq, Γ_short.house_value_le, large.field_le, ← pow_succ']
    simpa using pow_add_pow_le_pow large.two_le (j := 0) (k := j + 1) (by omega)
  -- Add variables `G` that generate `𝓞 F` modulo `a`, and variables `U` in which `1` is a rational
  -- combination of short polynomials whose values are small multiples of `a`.
  obtain ⟨G_level, U_level⟩ : (l + 2) * l ≤ k ∧ 3 * (l + 1) + 7 ≤ k := by grind
  obtain ⟨G, hG : FewSmallIntegers G ((l + 2) * l) (Y ^ k),
      generates : ∀ y : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ G ((l + 2) * l), ∃ q : 𝓞 F, y = value c + a * q⟩ :=
    exists_eq_value_add_mul ha a_le hl
  obtain ⟨U, hU : FewSmallIntegers U (l + 1) (Y ^ k),
      small : 1 ∈ smallMultipleSpan U (Y ^ k) a k⟩ :=
    exists_one_mem_smallMultipleSpan ha a_le large' (by omega) U_level
  rw [value_eq] at generates small
  let S := S₀ ∪ G ∪ U
  obtain ⟨S₀_subset, G_subset⟩ : S₀ ⊆ S ∧ G ⊆ S := union_subset_iff.1 subset_union_left
  have card_le : i + (l + 2) * l + (l + 1) ≤ k := by linarith
  have few : FewSmallIntegers S k (Y ^ k) :=
    (((hS₀.mono le_rfl le_pow).union hG).union hU).mono card_le le_rfl
  -- In `S` everything has the level `k`.
  have short : IsShort (𝓞 F) S (Y ^ k) k (Γ ^ n) := Γ_short.mono one_le (by omega) S₀_subset le_pow
  have one_mem : 1 ∈ smallMultipleSpan S (Y ^ k) (value (Γ ^ n)) k :=
    smallMultipleSpan_mono large'.one_le subset_union_right small
  have values (y : 𝓞 F) : ∃ c ∈ ofDegreeLE ℤ S k, value c = y := by
    -- Write `y = c(g) + a q`. The trace of `q Γ ^ n` is a polynomial over `ℤ` with the value `a q`.
    obtain ⟨c, hc, q, y_eq⟩ := generates y
    refine ⟨c + trace (q • Γ ^ n), add_mem (ofDegreeLE_mono hc G_level G_subset)
      (trace_mem_ofDegreeLE_int (Submodule.smul_mem _ q short.mem)), ?_⟩
    rw [map_add, separates.value_trace_smul_pow hn, y_eq]
  refine ⟨S, few, fun x hx p hp p_near => ?_⟩
  -- So `x` has an interpolant `c` over `ℤ` of small degree, and `p - c` is a combination of short
  -- relations. Round it to an integral relation `q`.
  obtain ⟨c, hc, c_near⟩ : ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c.Interpolates (↑) n x :=
    hx.exists_mem_ofDegreeLE values
  have sub_vanishes : p - c ∈ vanishingIdealAt ^ n := by simpa using! sub_mem p_near c_near
  have degree_le : p - c ∈ ofDegreeLE ℚ S (2 * n * k) :=
    sub_mem (ofDegreeLE_mono hp (by nlinarith) S₀_subset) (mem_ofDegreeLE_of_tower ℚ hc)
  have relation : p - c ∈ shortRelationSpan S (Y ^ k) n K :=
    have level_le : 2 * (2 * n * k) + n * (2 * k + 2) ≤ K := by nlinarith [level_lt.pos]
    shortRelationSpan_mono large'.one_le le_rfl level_le <|
      mem_shortRelationSpan_of_one_mem_smallMultipleSpan large' few.house_le separates short hn
        one_mem sub_vanishes degree_le
  obtain ⟨q, hq, vanishes, q_near⟩ : ∃ q ∈ ofDegreeLE ℤ S K,
      q ∈ vanishingIdealAt ^ n ∧ houseNorm (p - c - q) ≤ (#S + 1) ^ K * (Y ^ k) ^ K :=
    exists_near_of_mem_shortRelationSpan (by positivity) relation
  -- The error is at most `(Y ^ k) ^ (2 K)`, as `#S + 1 ≤ k + 1 ≤ Y ^ k`.
  exact ⟨c + q, add_mem (ofDegreeLE_mono hc (by linarith)) hq,
    by simpa [Interpolates, add_sub_right_comm] using add_mem c_near vanishes,
    by grw [← sub_sub, q_near, few.card_le, large.add_one_le_pow k, two_mul, pow_add]⟩

/-- **Small interpolants of critical values.** There is a set `S` of at most `r³` integers, of house
at most `e ^ y`, with this property. If the integer `x` agrees to order `n > 0` at `g` with some
polynomial over `ℤ` (`IsCriticalValue`), it agrees with one in the variables `S`, of degree at most
`r⁴` and `houseNorm` at most `3 ^ r³ house x + e ^ y`; so a large `x` loses only a factor free of
the discriminant. Here `log d ≤ r` for the degree `d` of `F`, `1000 n ≤ r` and
`2 r⁹ (8 (1 + log d) + log |disc F| / d) ≤ y`; the factor `1000` absorbs all numerals. -/
theorem exists_small_interpolant_of_isCriticalValue (hn : 0 < n) {r : ℕ} {y : ℝ}
    (hr : log (finrank ℚ F) ≤ r) (le_r : 1000 * n ≤ r)
    (hy : 2 * r ^ 9 * logDegreeRootDiscr F ≤ y) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (r ^ 3) (exp y) ∧ ∀ x : 𝓞 F, IsCriticalValue n x →
      HasInterpolantIn S n (r ^ 4) x (3 ^ r ^ 3 * house (x : F) + exp y) := by
  -- In the variables `S₀` polynomials have rational approximations of small norm (`frame`). To
  -- order two they prescribe value and gradient at `g`, so Siegel's lemma gives `#S₀` short
  -- equations of `g` over `ℤ` with nonzero Jacobian; their Bezoutian is `Γ`. All steps use the
  -- number `2 r` of bits of the degree.
  let X := exp (logDegreeRootDiscr F)
  have h : BoundsDegreeDiscr F X := ⟨le_rfl⟩
  have le_pow : finrank ℚ F ≤ 2 ^ (2 * r) :=
    mod_cast (le_exp_of_log_le hr).trans (Real.exp_le_two_pow (by simp))
  have le_sq : 1000 * r ≤ r ^ 2 := by nlinarith
  have le_cube : 1000 * n * r ^ 2 ≤ r ^ 3 := by grw [le_r, ← pow_succ']
  obtain ⟨S₀, few₀, frame⟩ := h.exists_finset_rat_approx_houseNorm_le le_pow
  have card₀ : #S₀ ≤ 2 * (2 * r) := few₀.card_le
  have large : BoundsDegreeDiscr F (X ^ r ^ 2) := h.mono (le_self_pow₀ h.one_le (by omega))
  have hS₀ : FewSmallIntegers S₀ (2 * (2 * r)) (X ^ r ^ 2) :=
    few₀.mono le_rfl (pow_le_pow_right₀ h.one_le (by omega))
  have rational (P) (hP : P ∈ ofDegreeLE F S₀ 1) :
      ∃ p ∈ ofDegreeLE ℚ S₀ (37 * r), p - P ∈ vanishingIdealAt ^ 2 :=
    (frame (by omega) P hP).imp fun _ => .imp_right And.left
  obtain ⟨Γ, Γ_short, separates, value_ne⟩ := exists_bezoutian large hS₀.house_le rational
  -- The level of `Γ ^ n` and the number of variables are below `k = r³`.
  have level_lt : n * (#S₀ * (3 * (37 * r) + 4 + #S₀)) + 1 < r ^ 3 :=
    calc _ ≤ n * (4 * r * (116 * r)) + 1 := by gcongr <;> omega
      _ < r ^ 3 := by linarith [Nat.mul_pos hn (show 0 < r ^ 2 by omega)]
  have few : 2 * (2 * r) + (2 * r + 3) ^ 2 < r ^ 3 := by nlinarith
  have degree_le : 8 * n * r ^ 3 ≤ r ^ 4 := by grw [show 8 * n ≤ r by omega, ← pow_succ']
  obtain ⟨S, hS, rounding⟩ := exists_int_interpolant_near_rat_interpolant large hS₀
    (Γ_short.pow n) separates value_ne hn le_pow level_lt few degree_le
  -- The error of rounding is `X ^ (2 r⁹) ≤ e ^ y`, and it exceeds the houses in `S`.
  have error_le : ((X ^ r ^ 2) ^ r ^ 3) ^ (2 * r ^ 4) ≤ exp y := by
    simp only [X, ← exp_nat_mul, exp_le_exp]
    push_cast
    linarith
  refine ⟨S, hS.mono le_rfl ?_, fun x hx => ?_⟩
  · exact (le_self_pow₀ (one_le_pow₀ large.one_le) (by simp; omega)).trans error_le
  -- Round the interpolant `p` over `ℚ` that `frame` gives.
  have frame_le : (n + 1) ^ 2 * (2 * (2 * r) + 2) ≤ r ^ 3 :=
    calc _ ≤ 2 * n * r * (5 * r) := by grw [sq]; gcongr <;> omega
      _ ≤ r ^ 3 := by linarith
  obtain ⟨p, hp, p_near, p_le⟩ := frame frame_le (C x) (C_mem_ofDegreeLE (x : F))
  obtain ⟨c, hc, c_near, close⟩ := rounding x hx p hp p_near
  exact ⟨c, hc, c_near,
    by grw [le_map_add_map_sub' houseNorm c p, p_le, close, error_le, houseNorm_C]⟩

end WittVanishing
