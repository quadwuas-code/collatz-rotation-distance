import New.WittVanishing.FractionHeight.Main
import New.WittVanishing.FiltrationLiouville.Main
import New.WittVanishing.FiltrationLiouville.Points

/-!
# Fractions cost their denominators

This file states the result of step 6(b) (Lift) of the overview in the form that step 8 (Witt
vanishing theorem) uses, and checks the hypotheses of the Liouville inequality
`liouville_inequality_filtration` for the points of `Points`; `ModPrimes` applies them. The
height of a reduced fraction `N / t₀ ^ i` with `|N| ≤ t₀ ^ i` is all due to the primes dividing
`t₀`. In the code `X` is the record of constants `W ≪ U ≪ J ≈ W⁴ log t₀` (`JetScales`), while `X β`,
`V β` are small random integers. Let `ξ` be the point of the digits of `t₀ ^ i X β + N V β`
(`linePoint`) and `η` that of the `V β` with weights `κ β` (`weightPoint`), which allows `V β` the
denominator `t₀ ^ κ β`.

Main result (`residualHeight_linePoint_le`): let all weights be at most `maxExponent`, let
`i ≤ κ β`, and let `N` lie in the ring `R` with small interpolants and have
`house N ≤ t₀ ^ i e ^ J`. Then `ht ξ + (J / U²) ‖ξ‖ - b_{t₀}(ξ, η) ≤ (16 r n + 2) J`, for `r` blocks
and `n` digits, with `b_{t₀}` the pairing at `t₀`. As `ξ ⟂ η`, the left side is the residual height.
The error is small against the main term `i log t₀ ≈ (i / W⁴) J`, as the exponents in use go up to
`maxExponent ≫ W⁴` (`JetScales.pow_le`). The base `t₀` itself is kept small, `W⁴ log t₀ ≤ 2 J`,
since interpolation loses a factor `t₀ ^ (3 W⁴)` (`IsCentre.hasInterpolant_div`).
It comes from `FractionHeight.Main`, which writes fractions as values of polynomials over `ℤ` with
vanishing derivatives, such as `2 T - t₀ T²` at `T = 1 / t₀` for `1 / t₀`; the losses cost a further
weight.
The other hypotheses of `liouville_inequality_filtration`:
* `low`, `η_eq`: `hasNegligibleHeight_weightPoint`, `weightPoint_mul`;
* `low'`: `hasNegligibleHeight_linePoint`, for the order at `0`;
* `coprime`, `hw`, `congruent`: `isCoprime_and_normalizedLogAbsNorm_mem` and `defect_linePoint_le`,
  for the numerator `w = t₀ ^ maxExponent + M` of a fraction near one; the congruence plays "`w`
  divides".
-/

open NumberField CatZeroCone MetricLattice RealFiltration Finset
  CatZeroCone.Ultralimit DigitHeight DigitWeight WittJet FiltrationCone ModP FractionHeight
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace WittVanishing.JetScales

open HeightScales Subring

variable {F : Type} [Field F] [NumberField F] {R : Subring (𝓞 F)} {n : ℕ} {C : Type} [Fintype C]
  {X : JetScales R n C} {κ b : WittIndex C n → ℝ≥0} {β : WittIndex C n}

/-! ### Small integers -/

/-- Weights up to `maxExponent` on the pairs are moderate: at most `U`, on at most `U` entries. -/
theorem isModerate_of_le {A : WittIndex C n ⊕ WittIndex C n → DigitWeight n}
    (le : ∀ α, A α ≤ (X.maxExponent : ℝ≥0) • low n n) : X.IsModerate A where
  card_le := X.card_sum_le_W.trans (Nat.le_self_pow (by simp) X.W)
  le α := (le α).trans (smul_mono (X.scales.le_monomial (x := X.maxExponent) (y := X.U)) le_rfl)

theorem isModerate_weight (hb : ∀ β, b β ≤ X.maxExponent) :
    X.IsModerate (rightWeight (σ := WittIndex C n) b) :=
  isModerate_of_le fun α => smul_mono (α.rec (fun _ => zero_le) hb) le_rfl

/-- The points of the small integers have negligible height, for moderate weights. -/
theorem hasNegligibleHeight_smallIntegers {A} (h : X.IsModerate A) :
    HasNegligibleHeight (X.smallIntegers.point A) :=
  hasNegligibleHeight_point h fun α ω =>
    logHouseBall_mono _ X.scales.le_monomial (X.smallIntegers_mem ω α)

/-- The point of weights `κ ≤ maxExponent` on the small integers `V` has negligible height. -/
theorem hasNegligibleHeight_weightPoint (hκ : ∀ β, κ β ≤ X.maxExponent) :
    HasNegligibleHeight (X.weightPoint κ) :=
  hasNegligibleHeight_smallIntegers (isModerate_weight hκ)

theorem weightPoint_mul (t : ℝ≥0) (b : WittIndex C n → ℝ≥0) :
    (X.weightPoint fun β => t * b β) = t • X.weightPoint b := by
  -- Both are points of the small integers, and the weights scale entry by entry.
  rw [weightPoint, weightPoint, ← DigitUniformTuple.point_smul]
  congr 1
  ext1 (_ | _) <;> simp [rightWeight, mul_smul]

/-! ### The points of `t₀ ^ i X + N V` -/

variable [DecidableEq C] {i : ℕ} {N M : 𝓞 F}

/-- The points of `V` are points of the tuple `(t₀ ^ i X + N V, V)`. -/
theorem point_lineTuple : (X.lineTuple i N).point (rightWeight κ) = X.weightPoint κ :=
  DigitUniformTuple.point_congr <| Sum.rec (by simp) fun _ _ => ⟨1, one_ne_zero, by simp⟩

/-- The point of `t₀ ^ i X β + N V β` is orthogonal to the points of `V`. -/
theorem inner_linePoint_weightPoint : ⟪X.linePoint β i N, X.weightPoint κ⟫ = 0 := by
  -- Both are points of the tuple `(t₀ ^ i X + N V, V)`, for weights on different entries.
  rw [← point_lineTuple, linePoint, DigitUniformTuple.inner_point]
  simp [profileInner, logInner]

/-- Weight one on the low digits of `X β` alone is moderate. -/
theorem isModerate_lineWeight : X.IsModerate (lineWeight β) :=
  isModerate_of_le fun _ => by grind [low_le_smul X.one_le_maxExponent, zero_le]

/-- **Fractions cost their denominators.** Let `X β`, `V β` be the small random integers and `N ∈ R`
of house at most `t₀ ^ i e ^ J`. Let `ξ` be the point over `F` that records the lowest digits of
`t₀ ^ i X β + N V β`, as many as the depth of the block `β` (`linePoint`), and `η` the one that
gives the digits of the `V` the weights `κ ≤ maxExponent`, with `i ≤ κ β` (`weightPoint`). Then the
residual height `ht ξ + (J / U²) ‖ξ‖ - (b(ξ, η) - log t₀ ⟪ξ, η⟫)` is at most `(16 r n + 2) J`, for
`r` blocks; here `b(ξ, η)` is the fall in height when the lattice at `t₀` becomes
`∑ t₀ ^ (-a) η_a`. -/
theorem residualHeight_linePoint_le (hκ : ∀ β, κ β ≤ X.maxExponent) (hi : i ≤ κ β)
    (hN : N ∈ R.logHouseBall (i * Real.log X.t₀ + X.J)) :
    residualHeight X.t₀ (X.weightPoint κ) (X.linePoint β i N) ≤
      (16 * (Fintype.card (WittIndex C n) * n) + 2 : ℕ) * X.J := by
  -- The value `Y = t₀ ^ i X β + N V β` is a linear form in `(X, V)` with the coefficients `z`.
  let z := Sum.elim (Pi.single β ((X.t₀ : 𝓞 F) ^ i)) (Pi.single β N)
  let Y := (X.lineTuple i N).restrict (.punit (.inl β))
  have form (ω) : Y ω () = ∑ α, z α * X.smallIntegers ω α :=
    (X.lineTuple_inl ..).trans (by simp [z, Pi.single_apply])
  -- Over `t₀ ^ i` they are fractions `x / t₀ ^ r` with `r ≤ κ' α`, the weight of the entry `α`.
  let κ' : _ ⊕ _ → ℝ≥0 := Sum.elim (fun _ : WittIndex C n => 0) κ
  have fraction (α) : X.IsSmallFraction R X.t₀ (κ' α) (z α / X.t₀ ^ i) := by
    by_cases zero : z α = 0
    · exact ⟨0, by simp, 0, zero_mem_logHouseBall _, by simp [zero]⟩
    obtain rfl | rfl : α = .inl β ∨ α = .inr β := by cases α <;> grind
    · -- At `X β` the fraction is `1 / t₀ ^ 0`.
      exact ⟨0, by simp, 1, one_mem_logHouseBall _ (by simp [X.J_pos.le]),
        by simp [z, X.t₀_ne_zero]⟩
    · -- At `V β` it is `N / t₀ ^ i`.
      exact ⟨i, hi, N, hN, by simp [z]⟩
  -- So the fraction height bound applies to `ξ` and `η`.
  set ξ := X.linePoint β i N
  set η := X.weightPoint κ
  set b := X.divisorPairing X.t₀
  have cost : X.ht ξ - b.pair ξ η ≤
      (1 + 8 * n * Fintype.card (WittIndex C n ⊕ WittIndex C n)) * X.J := by
    rw [show ξ = Y.point fun _ => low n (blockDepth β) from DigitUniformTuple.point_single ..]
    exact X.interpolants.ht_sub_pair_le X.log_mem X.card_sum_le_W _ X.smallIntegers_mem
      (κ_le := Sum.rec (fun _ => zero_le) fun α => (hκ α).trans (mod_cast X.maxExponent_le))
      fraction (hj := ⟨by simp [blockDepth], blockDepth_le β⟩) form
  -- As `ξ` is orthogonal to `η`, the pairing is all excess. The norm term costs one more `J`.
  have excess_eq : b.excess ξ η = b.pair ξ η := by
    simp [BusemannPairing.excess, ξ, η, inner_linePoint_weightPoint]
  have short : X.J / X.U ^ 2 * ‖ξ‖ ≤ X.J := by
    have J_pos := X.J_pos
    grw [show ‖ξ‖ ≤ X.U ^ 2 from DigitUniformTuple.norm_point_le _ isModerate_lineWeight]
    exact X.scales.le_monomial
  rw [residualHeight, excess_eq]
  push_cast [Fintype.card_sum] at cost ⊢
  linear_combination cost + short

/-- The point over `F` that records the low digits of the small integer `X β` has negligible
height. -/
theorem hasNegligibleHeight_linePoint : HasNegligibleHeight (X.linePoint β 0 0) := by
  have same : X.lineTuple 0 0 = X.smallIntegers := by ext ω (_ | _) <;> simp
  rw [linePoint, same]
  exact hasNegligibleHeight_smallIntegers isModerate_lineWeight

/-! ### The numerator of a fraction near one

Let `q = t₀ ^ maxExponent` be the largest denominator, and `w = q + M` with `M` prime to `q` and
`2 house M ≤ q` (`HasDominantDenominator`). -/

section

variable (far : HasDominantDenominator M (X.t₀ ^ X.maxExponent))
include far

omit [DecidableEq C] in
/-- Let `q = t₀ ^ maxExponent`, and let `M` be prime to `q` with `2 house M ≤ q`. Then `w = q + M`,
the numerator of `1 + M / q`, is prime to `t₀`, and its mean log norm `log |N w| / [F : ℚ]` lies
between `log q - 1` and `U J`. -/
theorem isCoprime_and_normalizedLogAbsNorm_mem : IsCoprime (X.t₀ : 𝓞 F) (X.t₀ ^ X.maxExponent + M) ∧
    normalizedLogAbsNorm ((X.t₀ ^ X.maxExponent + M : 𝓞 F) : F) ∈
      Set.Icc (X.maxExponent * Real.log X.t₀ - 1) (X.U * X.J) := by
  have coprime : IsCoprime ((X.t₀ : 𝓞 F) ^ X.maxExponent) (X.t₀ ^ X.maxExponent + M) := by
    simpa using far.isCoprime.symm.mul_add_left_right 1
  have near : normalizedLogAbsNorm ((X.t₀ ^ X.maxExponent + M : 𝓞 F) : F) ∈
      Set.Icc (X.maxExponent * Real.log X.t₀ - 1) (X.maxExponent * Real.log X.t₀ + 1) := by
    simpa [add_comm M] using far.normalizedLogAbsNorm_mem_Icc (0 : Fin 1)
  have le : X.maxExponent * Real.log X.t₀ + 1 ≤ X.U * X.J := by
    grw [X.log_t₀_le]
    exact X.scales.le_monomial
  exact ⟨(IsCoprime.pow_left_iff (mod_cast X.one_le_maxExponent)).1 coprime,
    near.1, near.2.trans le⟩

local notation "q" => X.t₀ ^ X.maxExponent

variable (X β) in
/-- The entries `X β`, `V β` of `smallIntegers` in one block `β`, indexed as the data `(a, G)` of
a polynomial `a + G Ψ` in one variable (`IsSmallSystem`): `X β` is the constant `a`, at the only
exponent of degree below one (`LowExponent`), and `V β` is the multiplier `G`. -/
abbrev linePair : X.DigitUniformTuple (LowExponent Unit X.U 1 ⊕ Unit) :=
  X.smallIntegers.restrict (.sumMap ⟨fun _ => β, Function.injective_of_subsingleton _⟩ (.punit β))

omit [DecidableEq C] in
/-- Let `q = t₀ ^ maxExponent`, and let `M` be prime to `q` with `2 house M ≤ q`. The polynomial
`X β + V β Ψ` in one variable `Z`, with `Ψ = 1 + Z` and the small random integers `X β`, `V β`
(`linePair`), and the centre `M / q` satisfy the hypotheses `IsSmallSystem` for interpolating Taylor
coefficients, in order `j = 1` (values only): `Ψ` has degree at most one, coefficients at most `U`
and the value `(q + M) / q` at the centre, and `log q ≤ W³ J`. -/
theorem isSmallSystem_line :
    IsSmallSystem (j := 1) (fun _ : Unit => M) (fun _ => q) (fun _ : Unit => 1 + .X ()) 1
      (X.linePair β) q fun _ => q + M where
  far _ := far
  exists_base := ⟨1, (), fun _ => one_dvd _, fun _ ne => absurd rfl ne⟩
  log_le _ := by
    grw [Nat.cast_pow, Real.log_pow, X.log_t₀_le]
    exact X.scales.le_monomial
  order_le := X.depth_pos
  card_variable_le := by simpa using X.scales.le_monomial (x := 1) (y := X.L ^ 5)
  card_le := by simpa using mod_cast X.scales.le_monomial (x := 1) (y := X.W)
  abs_le _ e := by
    -- The coefficients are at most `2 ≤ U`.
    grw [← X.scales.le_monomial (x := 2) (y := X.U)]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_one,
      MvPolynomial.coeff_X]
    split_ifs <;> norm_num
  degree_le _ := Nat.cast_le_one.2 <| (MvPolynomial.totalDegree_add ..).trans (by simp)
  weight_le _ := X.scales.le_monomial (x := 1) (y := X.U)
  interpolates _ := by simp [MvPolynomial.Interpolates, add_div, X.t₀_ne_zero]
  mem ω _ := X.smallIntegers_mem ω _

variable (hβ : blockDepth β = 1)
include hβ

omit far in
/-- Let the block `β` have depth one and `t₀ ^ i ≠ 0`. Replace the constant polynomial `X β` of
`linePair` by `t₀ ^ i X β + N V β` (`addConstant`). The digit point of this tuple for the weight one
on the lowest digit of the constant term (`jetWeight` in order one) is `linePoint β i N`. -/
theorem point_addConstant_linePair (ne : (X.t₀ ^ i : 𝓞 F) ≠ 0) :
    ((X.linePair β).addConstant ne fun _ => N).point jetWeight = X.linePoint β i N := by
  -- The only exponent is `o = 0`, and it carries the weight on `1 - |o| = 1` digit.
  let o : LowExponent Unit X.U 1 := ⟨0, by simp⟩
  have weight : jetWeight = Pi.single (.inl o : _ ⊕ Unit) (low n (blockDepth β)) := by
    ext1 (e | _)
    · simp [jetWeight, Subsingleton.elim e o, hβ, o]
    · simp [jetWeight]
  -- So both points weigh a single entry, and this entry is `t₀ ^ i X β + N V β`.
  have constant (ω) := calc (X.linePair β).addConstant ne (fun _ => N) ω (.inl o)
    _ = X.t₀ ^ i * X.linePair β ω (.inl o) + N * X.linePair β ω (.inr ()) := by
        simp [o, DigitUniformTuple.addConstant_inl]
    _ = X.lineTuple i N ω (.inl β) := (X.lineTuple_inl ..).symm
  rw [weight, linePoint, DigitUniformTuple.point_single, DigitUniformTuple.point_single]
  exact congrArg (X.digitPoint _) (funext₂ fun ω _ => constant ω)

/-- **Congruence.** Put `w = q + M`. As `q X + w V ≡ q X` modulo `w`, the points over `F` that
record the lowest digit of `q X β + w V β` and of `X β` (`linePoint`, for a block `β` of depth
one) define nearly the same lattices at the primes of `w`. The measure is the `defect`, by which
the pairing at `w` falls short of `ν (‖x‖² + ‖y‖²) / 2` for the two points `x`, `y` and the mean
log norm `ν` of `w`; it is at most `J / U⁷`. -/
theorem defect_linePoint_le :
    (X.divisorPairing (q + M)).defect (X.linePoint β X.maxExponent (q + M)) (X.linePoint β 0 0) ≤
      X.J / X.U ^ 7 := by
  -- Let `ξ g` be the point of the value of `X β + V β (1 + Z)` at `g / q`. The centre moves from
  -- small integers, where the height is negligible, to `M / q`.
  have system := isSmallSystem_line (β := β) far
  let E := (X.linePair β).jetsAt (fun _ => 1 + .X ()) system.pos
  let ξ (g : 𝓞 F) := (E (Function.update 0 () g)).point jetWeight
  have congruent : (X.divisorPairing (M + (q : ℕ))).defect (ξ M) (ξ (-(q : ℕ))) ≤ X.J / X.U ^ 7 :=
    (system.isInterpolable 0 ()).defect_le fun N hN =>
      system.hasNegligibleHeight_jetsAt fun _ => ⟨N, hN, Function.update_self ..⟩
  -- If `1 + g / q = N / t₀ ^ i`, the value is proportional to `t₀ ^ i X β + N V β`.
  have point {g N : 𝓞 F} {i} (value : 1 + (g / X.t₀ ^ X.maxExponent : F) = N / X.t₀ ^ i) :
      ξ g = X.linePoint β i N := by
    rw [← point_addConstant_linePair hβ (by simp [X.t₀_ne_zero])]
    exact system.point_jetsAt_eq _ (values := by simp [MvPolynomial.Interpolates, ← value])
      (mono := fun e e' _ => by rw [Subsingleton.elim e e'])
  -- At `g = M` this is `q X β + (q + M) V β`, and at `g = -q` it is `X β`.
  have centre : ξ M = X.linePoint β X.maxExponent (q + M) :=
    point (by simp [add_div, X.t₀_ne_zero])
  have node : ξ (-(q : ℕ)) = X.linePoint β 0 0 := point (by simp [X.t₀_ne_zero])
  rwa [centre, node, add_comm M, Nat.cast_pow] at congruent

end

end WittVanishing.JetScales
