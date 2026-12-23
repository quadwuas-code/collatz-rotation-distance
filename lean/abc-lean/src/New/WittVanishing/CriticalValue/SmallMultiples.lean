import Lib.CommAlg.Generators
import Lib.NumberField.Ideal.Generators
import Lib.NumberField.Prime.CoprimeIntegers
import New.WittVanishing.CriticalValue.Defs

/-!
# Residues modulo `a` and multiples of `a` as values at small integers

This is the second step towards small interpolants of critical values (`CriticalValue.Main`). Let
`F` be a number field of degree `d`. Polynomials have one variable `T_x` for each `x ∈ 𝓞 F` and are
evaluated at the point `g`, `T_x = x` (`value`). *Short of level* `k` means degree at most `k` and
norm `∑ house (c m) ∏ house x ^ m(x)` at most `Y ^ k` (`IsShort`, `houseNorm`). Later files
take a polynomial `Γ` over `𝓞 F` whose other conjugates vanish at `g`. For `q ∈ 𝓞 F` the trace
`Tr (q Γ ^ n)` of the coefficients is over `ℤ`, but its value is `a q` with `a = Γ(g) ^ n`. The two
results here remove the factor `a`. They hold for any `a ≠ 0` in `𝓞 F`, if `Y` bounds the degree and
discriminant of `F` and exceeds the house of `a` times a constant of `F` by one;
then every class modulo `a` has a member of house at most `Y`.
* `exists_eq_value_add_mul`: every class modulo `a` is the value of a polynomial over
  `ℤ` of degree `O(log² d)` in `O(log² d)` integers of house at most `Y`. With the traces, every
  integer is such a value (`CriticalValue.Main`).
* `exists_one_mem_smallMultipleSpan`: `1 = ∑ r i • p i` with `r i ∈ ℚ` and `p i` over `ℤ` short of
  level `O(log d)`, of values `a q i` with `q i` of small house; for `a = 1 + i`, `1 = (1 / 2) • 2`.
  Hence `1` is a trace `Tr (q Γ ^ n)`, `q ∈ F`, plus a rational combination of short polynomials
  that vanish at `g` (`ShortRelations`).

Both rest on repeated squaring: monomials in `l` small variables represent the first `2 ^ l` powers
of a class modulo `a`, and stay near those of a given small number (`Approximates`). For the second
take the powers of `1 / H`, `H ∈ ℕ` prime to `a`; Siegel's lemma gives a relation with coefficients
below `H`, and `∑ c i / H ^ i ≠ 0` by the uniqueness of digits.
-/

open NumberField Module Real Finset MvPolynomial

noncomputable section

namespace WittVanishing

open Polynomial in
/-- Uniqueness of digits in base `H > 0`, for differences of digits: if the integers `c i` have
`|c i| < H` and `∑ c i / H ^ i = 0`, then all `c i` are zero. -/
theorem eq_zero_of_sum_mul_inv_pow_eq_zero {H m : ℕ} (pos : 0 < H) {c : Fin m → ℤ}
    (lt : ∀ j, |c j| < H) (eq : ∑ i : Fin m, c i * (H : ℚ)⁻¹ ^ (i : ℕ) = 0) : c = 0 := by
  -- The denominator `H` of the root divides the leading coefficient, which is a digit.
  let P := ofFn m c
  have coeff_lt (i) : |P.coeff i| < H := by
    obtain lt_m | le := lt_or_ge i m <;> simp [P, *]
  have root : P.aeval (H : ℚ)⁻¹ = 0 := by simpa [P, ofFn_eq_sum_monomial] using eq
  have dvd := den_dvd_of_is_root root
  rw [← Int.natAbs_dvd, Rat.isFractionRingDen, Rat.inv_natCast_den_of_pos pos] at dvd
  simpa [P, map_eq_zero_iff _ (injective_ofFn m)] using Int.eq_zero_of_abs_lt_dvd dvd (coeff_lt _)

variable {F : Type} [Field F] [NumberField F] {S S' : Finset (𝓞 F)} {a : 𝓞 F} {Y : ℝ} {j k : ℕ}

namespace IntegerVarPolynomial

/-- The *span of small multiples* of `a` of level `k`: the `ℚ`-span of the polynomials over `ℤ`
in the variables `S` that are short of level `k` and whose value is `a q` for an integer `q` of
house at most `Y ^ k`. The rational coefficients are not bounded, so the span can contain `1`; what
matters is from which level on. For an integer `a ≠ 0` of house at most `Y` the constant polynomial
`N(a)` shows it for the level `d`, and `exists_one_mem_smallMultipleSpan` lowers this to `O(log d)`.
-/
def smallMultipleSpan (S : Finset (𝓞 F)) (Y : ℝ) (a : F) (k : ℕ) :
    Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {p | IsShort ℤ S Y k p ∧ ∃ q : 𝓞 F, value p = a * q ∧ house (q : F) ≤ Y ^ k}

theorem smallMultipleSpan_mono {a : F} (hY : 1 ≤ Y) (hS : S ⊆ S') :
    smallMultipleSpan S Y a k ≤ smallMultipleSpan S' Y a k :=
  Submodule.span_mono fun _ => .imp_left (·.mono hY le_rfl hS)

/-- `P` is a polynomial over `ℤ`, short of level `k`, whose value approximates the class `u` at the
primes of `a` and the number `ξ` at the infinite places, in both cases up to a multiple of `a`, as
in the strong approximation theorem. Levels add in products. For example a natural number
`H ≤ Y ^ k` approximates its own class and itself. -/
structure Approximates (S : Finset (𝓞 F)) (Y : ℝ) (a : 𝓞 F) (k : ℕ) (P : IntegerVarPolynomial F)
    (u : 𝓞 F ⧸ Ideal.span {a}) (ξ : F) : Prop where
  /-- The polynomial is over `ℤ` and short of level `k`. -/
  short : IsShort ℤ S Y k P
  /-- The value is an integer in the class `u`. -/
  congruent : ∃ y : 𝓞 F, value P = y ∧ y = u
  /-- The value is `ξ + a w`, where the houses of `w` and `ξ` add up to at most `Y ^ k`. -/
  near : house ((value P - ξ) / a) + house ξ ≤ Y ^ k

namespace Approximates

variable {P P' : IntegerVarPolynomial F} {u u' : 𝓞 F ⧸ Ideal.span {a}} {ξ ξ' : F}

theorem natCast {H : ℕ} (le : H ≤ Y ^ k) : Approximates S Y a k H H H where
  short := by simpa using isShort_C (F := F) (S := S) (z := (H : ℤ)) (by simpa [house])
  congruent := ⟨H, by simp, by simp⟩
  near := by simpa [house]

theorem one : Approximates S Y a 0 1 1 1 := by simpa using natCast (H := 1) (by simp)

theorem mono (h : Approximates S Y a j P u ξ) (hY : 1 ≤ Y) (hk : j ≤ k) (hS : S ⊆ S') :
    Approximates S' Y a k P u ξ :=
  ⟨h.short.mono hY hk hS, h.congruent, h.near.trans (pow_le_pow_right₀ hY hk)⟩

/-- Products approximate products, and the levels add. -/
theorem mul (h : Approximates S Y a j P u ξ) (h' : Approximates S Y a k P' u' ξ') :
    Approximates S Y a (j + k) (P * P') (u * u') (ξ * ξ') where
  short := h.short.mul h'.short
  congruent := by
    obtain ⟨y, value_eq, rfl⟩ := h.congruent
    obtain ⟨y', value_eq', rfl⟩ := h'.congruent
    exact ⟨y * y', by simp [value_eq, value_eq'], rfl⟩
  near := by
    let w := (value P - ξ) / a
    let w' := (value P' - ξ') / a
    have error_eq : (value (P * P') - ξ * ξ') / a = w * value P' + ξ * w' := by
      rw [map_mul]
      ring
    have nonneg := house_nonneg (K := F)
    calc _ ≤ house w * house (value P') + house ξ * (house w' + house ξ') := by
          grw [error_eq, house_add_le, house_mul_le, house_mul_le, house_mul_le, mul_add, add_assoc]
      _ ≤ (house w + house ξ) * Y ^ k := by
          grw [h'.short.house_value_le, h'.near, add_mul] <;> apply nonneg
      _ ≤ Y ^ (j + k) := by
          have := h'.short.pow_nonneg
          grw [h.near, pow_add]

/-- Two polynomials that approximate the same class and the same number (`Approximates`, levels `j`
and `k`) are congruent modulo the span of small multiples of `a` (`smallMultipleSpan`) of every
level `l` above `j` and `k`. -/
theorem smodEq (h : Approximates S Y a j P u ξ) (h' : Approximates S Y a k P' u ξ) (hY : 2 ≤ Y)
    (ha : a ≠ 0) {l : ℕ} (lt : max j k < l := by omega) :
    P ≡ P' [SMOD smallMultipleSpan S Y a l] := by
  obtain ⟨y, value_eq, rfl⟩ := h.congruent
  obtain ⟨y', value_eq', same⟩ := h'.congruent
  obtain ⟨q, eq⟩ : a ∣ y - y' := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 same.symm)
  replace eq : value P - value P' = a * q := by
    rw [value_eq, value_eq']
    exact_mod_cast eq
  refine SModEq.sub_mem.2 (Submodule.subset_span ⟨h.short.sub hY h'.short, q, by rwa [map_sub], ?_⟩)
  calc house (q : F) = house ((value P - ξ) / a - (value P' - ξ) / a) := by simp [← sub_div, eq, ha]
    _ ≤ Y ^ j + Y ^ k := by
        grw [house_sub_le]
        linarith [h.near, h'.near, house_nonneg ξ]
    _ ≤ Y ^ l := pow_add_pow_le_pow hY lt

end Approximates

end IntegerVarPolynomial

open IntegerVarPolynomial

/-- Polynomials that approximate the powers of `1 / H` are congruent to them. Let `2 ≤ Y`, `a ≠ 0`,
let `0 < H ≤ Y ^ j` have the inverse `u` modulo `a`, and for `i ≤ m` let `p i` approximate `u ^ i`
and `1 / H ^ i` with the level `l`. Then `p m - 1 / H ^ m` is a rational combination of small
multiples of `a` (`smallMultipleSpan`) of each level `k > j + l`. -/
theorem smodEq_inv_pow (hY : 2 ≤ Y) (ha : a ≠ 0) {H l m : ℕ} {u : 𝓞 F ⧸ Ideal.span {a}}
    (inverse : H * u = 1) (pos : 0 < H) (H_le : H ≤ Y ^ j)
    {p : ℕ → IntegerVarPolynomial F}
    (hp : ∀ i ≤ m, Approximates S Y a l (p i) (u ^ i) ((H : F)⁻¹ ^ i)) (lt : j + l < k) :
    p m ≡ (H : ℚ)⁻¹ ^ m • 1 [SMOD smallMultipleSpan S Y a k] := by
  induction m with
  | zero =>
    -- Both `p 0` and `1` approximate `1`.
    have first : Approximates S Y a l (p 0) 1 1 := by simpa using hp
    simpa using first.smodEq .one hY ha (l := k)
  | succ i ih =>
    -- Both `H p (i + 1)` and `p i` approximate the `i`-th powers, so they are congruent.
    have next : Approximates S Y a (j + l) (H * p (i + 1)) (u ^ i) ((H : F)⁻¹ ^ i) := by
      simpa [pow_succ', ← mul_assoc, inverse, pos.ne', -inv_pow] using
        (Approximates.natCast H_le).mul (hp _ le_rfl)
    have step : H * p (i + 1) ≡ (H : ℚ)⁻¹ ^ i • 1 [SMOD smallMultipleSpan S Y a k] :=
      (next.smodEq (hp i i.le_succ) hY ha).trans (ih fun i le => hp i le.step)
    -- Divide by `H`.
    simpa [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, pos.ne', smul_smul, pow_succ'] using
      step.smul (H : ℚ)⁻¹

/-! From here on `a ≠ 0` and `1 + ρ house a ≤ Y`, where `ρ = exp (logDegreeRootDiscr F)` bounds the
covering radius of `𝓞 F`: each point of `F ⊗ ℝ` is within `ρ` of an integer. Then each class modulo
`a` has a member of house at most `Y`, which can serve as a variable. -/

variable (ha : a ≠ 0) (a_le : 1 + exp (logDegreeRootDiscr F) * house (a : F) ≤ Y)
include ha a_le

/-- Let `u` be a class modulo `a`, and let `ξ ∈ F` have house at most `1`. The variable of some
integer `t` of house at most `Y` approximates `u` and `ξ`. -/
theorem exists_approximates_X (u : 𝓞 F ⧸ Ideal.span {a}) {ξ : F} (hξ : house ξ ≤ 1) :
    ∃ t : 𝓞 F, house (t : F) ≤ Y ∧ Approximates {t} Y a 1 (X t) u ξ := by
  -- Take `t = x - q a`, where `x` is in the class `u` and the integer `q` is close to
  -- `(x - ξ) / a`.
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective u
  let ρ := exp (logDegreeRootDiscr F)
  obtain ⟨q, near⟩ : ∃ q : 𝓞 F, house ((x - ξ) / a - q : F) ≤ ρ := by
    simpa [house_le_iff_forall_embedding] using
      exists_integer_norm_sub_le (x := fun σ => σ ((x - ξ) / a : F)) (by simp)
  set w : F := (x - ξ) / a - q
  let t := x - q * a
  have t_eq : t = ξ + w * a := by simp [t, w, sub_mul, ha, ← add_sub_assoc]
  -- Both `t` and the pair `w`, `ξ` are bounded by `1 + ρ house a`.
  have one_le : 1 ≤ house (a : F) :=
    one_le_house_of_isIntegral a.isIntegral_coe (by simpa using ha)
  have t_le : house (t : F) ≤ Y := by
    grw [t_eq, house_add_le, house_mul_le, near, hξ, a_le]
  refine ⟨t, t_le, isShort_X (mem_singleton_self t) t_le, ⟨t, value_X t, by simp [t]⟩, ?_⟩
  calc house ((value (X t) - ξ) / a) + house ξ = house w + house ξ := by simp [t_eq, ha]
    _ ≤ 1 + ρ * house (a : F) := by grw [← one_le, near, hξ, mul_one, add_comm]
    _ ≤ Y ^ 1 := by simpa using a_le

/-- **Repeated squaring.** Let `Y` be large against the house of `a ≠ 0` (`a_le`), let
`u` be a class modulo `a`, and let `ξ ∈ F` have house at most `1`. There is a set `U` of at most `l`
integers of house at most `Y` such that for each `i < 2 ^ l` some polynomial over `ℤ` in `U`, of
degree at most `l` and norm at most `Y ^ l`, has a value in the class `u ^ i` that is `ξ ^ i` plus
`a` times a number of house at most `Y ^ l` (`Approximates`). -/
theorem exists_approximates_pow (u : 𝓞 F ⧸ Ideal.span {a}) {ξ : F} (hξ : house ξ ≤ 1) (l : ℕ) :
    ∃ U : Finset (𝓞 F), FewSmallIntegers U l Y ∧
      ∀ i < 2 ^ l, ∃ p, Approximates U Y a l p (u ^ i) (ξ ^ i) := by
  -- Each step adds a variable `t` for the exponent `2 ^ l`, and doubles the range of exponents.
  classical
  have one_le : 1 ≤ Y := by
    grw [← a_le, ← house_nonneg, mul_zero, add_zero]
  induction l with
  | zero => exact ⟨∅, ⟨le_rfl, by simp⟩, by simpa using ⟨1, Approximates.one⟩⟩
  | succ l ih =>
    obtain ⟨U, hU, powers⟩ := ih
    obtain ⟨t, t_le, ht⟩ := exists_approximates_X ha a_le (u ^ 2 ^ l) (ξ := ξ ^ 2 ^ l)
      ((house_pow ..).trans_le (pow_le_one₀ (house_nonneg _) hξ))
    refine ⟨U ∪ {t}, hU.union ⟨le_rfl, by simpa⟩, fun i hi => ?_⟩
    obtain lt | le := lt_or_ge i (2 ^ l)
    · exact (powers i lt).imp fun p hp => hp.mono one_le l.le_succ subset_union_left
    -- For an exponent `i + 2 ^ l` multiply the polynomial for `i` by the new variable.
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' le
    obtain ⟨p, hp⟩ := powers i (by omega)
    rw [pow_add, pow_add]
    exact ⟨p * X t, (hp.mono one_le le_rfl (by simp)).mul (ht.mono one_le le_rfl (by simp))⟩

/-- **Generation.** Let `[F : ℚ] ≤ 2 ^ l`. There is a set `G` of at most `(l + 2) l` integers of
house at most `Y` such that every integer of `F` is congruent modulo `a` to the value of a
polynomial over `ℤ` of degree at most `(l + 2) l` in the variables `G`. The count is that of `l + 2`
generators of the ring `𝓞 F / a` (`exists_generators_mod_ideal`) with `l` variables for the powers
of each. -/
theorem exists_eq_value_add_mul {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ G : Finset (𝓞 F), FewSmallIntegers G ((l + 2) * l) Y ∧
      ∀ x : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ G ((l + 2) * l), ∃ q : 𝓞 F, x = value c + a * q := by
  -- For each generator `g j` take variables `U j`, and polynomials `p j i` for its powers.
  classical
  obtain ⟨g, generates⟩ :=
    exists_generators_mod_ideal hl (I := .span {a}) (by simpa using ha)
  choose U hU powers using fun j =>
    exists_approximates_pow ha a_le (g j) (ξ := 0) (by simp [house]) l
  choose p hp using fun j (i : Fin (2 ^ l)) => powers j i i.2
  choose y value_eq congruent using fun j i => (hp j i).congruent
  let G := univ.biUnion U
  have hG : FewSmallIntegers G ((l + 2) * l) Y :=
    { card_le := by grw [card_biUnion_le_card_mul _ _ l fun j _ => (hU j).card_le, card_fin]
      house_le x hx := (mem_biUnion.1 hx).elim fun j hj => (hU j).house_le x hj.2 }
  refine ⟨G, hG, fun x => ?_⟩
  -- Modulo `a` write `x` as a combination of products of these powers, and put in the `p j i`.
  obtain ⟨r, hr, near⟩ := generates x
  have degree (j) : (minpoly ℤ (g j)).natDegree ≤ 2 ^ l := by
    grw [minpoly.natDegree_le, RingOfIntegers.rank, hl]
  obtain ⟨z, rfl⟩ :=
    (Submodule.mem_span_range_iff_exists_fun ℤ).1 (Algebra.mem_span_prod_pow degree hr)
  obtain ⟨q, eq⟩ : a ∣ x - ∑ e, z e • ∏ j, y j (e j) := by
    simpa [← Ideal.Quotient.eq_zero_iff_dvd, congruent] using Ideal.Quotient.eq_zero_iff_mem.2 near
  have mem (e : Fin (l + 2) → Fin (2 ^ l)) :
      ∏ j, p j (e j) ∈ ofDegreeLE ℤ G ((l + 2) * l) := by
    simpa using SetLike.prod_mem_graded _ (fun _ => l) _ (F := univ) fun j hj =>
      ofDegreeLE_mono (hp j (e j)).short.mem le_rfl (subset_biUnion_of_mem U hj)
  refine ⟨∑ e, z e • ∏ j, p j (e j), sum_mem fun e _ => zsmul_mem (mem e) _, q, ?_⟩
  simp [value_eq, eq_add_of_sub_eq' eq]

/-- **Small multiples.** Let `Y` be large against `F` and the house of the integer `a ≠ 0`, and let
`2 [F : ℚ] ≤ 2 ^ r` and `3 r + 7 ≤ k`. There is a set `U` of at most `r` integers of house at most
`Y` such that the constant `1` is a rational combination of polynomials over `ℤ` in `U`, of degree
at most `k` and house norm at most `Y ^ k`, whose values are `a` times integers of house at most
`Y ^ k`. `CriticalValue.Main` uses this for the value `a` of `Γ ^ n`, whose multiples are values of
traces. -/
theorem exists_one_mem_smallMultipleSpan (large : BoundsDegreeDiscr F Y) {r : ℕ}
    (hr : 2 * finrank ℚ F ≤ 2 ^ r) (hk : 3 * r + 7 ≤ k) :
    ∃ U : Finset (𝓞 F), FewSmallIntegers U r Y ∧ 1 ∈ smallMultipleSpan U Y a k := by
  -- Take `H > Y ^ (r + 3)` prime to `a`, and `p i`, `i < 2 d`, that are `H⁻¹ ^ i` modulo the span
  -- `N`. Siegel's lemma gives `c ≠ 0` with `|c i| < H` such that `∑ c i • p i` has the value zero.
  -- So `N` contains the constant `∑ c i / H ^ i`, which is not zero by the uniqueness of digits.
  have one_le := large.one_le
  have le_pow : Y ≤ Y ^ (r + 3) := le_self_pow₀ one_le (by omega)
  have mul_log_le : finrank ℚ F * log (house (a : F)) ≤ Y := by
    have nonneg := house_nonneg (a : F)
    grw [log_le_self nonneg]
    nlinarith [a_le, hundred_mul_finrank_le_exp F]
  obtain ⟨H, coprime, lt_H, H_le⟩ : ∃ H : ℕ, IsCoprime (H : 𝓞 F) a ∧
      (H : ℝ) ∈ Set.Ioc (Y ^ (r + 3)) ((Y ^ (r + 3)) ^ 2) :=
    exists_isCoprime_mem_Ioc ha le_rfl (large.hundred_le.trans le_pow) (mul_log_le.trans le_pow)
  rw [← pow_mul] at H_le
  have pos : 0 < H := Nat.cast_pos.1 (lt_H.trans' (by positivity))
  -- Let `p i` approximate the `i`-th powers of the inverses of `H`, modulo `a` and in `F`.
  obtain ⟨u, inverse⟩ : ∃ u : 𝓞 F ⧸ Ideal.span {a}, H * u = 1 := by
    simpa [isCoprime_zero_right, isUnit_iff_exists_inv] using
      coprime.map (Ideal.Quotient.mk (.span {a}))
  have inv_le : house (H : F)⁻¹ ≤ 1 := by
    simp [house_le_iff_forall_embedding, inv_le_one_of_one_le₀, pos.nat_succ_le]
  obtain ⟨U, hU, powers⟩ := exists_approximates_pow ha a_le u inv_le r
  choose! p hp using powers
  refine ⟨U, hU, ?_⟩
  set N := smallMultipleSpan U Y a k
  have short (i : Fin (2 * finrank ℚ F)) : IsShort ℤ U Y r (p i) := (hp i (by omega)).short
  have congruent (i : Fin (2 * finrank ℚ F)) : p i ≡ (H : ℚ)⁻¹ ^ (i : ℕ) • 1 [SMOD N] :=
    smodEq_inv_pow large.two_le ha inverse pos H_le (fun i _ => hp i (by omega)) (by omega)
  -- A short relation `∑ c i • p i` lies in the span, hence so does the constant `∑ c i / H ^ i`.
  obtain ⟨c, c_ne, c_le, value_eq⟩ := exists_value_sum_zsmul_eq_zero large short
  have relation_mem : ∑ i, c i • p i ∈ N := Submodule.subset_span
    ⟨(isShort_sum_zsmul large short c_le).mono one_le, 0, by simpa using value_eq,
      by simpa [house] using by positivity⟩
  let κ := ∑ i : Fin (2 * finrank ℚ F), c i * (H : ℚ)⁻¹ ^ (i : ℕ)
  have constant_mem : κ • 1 ∈ N := SModEq.zero.1 <|
    calc κ • 1 ≡ ∑ i, c i • p i [SMOD N] := by
          simp only [κ, sum_smul, mul_smul, ← Int.cast_smul_eq_zsmul ℚ]
          exact SModEq.sum fun i _ => (congruent i).symm.smul _
      _ ≡ 0 [SMOD N] := SModEq.zero.2 relation_mem
  -- This constant is not zero, because the `c i` are less than `H`.
  have ne_zero : κ ≠ 0 :=
    mt (eq_zero_of_sum_mul_inv_pow_eq_zero pos fun i => mod_cast (c_le i).trans_lt lt_H) c_ne
  exact (N.smul_mem_iff ne_zero).1 constant_mem

end WittVanishing
