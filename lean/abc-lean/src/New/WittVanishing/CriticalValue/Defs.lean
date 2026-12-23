import Lib.CommAlg.Augmentation
import Lib.NumberField.House.Ball
import Lib.NumberField.Presentation.Separation

/-!
# Critical values of polynomials over `ℤ`

This folder supplies the arithmetic input of the Witt vanishing theorem (steps 6(b) and 8 of the
overview) over a number field `F`; for `F = ℚ` its results are not needed. An integer `x` of `F` is
a *critical value* of order `n` if `x = c(g)` for a polynomial `c` over `ℤ` and an integral point
`g` at which the derivatives of `c` of orders `1` to `n - 1` vanish; for example `-4 √2` is the
value of `T³ - 6 T` at its critical point `√2`. These numbers play the part of the constants,
`dx = 0`, of a function field. The use: a height bound known for small rational integers
(`DigitHeight.SmallIntegers`) passes from the coefficients of `c` to its Taylor coefficients at `g`,
so to `x`, if `c` is small (`FractionHeight.Main`). The main theorem, in `CriticalValue.Main`,
bounds the degree and norm of `c`. Read `Defs`, `SeparatingPolynomial`, `SmallMultiples`,
`ShortRelations`, `Main`.

This file has the definition and two results. *Critical values are local*
(`isCriticalValue_of_forall_sub_mem`): `x` is one if it is congruent to one modulo `v ^ e` for each
prime `v`, where `e ≤ n² δ` and `v ^ δ` is the `v`-part of the different `𝔇`; in particular all
members of `𝔇 ^ n²` are, being congruent to `0`. Idea: subtract from the constant `x` a local
solution with the value `x`; the difference `P` vanishes at `g` and, after a local unit factor and
to order `n`, has coefficients in a high power of `𝔇`. A trace of a multiple of `P` then has
coefficients in `ℤ` and agrees with `P` to order `n`
(`mem_intCoeffsToOrder_of_mem_map_different_pow_sup`). *Small degree*
(`IsCriticalValue.exists_mem_ofDegreeLE`): `c` can be taken of degree `2 n k` in variables in which
every integer is a value of degree `k`. Read by `CriticalValue.Main` and `Atlas.OrderWithModulus`.
The bounds on variables and interpolants (`FewSmallIntegers`, `HasInterpolantIn`) at the end serve
`SeparatingPolynomial`, `SmallMultiples`, `Main` and `Interpolant.Fractions`.

## Glossary

* the point `g`: polynomials have one variable `T_a` for each integer `a` of `F`
  (`IntegerVarPolynomial`), and `g` is `T_a = a`; so an integral point is a choice of variables.
  Evaluation at `g`, over `F` or over `𝓞 F`, is `value`, with kernel `vanishingIdealAt`.
* `ofDegreeLE A S k`: the polynomials over `F` with coefficients from `A` (`ℤ`, `ℚ`, `𝓞 F` or `F`),
  of degree at most `k` in the variables `T_a`, `a ∈ S`.
* interpolant of `x`: a polynomial `P` such that `P - x` vanishes to order `n` at `g` (as in
  `Interpolant.Defs`).
* critical value of order `n` (`IsCriticalValue`): an integer with an interpolant over `ℤ`.
* `E` separates (`SeparatesConjugates`): for embeddings `σ ≠ τ` of `F`, the polynomial `τ E` (`τ`
  acts on the coefficients) vanishes at `σ g`. Example: `T_i + i` over `ℚ(i)`. Then the trace
  `Tr (P E ^ n)`, taken on coefficients, agrees with `P E ^ n` to order `n` at `g`.
* norm (`houseNorm`): `∑ house (c m) ∏ house a ^ m(a)` over the terms `c m T ^ m`; the house
  of a number is the largest absolute value of a conjugate.
* short of level `k` (`IsShort`): of degree at most `k` and norm at most `Y ^ k`, for a large real
  number `Y` that bounds the degree and discriminant of `F` and the houses of the variables;
  in `SeparatingPolynomial`, `Y` is `3`.
* relation of order `n`, in this folder: a polynomial that vanishes to order `n` at `g`.
-/

open NumberField MvPolynomial IsDedekindDomain

noncomputable section

namespace WittVanishing

open IntegerVarPolynomial

variable {F : Type} [Field F] {S : Finset (𝓞 F)} {k m n : ℕ} {x : 𝓞 F}
  {P : MvPolynomial (𝓞 F) (𝓞 F)}

variable (F n) in
/-- The ring of polynomials over `𝓞 F` that agree to order `n` at `g` with a polynomial over `ℤ`,
that is, modulo the `n`-th power of the ideal `vanishingIdealAt` of `g`. Its constants are the
critical values. -/
def intCoeffsToOrder : Subring (MvPolynomial (𝓞 F) (𝓞 F)) :=
  ((Ideal.Quotient.mk (vanishingIdealAt ^ n)).comp (map (algebraMap ℤ F))).range.comap
    ((Ideal.Quotient.mk _).comp (map (algebraMap _ F)))

theorem mem_intCoeffsToOrder : P ∈ intCoeffsToOrder F n ↔
    ∃ c, map (algebraMap ℤ F) c - map (algebraMap _ F) P ∈ vanishingIdealAt ^ n := by
  simp [intCoeffsToOrder, Ideal.Quotient.eq]

theorem X_mem_intCoeffsToOrder : X x ∈ intCoeffsToOrder F n := mem_intCoeffsToOrder.2 ⟨X x, by simp⟩

/-- `x` is a critical value of order `n`: the constant `x` agrees to order `n` at `g` with a
polynomial `c` over `ℤ`. For `n > 0` this says that `c(g) = x` and that the derivatives of `c` of
orders `1` to `n - 1` vanish at `g`. Rational integers are examples, every integer is one for
`n = 1`, and `n = 2` gives the values of polynomials over `ℤ` at their critical points. In `ℤ[√2]`,
for `n = 2`, the number `-4 √2` is the value of `T³ - 6 T` at the critical point `√2`. But `√2` is
not a critical value: these have `dx = 0` in the Kähler differentials of `ℤ[√2]` over `ℤ`, and
`d√2 ≠ 0`. -/
def IsCriticalValue (n : ℕ) (x : 𝓞 F) : Prop := C x ∈ intCoeffsToOrder F n

section

variable (presented : ∀ a : 𝓞 F, ∃ c ∈ ofDegreeLE ℤ S k, value c = a)
include presented

/-- Let every integer of `F` be the value at `g` of a polynomial over `ℤ` of degree at most `k` in
`S`. Then to order `n` at `g` the degree of a polynomial over `ℤ` can be lowered from `2 n k + k` to
`2 n k`. Each order costs `2 k`: a factor `u` of degree `2 k` is `u'` of degree `k` plus `u - u'`,
which vanishes at `g`. -/
theorem ofDegreeLE_add_le_sup_pow (n : ℕ) : ofDegreeLE ℤ S (2 * n * k + k) ≤
    ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
  induction n with
  | zero => simp
  | succ n ih =>
    -- In a product `u v` replace `u` by `u'` to order one, and `v` by `v'` to order `n`.
    rw [show 2 * (n + 1) * k + k = 2 * k + (2 * n * k + k) by ring, ofDegreeLE_add]
    refine Submodule.mul_le.2 fun u hu v hv => ?_
    obtain ⟨a, ha⟩ := exists_coe_eq_value hu
    obtain ⟨u', hu', value_eq⟩ := presented a
    obtain ⟨v', hv', w, hw, eq⟩ := Submodule.mem_sup.1 (ih hv)
    have difference : u - u' ∈ ofDegreeLE ℤ S (2 * k) :=
      sub_mem hu (ofDegreeLE_mono hu')
    have low : u' * v + (u - u') * v' ∈ ofDegreeLE ℤ S (2 * (n + 1) * k) :=
      add_mem (ofDegreeLE_mono (SetLike.mul_mem_graded hu' hv) (by linarith))
        (ofDegreeLE_mono (SetLike.mul_mem_graded difference hv') (by linarith))
    have high : w * (u - u') ∈ vanishingIdealAt ^ (n + 1) :=
      Ideal.mul_mem_mul hw (by simp [value_eq, ha])
    exact Submodule.mem_sup.2 ⟨_, low, _, high, by linear_combination (u - u') * eq⟩

/-- **Small degree.** Let `g` be the point at which each variable `T_a` has the value `a`. Let every
integer of `F` be the value at `g` of a polynomial over `ℤ` of degree at most `k` in the variables
`S`. Then for a critical value `x` of order `n` there is a polynomial `c` over `ℤ` in `S`, of degree
at most `2 n k`, that interpolates `x` to order `n` at `g`. -/
theorem IsCriticalValue.exists_mem_ofDegreeLE (hx : IsCriticalValue n x) :
    ∃ c ∈ ofDegreeLE ℤ S (2 * n * k), c.Interpolates (↑) n x := by
  -- Substitute the given polynomials `T a` for the variables. This preserves values at `g`, so
  -- it does not lower orders of vanishing.
  have lower := ofDegreeLE_add_le_sup_pow presented n
  choose T hT value_T using presented
  obtain ⟨c, hc⟩ := mem_intCoeffsToOrder.1 hx
  have interpolates : (map (algebraMap ℤ F) c).Interpolates (↑) n x := by simpa using! hc
  have near : (aeval T c).Interpolates (↑) n x :=
    aeval_map_algebraMap F T c ▸ interpolates.comp value_T
  -- Lower the degree again after each multiplication by a `T b`.
  have reduced (P : MvPolynomial (𝓞 F) ℤ) :
      aeval T P ∈ ofDegreeLE ℤ S (2 * n * k) ⊔ (vanishingIdealAt ^ n).restrictScalars ℤ := by
    induction P using MvPolynomial.induction_on with
    | C z => exact Submodule.mem_sup_left (aeval_C T z ▸ C_mem_ofDegreeLE z)
    | add P P' hP hP' => simpa using add_mem hP hP'
    | mul_X P b hP =>
      obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 hP
      rw [map_mul, aeval_X, ← eq, add_mul]
      exact add_mem (lower (SetLike.mul_mem_graded hu (hT b)))
        (Submodule.mem_sup_right (Ideal.mul_mem_right _ _ hw))
  obtain ⟨u, hu, w, hw, eq⟩ := Submodule.mem_sup.1 (reduced c)
  exact ⟨u, hu, by simpa [Interpolates, ← eq, sub_right_comm] using! sub_mem near hw⟩

end

/-- A polynomial over `𝓞 F` keeps its order of vanishing at `g` when it is read over `F`. -/
theorem map_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    map (algebraMap _ F) P ∈ vanishingIdealAt ^ n :=
  (map_mem_ker_eval_pow_iff (x := id) RingOfIntegers.coe_injective).2 hP

/-- A constant in `I ^ n` lies in the `n`-th power of the ideal of polynomials with value in `I`. -/
theorem C_mem_comap_pow {I : Ideal (𝓞 F)} (hx : x ∈ I ^ n) :
    C x ∈ I.comap (value (F := F)) ^ n :=
  Ideal.le_comap_pow C n (Ideal.pow_right_mono (fun a => by simp) n hx)

theorem mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow (hP : P ∈ vanishingIdealAt ^ n) :
    P ∈ intCoeffsToOrder F n :=
  mem_intCoeffsToOrder.2 ⟨0, by simpa using map_mem_vanishingIdealAt_pow hP⟩

variable [NumberField F]

/-- Let `n = m + 1` be the order and `𝔇` the different of `F`. If a polynomial `P` over `𝓞 F`
vanishes at `g` and agrees there to order `n` with one with coefficients in `𝔇 ^ i`, where
`n (n - 1) ≤ i + 1`, then it agrees to order `n` with one over `ℤ`. The bound on `i` lets `𝔇 ^ i`
clear all but one of `n (n - 1)` factors from `𝔇⁻¹`; for `n = 2` the exponent `i = 1` suffices. -/
theorem mem_intCoeffsToOrder_of_mem_map_different_pow_sup {i : ℕ} (hi : (m + 1) * m ≤ i + 1)
    (hP : P ∈ (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i).map C ⊔ vanishingIdealAt ^ (m + 1))
    (zero : value P = 0) : P ∈ intCoeffsToOrder F (m + 1) := by
  -- Dual bases give a separating linear form `E` with coefficients in `𝔇⁻¹` and `E(g) = 1`. Then
  -- `R = 1 - (1 - E ^ n) ^ (n - 1)` is `1` to order `n - 1` and a multiple of `E ^ n`, so
  -- `Tr (P R)` agrees with `P` to order `n`. As `R` has degree `n (n - 1)` in `E`, the product
  -- `P R` has coefficients in `𝔇⁻¹`, whose traces are integers.
  -- It is enough to treat a polynomial `P` over `𝔇 ^ i`.
  obtain ⟨P, coeff_mem, ν, hν, rfl⟩ := Submodule.mem_sup.1 hP
  refine add_mem ?_ (mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow hν)
  replace zero : value P = 0 := by simpa using sub_mem zero (Ideal.pow_le_self m.succ_ne_zero hν)
  -- Read `P` as `Q` over `F`. Take the trace of `Q R`, where `R` is a polynomial of degree
  -- `(m + 1) m` in a separating form `E` over the inverse different.
  obtain ⟨E, E_mem, hE, value_eq⟩ := exists_separatesConjugates_mem_coeffsIn_inverseDifferent F
  set I := inverseDifferent ℚ F
  let Q := map (algebraMap _ F) P
  let R := 1 - (1 - E ^ (m + 1)) ^ m
  have near : trace (Q * R) - Q ∈ vanishingIdealAt ^ (m + 1) :=
    hE.trace_hermite_interpolation value_eq (map_mem_vanishingIdealAt_pow (by simpa)) (add_comm m 1)
  -- Both `1` and `E` are in the module `M` of polynomials over the inverse different `I`.
  let M := coeffsIn (𝓞 F) I
  have one_le : 1 ≤ M := by simpa [M] using Submodule.one_le_traceDual_one
  have one_mem (j : ℕ) : 1 ∈ M ^ j := Submodule.one_le.1 (one_le_pow_of_one_le' one_le j)
  have power : (1 - E ^ (m + 1)) ^ m ∈ M ^ ((m + 1) * m) :=
    pow_mul M .. ▸ Submodule.pow_mem_pow _ (sub_mem (one_mem _) (M.pow_mem_pow E_mem _)) m
  have R_mem : R ∈ M ^ (i + 1) := pow_le_pow_right' one_le hi (sub_mem (one_mem _) power)
  -- The factor `Q` clears all but one of these denominators, so the trace of `Q R` is integral.
  have Q_mem : Q ∈ coeffsIn (𝓞 F) ((1 / I) ^ i) := fun a => by
    rw [coeff_map, ← coeSubmodule_differentIdeal (𝓞 ℚ) ℚ]
    exact (Submodule.map_pow _ (Algebra.ofId _ F) _).le
      (Submodule.mem_map_of_mem (mem_map_C_iff.1 coeff_mem a))
  have cleared : (1 / I) ^ i * I ^ (i + 1) ≤ I := by
    grw [pow_succ, ← mul_assoc, ← mul_pow, mul_comm (1 / I), Submodule.mul_one_div_le_one, one_pow,
      one_mul]
  have product : Q * R ∈ coeffsIn (𝓞 F) ((1 / I) ^ i * I ^ (i + 1)) :=
    (coeffsIn_mul ..).ge (Submodule.mul_mem_mul Q_mem (le_coeffsIn_pow R_mem))
  obtain ⟨c, hc⟩ : trace (Q * R) ∈ Set.range (map (algebraMap ℤ F)) :=
    mem_range_map_iff_coeffs_subset.2 fun z hz => by
      obtain ⟨a, -, rfl⟩ := mem_coeffs_iff.1 hz
      exact (mem_inverseDifferent.1 (cleared (product a)) 1).imp fun c hc => by simp_all
  exact mem_intCoeffsToOrder.2 ⟨c, by rwa [hc]⟩

variable (n) in
/-- The exponent `e` such that being a critical value of order `n` has to be tested only modulo
`v ^ e` at the prime `v`. It is `0` if `v` is unramified. If `v` has the exponent `δ > 0` in the
different and `n ≥ 2`, it is `δ (n² - n - 1) + n - 1`, which is `δ + 1` for `n = 2`. -/
def criticalValueExponent (v : HeightOneSpectrum (𝓞 F)) : ℕ :=
  if v.differentExponent ℚ = 0 then 0 else v.differentExponent ℚ * (n * (n - 1) - 1) + (n - 1)

/-- The exponent is at most `n² δ`, where `δ` is the exponent of `v` in the different. -/
theorem criticalValueExponent_le (v : HeightOneSpectrum (𝓞 F)) :
    criticalValueExponent n v ≤ n ^ 2 * v.differentExponent ℚ := by
  rw [criticalValueExponent]
  set δ := v.differentExponent ℚ
  split_ifs with unramified
  · simp
  -- As `δ ≥ 1`, the summand `n - 1` is at most `δ n`; and `n (n - 1) + n = n²`.
  have le_mul : n ≤ δ * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero unramified)
  calc δ * (n * (n - 1) - 1) + (n - 1)
    _ ≤ δ * (n * (n - 1)) + δ * n := by gcongr <;> omega
    _ = n ^ 2 * δ := by cases n <;> grind

/-- The local step, for the order `n = m + 1`. Let `P` vanish at `g` and lie in the `e`-th power of
the ideal of polynomials with value in the prime `v`, where `e` is the `criticalValueExponent` of
`v`. Then there is an `s`, whose value is a unit at `v`, such that `s` and `s P` agree to order `n`
at `g` with polynomials over `ℤ`. -/
theorem exists_mul_mem_intCoeffsToOrder (v : HeightOneSpectrum (𝓞 F))
    (hP : P ∈ v.asIdeal.comap value ^ criticalValueExponent (m + 1) v)
    (zero : value P = 0) : ∃ s ∈ intCoeffsToOrder F (m + 1),
      value s ∉ v.asIdeal ∧ s * P ∈ intCoeffsToOrder F (m + 1) := by
  -- Write `𝔇 = v ^ δ J`. Take for `s` a power of the variable of some `z ∈ J` outside `v`.
  set δ := v.differentExponent ℚ
  obtain ⟨J, split, not_dvd⟩ : ∃ J, differentIdeal (𝓞 ℚ) (𝓞 F) = v.asIdeal ^ δ * J ∧
      ¬ v.asIdeal ∣ J :=
    (FiniteMultiplicity.of_prime_left v.prime differentIdeal_ne_bot).exists_eq_pow_mul_and_not_dvd
  obtain ⟨z, hz, notMem⟩ := IsConcreteLE.not_le_iff_exists.1 (mt Ideal.dvd_iff_le.2 not_dvd)
  let i := (m + 1) * m - 1
  refine ⟨X z ^ (i + m), pow_mem X_mem_intCoeffsToOrder _,
    by simpa using mt (v.isPrime.mem_of_pow_mem _) notMem, ?_⟩
  -- By Taylor's formula, to order `m + 1` the coefficients of `s` lie in `J ^ i`, and those of `P`
  -- in `v ^ (δ i)`. So those of `s P` lie in `𝔇 ^ i`.
  let W (I : Ideal (𝓞 F)) := I.map C ⊔ vanishingIdealAt (F := F) ^ (m + 1)
  have taylor (I : Ideal (𝓞 F)) (j) : I.comap (value (F := F)) ^ (j + m) ≤ W (I ^ j) :=
    Ideal.comap_pow_le_map_sup_ker_pow value I j m
  have s_mem : X z ^ (i + m) ∈ W (J ^ i) := taylor J i (Ideal.pow_mem_pow (by simpa) _)
  have P_mem : P ∈ W (v.asIdeal ^ (δ * i)) := by
    by_cases unramified : δ = 0
    · simp [W, unramified, Ideal.map_top]
    · exact taylor _ _ ((ite_eq_right unramified : criticalValueExponent (m + 1) v = _) ▸ hP)
  have product : W (v.asIdeal ^ (δ * i)) * W (J ^ i) ≤ W (differentIdeal (𝓞 ℚ) (𝓞 F) ^ i) := by
    rw [split, mul_pow, ← pow_mul]
    simp only [W, Ideal.map_mul, Ideal.sup_mul, Ideal.mul_sup, sup_assoc]
    gcongr
    simp [Ideal.mul_le_left, Ideal.mul_le_right]
  exact mem_intCoeffsToOrder_of_mem_map_different_pow_sup (by omega)
    (product (Ideal.mul_mem_mul_rev P_mem s_mem)) (by simp [zero])

/-- The local criterion, tested on polynomials. Let `R` be the ring of polynomials that agree to
order `n` at `g` with one over `ℤ`. Suppose that for each prime `v` the constant `x` is congruent to
a member of `R` modulo the `e`-th power of the ideal of polynomials with value in `v`, where `e` is
the `criticalValueExponent` of `v`. Then `x ∈ R`, that is, `x` is a critical value of order `n`. -/
theorem isCriticalValue_of_locally_intCoeffsToOrder
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ Q ∈ intCoeffsToOrder F n, C x - Q ∈
      v.asIdeal.comap value ^ criticalValueExponent n v) :
    IsCriticalValue n x := by
  obtain _ | m := n
  · simp [IsCriticalValue, mem_intCoeffsToOrder]
  -- The ring `R` takes all values, so membership of `R` can be tested at each prime `v`.
  set R := intCoeffsToOrder F (m + 1)
  let π := value.toRingHom.comp R.subtype
  have onto : Function.Surjective π := fun a => ⟨⟨_, X_mem_intCoeffsToOrder⟩, value_X a⟩
  refine Subring.mem_of_forall_exists_mul_mem onto
    (fun _ => mem_intCoeffsToOrder_of_mem_vanishingIdealAt_pow) fun 𝔭 maximal => ?_
  let v : HeightOneSpectrum (𝓞 F) := ⟨𝔭, maximal.isPrime, NeZero.ne 𝔭⟩
  obtain ⟨Q, hQ, close⟩ := near v
  -- Correct `Q` by some `c ∈ R` in the same power of the prime, so that it has the value `x`.
  set e := criticalValueExponent (m + 1) v
  obtain ⟨c, hc, value_eq⟩ : ∃ c ∈ 𝔭.comap π ^ e, π c = value (C x - Q) := by
    rw [← Ideal.mem_map_iff_of_surjective π onto, Ideal.map_pow, 𝔭.map_comap_of_surjective π onto]
    exact Ideal.le_comap_pow _ e close
  have error : C x - Q - c.1 ∈ 𝔭.comap value ^ e :=
    sub_mem close (Ideal.le_comap_pow R.subtype (K := 𝔭.comap value) e hc)
  obtain ⟨s, hs, unit, mem⟩ :=
    exists_mul_mem_intCoeffsToOrder v error (by rw [map_sub, ← value_eq]; simp [π])
  exact ⟨s, hs, unit, by simpa [← mul_add, sub_sub] using add_mem mem (mul_mem hs (add_mem hQ c.2))⟩

/-- **Critical values are local.** If for each prime `v` the integer `x` is congruent to a critical
value of order `n` modulo `v ^ e`, where `e` is the `criticalValueExponent` of `v`, then `x` is one.
There is no condition at unramified primes. -/
theorem isCriticalValue_of_forall_sub_mem
    (near : ∀ v : HeightOneSpectrum (𝓞 F), ∃ y, IsCriticalValue n y ∧
    x - y ∈ v.asIdeal ^ criticalValueExponent n v) :
    IsCriticalValue n x :=
  isCriticalValue_of_locally_intCoeffsToOrder fun v =>
    have ⟨y, hy, close⟩ := near v
    ⟨C y, hy, by simpa using C_mem_comap_pow close⟩

/-! ### Bounds on variables and interpolants -/

/-- The set `S` consists of at most `k` integers of `F`, all of house at most `Y`. Such sets serve
as the variables of polynomials that are evaluated at `T x = x`. -/
structure FewSmallIntegers (S : Finset (𝓞 F)) (k : ℕ) (Y : ℝ) : Prop where
  card_le : S.card ≤ k
  house_le : ∀ x ∈ S, house (x : F) ≤ Y

namespace FewSmallIntegers

variable {S' : Finset (𝓞 F)} {k' : ℕ} {Y Y' : ℝ} (h : FewSmallIntegers S k Y)
include h

theorem mono (hk : k ≤ k') (hY : Y ≤ Y') : FewSmallIntegers S k' Y' :=
  ⟨h.card_le.trans hk, fun x hx => (h.house_le x hx).trans hY⟩

theorem union [DecidableEq (𝓞 F)] (h' : FewSmallIntegers S' k' Y) :
    FewSmallIntegers (S ∪ S') (k + k') Y :=
  ⟨by grw [Finset.card_union_le, h.card_le, h'.card_le],
    Finset.forall_mem_union.2 ⟨h.house_le, h'.house_le⟩⟩

end FewSmallIntegers

/-- The number `x` agrees to order `n` at `g` with a polynomial over `ℤ` in the variables `S`, of
degree at most `k` and house norm at most `B`. This is `IsCriticalValue` with bounds. -/
def HasInterpolantIn (S : Finset (𝓞 F)) (n k : ℕ) (x : F) (B : ℝ) : Prop :=
  ∃ c ∈ ofDegreeLE ℤ S k, c.Interpolates (↑) n x ∧ houseNorm c ≤ B

end WittVanishing
