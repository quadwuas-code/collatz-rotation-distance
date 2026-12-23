import Lib.Arithmetic.FewPrimes
import Lib.Field.Automorphism.Complex
import Lib.Valuation.AbsoluteValue.Basic
import Lib.NumberField.Approximation.Strong
import Lib.NumberField.Place.ValuationRing

/-!
# Absolute values above a place

This file passes between the primes of a number field `K` and the real absolute values of a field
`Ω` that contains it, such as `ℂ`. An absolute value is `p`-adic (`IsPadic`) if it is nonarchimedean
with `|p| = 1 / p`. It lies over a place of `K` (`AbsoluteValue.LiesOver`) if its restriction to `K`
is equal, and not just equivalent, to the absolute value of that place.

An absolute value above a prime of residue characteristic `p` is `p`-adic (`LiesOver.isPadic`).
Conversely, by Ostrowski's theorem a `p`-adic one lies above such a prime of every number field in
`Ω` (`AbsoluteValue.IsPadic.exists_liesOver`). If `Ω` is algebraically closed, `p`-adic absolute
values of `K` and of `Ω` that agree on a subfield of `K` correspond under an embedding `K → Ω` over
it (`AbsoluteValue.IsPadic.exists_algHom_apply_eq`). These notions are used for `p`-adic estimates
in `Lib.Padic` and `Lib.Theta`, among others.

Reference: Neukirch, Algebraic Number Theory, 1999.
-/

open Module Real IsDedekindDomain

/-! ### `p`-adic absolute values -/

namespace AbsoluteValue

variable {K Ω : Type*} [Field K] [Field Ω] {v w : AbsoluteValue Ω ℝ} {p : ℕ}

/-- An absolute value is nonarchimedean if and only if it is at most `1` on the natural numbers. -/
theorem isNonarchimedean_iff_forall_natCast_le_one : IsNonarchimedean w ↔ ∀ n : ℕ, w n ≤ 1 :=
  let := w.toNormedField
  IsUltrametricDist.isUltrametricDist_iff_isNonarchimedean_norm.symm.trans
    isUltrametricDist_iff_forall_norm_natCast_le_one

/-- The absolute value `w` is `p`-adic: `p` is a prime, and `w` is nonarchimedean with
`w p = 1 / p`. So `w` extends the usual `p`-adic absolute value of `ℚ`. -/
@[mk_iff] structure IsPadic (w : AbsoluteValue Ω ℝ) (p : ℕ) : Prop where
  prime : p.Prime
  isNonarchimedean : IsNonarchimedean w
  /-- The normalisation: `p` has absolute value `1 / p`. -/
  apply_prime : w p = (p : ℝ)⁻¹

/-- If `u` extends `w` along an embedding of fields, then one is `p`-adic if and only if the other
is, since this depends only on the values at the natural numbers. -/
theorem isPadic_iff_of_apply_eq {u : AbsoluteValue K ℝ} {φ : Ω →+* K} (above : ∀ x, u (φ x) = w x) :
    u.IsPadic p ↔ w.IsPadic p := by
  simp [isPadic_iff, isNonarchimedean_iff_forall_natCast_le_one, ← above]

namespace IsPadic

/-- The prime `p` is nonzero in a field with a `p`-adic absolute value. -/
theorem natCast_prime_ne_zero (hw : w.IsPadic p) : (p : Ω) ≠ 0 :=
  w.pos_iff.1 (by simp [hw.apply_prime, hw.prime.pos])

/-- A `p`-adic absolute value of `p` is less than `1`. -/
theorem apply_prime_lt_one (hw : w.IsPadic p) : w p < 1 := by
  rw [hw.apply_prime]
  exact inv_lt_one_of_one_lt₀ (mod_cast hw.prime.one_lt)

theorem isNontrivial (hw : w.IsPadic p) : w.IsNontrivial :=
  ⟨p, hw.natCast_prime_ne_zero, hw.apply_prime_lt_one.ne⟩

/-- A natural number has `p`-adic absolute value `1` if and only if `p` does not divide it. -/
theorem apply_natCast_eq_one_iff (hw : w.IsPadic p) {n : ℕ} : w n = 1 ↔ ¬p ∣ n :=
  NNReal.coe_eq_one.trans <|
    (w.toValuation hw.isNonarchimedean).map_natCast_eq_one_iff hw.prime hw.apply_prime_lt_one

/-- A natural number `n ≠ 0` has `p`-adic absolute value `1 / p ^ k`, where `p ^ k` is the largest
power of `p` in `n`. -/
theorem apply_natCast (hw : w.IsPadic p) {n : ℕ} (ne : n ≠ 0) :
    w n = ((p : ℝ) ^ n.factorization p)⁻¹ := by
  conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n p]
  simp [hw.apply_prime, hw.apply_natCast_eq_one_iff.2 (Nat.not_dvd_ordCompl hw.prime ne),
    -Nat.cast_div]

/-- A field with a `p`-adic absolute value has characteristic zero. -/
theorem charZero (hw : w.IsPadic p) : CharZero Ω := charZero_of_inj_zero fun n zero ↦
  not_not.1 fun ne ↦ by simpa [zero, hw.prime.ne_zero] using (hw.apply_natCast ne).symm

/-- At a `p`-adic absolute value, `|q|⁻¹` is the largest power of `p` in `q`, so at most `q`. -/
theorem inv_apply_natCast_le (hw : w.IsPadic p) (q : ℕ) : (w q)⁻¹ ≤ q := by
  obtain rfl | ne := eq_or_ne q 0
  · simp
  rw [hw.apply_natCast ne, inv_inv]
  exact mod_cast Nat.ordProj_le p ne

/-- The `p`-adic absolute value of a prime other than `p` is `1`. -/
theorem apply_prime_eq_one_of_ne (hw : w.IsPadic p) {q : ℕ} (hq : q.Prime) (ne : p ≠ q) : w q = 1 :=
  hw.apply_natCast_eq_one_iff.2 (mt (Nat.prime_dvd_prime_iff_eq hw.prime hq).1 ne)

/-- For an odd prime `p`, the `p`-adic absolute value of `2` is `1`. -/
theorem apply_two_eq_one_of_ne_two (hw : w.IsPadic p) (odd : p ≠ 2) : w 2 = 1 :=
  hw.apply_prime_eq_one_of_ne Nat.prime_two odd

/-- The restriction of a `p`-adic absolute value along an embedding of fields is `p`-adic. -/
theorem comp (hw : w.IsPadic p) (φ : K →+* Ω) : (w.comp φ.injective).IsPadic p :=
  (isPadic_iff_of_apply_eq fun _ ↦ rfl).1 hw

/-- An embedding of fields with `p`-adic absolute values that maps the unit ball into the unit ball
is an isometry. -/
theorem apply_map_eq {u : AbsoluteValue K ℝ} (hw : w.IsPadic p) (hu : u.IsPadic p) (φ : K →+* Ω)
    (ball : ∀ ⦃x⦄, u x ≤ 1 → w (φ x) ≤ 1) (x : K) : w (φ x) = u x := by
  -- If `u x ≥ 1` then `φ x⁻¹` is integral. So `u` is equivalent to the restriction of `w`.
  have reflects (x) (lt : w (φ x) < 1) : u x < 1 := by
    by_contra! large
    have integral : w (φ x⁻¹) ≤ 1 := ball (by simpa using inv_le_one_of_one_le₀ large)
    simp [inv_le_one₀, u.pos_iff.1 (one_pos.trans_le large), lt.not_ge] at integral
  -- Hence it is a power of it. The exponent is read off at `p`.
  obtain ⟨c, -, power : (fun x ↦ w (φ x) ^ c) = u⟩ :=
    isEquiv_iff_exists_rpow_eq.1 (isEquiv_of_lt_one_imp (hw.comp φ).isNontrivial reflects)
  obtain rfl : c = 1 :=
    (Real.rpow_right_inj (w.pos hw.natCast_prime_ne_zero) hw.apply_prime_lt_one.ne).1 <| by
      simpa [hw.apply_prime, hu.apply_prime] using congrFun power p
  simpa using congrFun power x

/-- **Conjugacy.** Let `K` be algebraic over `E` and `Ω` algebraically closed. If `p`-adic absolute
values of `K` and `Ω` agree on `E`, then one induces the other along an embedding over `E`. -/
theorem exists_algHom_apply_eq (E : Type*) [Field E] [Algebra E K] [Algebra E Ω]
    [Algebra.IsAlgebraic E K] [IsAlgClosed Ω] {u : AbsoluteValue K ℝ} (hu : u.IsPadic p)
    (hv : v.IsPadic p) (agree : ∀ a, u (algebraMap E K a) = v (algebraMap E Ω a)) :
    ∃ φ : K →ₐ[E] Ω, ∀ x, v (φ x) = u x := by
  have := (hu.comp (algebraMap E K)).charZero
  obtain ⟨φ, comap_eq⟩ : ∃ φ : K →ₐ[E] Ω, (v.valuationSubring hv.isNonarchimedean).comap
      (φ : K →+* Ω) = u.valuationSubring hu.isNonarchimedean :=
    ValuationSubring.exists_algHom_comap_eq (by simp [agree])
  exact ⟨φ, hv.apply_map_eq hu φ comap_eq.ge⟩

/-- A `p`-adic absolute value of an algebraically closed field induces each one of a field of
algebraic numbers along some embedding. -/
theorem exists_ringHom_apply_eq [CharZero K] [Algebra.IsAlgebraic ℚ K] [CharZero Ω] [IsAlgClosed Ω]
    {u : AbsoluteValue K ℝ} (hu : u.IsPadic p) (hv : v.IsPadic p) :
    ∃ φ : K →+* Ω, ∀ x, v (φ x) = u x := by
  -- They agree on the natural numbers, so on `ℚ`.
  have agree : u.comp (algebraMap ℚ K).injective = v.comp (algebraMap ℚ Ω).injective :=
    Rat.AbsoluteValue.eq_on_nat_iff_eq.1 fun n ↦ by
      obtain rfl | ne := eq_or_ne n 0
      · simp
      · rw [(hu.comp _).apply_natCast ne, (hv.comp _).apply_natCast ne]
  obtain ⟨φ, eq⟩ := hu.exists_algHom_apply_eq ℚ hv (DFunLike.congr_fun agree)
  exact ⟨φ, eq⟩

end IsPadic

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]

/-! ### Extensions of a place -/

/-- If `v` lies over `u`, the two agree on the smaller field. -/
theorem _root_.AbsoluteValue.LiesOver.apply {F : Type*} [Field F] [Algebra F Ω]
    {v : AbsoluteValue Ω ℝ} {u : AbsoluteValue F ℝ} (h : v.LiesOver u) (x : F) :
    v (algebraMap F Ω x) = u x :=
  congr($h.under_eq x)

/-- If `v` lies over a place of `K`, it lies over the place below it of any subfield `k`. -/
theorem _root_.AbsoluteValue.LiesOver.under {k : Type*} [Field k] [NumberField k] [Algebra k K]
    [Algebra k Ω] [IsScalarTower k K Ω] {w : Place K} {v : AbsoluteValue Ω ℝ}
    (h : v.LiesOver w.abs) : v.LiesOver (w.under k).abs where
  under_eq := AbsoluteValue.ext fun x ↦ by
    simp [IsScalarTower.algebraMap_apply k K Ω, h.apply, Place.abs_algebraMap]

/-- An absolute value lies over at most one place of `K`. -/
theorem _root_.AbsoluteValue.LiesOver.unique {w w' : Place K} {v : AbsoluteValue Ω ℝ}
    (h : v.LiesOver w.abs) (h' : v.LiesOver w'.abs) : w = w' :=
  Place.abs_injective (h.under_eq.symm.trans h'.under_eq)

/-! ### Absolute values above a prime -/

/-- The absolute value of a prime of residue characteristic `p` is `p`-adic. -/
theorem Place.isPadic_abs_finite (l : HeightOneSpectrum (𝓞 K)) :
    (Place.finite l).abs.IsPadic l.p :=
  ⟨l.prime_p, isNonarchimedean_abs_finite l, abs_finite_p l⟩

end NumberField

namespace AbsoluteValue.LiesOver

open NumberField NumberField.Place

variable {K : Type*} [Field K] [NumberField K] {Ω : Type*} [Field Ω] [Algebra K Ω]
  {l : HeightOneSpectrum (𝓞 K)} {v : AbsoluteValue Ω ℝ} (h : v.LiesOver (Place.finite l).abs)
include h

/-- An absolute value of `Ω` whose restriction to `K` is the absolute value of a prime of residue
characteristic `p` is `p`-adic: it is nonarchimedean on all of `Ω`, with value `1 / p` at `p`. -/
theorem isPadic : v.IsPadic l.p :=
  (AbsoluteValue.isPadic_iff_of_apply_eq h.apply).2 (isPadic_abs_finite l)

/-- An absolute value above a prime is nonarchimedean. -/
theorem isNonarchimedean : IsNonarchimedean v := h.isPadic.isNonarchimedean

theorem isNontrivial : v.IsNontrivial := h.isPadic.isNontrivial

/-- Above the prime `l`, an element of `K` has absolute value at most `1` if and only if it is
integral at `l`. -/
theorem apply_le_one_iff_valuation_le_one {x : K} :
    v (algebraMap K Ω x) ≤ 1 ↔ l.valuation K x ≤ 1 := by
  rw [h.apply, abs_finite_le_one_iff]

/-- Above the prime `l`, an element of `K` has absolute value less than `1` if and only if it
vanishes modulo `l`. -/
theorem apply_lt_one_iff_valuation_lt_one {x : K} :
    v (algebraMap K Ω x) < 1 ↔ l.valuation K x < 1 := by
  rw [h.apply, abs_finite_lt_one_iff]

/-- Above the prime `l`, the integers of absolute value less than `1` are the elements of `l`. -/
theorem apply_lt_one_iff_mem {z : 𝓞 K} : v (algebraMap K Ω z) < 1 ↔ z ∈ l.asIdeal :=
  h.apply_lt_one_iff_valuation_lt_one.trans (l.valuation_lt_one_iff_mem z)

/-- The unit ball of an absolute value above the prime `l` meets `K` in the local ring at `l`. -/
theorem comap_valuationSubring :
    (v.valuationSubring h.isNonarchimedean).comap (algebraMap K Ω) = l.valuationRing :=
  ValuationSubring.ext _ _ fun _ ↦ h.apply_le_one_iff_valuation_le_one

end AbsoluteValue.LiesOver

open NumberField in
/-- **Ostrowski's theorem**, nonarchimedean case. A `p`-adic absolute value of `Ω` restricts, on any
number field `k` in `Ω`, to the absolute value of a prime of residue characteristic `p`. -/
theorem AbsoluteValue.IsPadic.exists_liesOver {Ω : Type*} [Field Ω] {v : AbsoluteValue Ω ℝ}
    {p : ℕ} (hv : v.IsPadic p) (k : Type*) [Field k] [NumberField k] [Algebra k Ω] :
    ∃ l : HeightOneSpectrum (𝓞 k), l.p = p ∧ v.LiesOver (Place.finite l).abs := by
  -- The unit ball of `v` does not contain `1 / p`, so it meets `k` in that of a prime `l`.
  have pole : ¬v (algebraMap k Ω (p : k)⁻¹) ≤ 1 := by simp [hv.apply_prime, hv.prime.one_lt]
  obtain ⟨l, ring_eq⟩ :=
    (v.valuationSubring hv.isNonarchimedean).exists_comap_eq_valuationRing pole
  have ball ⦃x⦄ (le : (Place.finite l).abs x ≤ 1) : v (algebraMap k Ω x) ≤ 1 :=
    ring_eq.ge ((Place.abs_finite_le_one_iff l).1 le)
  -- The prime `l` lies over `p`, and the unit ball determines the absolute value.
  have hl := Place.isPadic_abs_finite l
  obtain rfl : l.p = p := by_contra fun ne ↦
    pole (ball (by simp [hl.apply_prime_eq_one_of_ne hv.prime ne]))
  exact ⟨l, rfl, ⟨ext (hv.apply_map_eq hl _ ball)⟩⟩
