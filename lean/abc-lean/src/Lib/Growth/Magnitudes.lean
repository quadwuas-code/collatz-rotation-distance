import Lib.Group.AddChar

/-!
# Comparing orders of magnitude

This file decides inequalities between real parameters of very different sizes by comparing
exponents. It serves the many such inequalities in the Witt vanishing theorem (step 8 of the
overview). The parameters are first written as monomials in new variables, the *magnitudes*
(`Magnitudes`), of which only a lower bound is known. For example, let three parameters `Q`, `s`,
`R` satisfy `100 ≤ Q`, `Q ^ 200 ≤ s` and `Q ^ 50 * s ≤ R`. The magnitudes are `x = Q ≥ 100`,
`y = s / Q ^ 200 ≥ 1` and `z = R / (Q ^ 50 * s) ≥ 1`, and then `Q = x`, `s = x ^ 200 * y` and
`R = x ^ 250 * y * z` (`IsMonomial`).

Every sum of products of parameters is bounded by one monomial (`IsBoundedBy`): in a product the
exponents add, and in a sum the larger ones are taken. So `Q ^ 3 * s + s` is at most `1 + 100⁻³`
times the monomial `x ^ 203 * y`. This is at most `R`, because no exponent is larger and the spare
factor `x ^ 47` makes up for the coefficient (`Magnitudes.le_monomial`). Lean finds the monomials
by instance search and compares them by computation. To set the method up, define the magnitudes and
give one instance of `IsMonomial` for each parameter, by `isMonomial_var` or `isMonomial_of_var_eq`;
`New.WittVanishing.Range` has a short example with two variables.
-/

open Finset AddChar

/-- A family of `k` real variables, the `i`-th of which is at least the positive integer `K i`. They
are chosen so that the parameters of an estimate are monomials in them. -/
structure Magnitudes {k : ℕ} (K : Fin k → ℕ+) where
  /-- The values of the variables. -/
  var : Fin k → ℝ
  /-- Each variable is at least its given lower bound. -/
  le_var : ∀ i, (K i : ℝ) ≤ var i

namespace Magnitudes

variable {k : ℕ} {K : Fin k → ℕ+} (𝓜 : Magnitudes K)

/-! ### Monomials in the magnitudes -/

theorem var_pos (i : Fin k) : 0 < 𝓜.var i := (Nat.cast_pos.2 (K i).pos).trans_le (𝓜.le_var i)

/-- The variables are nonzero, so they have Laurent monomials (`AddChar.laurentMonomial`). -/
instance (i : Fin k) : NeZero (𝓜.var i) := ⟨(𝓜.var_pos i).ne'⟩

/-- A bound for the monomial with the exponents `e ≤ 0`, if the variables are at least `K i`: its
value at `K`. For example `Q⁻² ≤ 100⁻²` for `Q ≥ 100`. Exponents below `-99` are replaced by `-99`;
this only weakens the bound, and keeps it cheap to compute. -/
def monomialBound (K : Fin k → ℕ+) (e : Fin k → ℤ) : ℚ :=
  ∏ i, (K i : ℚ) ^ max (e i) (-99)

variable {c c' : ℚ} {e e' : Fin k → ℤ} {x y : ℝ}

theorem monomial_pos (e : Fin k → ℤ) : 0 < laurentMonomial 𝓜.var e :=
  prod_pos (s := univ) fun i _ => zpow_pos (𝓜.var_pos i) _

/-- A monomial without positive exponents is at most its value at the lower bounds `K`, with the
exponents below `-99` replaced by `-99`. -/
theorem monomial_le_monomialBound (nonpos : e ≤ 0) :
    laurentMonomial 𝓜.var e ≤ monomialBound K e := by
  push_cast [laurentMonomial, monomialBound, coe_mk]
  refine prod_le_prod₀ (fun i _ => (zpow_pos (𝓜.var_pos i) _).le) fun i _ => ?_
  calc 𝓜.var i ^ e i ≤ (K i : ℝ) ^ e i := mod_cast
        Real.rpow_le_rpow_of_nonpos (z := e i) (by positivity) (𝓜.le_var i) (mod_cast nonpos i)
    _ ≤ (K i : ℝ) ^ max (e i) (-99) := zpow_le_zpow_right₀ (mod_cast (K i).pos) (le_max_left ..)

/-! ### Finding the monomial of an expression -/

/-- The real number `x` equals `c` times the monomial with the exponents `e`. Instance search finds
`c` and `e` for products, quotients and powers of numerals and of numbers known to be monomials. -/
class IsMonomial (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  eq : x = c * laurentMonomial 𝓜.var e

/-- The absolute value of `x` is at most `c` times the monomial with the exponents `e`. Instance
search finds `c` and `e` for sums, products, quotients and powers of monomials and of numbers known
to be bounded. In a quotient the denominator must be a monomial or have a bounded inverse. -/
class IsBoundedBy (x : ℝ) (c : outParam ℚ) (e : outParam (Fin k → ℤ)) : Prop where
  abs_le : |x| ≤ c * laurentMonomial 𝓜.var e

section IsMonomial

instance : 𝓜.IsMonomial 1 1 0 := ⟨by simp⟩

instance (n : ℕ) [n.AtLeastTwo] : 𝓜.IsMonomial ofNat(n) n 0 := ⟨by simp; rfl⟩

variable [hx : 𝓜.IsMonomial x c e] [hy : 𝓜.IsMonomial y c' e']

instance : 𝓜.IsMonomial (x * y) (c * c') (e + e') :=
  ⟨by rw [hx.eq, hy.eq, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]⟩

instance : 𝓜.IsMonomial x⁻¹ c⁻¹ (-e) := ⟨by rw [hx.eq, Rat.cast_inv, map_neg_eq_inv, mul_inv]⟩

instance : 𝓜.IsMonomial (x / y) (c * c'⁻¹) (e + -e') := div_eq_mul_inv x y ▸ inferInstance

instance (n : ℕ) : 𝓜.IsMonomial (x ^ n) (c ^ n) (n • e) :=
  ⟨by rw [hx.eq, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩

instance (priority := low) : 𝓜.IsBoundedBy x |c| e :=
  ⟨by rw [hx.eq, Rat.cast_abs, abs_mul, abs_of_pos (𝓜.monomial_pos e)]⟩

end IsMonomial

/-- A monomial with a positive coefficient is positive. -/
theorem pos_of_isMonomial [hx : 𝓜.IsMonomial x c e] (coeff_pos : 0 < c := by decide +kernel) :
    0 < x :=
  hx.eq ▸ mul_pos (mod_cast coeff_pos) (𝓜.monomial_pos e)

/-- Each variable is a monomial. -/
theorem isMonomial_var (i : Fin k) : 𝓜.IsMonomial (𝓜.var i) 1 (Pi.single i 1) :=
  ⟨by simp [laurentMonomial, Pi.single_apply]⟩

/-- If the `i`-th variable is `y / x`, and `x` is a monomial, then `y` is that monomial with the
`i`-th exponent raised by one. -/
theorem isMonomial_of_var_eq (i : Fin k) (x : ℝ) [hx : 𝓜.IsMonomial x c e]
    (eq : 𝓜.var i = y / x := by rfl)
    (expands : c = c' ∧ e + Pi.single i 1 = e' := by decide +kernel) : 𝓜.IsMonomial y c' e' := by
  obtain ⟨rfl, rfl⟩ := expands
  have ne : x ≠ 0 := (div_ne_zero_iff.1 (eq ▸ (𝓜.var_pos i).ne')).2
  have := 𝓜.isMonomial_var i
  have product : 𝓜.IsMonomial (x * 𝓜.var i) (c * 1) (e + Pi.single i 1) := inferInstance
  rwa [eq, mul_div_cancel₀ _ ne, mul_one] at product

/-! ### Bounding an expression by a monomial -/

section IsBounded

variable [hx : 𝓜.IsBoundedBy x c e]

/-- The exponents of a bound may be raised from `e` to `e'`, and its coefficient is then multiplied
by `monomialBound K (e - e')`. For example `5 Q ≤ (5 / 100) Q ^ 2` for `Q ≥ 100`. -/
theorem abs_le_of_exponent_le (x : ℝ) [hx : 𝓜.IsBoundedBy x c e] (le : e ≤ e') :
    |x| ≤ c * monomialBound K (e - e') * laurentMonomial 𝓜.var e' := by
  have nonneg : (0 : ℝ) ≤ c :=
    nonneg_of_mul_nonneg_left ((abs_nonneg x).trans hx.abs_le) (𝓜.monomial_pos e)
  have pos := 𝓜.monomial_pos e'
  calc |x| ≤ c * laurentMonomial 𝓜.var e := hx.abs_le
    _ = c * laurentMonomial 𝓜.var (e - e') * laurentMonomial 𝓜.var e' := by
      rw [mul_assoc, ← map_add_eq_mul, sub_add_cancel]
    _ ≤ _ := by grw [𝓜.monomial_le_monomialBound (sub_nonpos.2 le)]

instance : 𝓜.IsBoundedBy |x| c e := ⟨(abs_abs x).trans_le hx.abs_le⟩

instance (n : ℕ) : 𝓜.IsBoundedBy (x ^ n) (c ^ n) (n • e) :=
  ⟨by grw [abs_pow, hx.abs_le, Rat.cast_pow, map_nsmul_eq_pow, mul_pow]⟩

instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x * y) (c * c') (e + e') :=
  ⟨by
    rw [abs_mul, Rat.cast_mul, map_add_eq_mul, mul_mul_mul_comm]
    exact mul_le_mul_of_nonneg hx.abs_le hy.abs_le (abs_nonneg x) ((abs_nonneg y).trans hy.abs_le)⟩

instance [𝓜.IsBoundedBy y⁻¹ c' e'] : 𝓜.IsBoundedBy (x / y) (c * c') (e + e') :=
  div_eq_mul_inv x y ▸ inferInstance

/-- In a sum each exponent is the larger of those of the two terms. For example
`Q ^ 2 + 5 Q ≤ (105 / 100) Q ^ 2` for `Q ≥ 100`. -/
instance [hy : 𝓜.IsBoundedBy y c' e'] : 𝓜.IsBoundedBy (x + y)
    (c * monomialBound K (e - e ⊔ e') + c' * monomialBound K (e' - e ⊔ e')) (e ⊔ e') :=
  ⟨by
    grw [abs_add_le, 𝓜.abs_le_of_exponent_le x (le_sup_left (b := e')),
      𝓜.abs_le_of_exponent_le y (le_sup_right (a := e))]
    simp [add_mul]⟩

/-- If `0 ≤ y ≤ x`, then a monomial that bounds `x` also bounds `y`. In a proof,
`have := 𝓜.boundedBy_of_nonneg_of_le h` makes the inequality `h` known to instance search. -/
theorem boundedBy_of_nonneg_of_le (le : y ≤ x)
    (nonneg : 0 ≤ y := by positivity) : 𝓜.IsBoundedBy y c e :=
  ⟨((abs_of_nonneg nonneg).trans_le le).trans ((le_abs_self x).trans hx.abs_le)⟩

/-- **Comparison of magnitudes.** Let `|x|` be at most `c` times the monomial with the exponents
`e`, and let `y` be `c'` times that with the exponents `e'`. Then `x ≤ y` if `e ≤ e'` and the spare
factor makes up for the coefficient: `c * monomialBound K (e - e') ≤ c'`. -/
theorem le_monomial [hy : 𝓜.IsMonomial y c' e']
    (le : (∀ i, e i ≤ e' i) ∧ c * monomialBound K (e - e') ≤ c' := by decide +kernel) :
    x ≤ y := by
  grw [le_abs_self x, 𝓜.abs_le_of_exponent_le x le.1, hy.eq]
  exact mul_le_mul_of_nonneg_right (mod_cast le.2) (𝓜.monomial_pos e').le

end IsBounded

end Magnitudes
