import Mathlib

/-!
# Reductions and the integral closure of an ideal

Let `I` and `J` be ideals of a commutative ring, or more generally submodules of a commutative
algebra. Then `J` is a *reduction* of `I` if `J ≤ I` and `I ^ (n + 1) = J I ^ n` for some `n`. The
*integral closure* `J̄` of an ideal is defined here as the sum of all ideals of which `J` is a
reduction. In a Noetherian ring it consists of the elements `x` with an equation
`x ^ d + a₁ x ^ (d - 1) + ⋯ + a_d = 0`, `a_i ∈ J ^ i`; this is not needed here.

Main result (Northcott–Rees, `isReduction_integralClosure`): in a Noetherian ring `J` is a reduction
of `J̄`, since a reduction of two ideals is a reduction of their sum. So the powers of `J̄` lie in
those of `J`, with a bounded loss of exponents (`eventually_integralClosure_pow_le`). Used in the
valuative criteria (`Lib.Valuation.IntegralClosure.Domination`) and in
`New.WittVanishing.OneDenominator.Negligible`.

Reference: Huneke, Swanson, Integral Closure of Ideals, Rings, and Modules, 2006, §1.2, Cor. 1.2.5;
Northcott, Rees, 1954.
-/

namespace Submodule

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {I I' J : Submodule R A}

/-- `J` is a reduction of `I` (Northcott–Rees): `J ≤ I` and `I ^ (n + 1) = J I ^ n` for some `n`. -/
def IsReduction (J I : Submodule R A) : Prop := J ≤ I ∧ ∃ n : ℕ, I ^ (n + 1) = J * I ^ n

/-- A submodule is a reduction of itself. -/
theorem IsReduction.refl : J.IsReduction J := ⟨le_rfl, 0, by simp⟩

/-- If `J` is a reduction of `I`, there is an `r` with `I ^ (l + r) = J ^ l I ^ r` for all `l`. -/
theorem IsReduction.exists_pow_add_eq (h : J.IsReduction I) :
    ∃ r : ℕ, ∀ l : ℕ, I ^ (l + r) = J ^ l * I ^ r := by
  -- Move the factors `I` past `I ^ r` one at a time; each becomes `J`.
  obtain ⟨-, r, eq⟩ := h
  have step : I ^ r * I = J * I ^ r := (pow_succ I r).symm.trans eq
  exact ⟨r, fun l ↦ by rw [add_comm, pow_add, (SemiconjBy.pow_right step l).eq]⟩

/-- A reduction of a reduction is a reduction. -/
theorem IsReduction.trans (h : J.IsReduction I) (h' : I.IsReduction I') : J.IsReduction I' := by
  obtain ⟨le, n, eq⟩ := h
  obtain ⟨r, power⟩ := h'.exists_pow_add_eq
  exact ⟨le.trans h'.1, n + r, by rw [add_right_comm, power, power, eq, mul_assoc]⟩

/-- If `I ^ (n + 1) ≤ J (I + J) ^ n`, then `J` is a reduction of `I + J`. -/
theorem isReduction_sup {n : ℕ} (le : I ^ (n + 1) ≤ J * (I ⊔ J) ^ n) : J.IsReduction (I ⊔ J) := by
  -- A product of members of `I` and `J` has all factors from `I` or has a factor from `J`.
  set S := I ⊔ J
  have binomial (m : ℕ) : S ^ (m + 1) = I ^ (m + 1) ⊔ J * S ^ m := by
    induction m with
    | zero => simp [S]
    | succ m ih =>
      calc S ^ (m + 2) = I * (I ^ (m + 1) ⊔ J * S ^ m) ⊔ J * S ^ (m + 1) := by
            rw [← ih, ← sup_mul, ← pow_succ']
        _ = I ^ (m + 2) ⊔ J * ((I ⊔ S) * S ^ m) := by
          simp only [← add_eq_sup]
          ring
        _ = _ := by rw [sup_left_idem, ← pow_succ']
  exact ⟨le_sup_right, n, (binomial n).trans (sup_eq_right.2 le)⟩

/-- If `J` is a reduction of two submodules, then it is a reduction of their sum. -/
theorem IsReduction.sup (h : J.IsReduction I) (h' : J.IsReduction I') :
    J.IsReduction (I ⊔ I') := by
  obtain ⟨-, n, eq⟩ := h
  have le : I ^ (n + 1) ≤ I' * (I ⊔ I') ^ n := by grw [eq, h'.1, ← le_sup_left]
  exact h'.trans (isReduction_sup le)

end Submodule

namespace Ideal

variable {R : Type*} [CommRing R] {I J : Ideal R}

variable (J) in
/-- The integral closure `J̄` of an ideal `J`: the sum of all ideals of which `J` is a reduction.
For example, `u v` lies in the integral closure of `J = (u ^ 2, v ^ 2)`, as
`I = (u ^ 2, u v, v ^ 2)` satisfies `I ^ 2 = J I`. In a ring that is not Noetherian this can be
larger than the usual integral closure. -/
def integralClosure : Ideal R := sSup {I | J.IsReduction I}

/-- If `J` is a reduction of `I`, then `I` lies in the integral closure of `J`. -/
theorem le_integralClosure_of_isReduction (h : J.IsReduction I) : I ≤ J.integralClosure :=
  le_sSup h

/-- An ideal is contained in its integral closure. -/
theorem le_integralClosure : J ≤ J.integralClosure := le_integralClosure_of_isReduction .refl

/-- **Northcott–Rees.** An ideal of a Noetherian ring is a reduction of its integral closure, which
is therefore the largest ideal of which it is a reduction. -/
theorem isReduction_integralClosure [IsNoetherianRing R] : J.IsReduction J.integralClosure :=
  -- In a Noetherian ring the sum of a set of ideals is the sum of finitely many of them.
  WellFoundedGT.isSupClosedCompact inferInstance {I | J.IsReduction I} ⟨J, .refl⟩
    fun _ h _ h' ↦ h.sup h'

variable (J) in
/-- **From integral dependence to powers.** In a Noetherian ring the powers of `J̄` lie in those of
`J` with a bounded loss of exponents: for all large `r` we have `J̄ ^ (l + r) ≤ J ^ l` for all
`l`. -/
theorem eventually_integralClosure_pow_le [IsNoetherianRing R] :
    ∀ᶠ r in .atTop, ∀ l : ℕ, J.integralClosure ^ (l + r) ≤ J ^ l := by
  obtain ⟨r, power⟩ := J.isReduction_integralClosure.exists_pow_add_eq
  filter_upwards [Filter.eventually_ge_atTop r] with r' le l
  calc _ ≤ J.integralClosure ^ (l + r) := pow_le_pow_right (by lia)
    _ ≤ J ^ l := (power l).trans_le mul_le_left

end Ideal
