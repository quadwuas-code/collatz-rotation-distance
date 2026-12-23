import Mathlib

/-!
# Standard nodes on the projective line

This file defines four standard families of nodes, that is, of distinct marked points of `A ∪ {∞}`
(`OnePoint A`) for a commutative ring `A`; for a field this is the projective line. They are the
triple `0, 1, ∞` (`zeroOneInfty`) and, in characteristic zero, the harmonic quadruple `0, 1, -1, ∞`
(`fourMarkedPoints`), the fourth roots of unity (`fourthRoots`, which lie in `A`) and the points
`∞, -1, …, -N` (`negMarkedPoints`).

The fourth roots depend on a chosen `I` with `I ^ 2 = -1`. The other families are compatible with
ring homomorphisms between rings over which they are defined. In particular `0, 1, ∞` remain
distinct modulo every prime (`map_zeroOneInfty`). The families are the marked points of parabolic
bundles in `New.ModP.SpectralMeasure` and `New.Zeta.HeightUpperBound`.
-/

open OnePoint

namespace ParabolicBundle

variable (A : Type) [CommRing A]

/-- The three distinct points `0, 1, ∞` of the projective line over a nontrivial ring, in this
order. -/
def zeroOneInfty [Nontrivial A] : Fin 3 ↪ OnePoint A :=
  ⟨![(0 : A), (1 : A), ∞], by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all⟩

theorem coe_zeroOneInfty [Nontrivial A] :
    ⇑(zeroOneInfty A) = ![((0 : A) : OnePoint A), (1 : A), ∞] := rfl

variable {A}

theorem map_zeroOneInfty [Nontrivial A] {B : Type} [CommRing B] [Nontrivial B] (f : A →+* B)
    (v : Fin 3) : (zeroOneInfty A v).map f = zeroOneInfty B v := by
  fin_cases v <;> simp [coe_zeroOneInfty]

variable [CharZero A]

/-- The integers `0, 1, -1`, which form a harmonic quadruple with `∞`. -/
abbrev harmonicNode : Fin 3 → ℤ := ![0, 1, -1]

variable (A) in
/-- The four distinct points `0, 1, -1, ∞` of the projective line over a ring of characteristic
zero. The index `none` stands for `∞`. -/
def fourMarkedPoints : Option (Fin 3) ↪ OnePoint A :=
  .optionMap ⟨fun i => harmonicNode i, Int.cast_injective.comp (by decide)⟩

theorem fourMarkedPoints_apply (v) :
    fourMarkedPoints A v = v.elim ∞ fun i => ↑(harmonicNode i : A) := by
  cases v <;> rfl

theorem map_fourMarkedPoints {B : Type} [CommRing B] [CharZero B] (f : A →+* B) (v) :
    (fourMarkedPoints A v).map f = fourMarkedPoints B v := by
  cases v <;> simp [fourMarkedPoints_apply]

/-- A square root of `-1` is none of the points `0, 1, -1, ∞`. -/
theorem coe_notMem_range_fourMarkedPoints {I : A} (sq_eq : I ^ 2 = -1) :
    (I : OnePoint A) ∉ Set.range (fourMarkedPoints A) := by
  rintro ⟨v, eq⟩
  fin_cases v <;> cases eq <;> norm_num at sq_eq

section FourthRoots

variable {I : A} (sq_eq : I ^ 2 = -1)

/-- The fourth roots of unity `-1, -I, I` and, at `none`, `1`. -/
def fourthRoots : Option (Fin 3) ↪ A :=
  ⟨(·.elim 1 ![-1, -I, I]), fun v w => by fin_cases v <;> fin_cases w <;> simp <;> grind⟩

theorem fourthRoots_apply (v) : fourthRoots sq_eq v = v.elim 1 ![-1, -I, I] := rfl

theorem fourthRoots_pow_four (v) : fourthRoots sq_eq v ^ 4 = 1 := by
  fin_cases v <;> simp [fourthRoots_apply] <;> grind

end FourthRoots

/-- The Möbius map `w ↦ I (1 + w) / (1 - w)` takes the fourth roots of unity `-1, -I, I, 1` to
`0, 1, -1, ∞`, and `0` to `I`. -/
theorem exists_smul_fourthRoots {K : Type} [Field K] [CharZero K] [DecidableEq K] {I : K}
    (sq_eq : I ^ 2 = -1) : ∃ γ : GL (Fin 2) K,
      (∀ v, γ • (fourthRoots sq_eq v : OnePoint K) = fourMarkedPoints K v) ∧
        γ • ((0 : K) : OnePoint K) = I := by
  let γ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![I, I; -1, 1] (by simp; grind)
  have action (w : K) : γ • OnePoint.some w = if w = 1 then ∞ else ↑(I * (1 + w) / (1 - w)) := by
    simp [γ, smul_some_eq_ite, neg_add_eq_zero, mul_add, sub_eq_add_neg, add_comm]
  refine ⟨γ, fun v => ?_, by simp [action]⟩
  -- Evaluate at the four roots, with `I (1 - I) = 1 + I` and `I (1 + I) = -(1 - I)`.
  fin_cases v <;> simp [fourthRoots_apply, fourMarkedPoints_apply, action] <;> grind

variable (A) in
/-- The `N + 1` distinct points `∞, -1, …, -N` of the projective line over a ring of characteristic
zero, indexed by `none` and by `i < N` for `-(i + 1)`. -/
def negMarkedPoints (N : ℕ) : Option (Fin N) ↪ OnePoint A :=
  .optionMap ⟨fun i => -((i : ℕ) + 1), fun _ _ => by simp [Fin.ext_iff]⟩

theorem negMarkedPoints_apply {N : ℕ} (v) :
    negMarkedPoints A N v = v.elim ∞ fun i => ↑(-((i : ℕ) + 1) : A) := by
  cases v <;> rfl

theorem map_negMarkedPoints {B : Type} [CommRing B] [CharZero B] (f : A →+* B) {N : ℕ} (v) :
    (negMarkedPoints A N v).map f = negMarkedPoints B N v := by
  cases v <;> simp [negMarkedPoints_apply]

end ParabolicBundle
