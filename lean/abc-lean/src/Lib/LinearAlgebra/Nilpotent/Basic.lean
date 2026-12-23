import Lib.Field.Automorphism.Complex
import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Rank.Basic

/-!
# Nilpotent matrices

This file gives a criterion for a square matrix `f` over a field of characteristic zero to be
nilpotent: its products with the polynomials in `f` have trace zero
(`Matrix.isNilpotent_of_trace_mul_eq_zero`). Over a ring without zero divisors, a nilpotent `n × n`
matrix has characteristic polynomial `X ^ n` (`Matrix.charpoly_eq_X_pow_of_isNilpotent`), so its
`n`-th power is zero.

These facts are used for gradings and representations of Lie algebras, in `Lib.Lie`.

Reference: Jacobson, Rational methods in the theory of Lie algebras, Ann. of Math. 36, 1935, p. 877;
cf. Jacobson, Lie Algebras, 1962.
-/

/-! ## The trace criterion -/

namespace Matrix

open Polynomial

variable {K ι : Type*} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] {f : Matrix ι ι K}

/-- In characteristic zero, a matrix `f` is nilpotent if `f g` has trace zero for every polynomial
`g` in `f`; equivalently, if all positive powers of `f` have trace zero. -/
theorem isNilpotent_of_trace_mul_eq_zero (zero : ∀ g ∈ Algebra.adjoin K {f}, (f * g).trace = 0) :
    IsNilpotent f := by
  -- The ring `A = K[f]` is Artinian, so the ideals `f ^ k A` become stationary, and
  -- `f ^ (2 k + 1) y = f ^ k` for some `k` and `y`.
  let A := Algebra.adjoin K {f}
  let x : A := ⟨f, Algebra.self_mem_adjoin_singleton K f⟩
  have : IsArtinianRing A := .of_finite K A
  obtain ⟨k, stationary⟩ := IsArtinian.range_smul_pow_stabilizes A x
  obtain ⟨y, fixes⟩ : ∃ y, x ^ k * (x ^ (k + 1) * y) = x ^ k := by
    simpa [-Subtype.exists, ← mul_assoc, ← pow_add] using
      (stationary (k + (k + 1)) le_self_add).le ⟨1, rfl⟩
  -- Then `e = f ^ (k + 1) y` fixes `f ^ k` and is an idempotent of trace zero. So it vanishes.
  let e := x ^ (k + 1) * y
  have idempotent : IsIdempotentElem e := show e * e = e by linear_combination x * y * fixes
  have trace_eq : e.1.trace = 0 := by simpa [e, pow_succ', mul_assoc] using zero _ (x ^ k * y).2
  have vanishes : e.1 = 0 := toLinAlgEquiv'.map_eq_zero_iff.1 <|
    LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero
      ((idempotent.map A.val).map toLinAlgEquiv') ((trace_toLin'_eq _).trans trace_eq)
  have power : f ^ k * e.1 = f ^ k := congr($(fixes).1)
  exact ⟨k, by rw [← power, vanishes, mul_zero]⟩

/-! ## Nilpotent matrices over a ring without zero divisors -/

variable {R : Type*} [CommRing R] [NoZeroDivisors R] {M : Matrix ι ι R}

/-- A nilpotent `n × n` matrix has characteristic polynomial `X ^ n`: the difference is a nilpotent
polynomial. -/
theorem charpoly_eq_X_pow_of_isNilpotent (hM : IsNilpotent M) :
    M.charpoly = X ^ Fintype.card ι :=
  sub_eq_zero.1 (isNilpotent_charpoly_sub_pow_of_isNilpotent hM).eq_zero

/-- A unipotent matrix has determinant one. -/
theorem det_one_add_of_isNilpotent (hM : IsNilpotent M) : (1 + M).det = 1 := by
  simpa [eval_charpoly] using congr(eval 1 $(charpoly_eq_X_pow_of_isNilpotent hM.neg))

/-- A nilpotent `n × n` matrix `M` satisfies `M ^ k = 0` for all `k ≥ n`. -/
theorem pow_eq_zero_of_isNilpotent_of_card_le (hM : IsNilpotent M) {k : ℕ}
    (le : Fintype.card ι ≤ k) :
    M ^ k = 0 :=
  pow_eq_zero_of_le le (by simpa [charpoly_eq_X_pow_of_isNilpotent hM] using M.aeval_self_charpoly)

end Matrix
