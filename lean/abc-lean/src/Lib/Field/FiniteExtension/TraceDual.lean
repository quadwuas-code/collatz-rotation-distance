import Lib.Field.Adjoin

/-!
# The trace dual basis

This file gives an identity for the dual of a basis under the trace form. Let `L` be a number field
with basis `b` over `ℚ`; the dual basis `b^∨` (`Module.Basis.traceDual`) is defined by
`Tr (bᵢ bⱼ^∨) = δᵢⱼ`. For embeddings `σ` and `τ` of `L` in an algebraically closed field,
`∑ σ (bᵢ) τ (bᵢ^∨)` is `1` if `σ = τ` and `0` otherwise (`sum_apply_mul_apply_traceDual`): the trace
is the sum over the embeddings, so the conjugates of `b` and of `b^∨` form inverse matrices. This is
used for the different (`Lib.NumberField.Discriminant.Different`), for adelic duality
(`Lib.NumberField.Adelic.Duality`) and for scalar extension of Hermitian data
(`Lib.Hermitian.Datum.Extension`).
-/

/-- For two embeddings `σ` and `τ` of a number field in an algebraically closed field, the sum
`∑ σ (bᵢ) τ (bᵢ^∨)` is `1` if `σ = τ` and `0` otherwise. Here `b^∨` is the dual basis for the trace
form. -/
theorem Module.Basis.sum_apply_mul_apply_traceDual {L Ω ι : Type*} [Field L] [NumberField L]
    [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [DecidableEq (L →+* Ω)] [Fintype ι] [DecidableEq ι]
    (b : Basis ι ℚ L) (σ τ : L →+* Ω) :
    ∑ i, σ (b i) * τ (b.traceDual i) = if σ = τ then 1 else 0 := by
  classical
  let A : Matrix ι (L →ₐ[ℚ] Ω) Ω := .of fun i τ ↦ τ (b.traceDual i)
  let B : Matrix (L →ₐ[ℚ] Ω) ι Ω := .of fun σ i ↦ σ (b i)
  have traces : A * B = 1 := Matrix.ext fun i j ↦ by
    simp [A, B, Matrix.mul_apply, ← map_mul, ← trace_eq_sum_embeddings, b.trace_traceDual_mul,
      Matrix.one_apply, eq_comm]
  have square : Fintype.card ι = Fintype.card (L →ₐ[ℚ] Ω) := by
    rw [AlgHom.card, finrank_eq_card_basis b]
  have inverse : B * A = 1 := (Matrix.mul_eq_one_comm_of_card_eq _ _ _ square).1 traces
  simpa [A, B, Matrix.mul_apply, Matrix.one_apply, DFunLike.ext_iff] using
    congr($inverse σ.toRatAlgHom τ.toRatAlgHom)
