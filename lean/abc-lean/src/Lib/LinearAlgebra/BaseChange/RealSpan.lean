import Lib.LinearAlgebra.BaseChange.Basic

/-!
# Real spans of rational subspaces

This file compares a subspace `U` of `ℚ^ι` with its spans in `ℝ^ι` (`U.realSpan`) and in `ℂ^ι`
(`U.complexSpan`). Both are base changes, so the lemmas on `piBaseChange` apply to them as they
stand; some that mention the inclusion of `ℚ` are restated here with casts. A complex vector lies
in the complex span if and only if its real and imaginary parts lie in the real span
(`mem_piBaseChange_iff_re_im_mem_realSpan`), and `U` is dense in its real span
(`realSpan_subset_closure`). Finally, a complex subspace that the real part maps bijectively onto a
real subspace has half its dimension (`two_mul_finrank_eq_of_mem_iff_re`).

Users include `Lib.MixedDomain.Analytic.Holomorphic` and `Lib.MixedDomain.Hodge`.
-/

open Matrix

namespace Submodule

variable {ι κ : Type*} {U : Submodule ℚ (ι → ℚ)}

/-! ### Real and imaginary parts -/

/-- A complex vector lies in the complex span of `U` if and only if its real and imaginary parts lie
in the real span. -/
theorem mem_piBaseChange_iff_re_im_mem_realSpan {z : ι → ℂ} :
    z ∈ U.complexSpan ↔ Complex.re ∘ z ∈ U.realSpan ∧ Complex.im ∘ z ∈ U.realSpan := by
  rw [complexSpan, ← piBaseChange_piBaseChange (F := ℝ)]
  refine ⟨fun hz ↦ ⟨comp_mem_of_mem_piBaseChange hz Complex.reLm,
    comp_mem_of_mem_piBaseChange hz Complex.imLm⟩, fun ⟨re_mem, im_mem⟩ ↦ ?_⟩
  convert add_mem (algebraMap_comp_mem_piBaseChange_iff.2 re_mem)
    (smul_mem _ Complex.I (algebraMap_comp_mem_piBaseChange_iff.2 im_mem))
  ext i
  simp [mul_comm Complex.I]

/-- The real part of a vector in the complex span of `U` lies in the real span. -/
theorem re_comp_mem_realSpan {w : ι → ℂ} (hw : w ∈ U.complexSpan) :
    Complex.re ∘ w ∈ U.realSpan :=
  (mem_piBaseChange_iff_re_im_mem_realSpan.1 hw).1

/-- The real span is the set of real vectors of the complex span. -/
theorem ofReal_mem_piBaseChange_iff {a : ι → ℝ} :
    Complex.ofReal ∘ a ∈ U.complexSpan ↔ a ∈ U.realSpan :=
  ringHom_comp_mem_piBaseChange_iff Complex.ofRealHom

variable (U) in
/-- A rational subspace is dense in its real span. -/
theorem realSpan_subset_closure :
    (U.realSpan : Set (ι → ℝ)) ⊆ closure ((fun a => (↑) ∘ a) '' (U : Set (ι → ℚ))) := by
  -- Approximate the coefficients of a linear combination by rational numbers.
  intro x hx
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun ℝ).1 hx
  refine map_mem_closure (f := fun c : s → ℝ => ∑ v, c v • algebraMap ℚ ℝ ∘ v.1) (by fun_prop)
    (DenseRange.piMap (fun _ => Rat.denseRange_cast) c) ?_
  rintro _ ⟨q, rfl⟩
  exact ⟨∑ v, q v • v.1, U.sum_smul_mem _ fun v _ => hs v.2, funext fun i => by simp⟩

variable [Fintype ι]

/-- A real matrix that preserves the real span preserves the complex span. -/
theorem map_ofReal_mulVec_mem_piBaseChange {A : Matrix ι ι ℝ}
    (stable : ∀ x ∈ U.realSpan, A *ᵥ x ∈ U.realSpan) {z : ι → ℂ} (hz : z ∈ U.complexSpan) :
    A.map Complex.ofReal *ᵥ z ∈ U.complexSpan := by
  rw [complexSpan, ← piBaseChange_piBaseChange (F := ℝ)] at hz ⊢
  exact map_mulVec_mem_piBaseChange stable hz

/-! ### Images and preimages -/

/-- Taking real spans commutes with the image under a rational matrix. -/
theorem realSpan_map (A : Matrix κ ι ℚ) :
    (U.map A.mulVecLin).realSpan = U.realSpan.map (A.map ((↑) : ℚ → ℝ)).mulVecLin :=
  piBaseChange_map ℝ U A

/-- Taking real spans commutes with the preimage under a rational matrix. -/
theorem realSpan_comap [Fintype κ] (A : Matrix κ ι ℚ) (W : Submodule ℚ (κ → ℚ)) :
    (W.comap A.mulVecLin).realSpan = W.realSpan.comap (A.map ((↑) : ℚ → ℝ)).mulVecLin :=
  ext fun _ ↦ mem_piBaseChange_comap_iff

end Submodule

/-! ### Casts of vectors and matrices -/

/-- A real vector space is divisible: multiplication by a positive integer is onto. -/
theorem nsmul_surjective {V : Type*} [AddCommGroup V] [Module ℝ V] (n : ℕ) [NeZero n] :
    Function.Surjective (n • · : V → V) := by
  simpa only [Nat.cast_smul_eq_nsmul] using MulAction.surjective₀ (α := V) (NeZero.ne (n : ℝ))

namespace Matrix

variable {ι κ : Type*}

/-- Casting an integer matrix to `ℚ` and then to `K` is the same as casting it to `K`. -/
theorem map_intCast_map_ratCast {K : Type*} [DivisionRing K] (A : Matrix κ ι ℤ) :
    (A.map ((↑) : ℤ → ℚ)).map ((↑) : ℚ → K) = A.map (↑) := by
  ext
  simp

/-- A homomorphism of fields fixes matrices with rational entries. -/
theorem map_ratCast_map {K L F : Type*} [Field K] [Field L] [FunLike F K L]
    [RingHomClass F K L] (f : F) (A : Matrix κ ι ℚ) : (A.map ((↑) : ℚ → K)).map f = A.map (↑) := by
  ext
  simp

variable [Fintype ι]

/-- A rational matrix acts on rational vectors as its extension to a field does. -/
theorem ratCast_comp_mulVec {K : Type*} [Field K] [CharZero K] (A : Matrix κ ι ℚ) (a : ι → ℚ) :
    ((↑) ∘ (A *ᵥ a) : κ → K) = A.map (↑) *ᵥ ((↑) ∘ a) :=
  funext ((Rat.castHom K).map_mulVec A a)

/-- The inclusion of real matrices into complex matrices preserves products. -/
theorem map_ofReal_mul {μ : Type*} (A : Matrix κ ι ℝ) (B : Matrix ι μ ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
  Matrix.map_mul (f := Complex.ofRealHom)

/-- A real matrix commutes with taking real parts. -/
theorem re_comp_map_ofReal_mulVec (A : Matrix κ ι ℝ) (z : ι → ℂ) :
    Complex.re ∘ (A.map Complex.ofReal).mulVec z = A.mulVec (Complex.re ∘ z) :=
  A.comp_map_mulVec Complex.reLm z

/-- A real matrix commutes with taking imaginary parts. -/
theorem im_comp_map_ofReal_mulVec (A : Matrix κ ι ℝ) (z : ι → ℂ) :
    Complex.im ∘ (A.map Complex.ofReal).mulVec z = A.mulVec (Complex.im ∘ z) :=
  A.comp_map_mulVec Complex.imLm z

/-- A real matrix acts on real vectors as its complexification does. -/
theorem ofReal_comp_mulVec (A : Matrix κ ι ℝ) (v : ι → ℝ) :
    Complex.ofReal ∘ A.mulVec v = (A.map Complex.ofReal).mulVec (Complex.ofReal ∘ v) :=
  funext (Complex.ofRealHom.map_mulVec A v)

/-- An integer matrix acts on real vectors as it does on complex vectors. -/
theorem ofReal_comp_intCast_mulVec (A : Matrix κ ι ℤ) (v : ι → ℝ) :
    Complex.ofReal ∘ (A.map (↑) *ᵥ v) = A.map (↑) *ᵥ Complex.ofReal ∘ v :=
  ofReal_comp_mulVec ..

/-- A rational matrix acts on real vectors as it does on complex vectors. -/
theorem ofReal_comp_ratCast_mulVec (A : Matrix κ ι ℚ) (v : ι → ℝ) :
    Complex.ofReal ∘ (A.map (↑) *ᵥ v) = A.map (↑) *ᵥ Complex.ofReal ∘ v :=
  ofReal_comp_mulVec ..

end Matrix

/-! ### Complex subspaces that are graphs -/

open Complex Module in
/-- Let the complex subspace `E` consist of the vectors `x + i J x`, for `x` in a real subspace `V`.
Then the real dimension of `V` is twice the complex dimension of `E`. An example is the
`-i`-eigenspace of a complex structure `J` on `V`. -/
theorem Submodule.two_mul_finrank_eq_of_mem_iff_re {ι : Type*} {E : Submodule ℂ (ι → ℂ)}
    {V : Submodule ℝ (ι → ℝ)} {J : (ι → ℝ) → ι → ℝ}
    (graph : ∀ z, z ∈ E ↔ re ∘ z ∈ V ∧ im ∘ z = J (re ∘ z)) : 2 * finrank ℂ E = finrank ℝ V := by
  -- The real part is an isomorphism of real vector spaces from `E` to `V`.
  let realPart : E ≃ₗ[ℝ] V :=
    { toFun z := ⟨re ∘ z, ((graph z).1 z.2).1⟩
      invFun x := ⟨fun i ↦ ⟨x.1 i, J x i⟩, (graph _).2 ⟨x.2, rfl⟩⟩
      left_inv z := by simp [← ((graph z).1 z.2).2]
      map_add' _ _ := rfl
      map_smul' c z := by ext; simp }
  rw [← realPart.finrank_eq, ← finrank_real_complex, finrank_mul_finrank]
