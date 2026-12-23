import Lib.CommAlg.IntegralExtension.Ideal
import Lib.CommAlg.Submodule.Pow
import Lib.Valuation.Extension.Basic

/-!
# The valuative criterion for integral dependence

This file turns inequalities at all valuations into equations of integral dependence. Here `K` is a
field and an algebra over a ring `k`. An element `a ∈ K` is valuatively dominated by a family `b`
(`IsValuativelyDominated`) if at every valuation ring that contains the image of `k` some `b j` is
at least as large as `a`.

For `a ≠ 0` this gives an identity `P(b / a) = 1`, where `P` is a polynomial over `k` without
constant term (`exists_aeval_div_eq_one`), because every proper ideal of a subring of `K` lies in
the maximal ideal of a valuation ring. In homogeneous form: a submodule `W` that contains enough of
the `b j` is a reduction of `k a + W` (`exists_isReduction`). This is applied to linear systems and
pluricanonical forms (`Lib.Birational.Effective`).

Reference: Zariski, Samuel, Commutative Algebra II, 1960, Appendix 4, Theorem 1; Huneke, Swanson,
Integral Closure of Ideals, Rings, and Modules, 2006, Proposition 6.8.2.
-/

open MvPolynomial Set Submodule

variable {k K ι : Type*} [CommRing k] [Field K] [Algebra k K]

variable (k) in
/-- `a` is valuatively dominated by the family `b`: at every valuation ring of `K` that contains the
image of `k`, one has `|a| ≤ |b j|` for some `j`. This is integral dependence on the span of `b`,
tested by valuations. For example, `x y` is dominated by `(x ^ 2, y ^ 2)`. The empty family
dominates nothing, not even `a = 0`. -/
def IsValuativelyDominated (a : K) (b : ι → K) : Prop :=
  ∀ O : ValuationSubring K, O.IsOver k → ∃ j, O.valuation a ≤ O.valuation (b j)

namespace IsValuativelyDominated

variable {a : K} {b : ι → K}

/-- If `a ≠ 0` is valuatively dominated by the family `b`, then `P(b / a) = 1` for some polynomial
`P` over `k` without constant term. -/
theorem exists_aeval_div_eq_one (h : IsValuativelyDominated k a b) (ha : a ≠ 0) :
    ∃ P : MvPolynomial ι k, constantCoeff P = 0 ∧ aeval (fun j ↦ b j / a) P = 1 := by
  -- The values of the polynomials without constant term form an ideal `I` of `k[b / a]`. If it were
  -- proper, it would lie in the maximal ideal of some `O`, where `|b j / a| < 1` for all `j`.
  let f : MvPolynomial ι k →+* K := (aeval fun j ↦ b j / a).toRingHom
  let I : Ideal f.range := (RingHom.ker constantCoeff).map f.rangeRestrict
  have top : I = ⊤ := by
    by_contra proper
    obtain ⟨O, le, small⟩ := I.image_subset_nonunits_valuationSubring proper
    obtain ⟨j, dominated⟩ := h O fun c ↦ le ⟨C c, by simp [f]⟩
    have lt : O.valuation (b j / a) < 1 :=
      small ⟨_, Ideal.mem_map_of_mem _ (constantCoeff_X k j), aeval_X ..⟩
    exact dominated.not_gt (by simpa [div_lt_one₀, zero_lt_iff, ha] using lt)
  obtain ⟨P, constant, one : f.rangeRestrict P = 1⟩ :=
    (Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective).1 (top.ge mem_top)
  exact ⟨P, constant, congr($one.1)⟩

/-- **Valuative criterion for reductions.** If `b` dominates `a`, there is a finite set `t` of
indices such that each `k`-submodule `W` that contains the `b j` with `j ∈ t` is a reduction of
`k a + W`. -/
theorem exists_isReduction (h : IsValuativelyDominated k a b) :
    ∃ t : Finset ι, ∀ W : Submodule k K, (∀ j ∈ t, b j ∈ W) → W.IsReduction ((k ∙ a) ⊔ W) := by
  -- Write `1 = P(b / a)`, where `P` has degree `n` and no constant term. So `1 ∈ V (1 + V) ^ n`,
  -- where `V` is the span of the `b j / a` that occur. Multiply this by `a ^ (n + 1)`.
  obtain rfl | ne := eq_or_ne a 0
  · simp [IsReduction.refl]
  obtain ⟨P, constant, one⟩ := h.exists_aeval_div_eq_one ne
  obtain ⟨t, P, rfl⟩ := P.exists_finset_rename
  rw [constantCoeff_rename, constantCoeff_eq] at constant
  let n := P.totalDegree
  let V := span k (range fun j : t ↦ b j / a)
  have one_mem : 1 ∈ V * (1 ⊔ V) ^ n := by
    rw [← one, aeval_rename, ← P.sum_homogeneousComponent, map_sum, Finset.sum_range_succ']
    refine add_mem (sum_mem fun d hd ↦ ?_) (by simp [constant])
    have le : V ^ (d + 1) ≤ V * (1 ⊔ V) ^ n := by
      rw [pow_succ']
      gcongr <;> simp [n, (Finset.mem_range.1 hd).le]
    exact le (mem_span_range_pow_iff.2 ⟨_, P.homogeneousComponent_isHomogeneous _, rfl⟩)
  refine ⟨t, fun W mem ↦ isReduction_sup (n := n) ?_⟩
  have scaled : (k ∙ a) * V ≤ W := by
    simpa [V, span_mul_span, span_le, subset_def, mul_div_cancel₀, ne] using mem
  calc (k ∙ a) ^ (n + 1) ≤ (k ∙ a) ^ (n + 1) * (V * (1 ⊔ V) ^ n) :=
        le_mul_of_one_le_right' (one_le.2 one_mem)
    _ = (k ∙ a) * V * ((k ∙ a) * (1 ⊔ V)) ^ n := by ring
    _ ≤ W * ((k ∙ a) ⊔ W) ^ n := by grw [Submodule.mul_sup, mul_one, scaled]

/-- An element that is dominated by a family of elements of a `k`-algebra `R` is integral over
`R`. -/
theorem isIntegral {R : Type*} [CommRing R] [Algebra k R] [Algebra R K] [IsScalarTower k R K]
    {b : ι → R} (h : IsValuativelyDominated k a fun j ↦ algebraMap R K (b j)) : IsIntegral R a := by
  refine isIntegral_iff_forall_mem_valuationSubring.2 fun O hO ↦ ?_
  obtain ⟨j, le⟩ := h O (.of_tower hO k)
  exact O.mem_of_valuation_le le (hO (b j))

end IsValuativelyDominated

