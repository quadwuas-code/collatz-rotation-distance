import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Roots, coefficients and values of a polynomial over a normed field

This file compares the roots of a polynomial `p = ∑ cᵢ Xⁱ` of degree `n` over a normed field `K`
with its coefficients and its values. If `|cₙ| ≥ 1`, a root `a` satisfies `|a| ≤ ∑ |cᵢ|`, a weak
form of Cauchy's bound, stated for the image of a polynomial under a homomorphism to `K`
(`norm_le_sum_norm_coeff`); so the values of an integral element are bounded by those of finitely
many elements of the base ring (`RingHom.IsIntegralElem.exists_norm_le`). If `p` is monic and
complex, `a` satisfies `|a| ≤ 2 |cⱼ| ^ (1 / (n - j))` for some `j < n`
(`Monic.exists_norm_pow_le_of_isRoot`). This is Fujiwara's bound with `c₀` in place of `c₀ / 2`, and
it follows from Cauchy's bound after scaling the root to `2`.

If `K` is algebraically closed, `|p(x)|` is `|cₙ|` times the product of the distances from `x` to
the roots. So a monic `p` with `|p(x)| < εⁿ` has a root at distance less than `ε` from `x`
(`Monic.exists_isRoot_norm_sub_lt`). The bounds are used over both archimedean and nonarchimedean
fields.

Reference: Cauchy, Mémoire sur la résolution des équations numériques et sur la théorie de
l'élimination, 1829; Fujiwara, Über die obere Schranke des absoluten Betrages der Wurzeln einer
algebraischen Gleichung, 1916.
-/

open Finset

namespace Polynomial

variable {K : Type*} [NormedField K] {p : K[X]} {a x : K} {ε : ℝ}

/-! ### The coefficients bound the roots -/

/-- **A weak form of Cauchy's bound.** Let `χ` map the coefficients of `q` to `K`, and let `a` be a
root of the image. If the image of the leading coefficient has norm at least `1`, then `a` has norm
at most the sum of the norms of the images of all the coefficients. -/
theorem norm_le_sum_norm_coeff {A : Type*} [CommRing A] {q : A[X]} (χ : A →+* K)
    (one_le : 1 ≤ ‖χ q.leadingCoeff‖) (root : q.eval₂ χ a = 0) :
    ‖a‖ ≤ ∑ i ∈ range (q.natDegree + 1), ‖χ (q.coeff i)‖ := by
  have ne : χ q.leadingCoeff ≠ 0 := norm_pos_iff.1 (one_pos.trans_le one_le)
  -- The image has the same degree `n`, so `|a| < max |cᵢ| / |cₙ| + 1` with the maximum over
  -- `i < n`.
  have cauchy : ‖a‖₊ < (range q.natDegree).sup (‖χ <| q.coeff ·‖₊) / ‖χ q.leadingCoeff‖₊ + 1 := by
    have leading := leadingCoeff_map_of_leadingCoeff_ne_zero χ ne
    simpa [cauchyBound, natDegree_map_of_leadingCoeff_ne_zero χ ne, leading] using
      IsRoot.norm_lt_cauchyBound (leadingCoeff_ne_zero.1 (leading.trans_ne ne))
        ((eval_map ..).trans root)
  -- Bound the maximum by the sum, and use `1 ≤ |cₙ|` in both terms.
  replace one_le : 1 ≤ ‖χ q.leadingCoeff‖₊ := one_le
  grw [div_le_self zero_le one_le, Finset.sup_le fun _ ↦ single_le_sum_of_canonicallyOrdered,
    one_le] at cauchy
  simpa [sum_range_succ, ← NNReal.coe_le_coe] using cauchy.le

variable (K) in
/-- **A form of Cauchy's bound** for an element `b` that is integral over `A`: its values under the
homomorphisms to `K` are bounded by those of finitely many elements of `A` (in the proof, the
coefficients of a monic equation). -/
theorem _root_.RingHom.IsIntegralElem.exists_norm_le {A B : Type*} [CommRing A] [CommRing B]
    {f : A →+* B} {b : B} (hb : f.IsIntegralElem b) : ∃ (n : ℕ) (c : ℕ → A),
      ∀ χ : B →+* K, ‖χ b‖ ≤ ∑ i ∈ range n, ‖χ (f (c i))‖ := by
  obtain ⟨P, monic, root⟩ := hb
  refine ⟨P.natDegree + 1, P.coeff, fun χ ↦ ?_⟩
  have value : P.eval₂ (χ.comp f) (χ b) = 0 := by rw [← hom_eval₂, root, map_zero]
  exact norm_le_sum_norm_coeff _ (by simp [monic.leadingCoeff]) value

/-- **Fujiwara's bound**, with `c₀` in place of `c₀ / 2`. If `y` is a root of a monic complex
polynomial `∑ cⱼ Xʲ` of degree `n`, then `|y| ^ (n - j) ≤ 2 ^ (n - j) |cⱼ|` for some `j < n`. -/
theorem Monic.exists_norm_pow_le_of_isRoot {p : ℂ[X]} {y : ℂ} (hp : p.Monic) (hy : p.IsRoot y) :
    ∃ j < p.natDegree, ‖y‖ ^ (p.natDegree - j) ≤ 2 ^ (p.natDegree - j) * ‖p.coeff j‖ := by
  obtain rfl | ne := eq_or_ne y 0
  · have pos : 0 < p.natDegree :=
      natDegree_pos_iff_degree_pos.2 (degree_pos_of_root hp.ne_zero hy)
    exact ⟨0, pos, by simp [pos.ne']⟩
  -- The monic polynomial `q` with the coefficients `cⱼ (2 / y) ^ (n - j)` has the root `2`.
  let q := p.scaleRoots (2 / y)
  have root : q.IsRoot 2 := by simpa [ne, hy.eq_zero] using p.scaleRoots_eval_mul y (2 / y)
  -- By Cauchy's bound one of these coefficients is larger than one.
  have cauchy : 2 < (range p.natDegree).sup (‖q.coeff ·‖₊) + 1 := by
    simpa [cauchyBound, q, hp.leadingCoeff] using
      root.norm_lt_cauchyBound (scaleRoots_ne_zero hp.ne_zero _)
  obtain ⟨j, lt, large⟩ : ∃ j < p.natDegree, 1 < ‖q.coeff j‖₊ := by
    simpa [← one_add_one_eq_two, Finset.lt_sup_iff] using cauchy
  refine ⟨j, lt, ?_⟩
  rw [mul_comm]
  simpa [q, ← NNReal.coe_le_coe, div_pow, ← mul_div_assoc, le_div_iff₀, ne] using large.le

/-! ### Values as products over the roots -/

/-- Let `K` be algebraically closed. If `p` is monic of degree `n` and `|p(x)| < εⁿ`, where `ε ≥ 0`,
then `p` has a root at distance less than `ε` from `x`. -/
theorem Monic.exists_isRoot_norm_sub_lt [IsAlgClosed K] (monic : p.Monic) (hε : 0 ≤ ε)
    (small : ‖p.eval x‖ < ε ^ p.natDegree) : ∃ r, p.IsRoot r ∧ ‖x - r‖ < ε := by
  contrapose! small with far
  have splits := IsAlgClosed.splits p
  calc ε ^ p.natDegree = (p.roots.map fun _ ↦ ε).prod := by simp [splits.natDegree_eq_card_roots]
    _ ≤ (p.roots.map (‖x - ·‖)).prod :=
        Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hε) fun r hr ↦ far r (isRoot_of_mem_roots hr)
    _ = ‖p.eval x‖ := by
        rw [splits.eval_eq_prod_roots_of_monic monic]
        exact Multiset.prod_hom' _ (normHom (α := K)) _

end Polynomial
