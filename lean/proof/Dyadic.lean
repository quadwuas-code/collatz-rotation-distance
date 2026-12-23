import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
Independent check, CLZ-002, v12. A quotient by bounded exact relations cannot kill
an independent family of widely separated dyadic translates. We work upwards
from the least supported exponent, using divisibility of a single determinant.
-/

open Module Submodule Finset
namespace DyadicAudit

variable {ι : Type} [Fintype ι]

/-- A vector of bounded integral entries in the rational free space. -/
def Small (h : ℕ) (x : ι → ℚ) : Prop :=
  ∀ i, ∃ z : ℤ, x i = (z : ℚ) ∧ |z| ≤ 2^h

/-- Extend independent generators to a basis of bounded integral rows, while
preserving a spanning subset of the original generators. -/
theorem extendSmall (h : ℕ) (S : Set (ι → ℚ)) (hs : ∀ x ∈ S, Small h x) :
    ∃ b : Basis ι ℚ (ι → ℚ), (∀ i, Small h (b i)) ∧
      ∀ x ∈ span ℚ S, ∀ i, b i ∉ S → b.repr x i = 0 := by
  classical
  let T : Set (ι → ℚ) := {x | Small h x}
  have ht : span ℚ T = ⊤ := by
    apply top_unique
    rw [← (Pi.basisFun ℚ ι).span_eq]
    apply span_mono
    rintro _ ⟨i, rfl⟩
    intro j
    rw [Pi.basisFun_apply, Pi.single_apply]
    split
    · exact ⟨1, by simp, by simpa using (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := h))⟩
    · exact ⟨0, by simp, by simp⟩
  obtain ⟨U, hUS, hU, hli⟩ := exists_linearIndependent ℚ S
  have hi : LinearIndepOn ℚ id U := hli
  have hut : U ⊆ T := fun x hx => hs x (hUS hx)
  let E := hi.extend hut
  have het : E ⊆ T := hi.extend_subset hut
  have hue : U ⊆ E := hi.subset_extend hut
  have heq : span ℚ E = ⊤ := (hi.span_extend_eq_span hut).trans ht
  have he : LinearIndependent ℚ ((↑) : E → (ι → ℚ)) :=
    (hi.linearIndepOn_extend hut).linearIndependent
  have hspan : ⊤ ≤ span ℚ (Set.range ((↑) : E → (ι → ℚ))) := by
    rw [Subtype.range_coe, heq]
  let b₀ := Basis.mk he hspan
  let e := b₀.indexEquiv (Pi.basisFun ℚ ι)
  let b := b₀.reindex e
  refine ⟨b, fun i => ?_, ?_⟩
  · change Small h ((b₀.reindex e) i)
    rw [Basis.reindex_apply]
    unfold b₀
    rw [Basis.mk_apply]
    exact het (e.symm i).property
  intro x hx i hiS
  rw [← hU] at hx
  change b.coord i x = 0
  suffices span ℚ U ≤ LinearMap.ker (b.coord i) from this hx
  apply span_le.mpr
  intro y hy
  let j : E := ⟨y, hue hy⟩
  have hyj : b (e j) = y := by
    change (b₀.reindex e) (e j) = y
    rw [Basis.reindex_apply, e.symm_apply_apply]
    exact Basis.mk_apply he hspan j
  have hne : e j ≠ i := by
    intro hji
    apply hiS
    rw [← hji, hyj]
    exact hUS hy
  change b.coord i y = 0
  rw [← hyj, Basis.coord_apply, Basis.repr_self_apply, ite_eq_right hne]

theorem smallDet [DecidableEq ι] {h : ℕ} (v : ι → ι → ℚ)
    (hv : ∀ i, Small h (v i)) :
    ∃ z : ℤ, (Pi.basisFun ℚ ι).det v = (z : ℚ) ∧
      |z| ≤ (Fintype.card ι).factorial * ((2 : ℤ)^h)^(Fintype.card ι) := by
  choose a ha hab using fun i j => hv i j
  let M := Matrix.of a
  refine ⟨M.det, ?_, ?_⟩
  · rw [Pi.basisFun_det_apply]
    change _ = Int.castRingHom ℚ M.det
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact ha i j
  · have hdet := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := (2 : ℤ)^h) hab
    rw [nsmul_eq_mul] at hdet
    exact hdet

/-- For a bounded basis, a single small nonzero integer clears the coordinates
of every integral row in the same box. -/
theorem clearBasis {h : ℕ} (b : Basis ι ℚ (ι → ℚ)) (hb : ∀ i, Small h (b i)) :
    ∃ z : ℤ, z ≠ 0 ∧ |z| ≤ (Fintype.card ι).factorial * ((2 : ℤ)^h)^(Fintype.card ι) ∧
      ∀ x, Small h x → ∀ i, ∃ y : ℤ, (z : ℚ) * b.repr x i = (y : ℚ) := by
  classical
  obtain ⟨z, hz, hzle⟩ := smallDet b hb
  refine ⟨z, ?_, hzle, ?_⟩
  · intro h
    apply ((Pi.basisFun ℚ ι).isUnit_det b).ne_zero
    rw [hz, h, Int.cast_zero]
  intro x hx i
  have huv : ∀ k, Small h ((Function.update (⇑b) i x) k) := by
    intro k
    rw [Function.update_apply]
    split
    · exact hx
    · exact hb k
  obtain ⟨y, hy, _⟩ := smallDet _ huv
  refine ⟨y, ?_⟩
  rw [← hz, ← hy]
  have hdet := (Pi.basisFun ℚ ι).det_smul_mk_coord_eq_det_update
    b.linearIndependent b.span_eq.ge i
  have hbe : Basis.mk b.linearIndependent b.span_eq.ge = b := by
    ext k : 1
    exact Basis.mk_apply _ _ _
  rw [hbe] at hdet
  exact DFunLike.congr_fun hdet x

/-- Divisibility obstruction. The assumptions do not require S itself to be
independent, finite, or a basis. -/
theorem unit_not_in_span {h : ℕ} {N : ℤ}
    (hN : (Fintype.card ι).factorial * ((2 : ℤ)^h)^(Fintype.card ι) < N)
    (S : Set (ι → ℚ)) (hs : ∀ x ∈ S, Small h x)
    (f : (ι → ℚ) →ₗ[ℚ] ℚ)
    (hval : ∀ x ∈ S, ∃ k : ℤ, f x = (N : ℚ) * (k : ℚ))
    {x : ι → ℚ} (hx : Small h x) (hone : f x = 1) :
    x ∉ span ℚ S := by
  intro hmem
  obtain ⟨b, hb, hzero⟩ := extendSmall h S hs
  obtain ⟨z, hz, hbound, hclear⟩ := clearBasis b hb
  have hi : ∀ i, ∃ k : ℤ, (z : ℚ) * (b.repr x i * f (b i)) = (N : ℚ) * (k : ℚ) := by
    intro i
    by_cases hbi : b i ∈ S
    · obtain ⟨k, hk⟩ := hval (b i) hbi
      obtain ⟨y, hy⟩ := hclear x hx i
      refine ⟨y * k, ?_⟩
      rw [hk, Int.cast_mul, ← hy]
      ring
    · exact ⟨0, by rw [hzero x hmem i hbi]; simp⟩
  choose k hk using hi
  have hsum := congrArg f (b.sum_repr x)
  simp only [map_sum, map_smul, smul_eq_mul, hone] at hsum
  have hdiv : N ∣ z := by
    refine ⟨∑ i, k i, Int.cast_injective (α := ℚ) ?_⟩
    rw [Int.cast_mul, Int.cast_sum, Finset.mul_sum, ← mul_one (z : ℚ), ← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => hk i)
  exact (lt_of_le_of_lt hbound hN).not_ge (Int.le_abs_of_dvd hz hdiv)

/-- Binary coefficient budget of the cleaned §5. -/
def J (D h : ℕ) := 10 * (D+1)^2 * (h + (D.log2 + 1) + 1)

theorem det_bound {D h n : ℕ} (hn : n ≤ D) :
    (n.factorial : ℤ) * ((2 : ℤ)^h)^n < 2^(J D h + 1) := by
  have hfac : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le n)
  have hsmall : n*n + h*n ≤ J D h := by
    calc
      n*n + h*n ≤ D*D + h*D := by gcongr
      _ ≤ J D h := by
        unfold J
        nlinarith [Nat.zero_le (h * D^2), Nat.zero_le (D.log2 * D^2),
          Nat.zero_le (D.log2 * D)]
  have hfac' : (n.factorial : ℤ) ≤ ((2 : ℤ)^n)^n := by exact_mod_cast hfac
  calc
    (n.factorial : ℤ) * (2^h)^n ≤ ((2 : ℤ)^n)^n * (2^h)^n := by gcongr
    _ = (2 : ℤ)^(n*n+h*n) := by rw [pow_add, pow_mul, pow_mul]
    _ < 2^(J D h+1) := pow_lt_pow_right₀ (by decide : (1 : ℤ) < 2) (by omega)

/-- The bounded *exact* relations, written in the rational free space. -/
def relations (h : ℕ) (ev : (ι → ℚ) →ₗ[ℚ] ℚ) : Set (ι → ℚ) :=
  {x | Small h x ∧ ev x = 0}

/-- Cleared translated rows are independent modulo the span of all the
bounded exact relations. Gaps only have to exceed J, without a count term. -/
theorem cleared_independent {β : Type} [Fintype β] {D h : ℕ}
    (hd : Fintype.card ι ≤ D) (ev : (ι → ℚ) →ₗ[ℚ] ℚ)
    (w : β → ι → ℚ) (hw : ∀ i, Small h (w i))
    (m : β → ℕ) (hg : ∀ i j, i ≠ j → m i ≤ m j → m i + J D h < m j)
    (u : ℚ) (hu : u ≠ 0) (he : ∀ i, ev (w i) = u * 2^(m i)) :
    LinearIndependent ℚ (fun i => (span ℚ (relations h ev)).mkQ (w i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hsum i₀
  by_contra hneq
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image
    (univ.filter (fun j => g j ≠ 0)) m ⟨i₀, by simp [hneq]⟩
  have hgi : g i ≠ 0 := (mem_filter.mp hi).2
  let S := relations h ev ∪ {y | ∃ j, m i + J D h < m j ∧ y = w j}
  have hs : ∀ x ∈ S, Small h x := by
    rintro x (hx | ⟨j, _, rfl⟩)
    · exact hx.1
    · exact hw j
  let p := span ℚ S
  have hall : (∑ j, g j • w j) ∈ p := by
    apply (span_mono (R := ℚ) (show relations h ev ⊆ S from Set.subset_union_left))
    apply (Submodule.Quotient.mk_eq_zero _).mp
    change (span ℚ (relations h ev)).mkQ _ = 0
    simp only [map_sum, map_smul]
    exact hsum
  have hrest : (∑ j ∈ univ.erase i, g j • w j) ∈ p := by
    apply Submodule.sum_mem
    intro j hj
    by_cases hz : g j = 0
    · rw [hz, zero_smul]
      exact p.zero_mem
    have hm := hmin j (by simp [hz])
    have hne := (mem_erase.mp hj).1.symm
    exact p.smul_mem _ (subset_span (Or.inr ⟨j, hg i j hne hm, rfl⟩))
  rw [← Finset.add_sum_erase _ (fun j => g j • w j) (mem_univ i)] at hall
  have hmem : w i ∈ p := by
    have hh := p.smul_mem (g i)⁻¹ (p.sub_mem hall hrest)
    rwa [add_sub_cancel_right, inv_smul_smul₀ hgi] at hh
  let f := (u * (2 : ℚ)^(m i))⁻¹ • ev
  have hunit : u * (2 : ℚ)^(m i) ≠ 0 := mul_ne_zero hu (by positivity)
  have hone : f (w i) = 1 := by
    change _ * ev (w i) = 1
    rw [he, inv_mul_cancel₀ hunit]
  have hval : ∀ x ∈ S, ∃ k : ℤ, f x = (((2 : ℤ)^(J D h+1) : ℤ) : ℚ) * (k : ℚ) := by
    rintro x (hx | ⟨j, hj, rfl⟩)
    · refine ⟨0, ?_⟩
      change _ * ev x = _
      rw [hx.2, mul_zero, Int.cast_zero, mul_zero]
    · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le
        (show m i + (J D h + 1) ≤ m j from by omega)
      refine ⟨2^r, ?_⟩
      change _ * ev (w j) = _
      rw [he, hr, pow_add, pow_add, mul_assoc (2^m i),
        ← mul_assoc u (2^m i), inv_mul_cancel_left₀ hunit]
      push_cast
      rfl
  exact unit_not_in_span (det_bound hd) S hs f hval (hw i) hone hmem

/-- Section 5 translated-difference independence, before clearing the denominator.
The rows w are the free-coordinate vectors of the differences, N_h is expressed
exactly by span ℚ (relations h ev), and u is their common nonzero factor.
Gap J suffices, so the stronger chosen separation in §5 also suffices. -/
theorem translated_independent {β : Type} [Fintype β] {D h c : ℕ}
    (hd : Fintype.card ι ≤ D) (hc : 3*(c+1) ≤ h)
    (ev : (ι → ℚ) →ₗ[ℚ] ℚ)
    (w : β → ι → ℚ)
    (hw : ∀ i j, ∃ z : ℤ, (2 : ℚ)^c * w i j = (z : ℚ) ∧ |z| ≤ 2^(2*c+1))
    (m : β → ℕ) (hg : ∀ i j, i ≠ j → m i ≤ m j → m i + J D h < m j)
    (u : ℚ) (hu : u ≠ 0) (he : ∀ i, ev (w i) = u * 2^(m i)) :
    LinearIndependent ℚ (fun i => (span ℚ (relations h ev)).mkQ (w i)) := by
  let v := fun i => (2 : ℚ)^c • w i
  have hv : ∀ i, Small h (v i) := by
    intro i j
    obtain ⟨z, hz, hb⟩ := hw i j
    exact ⟨z, hz, hb.trans (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega))⟩
  have he' : ∀ i, ev (v i) = (2^c * u) * 2^(m i) := by
    intro i
    unfold v
    rw [map_smul, smul_eq_mul, he, mul_assoc]
  have hli := cleared_independent hd ev v hv m hg _ (mul_ne_zero (by positivity) hu) he'
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro g hsum
  apply hli
  calc
    ∑ i, g i • (span ℚ (relations h ev)).mkQ (v i) =
        (2 : ℚ)^c • ∑ i, g i • (span ℚ (relations h ev)).mkQ (w i) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold v
      rw [map_smul, smul_comm]
    _ = 0 := by rw [hsum, smul_zero]

/-- The same single-label test on all shifts gives the dimension bound. -/
theorem dimension_ge_shifts {β : Type} [Fintype β] [DecidableEq ι] {D h : ℕ}
    (hd : Fintype.card ι ≤ D) (ev : (ι → ℚ) →ₗ[ℚ] ℚ)
    (axis : β → ι)
    (m : β → ℕ) (hg : ∀ i j, i ≠ j → m i ≤ m j → m i + J D h < m j)
    (u : ℚ) (hu : u ≠ 0) (he : ∀ i, ev (Pi.single (axis i) 1) = u * 2^(m i)) :
    Fintype.card β ≤ finrank ℚ ((ι → ℚ) ⧸ span ℚ (relations h ev)) := by
  have hb : ∀ i, Small h (Pi.single (axis i) 1) := by
    intro i j
    rw [Pi.single_apply]
    split
    · exact ⟨1, by simp, by simpa using (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := h))⟩
    · exact ⟨0, by simp, by simp⟩
  exact (cleared_independent hd ev _ hb m hg u hu he).fintype_card_le_finrank

/-!
The separate argument below checks the original last step directly, this time
working from the highest supported exponent. It is not used by the quotient proof.
-/

theorem dominant_highest {β : Type} [Fintype β] [DecidableEq β]
    {L b : ℕ} (hcard : Fintype.card β < 2^b)
    (z : β → ℤ) (hz : ∀ j, |z j| ≤ 2^L)
    (m : β → ℕ) (hg : ∀ i j, i ≠ j → m i ≤ m j → m i + L + b < m j)
    (i : β) (hi : z i ≠ 0) (hm : ∀ j, z j ≠ 0 → m j ≤ m i) :
    |∑ j ∈ univ.erase i, z j * 2^(m j)| < |z i * 2^(m i)| := by
  have htwo : 0 < (2 : ℤ)^b := by positivity
  have ht : ∀ j ∈ univ.erase i, (2 : ℤ)^b * |z j * 2^(m j)| ≤ 2^(m i) := by
    intro j hj
    by_cases hzero : z j = 0
    · simp [hzero]
    have hgap := hg j i (mem_erase.mp hj).1 (hm j hzero)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2^(m j))]
    calc
      (2 : ℤ)^b * (|z j| * 2^m j) ≤ 2^b * (2^L * 2^m j) := by gcongr; exact hz _
      _ = 2^(b + (L + m j)) := by rw [pow_add, pow_add]
      _ ≤ 2^(m i) := pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
  have hc : ((univ.erase i).card : ℤ) < 2^b := by
    exact_mod_cast lt_of_le_of_lt (Finset.card_le_univ _) hcard
  have hlo : (2 : ℤ)^(m i) ≤ |z i * 2^(m i)| := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℤ) < 2^(m i))]
    exact le_mul_of_one_le_left (by positivity) (by have hp := abs_pos.mpr hi; omega)
  refine lt_of_lt_of_le ?_ hlo
  apply lt_of_mul_lt_mul_left _ htwo.le
  calc
    (2 : ℤ)^b * |∑ j ∈ univ.erase i, z j * 2^m j| ≤
        2^b * ∑ j ∈ univ.erase i, |z j * 2^m j| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) htwo.le
    _ ≤ ∑ _j ∈ univ.erase i, (2 : ℤ)^m i := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum ht
    _ = ((univ.erase i).card : ℤ) * 2^m i := by rw [Finset.sum_const, nsmul_eq_mul]
    _ < 2^b * 2^m i := by gcongr

/-- In the parameters of §5, bounded integer coefficients cannot witness
a nontrivial relation on the dyadic evaluations. -/
theorem no_bounded_dependence {β : Type} [Fintype β] {D h : ℕ}
    (hd : Fintype.card β ≤ D)
    (z : β → ℤ) (hz : ∀ j, |z j| ≤ 2^(J D h))
    (m : β → ℕ) (hg : ∀ i j, i ≠ j → m i ≤ m j →
      m i + J D h + (D.log2 + 1) < m j)
    (hzero : ∑ j, z j * 2^(m j) = 0) :
    ∀ j, z j = 0 := by
  classical
  intro j
  by_contra hj
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image
    (univ.filter (fun j => z j ≠ 0)) m ⟨j, by simp [hj]⟩
  have hlt := dominant_highest (hd.trans_lt Nat.lt_log2_self) z hz m hg i
    (mem_filter.mp hi).2 (fun t ht => hmax t (by simp [ht]))
  rw [← Finset.sum_erase_add _ (fun t => z t * 2^m t) (mem_univ i)] at hzero
  rw [eq_neg_of_add_eq_zero_left hzero, abs_neg] at hlt
  exact (lt_irrefl _ hlt)

#print Small
#print J
#print relations
#check translated_independent
#check dimension_ge_shifts
#check no_bounded_dependence

#print axioms extendSmall
#print axioms smallDet
#print axioms clearBasis
#print axioms unit_not_in_span
#print axioms det_bound
#print axioms cleared_independent
#print axioms translated_independent
#print axioms dimension_ge_shifts
#print axioms dominant_highest
#print axioms no_bounded_dependence

end DyadicAudit
