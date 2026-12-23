import Stable92
import Geo92

/-!
Realize the quotient on the actual two-path axis set. Exactness of the
relations lets evaluation descend, and one positive endpoint supplies a
family of independent translated axes. The cutoffs use the same binary
length in the geometric and arithmetic estimates.
-/

noncomputable section
namespace End92

open Module DyadicAudit Submodule

/-- Every bounded relation is exact before spanning. -/
theorem relation_span_ker92 {ι : Type} (ev : (ι → ℚ) →ₗ[ℚ] ℚ) (h : ℕ) :
    span ℚ (relations h ev) ≤ LinearMap.ker ev :=
  span_le.mpr (fun _ hx => hx.2)

def quotEv92 {ι : Type} (ev : (ι → ℚ) →ₗ[ℚ] ℚ) (h : ℕ) :
    ((ι → ℚ) ⧸ span ℚ (relations h ev)) →ₗ[ℚ] ℚ :=
  (span ℚ (relations h ev)).liftQ ev (relation_span_ker92 ev h)

@[simp] theorem quotEv92_mkQ {ι : Type} (ev : (ι → ℚ) →ₗ[ℚ] ℚ) (h : ℕ)
    (x : ι → ℚ) :
    quotEv92 ev h ((span ℚ (relations h ev)).mkQ x) = ev x :=
  Submodule.liftQ_apply _ _ _

/-- The standard simp rule for mkQ may reduce its application to Quotient.mk
before the previous rule fires. Cover this normal form as well. -/
@[simp] theorem quotEv92_mk {ι : Type} (ev : (ι → ℚ) →ₗ[ℚ] ℚ) (h : ℕ)
    (x : ι → ℚ) :
    quotEv92 ev h (Submodule.Quotient.mk x) = ev x :=
  Submodule.liftQ_apply _ _ _

theorem budget_eq92 (d h : ℕ) : J d h = heightBudget d h := by
  unfold J heightBudget bits
  rw [Nat.log2_eq_log_two]

variable {a s n c R h : ℕ} {G : Finset ℕ} (P : Paths a s n)
  (F : Shifts a s c R G)

include P in theorem axis_card92 : Fintype.card (Axis n F.S) ≤ D s := by
  simp only [Axis, Label, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_bool, Fintype.card_fin, Fintype.card_coe, D]
  exact Nat.mul_le_mul (by have := P.ns; omega) F.size

theorem shift_card92 (ha : 0 < a) : 2 ≤ F.S.card :=
  Finset.one_lt_card.mpr ⟨0, F.zero_mem, a, F.a_mem_S, ne_of_lt ha⟩

private theorem dist_gap92 {x y : ℕ} (hg : heightBudget (D s) h ≤ R)
    (hsep : R < Nat.dist x y) (hle : x ≤ y) :
    x + J (D s) h < y := by
  rw [budget_eq92]
  rw [Nat.dist_eq_sub_of_le hle] at hsep
  omega

theorem shift_gap92 (hg : heightBudget (D s) h ≤ R) (x y : F.S)
    (hne : x ≠ y) (hle : x.val ≤ y.val) : x.val + J (D s) h < y.val :=
  dist_gap92 hg (F.sep _ x.property _ y.property (fun e => hne (Subtype.ext e))) hle

theorem inner_gap92 (hg : heightBudget (D s) h ≤ R) (x y : F.I)
    (hne : x ≠ y) (hle : x.val ≤ y.val) : x.val + J (D s) h < y.val :=
  dist_gap92 hg (F.sep _ (F.inner x.property) _ (F.inner y.property)
    (fun e => hne (Subtype.ext e))) hle

theorem quotient_lb92 (hg : heightBudget (D s) h ≤ R) :
    F.S.card ≤ finrank ℚ (Free n F.S ⧸ span ℚ (relations h (ev92 P F.S))) := by
  let axis : F.S → Axis n F.S := fun x => (.inl false, x)
  have hn : (P.Z false : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (P.zpos false).ne'
  have he : ∀ x : F.S, ev92 P F.S (Pi.single (axis x) 1) =
      (P.Z false : ℚ) * 2^x.val := by
    intro x
    change ev92 P F.S (ax92 F.S (axis x)) = _
    rw [ev_ax92]
    change ((2^x.val * P.Z false : ℕ) : ℚ) = _
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  have hd := dimension_ge_shifts (axis_card92 P F) (ev92 P F.S) axis
    Subtype.val (shift_gap92 F hg) _ hn he
  rw [Fintype.card_coe] at hd
  exact hd

theorem quotient_ub92 (h : ℕ) :
    finrank ℚ (Free n F.S ⧸ span ℚ (relations h (ev92 P F.S))) ≤ D s := by
  apply (span ℚ (relations h (ev92 P F.S))).finrank_quotient_le.trans
  exact (finrank_pi ℚ).le.trans (axis_card92 P F)

end End92
