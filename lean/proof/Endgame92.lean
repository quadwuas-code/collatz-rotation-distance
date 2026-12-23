import V05Geo
import Cramer92
import Cutoffs92
import Rational92
import Rows92
import Evaluate92
import Height92
import V05Final

/-!
On the stable quotient, short relations on a chosen axis basis cannot
exist. Both endpoint shifts give a projective height lower bound. The
second basis consists of actual dyadic rows, so the coordinate-height
budget applies to the frame submitted to the effective theorem.
-/
noncomputable section
namespace End92
open Finset Module Submodule DyadicAudit NumberField Height

variable {a s n c R d h : ℕ} (P : Paths a s n) (F : Shifts a s c R (generators P))

abbrev relSpace (h : ℕ) := span ℚ (relations h (ev92 P F.S))
abbrev V92 (h : ℕ) := Free n F.S ⧸ relSpace P F h

def ThreeSmall (d t : ℕ) (x : Fin d → ℚ) (rows : Fin d → Fin d → ℚ) : Prop :=
  ∀ v₂ v₃ : FinitePlace ℚ, v₂ (2 : ℚ) * 2 = 1 → v₃ (3 : ℚ) * 3 = 1 →
    (∏ i, Rat.infinitePlace (x i) / ⨆ j, Rat.infinitePlace (x j)) *
    ((∏ i, v₂ (x i) / ⨆ j, v₂ (x j)) * (∏ i, v₃ (rows i ⬝ᵥ x) / ⨆ j, v₃ (x j))) ≤
      mulHeight x ^ (-(d + 1 / (t:ℝ)) : ℝ)

variable [NeZero d]
variable (B C : Basis (Fin d) ℚ (V92 P F h))
variable (idx : Fin d → Axis n F.S) (hi : Fin d → HighIdx n F.S F.I)

omit [NeZero d] in
theorem low_eval92
    (hb : ∀ i, B i = (relSpace P F h).mkQ (ax92 F.S (idx i))) :
    ∀ i, quotEv92 (ev92 P F.S) h (B i) = (valAxis P F.S (idx i) : ℚ) := by
  intro i
  rw [hb]
  exact (quotEv92_mkQ _ _ _).trans (ev_ax92 P F.S _)

theorem low_height92
    (hb : ∀ i, B i = (relSpace P F h).mkQ (ax92 F.S (idx i)))
    (hw : 3*(c+1) ≤ h) (hd : d ≤ D s)
    (ha : bound s < a) (hj : heightBudget (D s) h < Cstar s) :
    (a : ℝ)/4 ≤ Real.log (mulHeight (fun i => (valAxis P F.S (idx i) : ℚ))) := by
  let z₀ : Axis n F.S := (.inl false, ⟨0, F.zero_mem⟩)
  let z₁ : Axis n F.S := (.inl false, ⟨a, F.a_mem_S⟩)
  let q := (relSpace P F h).mkQ
  let f := quotEv92 (ev92 P F.S) h
  have hval (z : Axis n F.S) : f (q (ax92 F.S z)) = (valAxis P F.S z : ℚ) :=
    (quotEv92_mkQ _ _ _).trans (ev_ax92 P F.S _)
  have hn : f (q (ax92 F.S z₀)) ≠ 0 := by
    rw [hval]
    exact Nat.cast_ne_zero.mpr (valAxis_pos P F.S _).ne'
  have hr : f (q (ax92 F.S z₁)) = (2:ℚ)^a * f (q (ax92 F.S z₀)) := by
    rw [hval, hval]
    simp [valAxis, z₀, z₁]
  have lim := cutoff_point_size hj (cutoff_J_ge _ _) ha
  exact pointHeightLower92 _ (fun i => valAxis_pos P F.S (idx i)) hd lim B f
    (low_eval92 P F B idx hb) _ _ hn hr
    (cramer_axis92 (axis_card92 P F) hw B idx hb z₀)
    (cramer_axis92 (axis_card92 P F) hw B idx hb z₁)

omit [NeZero d] in
theorem high_eval92
    (hb : ∀ i, B i = (relSpace P F h).mkQ (ax92 F.S (idx i)))
    (hh : ∀ i, C i = (relSpace P F h).mkQ (highRow P F (hi i))) :
    ∀ i, (fun j => B.repr (C i) j) ⬝ᵥ (fun j => (valAxis P F.S (idx j) : ℚ))
      = ev92 P F.S (highRow P F (hi i)) := by
  intro i
  rw [basisEval92 B _ _ (low_eval92 P F B idx hb), hh]
  exact quotEv92_mkQ _ _ _

theorem endgame92 (effective : EffectiveST)
    (hb : ∀ i, B i = (relSpace P F h).mkQ (ax92 F.S (idx i)))
    (hh : ∀ i, C i = (relSpace P F h).mkQ (highRow P F (hi i)))
    (hw : 3*(c+1) ≤ h) (hd : d ≤ D s)
    (ha : bound s < a) (hj : heightBudget (D s) h < Cstar s)
    {h' : ℕ}
    (stable : relSpace P F h = relSpace P F h')
    (land : Real.exp (4 ^ d * ((d : ℝ) + 1)^2 *
      (1 + (heightBudget (D s) h : ℝ))) ≤ (2 : ℝ)^h')
    (small : ThreeSmall d (t s) (fun i => (valAxis P F.S (idx i) : ℚ))
        (fun i j => B.repr (C i) j)) : False := by
  let x := fun i => (valAxis P F.S (idx i) : ℚ)
  have hx : x ≠ 0 := by
    intro H
    exact (Nat.cast_ne_zero.mpr (valAxis_pos P F.S (idx 0)).ne' : x 0 ≠ 0)
      (congrFun H 0)
  have large := cutoff_large hj ha (low_height92 P F B idx hb hw hd ha hj)
  refine reject_normal92 (h := h) (h' := h') (ev := ev92 P F.S) stable idx B hb
    (x := x) (low_eval92 P F B idx hb) ?_
  refine rationalST_of_effective effective (cutoff_t_pos s) hd x hx _
    (basisRowsLI92 B C) ?_ small large land
  intro i
  rw [hh i]
  exact cramer92 (axis_card92 P F) hw B idx hb (highRow P F (hi i))
    (highRow_bound P F (hi i))

end End92
