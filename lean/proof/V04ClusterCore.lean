import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Dist

namespace End92
namespace Cluster

def Sep (R : ℕ) (S : Finset ℕ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R < Nat.dist x y

/-- Extend already-selected representatives to a maximal separated set.
Every point omitted by maximality is close, by the gap. -/
theorem enlarge {R c : ℕ} {U I : Finset ℕ}
    (hgap : ∀ x ∈ U, ∀ y ∈ U, Nat.dist x y ≤ c ∨ R < Nat.dist x y)
    (hsub : I ⊆ U) (hI : Sep R I) :
    ∃ S : Finset ℕ, I ⊆ S ∧ S ⊆ U ∧ Sep R S ∧
      ∀ x ∈ U, ∃ y ∈ S, Nat.dist x y ≤ c := by
  classical
  let opts := U.powerset.filter fun S => I ⊆ S ∧ Sep R S
  have hne : opts.Nonempty :=
    ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, Finset.Subset.refl _, hI⟩⟩
  obtain ⟨S, hS, maxS⟩ := Finset.exists_max_image opts Finset.card hne
  obtain ⟨hSU, hIS, sep⟩ := Finset.mem_filter.mp hS
  have sub : S ⊆ U := Finset.mem_powerset.mp hSU
  refine ⟨S, hIS, sub, sep, ?_⟩
  intro x hx
  by_contra h
  have xn : x ∉ S := fun hh => h ⟨x, hh, by simp⟩
  have far : ∀ y ∈ S, R < Nat.dist x y := by
    intro y hy
    exact (hgap x hx y (sub hy)).resolve_left fun hn => h ⟨y, hy, hn⟩
  have bigger : insert x S ∈ opts := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
      (Finset.insert_subset_iff.mpr ⟨hx, sub⟩), ?_, ?_⟩
    · exact fun _ hy => Finset.mem_insert_of_mem (hIS hy)
    · intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hxu | hu' <;>
        rcases Finset.mem_insert.mp hv with hxv | hv'
      · exact False.elim (huv (hxu.trans hxv.symm))
      · exact hxu.symm ▸ far v hv'
      · rw [Nat.dist_comm]
        exact hxv.symm ▸ far u hu'
      · exact sep u hu' v hv' huv
  have he := maxS _ bigger
  rw [Finset.card_insert_of_notMem xn] at he
  exact Nat.not_succ_le_self _ he

/-- A dense consecutive pair. Extending the inner set preserves both
distinguished shifts. A failed density test gives the next growth step. -/
theorem dense {A : ℕ → Finset ℕ} {a p W c R : ℕ}
    (hp : 1 ≤ p) (mono : Monotone A) (hz : 0 ∈ A 1) (ha : a ∈ A 1)
    (hcard : (A p).card ≤ W) (hgrowth : W * 99^(p-1) < 100^(p-1))
    (hRa : R < a)
    (hgap : ∀ x ∈ A p, ∀ y ∈ A p, Nat.dist x y ≤ c ∨ R < Nat.dist x y) :
    ∃ (k : ℕ) (I S : Finset ℕ), k < p ∧ I ⊆ A k ∧ 0 ∈ I ∧ a ∈ I ∧
      I ⊆ S ∧ S ⊆ A (k + 1) ∧ Sep R S ∧ 99*S.card ≤ 100*I.card ∧
      ∀ x ∈ A (k+1), ∃ y ∈ S, Nat.dist x y ≤ c := by
  by_contra h
  have growth : ∀ l : ℕ, l+1 ≤ p →
      ∃ I : Finset ℕ, I ⊆ A (l+1) ∧ 0 ∈ I ∧ a ∈ I ∧ Sep R I ∧
        100^l ≤ I.card * 99^l := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨{0,a}, ?_, by simp, by simp, ?_, ?_⟩
      · exact Finset.insert_subset_iff.mpr ⟨hz, Finset.singleton_subset_iff.mpr ha⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy rfl)
        · rw [Nat.dist_zero_left]; exact hRa
        · rw [Nat.dist_zero_right]; exact hRa
        · exact False.elim (hxy rfl)
      · rw [pow_zero, pow_zero, Nat.mul_one]
        exact Finset.card_pos.mpr ⟨0, by simp⟩
    | succ l ih =>
      intro hl
      obtain ⟨I, hi, hi0, hia, sepI, sizeI⟩ := ih (by omega)
      have gap' : ∀ x ∈ A (l+1+1), ∀ y ∈ A (l+1+1),
          Nat.dist x y ≤ c ∨ R < Nat.dist x y :=
        fun x hx y hy => hgap x (mono hl hx) y (mono hl hy)
      obtain ⟨S, hIS, hS, sepS, cov⟩ := enlarge gap' (hi.trans (mono (Nat.le_succ _))) sepI
      have low : 100*I.card < 99*S.card :=
        Nat.lt_of_not_ge fun good =>
          h ⟨l+1, I, S, hl, hi, hi0, hia, hIS, hS, sepS, good, cov⟩
      refine ⟨S, hS, hIS hi0, hIS hia, sepS, ?_⟩
      calc
        100^(l+1) = 100 * 100^l := pow_succ' _ _
        _ ≤ 100 * (I.card * 99^l) := Nat.mul_le_mul_left _ sizeI
        _ = (100*I.card)*99^l := (Nat.mul_assoc ..).symm
        _ ≤ (99*S.card)*99^l := Nat.mul_le_mul_right _ low.le
        _ = S.card * 99^(l+1) := by rw [pow_succ', Nat.mul_comm 99 S.card, Nat.mul_assoc]
  obtain ⟨I, hi, _, _, _, hi'⟩ := growth (p-1) (by omega)
  rw [Nat.sub_add_cancel hp] at hi
  exact hgrowth.not_ge (hi'.trans (Nat.mul_le_mul_right _
    ((Finset.card_le_card hi).trans hcard)))

end Cluster
end End92

