import Shifts92
import V04ClusterCore

namespace End92

/-- Starting from the counted layers, choose separated representatives with
both distinguished shifts and injective translation for each generator. -/
theorem cluster92 {a s c R : ℕ} {G : Finset ℕ} {A : ℕ → Finset ℕ}
    (hs : 1 ≤ s)
    (data : Monotone A ∧ 0 ∈ A 1 ∧ a ∈ A 1 ∧
      (∀ k, ∀ x ∈ A k, ∀ g ∈ G, x+g ∈ A (k+1)) ∧
      (A (p s)).card ≤ W s ∧ (∀ x ∈ A (p s), x ≤ 128*p s*a) ∧
      W s * 99^(p s-1) < 100^(p s-1))
    (hR : 2*c < R) (ha : R < a)
    (gap : ∀ x ∈ A (p s), ∀ y ∈ A (p s), Nat.dist x y ≤ c ∨ R < Nat.dist x y) :
    Nonempty (Shifts a s c R G) := by
  obtain ⟨mono, hz, ha1, step, size, maxexp, growth⟩ := data
  have hp : 1 ≤ p s := by unfold p g; omega
  obtain ⟨k, I, S, hk, hi, h0, hai, his, hs', sep, dense, cov⟩ :=
    Cluster.dense hp mono hz ha1 size growth ha gap
  have sub : S ⊆ A (p s) := hs'.trans (mono hk)
  have choose : ∀ x : ℕ, ∃ y ∈ S, x ∈ A (k+1) → Nat.dist x y ≤ c := by
    intro x
    by_cases hx : x ∈ A (k+1)
    · obtain ⟨y, hy, hy'⟩ := cov x hx
      exact ⟨y, hy, fun _ => hy'⟩
    · exact ⟨0, his h0, fun h => False.elim (hx h)⟩
  let rep : ℕ → ℕ := fun x => Classical.choose (choose x)
  have hrep : ∀ x, rep x ∈ S ∧ (x ∈ A (k+1) → Nat.dist x (rep x) ≤ c) :=
    fun x => Classical.choose_spec (choose x)
  have near : ∀ x ∈ I, ∀ g ∈ G, Nat.dist (x+g) (rep (x+g)) ≤ c :=
    fun x hx g hg => (hrep _).2 (step k x (hi hx) g hg)
  refine ⟨⟨S, I, rep, h0, hai, his, dense, (Finset.card_le_card sub).trans size,
    (fun x hx => maxexp x (sub hx)), sep, (fun x => (hrep x).1), near, ?_⟩⟩
  intro u hu x hx y hy he
  by_contra hne
  have far := sep x (his hx) y (his hy) hne
  have tri := Nat.dist.triangle_inequality (x+u) (rep (x+u)) (y+u)
  rw [Nat.dist_add_add_right, he, Nat.dist_comm (rep (y+u)) (y+u)] at tri
  have left := near x hx u hu
  rw [he] at left
  have right := near y hy u hu
  exact far.not_ge (tri.trans ((Nat.add_le_add left right).trans
    (by rw [← two_mul]; exact hR.le)))

end End92
