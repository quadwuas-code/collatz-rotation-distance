import Core92

namespace End92

/-- Separated dyadic shifts and the representatives of all translated inner shifts. -/
structure Shifts (a s c R : ℕ) (G : Finset ℕ) where
  S : Finset ℕ
  I : Finset ℕ
  rep : ℕ → ℕ
  zero : 0 ∈ I
  a_mem : a ∈ I
  inner : I ⊆ S
  density : 99*S.card ≤ 100*I.card
  size : S.card ≤ W s
  exp_le : ∀ x ∈ S, x ≤ 128*p s*a
  sep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → R < Nat.dist x y
  rep_mem : ∀ x, rep x ∈ S
  near : ∀ x ∈ I, ∀ g ∈ G, Nat.dist (x+g) (rep (x+g)) ≤ c
  inj : ∀ g ∈ G, ∀ x ∈ I, ∀ y ∈ I, rep (x+g) = rep (y+g) → x = y

namespace Shifts
variable {a s c R : ℕ} {G : Finset ℕ} (F : Shifts a s c R G)

def translate (g : ℕ) (x : F.I) : F.S :=
  ⟨F.rep (x.val + g), F.rep_mem _⟩

theorem translate_injective {g : ℕ} (hg : g ∈ G) : Function.Injective (F.translate g) := by
  intro x y he
  exact Subtype.ext (F.inj g hg _ x.property _ y.property (congrArg Subtype.val he))

theorem translate_near {g : ℕ} (hg : g ∈ G) (x : F.I) :
    Nat.dist (x.val + g) (F.translate g x).val ≤ c :=
  F.near x.val x.property g hg

theorem zero_mem : 0 ∈ F.S := F.inner F.zero
theorem a_mem_S : a ∈ F.S := F.inner F.a_mem

end Shifts
end End92
