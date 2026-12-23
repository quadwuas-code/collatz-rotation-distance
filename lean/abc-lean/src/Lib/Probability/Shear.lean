import Lib.Probability.Independent

/-!
# Shears of tuples of pairs

This file provides the change of variables `(X, V) ↦ (X + c V, V)` of step 8 (Witt vanishing
theorem). There `X` and `V` are uniform vectors of residues modulo `p ^ n`, with one entry for each
Witt coordinate `β ∈ B`, and `c β` is the residue of a coordinate of the `p`-adic point at which
polynomials are expanded. One tuple `v : B ⊕ B → R` holds both vectors: `X β = v (.inl β)` and
`V β = v (.inr β)`. The pair `(X β, V β)` is the *block* at `β`.

The blocks of a uniform tuple are uniform and independent (`Uniform.blocks`). The map `shear c` is a
bijection, so it keeps a tuple uniform (`Uniform.comp_equiv`). The shear law of
step 5 describes its effect on digit filtrations when `c` is a power of `p`.
-/

/-- A uniform tuple indexed by `B ⊕ B` is a uniform tuple, indexed by `B`, of pairs, the *blocks*.
So the blocks are uniform and independent. -/
theorem Discrete.Uniform.blocks {B α : Type} {E : SampleSpace → B ⊕ B → α} (hE : Uniform E) :
    Uniform fun ω β => (E ω (.inl β), E ω (.inr β)) :=
  hE.comp_equiv ((Equiv.sumArrowEquivProdArrow ..).trans
    (Equiv.arrowProdEquivProdArrow B (fun _ => α) fun _ => α).symm)

namespace Discrete

/-- The bijection that takes each pair `(X β, V β)` to `(X β + c β V β, V β)`. Here `X` is
the part of the tuple on the left copy of `B`, and `V` the part on the right copy. -/
@[simps apply] def shear {R B : Type*} [CommRing R] (c : B → R) : (B ⊕ B → R) ≃ (B ⊕ B → R) where
  toFun v := Sum.elim (v ∘ .inl + c * v ∘ .inr) (v ∘ .inr)
  invFun v := Sum.elim (v ∘ .inl - c * v ∘ .inr) (v ∘ .inr)
  left_inv _ := by simp
  right_inv _ := by simp

end Discrete
