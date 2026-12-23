import Mathlib

/-!
# Extension of the constants of a function field

If `K` is the function field of a geometrically integral variety over `k` and `F` is an extension
of `k`, then the function field of the base change to `F` is the linearly disjoint compositum of `F`
and `K` over `k`.
-/

/-- The extension `L / F` arises from `K / k` by extension of the constants along `a : k → F`, with
the embedding `φ` of `K` in `L`. That is, `L` is a *linearly disjoint compositum* of `F` and `K`
over `k`, or equivalently the fraction field of `F ⊗[k] K`: the images of `F` and `K` are linearly
disjoint over `k` (Mathlib's `IntermediateField.LinearDisjoint`, when `F` and `K` are intermediate
fields of `L / k`) and generate `L`. Such an `L` exists if and only if `F ⊗[k] K` is a domain. The
simplest example is `K = k(t)` and `L = F(t)`. -/
structure Field.IsDisjointCompositum {k F K L : Type*} [Field k] [Field F] [Field K] [Field L]
    [Algebra k K] [Algebra F L] (a : k →+* F) (φ : K →+* L) : Prop where
  /-- The two embeddings of `k` in the compositum agree. -/
  comp_eq : φ.comp (algebraMap k K) = (algebraMap F L).comp a
  /-- Finitely many elements of `K` that are linearly independent over `k` have images under `φ`
    that are linearly independent over `F`. -/
  linearIndependent_fin (n) (x : Fin n → K) : LinearIndependent k x → LinearIndependent F (φ ∘ x)
  /-- The image of `K` generates the compositum as a field over `F`. -/
  adjoin_eq_top : IntermediateField.adjoin F (Set.range φ) = ⊤
