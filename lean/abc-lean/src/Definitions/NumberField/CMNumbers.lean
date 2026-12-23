import Mathlib

/-!
# CM numbers

This file defines the field `ℚ^cm ⊆ ℂ` of CM numbers (`Complex.cmNumbers`). It contains all
roots of unity and the images of all totally real fields and CM fields
(`Theorems.mem_cmNumbers_of_isOfFinOrder`,
`Theorems.mem_cmNumbers_of_isTotallyReal_or_isCMField`). It is used to state the bound for
torsion points over `K ℚ^cm` (`Theorems.torsion_conjecture_cm`).
-/

/-- The field `ℚ^cm` of CM numbers: the complex numbers `a` with `σ (conj a) = conj (σ a)` for every
field automorphism `σ` of `ℂ`, continuous or not. It is the compositum of all CM fields, that is
`ℚ^tr(i)` with `ℚ^tr` the field of totally real algebraic numbers; it is not the field of singular
moduli. That it is no larger than the compositum is not proved here, and a bound for points over
`K ℚ^cm` does not need it. -/
def Complex.cmNumbers : IntermediateField ℚ ℂ where
  carrier := {a | ∀ σ : ℂ ≃+* ℂ, σ (star a) = star (σ a)}
  mul_mem' := by simp +contextual
  add_mem' := by simp +contextual
  inv_mem' := by simp +contextual
  algebraMap_mem' := by simp
