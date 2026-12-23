import Integration92
import V12Target
import Theorems.Subspace

/-!
The exact ordinary-cycle theorem. All inputs other than the numerical
cycle data and the given rotation hypotheses have been discharged.
-/
namespace End92

theorem ordinary_rotation92 (n k j s : ℕ)
    (positive : 0 < n) (period : 0 < k) (returns : Collatz.iterate k n = n)
    (least : ∀ t, 0 < t → t < k → Collatz.iterate t n ≠ n)
    (proper : 0 < j) (within : j < oddCount n k) (cap : 1 ≤ s)
    (nearby : ((Finset.range (oddCount n k)).filter fun i =>
      fee n i ≠ fee n ((i + j) % oddCount n k)).card ≤ s) :
    oddCount n k ≤ 2 ^ (2 ^ (2 ^ (92 * s))) :=
  rotation92_of_effective (@Theorems.schmidt_subspace_effective)
    n k j s positive period returns least proper within cap nearby

/-- The target in which only ordinary first-hit times define the gaps. -/
theorem ordinary_first_hits92 : V12.DirectTarget :=
  V12.target_iff_direct.mp ordinary_rotation92

/-- Exact type check against the separately defined ordinary target. -/
theorem certified_target92 : Target92 := ordinary_rotation92

#check @ordinary_rotation92
#print axioms ordinary_rotation92
#print axioms ordinary_first_hits92
#print axioms certified_target92
#print axioms Theorems.schmidt_subspace_effective

end End92
