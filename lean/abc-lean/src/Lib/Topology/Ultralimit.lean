import Mathlib

/-!
# Limits along an ultrafilter

This file provides the limits that replace the extraction of convergent subsequences in compactness
arguments. In a normed group whose closed balls are compact, such as a finite-dimensional real or
complex vector space, a family that is bounded along an ultrafilter converges along it, to
`limUnder` (`Ultrafilter.tendsto_limUnder_of_norm_le`). This is used for Montel's theorem, for
limits of bounded holomorphic functions and for ultralimits of metric cones.
-/

open Filter Topology

/-- In a seminormed group with compact closed balls, a family that is eventually bounded along an
ultrafilter converges along that ultrafilter. -/
theorem Ultrafilter.tendsto_limUnder_of_norm_le {I F : Type*} [SeminormedAddGroup F] [ProperSpace F]
    (𝒰 : Ultrafilter I) {u : I → F} {M : ℝ} (bounded : ∀ᶠ i in 𝒰, ‖u i‖ ≤ M) :
    Tendsto u 𝒰 (𝓝 (limUnder 𝒰 u)) :=
  have ⟨a, _, ha⟩ := (isCompact_closedBall 0 M).ultrafilter_le_nhds' (𝒰.map u)
    (bounded.mono fun _ ↦ mem_closedBall_zero_iff.2)
  tendsto_nhds_limUnder ⟨a, ha⟩
