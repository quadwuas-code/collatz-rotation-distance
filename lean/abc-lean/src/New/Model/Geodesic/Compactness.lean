import New.Seed.Tensor.Duality

/-!
# Compactness in the space of functionals

This is the first file of step 2 (geodesic functional), whose plan is in `Geodesic.Main`; it
provides limits of functionals. A functional `F` is a rank function of tensors whose legs sit at
points of a set; an `m × m` identity matrix with legs at `p`, `q` has the value `m ^ F.dist p q` for
a pseudometric `F.dist` (`New.Seed.Tensor.Functional`). `K` is a ring with a non-archimedean
absolute value and a seminorm. Main result (`isCompact_of_dist_le`): for pointwise convergence, a
closed set `C` of functionals is compact if for some `z` and each `p` the distance `F.dist z p` is
bounded over all `F ∈ C`. Two bounds of the folder `New.Seed.Tensor` give this. Moving the legs `v`
of a tensor from `y v` to `y' v` multiplies its value by at most `exp (c ∑ dist (y v) (y' v))`,
where `c` does not depend on `F` (`exists_le_mul_exp_sum_dist`), and its values with all legs at `z`
have a common bound (`exists_push_const_rel_scalar_one`). So the values are bounded
(`exists_apply_le_of_dist_le`), and Tychonoff's theorem applies. Used in `Basic`, `NormedPlane` and
`ValuedPoints.ExactMetric`.

Reference: Wigderson, Zuiddam, Asymptotic spectra: theory, applications and extensions, draft Oct
2023, Lemma 3.32 (the spectrum is compact); routine.
-/

open Topology

namespace Tensor.Functional

variable {K : Type} [ValuedSeminormedRing K] {P : Type}

/-- The topology of pointwise convergence of the values on the tensor classes with legs indexed by
`P`. -/
noncomputable instance : TopologicalSpace (Functional K P) :=
  .induced (⇑) inferInstance

/-- The value on a tensor class depends continuously on the functional. -/
@[fun_prop] protected theorem continuous_apply (a : TensorClass K P) :
    Continuous fun F : Functional K P => F a :=
  (continuous_apply a).comp continuous_induced_dom

/-- The wire distance of two points depends continuously on the functional. -/
@[fun_prop] theorem continuous_dist (p q : P) : Continuous fun F : Functional K P => F.dist p q :=
  ((Functional.continuous_apply _).log fun F => by simp [comap_ghz]).div_const _

/-- Sending a functional to its function of values is a closed embedding into the real functions on
the tensor classes, both sides with the topology of pointwise convergence. -/
theorem isClosedEmbedding_coe : IsClosedEmbedding ((⇑) : Functional K P → TensorClass K P → ℝ) := by
  refine ⟨DFunLike.coe_injective.isEmbedding_induced, ?_⟩
  -- The range is the intersection of two closed sets: the functions that obey the bounds, and the
  -- multiplicative functions.
  convert isClosed_setOf_isAsympMonotone.inter
    (MonoidHom.isClosed_range_coe (Multiplicative (TensorClass K P)) ℝ) using 1
  apply subset_antisymm
  · rintro _ ⟨F, rfl⟩
    exact ⟨F.isAsympMonotone, F.toMonoidHom, rfl⟩
  · rintro _ ⟨obeys, χ, rfl⟩
    exact ⟨⟨AddChar.toMonoidHomEquiv.symm χ, obeys⟩, rfl⟩

/-- The values on a tensor class have a common bound for all functionals that keep each point `p`
within the wire distance `b p` of the point `z`. -/
theorem exists_apply_le_of_dist_le (a : TensorClass K P) (z : P) (b : P → ℝ) :
    ∃ M, ∀ F : Functional K P, (∀ p, F.dist z p ≤ b p) → F a ≤ M := by
  -- Move all legs to `z`.
  obtain ⟨x, rel⟩ := a.exists_push_const_rel_scalar_one z
  obtain ⟨Q, c, hc, moved⟩ := exists_le_mul_exp_sum_dist P a
  refine ⟨.exp x * .exp (∑ p : Q, c * b p), fun F near => ?_⟩
  have gathered : F.comap (fun _ => z) a ≤ .exp x := by simpa using F.isAsympMonotone.le_exp rel
  grw [← near, ← gathered]
  simpa using moved F (fun _ => z) id

/-- **Compactness.** A closed set `C` of functionals is compact if for each point `p` the wire
distance `F.dist z p` has a bound, which may depend on `p`, for all `F ∈ C`. -/
theorem isCompact_of_dist_le {C : Set (Functional K P)} (hC : IsClosed C) (z : P)
    (h : ∀ p, ∃ b, ∀ F ∈ C, F.dist z p ≤ b) : IsCompact C := by
  -- The values on each tensor are bounded, so `C` lies in a product of compact intervals.
  choose b hb using h
  choose M bounded using fun a : TensorClass K P => exists_apply_le_of_dist_le a z b
  have box : IsCompact {F : Functional K P | ⇑F ∈ Set.Icc 0 M} :=
    isClosedEmbedding_coe.isCompact_preimage isCompact_Icc
  exact box.of_isClosed_subset hC fun F hF => ⟨F.nonneg, fun a => bounded a F (hb · F hF)⟩

end Tensor.Functional

