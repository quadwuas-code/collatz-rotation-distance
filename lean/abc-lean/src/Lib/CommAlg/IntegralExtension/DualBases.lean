import Lib.Derivation.Unramified

/-!
# Dual bases for the trace

This file proves that a ring on which a finite group acts without inertia is étale over the
invariants, in a form that allows infinite groups and a denominator.
Let `E` be a commutative `A`-algebra with an `A`-linear form `τ`,
the *trace*. Finite families `a` and `c` in `E` are *dual bases up to the factor* `u = ∑ aᵢ cᵢ` if
`u b = ∑ τ (cᵢ b) aᵢ` for all `b` (`HasDualBases`). Then the differentials of `E` over `A`
vanish wherever `u` is invertible.

Main result (`MulSemiringAction.exists_hasDualBases`): let a group `G` act on a ring `C` that is
integral over the invariants `A`, let an embedding `j` of `E` in `C` have finitely many conjugates,
and let `S` be a multiplicative subset of `E`. If no other conjugate is congruent to `j` modulo a
prime of `C` disjoint from `S`, then the sum of the conjugates has dual bases up to a member of `S`.
Indeed, off `S` their graphs do not meet the diagonal of `Spec (E ⊗ E)`, so some tensor
`∑ aᵢ ⊗ cᵢ` vanishes on all these graphs and has `∑ aᵢ cᵢ ∈ S`. For `S = {1}` the ring `E` is finite
and étale over `A` (`MulSemiringAction.finite_and_etale`); for a finite group with trivial inertia
groups, `C` itself is étale over the invariants (`MulSemiringAction.etale_of_free`). The file is
used for free actions (`Lib.CommAlg.IntegralExtension.FreeAction`), discriminants of covers
(`Lib.Elimination.ComplexPoints.Discriminant`), inertia groups (`Lib.Valuation.Inertia.Field`) and
integral expansions (`Lib.LaurentSeries.Eisenstein`).

Reference: Chase, Harrison, Rosenberg, Galois theory and Galois cohomology of commutative rings,
1965, Thm 1.3; Stacks Project, tag 0BST.
-/

open MulAction TensorProduct

variable {A E : Type*} [CommRing A] [CommRing E] [Algebra A E] {τ : E →ₗ[A] A} {u b : E}

variable (τ u) in
/-- The form `τ` has dual bases up to the factor `u`: for some finite families `a` and `c` with
`∑ aᵢ cᵢ = u`, each product `u b` is the combination of the `aᵢ` with the coefficients `τ (cᵢ b)`.
For the trace of a finite separable field extension one can take `u = 1`, a basis and its dual
basis. For `u = 0` it holds for every `τ`. -/
def LinearMap.HasDualBases : Prop :=
  ∃ (n : ℕ) (a c : Fin n → E), ∑ i, a i * c i = u ∧ ∀ b, ∑ i, τ (c i * b) • a i = u * b

/-- Let `τ` have dual bases up to the factor `u`. If `j` maps `E` to an algebra `R` and makes `u` a
unit, then `d (j b) = 0` in the module of differentials of `R` over `A`, for all `b` in `E`. -/
theorem LinearMap.HasDualBases.D_apply_eq_zero (h : τ.HasDualBases u) {R : Type*} [CommRing R]
    [Algebra A R] (j : E →ₐ[A] R) (unit : IsUnit (j u)) (b : E) :
    KaehlerDifferential.D A R (j b) = 0 := by
  -- Compute `σ b = ∑ aₗ d (u cₗ b)` in two ways.
  algebraize [j.toRingHom]
  let d := (KaehlerDifferential.D A R).compAlgebraMap E
  obtain ⟨n, a, c, sum, dual⟩ := h
  let σ (b) := ∑ l, a l • d (u * (c l * b))
  -- Expanding `u cₗ b` in the `aᵢ` and summing over `l` first shows that `σ` is linear over `E`.
  have expand (b) : σ b = ∑ i, (u * (c i * b)) • d (a i) := by
    simp only [σ, ← dual, map_sum, d.map_smul, Finset.smul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    simp only [mul_left_comm, smul_assoc, smul_comm (a _)]
  have linear : σ b = b • σ 1 := by
    simp [expand, Finset.smul_sum, smul_smul, mul_comm, mul_left_comm]
  -- The Leibniz rule gives the further term `u² d b`, as `∑ aₗ cₗ = u`.
  have leibniz : σ b = b • σ 1 + u • (∑ l, a l * c l) • d b := by
    simp only [σ, ← mul_assoc, d.leibniz _ b, mul_one, Finset.smul_sum, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by module
  rw [sum] at leibniz
  have multiple : j u • j u • d b = 0 := left_eq_add.1 (linear.symm.trans leibniz)
  simpa [unit.smul_eq_zero] using! multiple

/-! ### Existence -/

variable {C : Type*} [CommRing C] [Algebra A C] [Algebra.IsIntegral A C] {j : E →ₐ[A] C}
  {S : Submonoid E}

open Algebra.TensorProduct in
/-- **Graphs that miss the diagonal.** Let `C` be integral over `A`, let `j` and finitely many `χ y`
be homomorphisms `E → C`, and let `S` be a multiplicative subset of `E`. Suppose that no `χ y`
agrees with `j` modulo a prime of `C` disjoint from `j(S)`: off `S`, their graphs do not meet the
diagonal of `Spec (E ⊗ E)`. Then some tensor `∑ aᵢ ⊗ cᵢ` has the value `∑ aᵢ cᵢ ∈ S` on the diagonal
and vanishes on these graphs. -/
theorem AlgHom.exists_sum_mul_eq_zero {ι : Type*} [Fintype ι] (χ : ι → E →ₐ[A] C)
    (apart : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → (∀ u ∈ S, j u ∉ 𝔮) → ∀ y, ¬ ∀ b, χ y b - j b ∈ 𝔮) :
    ∃ (n : ℕ) (a c : Fin n → E),
      ∑ i, a i * c i ∈ S ∧ ∀ y, ∑ i, j (a i) * χ y (c i) = 0 := by
  -- Let `I` be the ideal of these graphs, and `δ` the restriction to the diagonal.
  let μ (y) := productMap j (χ y)
  let δ := lmul' (S := E) A
  let I := Finset.univ.inf fun y ↦ RingHom.ker (μ y)
  suffices ∃ e ∈ I, δ e ∈ S by
    obtain ⟨e, zero, mem⟩ := this
    obtain ⟨n, a, c, rfl⟩ := exists_sum_tmul_eq e
    exact ⟨n, a, c, by simpa [δ] using mem, by simpa [I, μ] using zero⟩
  -- Otherwise some prime `𝔭` of `E` contains `δ(I)` and misses `S`.
  by_contra! notMem
  have onto : Function.Surjective δ := fun u ↦ ⟨u ⊗ₜ 1, by simp [δ]⟩
  obtain ⟨𝔭, _, le, disjoint⟩ := (I.map δ).exists_le_prime_disjoint S
    (by simpa [Set.disjoint_left, I.mem_map_iff_of_surjective δ onto])
  -- As a point of the diagonal it lies on the graph of some `χ y`. As `μ y` is integral, a prime
  -- `𝔮` of `C` lies over it.
  obtain ⟨y, -, graph⟩ := (𝔭.comap_isPrime δ).inf_le'.1 (Ideal.map_le_iff_le_comap.1 le)
  algebraize [(μ y).toRingHom]
  have : Algebra.IsIntegral (E ⊗[A] E) C := .tower_top A
  obtain ⟨𝔮, -, _, above⟩ := (𝔭.comap δ).exists_ideal_over_prime_of_isIntegral (⊥ : Ideal C) graph
  replace above (e) : μ y e ∈ 𝔮 ↔ δ e ∈ 𝔭 := Ideal.ext_iff.1 above e
  -- It misses `S`, and it contains all differences `χ y b - j b`.
  have off (u) (hu : u ∈ S) : j u ∉ 𝔮 := fun mem ↦
    disjoint.notMem_of_mem_right hu (by simpa [μ, δ, mem] using above (u ⊗ₜ 1))
  have agree (b) : χ y b - j b ∈ 𝔮 := by
    have diagonal := above (1 ⊗ₜ b - b ⊗ₜ 1)
    rw [map_sub, map_sub] at diagonal
    simpa [μ, δ] using diagonal
  exact apart 𝔮 ‹_› off y agree

section

variable {G : Type*} [Group G] [MulSemiringAction G C] [SMulCommClass G A C]
  [Algebra.IsInvariant A C G] [FaithfulSMul A C]
  (injective : Function.Injective j) (finite : (orbit G ⇑j).Finite)
include injective finite

/-- **Dual bases where there is no inertia.** Let `G` act on `C` with the ring of invariants `A`,
over which `C` is integral. Let the embedding `j` of `E` in `C` have finitely many conjugates
`g • j`, and let none but `j` agree with `j` modulo a prime of `C` disjoint from `S`. Then the trace
`τ`, the sum of the conjugates, has dual bases up to a member of `S`. -/
theorem MulSemiringAction.exists_hasDualBases
    (free : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → (∀ u ∈ S, j u ∉ 𝔮) → ∀ g : G,
      (∀ b, g • j b - j b ∈ 𝔮) → g • ⇑j = j) :
    ∃ τ : E →ₗ[A] A, (∃ u ∈ S, τ.HasDualBases u) ∧
      ∀ b, algebraMap A C (τ b) = ∑ᶠ y : orbit G ⇑j, y.1 b := by
  -- Each conjugate `y = g y • j` is a homomorphism `χ y`. The group permutes the conjugates, so
  -- their sum `τ` has values in `A`.
  classical
  have := finite.fintype
  choose g moves using fun y : orbit G ⇑j ↦ mem_orbit_iff.1 y.2
  let χ (y) := (toAlgHom A C (g y)).comp j
  have value (y b) : χ y b = y.1 b := congrFun (moves y) b
  have invariant (b) (h : G) : h • ∑ y, χ y b = ∑ y, χ y b := by
    simp only [Finset.smul_sum, value]
    exact Equiv.sum_comp (toPerm h) fun y : orbit G ⇑j ↦ y.1 b
  have mem (b) : ∃ r, Algebra.linearMap A C r = (∑ y, (χ y).toLinearMap) b := by
    simpa using Algebra.IsInvariant.isInvariant (A := A) _ (invariant b)
  let τ : E →ₗ[A] A := .codRestrictOfInjective _ _ (FaithfulSMul.algebraMap_injective A C) mem
  have trace (b) : algebraMap A C (τ b) = ∑ y, χ y b := by
    simpa using LinearMap.codRestrictOfInjective_comp_apply _ _ _ mem b
  -- The other conjugates differ from `j` modulo each prime that misses `S`. So some tensor
  -- `∑ aᵢ ⊗ cᵢ` vanishes on their graphs and has a value in `S` on the diagonal.
  let y₀ : orbit G ⇑j := ⟨j, mem_orbit_self _⟩
  obtain ⟨n, a, c, diagonal, graph⟩ := j.exists_sum_mul_eq_zero (fun y : {y // y ≠ y₀} ↦ χ y)
    fun 𝔮 prime off ⟨y, ne⟩ agree ↦
      ne (Subtype.ext ((moves y).symm.trans (free 𝔮 prime off (g y) agree)))
  -- So `a` and `c` are dual bases: in the sum over the conjugates only the term of `j` is left.
  have dual (b) : ∑ i, τ (c i * b) • a i = (∑ i, a i * c i) * b := injective <|
    calc j (∑ i, τ (c i * b) • a i) = ∑ y, (∑ i, j (a i) * χ y (c i)) * χ y b := by
          simp [Algebra.smul_def, trace, Finset.mul_sum, Finset.sum_comm (γ := Fin n), mul_comm,
            mul_left_comm]
      _ = (∑ i, j (a i) * χ y₀ (c i)) * χ y₀ b :=
          Fintype.sum_eq_single _ fun y ne ↦ by simp [graph ⟨y, ne⟩]
      _ = j ((∑ i, a i * c i) * b) := by simp [value, y₀]
  exact ⟨τ, ⟨∑ i, a i * c i, diagonal, n, a, c, rfl, dual⟩,
    by simp [trace, value, finsum_eq_sum_of_fintype]⟩

/-- **No inertia, finite and étale.** In the same setting, let each `g` that fixes `E` modulo some
prime of `C` fix `E`. Then `E` is finite and étale over `A`. -/
theorem MulSemiringAction.finite_and_etale
    (free : ∀ 𝔮 : Ideal C, 𝔮.IsPrime → ∀ g : G, (∀ b, g • j b - j b ∈ 𝔮) → g • ⇑j = j) :
    Module.Finite A E ∧ Algebra.Etale A E := by
  -- The trace has dual bases with the factor `1`, so `E` has no differentials.
  obtain ⟨τ, ⟨_, rfl, dual : τ.HasDualBases 1⟩, -⟩ :=
    exists_hasDualBases (S := ⊥) injective finite fun 𝔮 prime _ ↦ free 𝔮 prime
  have : Algebra.FormallyUnramified A E :=
    .of_derivation_eq_zero (dual.D_apply_eq_zero (.id A E) isUnit_one)
  -- The module `E` is a direct summand of `Aⁿ`, so it is flat and finitely presented.
  obtain ⟨n, a, c, -, dual⟩ := dual
  let i : E →ₗ[A] Fin n → A := .pi fun i ↦ τ ∘ₗ .mulLeft A (c i)
  let s := Fintype.linearCombination A a
  have retract (b) : s (i b) = b := by simpa [s, i, Fintype.linearCombination_apply] using dual b
  have : Module.Finite A E := .of_surjective s (Function.RightInverse.surjective retract)
  have : Module.Projective A E := .of_split i s (LinearMap.ext retract)
  have := Module.finitePresentation_of_projective A E
  exact ⟨‹_›, .of_formallyUnramified_of_flat⟩

end

/-- **No inertia, no ramification.** Let a finite group act on `C`, and let the inertia group of
each prime act trivially. Then `C` is étale over the invariants. -/
theorem MulSemiringAction.etale_of_free {G : Type*} [Group G] [Finite G] [MulSemiringAction G C]
    (free : ∀ (P : Ideal C) [P.IsPrime], ∀ g ∈ P.inertia G, ∀ c : C, g • c = c) :
    Algebra.Etale (FixedPoints.subalgebra ℤ C G) C :=
  -- Take all of `C` for `E`.
  have := Algebra.IsInvariant.isIntegral (FixedPoints.subalgebra ℤ C G) C G
  (finite_and_etale (j := .id _ C) Function.injective_id (Set.finite_range _)
    fun P _ g close ↦ funext (free P g close)).2
