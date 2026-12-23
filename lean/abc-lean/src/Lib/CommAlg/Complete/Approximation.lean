import Lib.LinearAlgebra.Integral.SubringGL

/-!
# Successive approximation in a complete ring

This file solves equations order by order in a ring `R` with an ideal `I`. If `I`-adic Cauchy
sequences converge and `z (n + 1) - z n ∈ I ^ (n + 1)` for all `n`, then `z` has a limit that is
congruent to each `z n` modulo `I ^ (n + 1)` (`IsPrecomplete.exists_limit_of_succ_sub_mem_pow`).
Now let `R` be `I`-adically complete. Then a map that improves congruences has a fixed point
(`IsAdicComplete.exists_isFixedPt_ideal` for vectors over `I`, `IsAdicComplete.exists_isFixedPt` for
all vectors). Cauchy sequences of invertible matrices have invertible limits
(`Ideal.exists_forall_sub_mem_matrix_pow`). These tools are used for `p`-adic
rings, for Frobenius structures and their period matrices, and for Lie algebras over complete rings.
-/

open Finset Matrix

/-- Suppose that `I`-adic Cauchy sequences converge in `A`. If `z (n + 1) ≡ z n` modulo
`I ^ (n + 1)` for all `n`, then some `l` satisfies `l ≡ z n` modulo `I ^ (n + 1)` for all `n`. -/
theorem IsPrecomplete.exists_limit_of_succ_sub_mem_pow {A : Type*} [CommRing A] {I : Ideal A}
    [IsPrecomplete I A] {z : ℕ → A} (hz : ∀ n : ℕ, z (n + 1) - z n ∈ I ^ (n + 1)) :
    ∃ l, ∀ n : ℕ, l - z n ∈ I ^ (n + 1) := by
  have smodEq_iff {x y : A} {n : ℕ} : x ≡ y [SMOD I ^ n • (⊤ : Ideal A)] ↔ y - x ∈ I ^ n := by
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
  obtain ⟨l, limit⟩ := IsPrecomplete.prec' z <| (AdicCompletion.isAdicCauchy_iff I A z).2
    fun n ↦ smodEq_iff.2 (Ideal.pow_le_pow_right n.le_succ (hz n))
  -- We have `l - z n = (l - z (n + 1)) + (z (n + 1) - z n)`.
  simp only [smodEq_iff] at limit
  exact ⟨l, fun n ↦ by simpa using add_mem (limit (n + 1)) (hz n)⟩

/-- **The contraction principle.** Let `R` be `I`-adically complete, and let `T` be a map of vectors
with entries in `I`. If `x' ≡ x` modulo `I ^ m` implies `T x' ≡ T x` modulo `I ^ (m + 1)`, then `T`
has a fixed point. -/
theorem IsAdicComplete.exists_isFixedPt_ideal {R ι : Type*} [CommRing R] {I : Ideal R}
    [IsAdicComplete I R] {T : (ι → I) → ι → I}
    (contracts : ∀ x x' (m : ℕ), (∀ i, (x' i - x i).1 ∈ I ^ m) →
      ∀ i, (T x' i - T x i).1 ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  -- The iterates `x m` of `T` at `0` form a Cauchy sequence, whose limit `l` has entries in `I`.
  let x (m : ℕ) : ι → I := m.rec 0 fun _ ↦ T
  have cauchy (m : ℕ) : ∀ i, (x (m + 1) i - x m i).1 ∈ I ^ (m + 1) :=
    m.rec (by simp [x]) fun _ ↦ contracts _ _ _
  choose l limit using fun i ↦
    IsPrecomplete.exists_limit_of_succ_sub_mem_pow (z := fun m : ℕ ↦ (x m i).1) (cauchy · i)
  lift l to ι → I using fun i ↦ by simpa [x] using limit i 0
  -- Both `l` and `T l` are congruent to `x (m + 1)` modulo `I ^ (m + 2)`.
  have close (m : ℕ) (i) : (T l i - l i).1 ∈ I ^ (m + 2) := by
    simpa [x] using sub_mem (contracts (x m) l _ (limit · m) i) (limit i (m + 1))
  exact ⟨l, Subtype.val_injective.comp_left <| IsHausdorff.StrictMono.funext' I
    (strictMono_id.add_const 2) fun m i ↦ Ideal.Quotient.eq.2 (close m i)⟩

/-- The contraction principle on the whole ring. Let `R` be `I`-adically complete, and let `T` be a
map of vectors over `R`. If `x' ≡ x` modulo `I ^ m` implies `T x' ≡ T x` modulo `I ^ (m + 1)`, then
`T` has a fixed point. -/
theorem IsAdicComplete.exists_isFixedPt {R ι : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] {T : (ι → R) → ι → R} (contracts : ∀ x x' (m : ℕ),
      (∀ i, x' i - x i ∈ I ^ m) → ∀ i, T x' i - T x i ∈ I ^ (m + 1)) : ∃ x, T x = x := by
  -- All values of `T` lie in `T 0 + I`. Move the origin to `T 0`.
  let S (x : ι → I) (i) : I :=
    ⟨T (T 0 + (↑) ∘ x) i - T 0 i, by simpa using contracts _ _ 0 (by simp) i⟩
  obtain ⟨x, fixed⟩ : ∃ x, S x = x := exists_isFixedPt_ideal fun _ _ m near i ↦ by
    simpa [S] using contracts _ _ m (by simpa using near) i
  exact ⟨T 0 + (↑) ∘ x, funext fun i ↦ eq_add_of_sub_eq' congr(($fixed i).1)⟩

/-! ### Matrices modulo an ideal -/

variable {R S : Type} [CommRing R] [CommRing S] {I : Ideal R} {n : ℕ}
  {M N : Matrix (Fin n) (Fin n) R}

namespace Matrix

/-- Two matrices have the same image under `π` if and only if the entries of their difference lie in
the kernel of `π`. -/
theorem map_eq_iff_sub_mem_ker {π : R →+* S} :
    M.map π = N.map π ↔ M - N ∈ (RingHom.ker π).matrix (Fin n) := by
  simp [← Matrix.ext_iff, sub_eq_zero]

/-- Two matrices agree modulo `I` if and only if the entries of their difference lie in `I`. -/
theorem map_mk_eq_iff :
    M.map (Ideal.Quotient.mk I) = N.map (Ideal.Quotient.mk I) ↔ M - N ∈ I.matrix (Fin n) := by
  rw [map_eq_iff_sub_mem_ker, Ideal.mk_ker]

/-- A matrix that is congruent to an invertible one, modulo an ideal in the Jacobson radical, is
invertible. -/
theorem isUnit_of_sub_mem (le : I ≤ Ring.jacobson R) {κ : GL (Fin n) R}
    (congruent : M - κ.1 ∈ I.matrix (Fin n)) : IsUnit M :=
  have := isLocalHom_of_le_jacobson le
  isUnit_of_map (Ideal.Quotient.mk I) ((map_mk_eq_iff.2 congruent).symm.subst (κ.map _).isUnit)

end Matrix

/-- If `R` is `I`-adically complete, a sequence of invertible matrices `u m` with
`u (m + 1) ≡ u m` modulo `I ^ (m + 1)` has an invertible limit. -/
theorem Ideal.exists_forall_sub_mem_matrix_pow (I : Ideal R) [IsAdicComplete I R]
    {u : ℕ → GL (Fin n) R}
    (cauchy : ∀ m : ℕ, (u (m + 1)).1 - (u m).1 ∈ (I ^ (m + 1)).matrix (Fin n)) :
    ∃ g : GL (Fin n) R, ∀ m : ℕ, g.1 - (u m).1 ∈ (I ^ (m + 1)).matrix (Fin n) := by
  -- The entries have limits. The matrix of the limits is invertible, since it is so modulo `I`.
  choose M limit using fun i j ↦
    IsPrecomplete.exists_limit_of_succ_sub_mem_pow (z := (u · i j)) (cauchy · i j)
  have unit : IsUnit (of M) := isUnit_of_sub_mem (IsAdicComplete.le_jacobson I) (κ := u 0)
    fun i j ↦ by simpa using limit i j 0
  exact ⟨unit.unit, fun m i j ↦ limit i j m⟩
