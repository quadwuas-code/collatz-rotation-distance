import Mathlib

/-!
# Hilbert's Nullstellensatz

Let `B` be an algebra of finite type over a Jacobson ring `A`, such as a field or `ℤ`, and `I` an
ideal of `B`. If `b` is not in the radical of `I`, some maximal ideal contains `I` but not `b`, and
its residue field is finite over `A` (`Ideal.exists_isMaximal_notMem_finite`).

Over a field `k` this gives a point with values in any algebraically closed extension of `k` that
lies on `I` and off `b = 0` (`IsAlgClosed.exists_algHom_apply_ne_zero`). So a proper ideal has a
zero, and in the reduced case only `0` vanishes at all points. Over `ℤ` it gives a finite quotient
of a finitely generated domain in which a given nonzero element survives
(`Ideal.exists_finite_quotient_notMem`), which is used to find finite quotients of finitely
generated groups of matrices.

Reference: Hilbert, Ueber die vollen Invariantensysteme, Math. Ann. 42, 1893, §3 (for homogeneous
polynomials); Bourbaki, Commutative Algebra, 1972, ch. V §3.4 (over a Jacobson ring).
-/

/-- **Nullstellensatz over a Jacobson ring.** Let `B` be of finite type over a Jacobson ring `A`. If
`b` is not in the radical of the ideal `I`, some maximal ideal `𝔪` contains `I` but not `b`, and
`B ⧸ 𝔪` is a finite `A`-module. -/
theorem Ideal.exists_isMaximal_notMem_finite (A : Type*) {B : Type*} [CommRing A] [IsJacobsonRing A]
    [CommRing B] [Algebra A B] [Algebra.FiniteType A B] {I : Ideal B} {b : B} (hb : b ∉ I.radical) :
    ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 ∧ Module.Finite A (B ⧸ 𝔪) := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := A)
  obtain ⟨𝔪, le, maximal, notMem⟩ : ∃ 𝔪 : Ideal B, I ≤ 𝔪 ∧ 𝔪.IsMaximal ∧ b ∉ 𝔪 := by
    simpa [radical_eq_jacobson, jacobson] using hb
  let := Quotient.field 𝔪
  exact ⟨𝔪, le, maximal, notMem, finite_of_finite_type_of_isJacobsonRing A _⟩

section Points

variable (k L : Type*) {B : Type*} [Field k] [Field L] [Algebra k L] [IsAlgClosed L] [CommRing B]
  [Algebra k B] [Algebra.FiniteType k B] {I : Ideal B}

/-- **Nullstellensatz.** Let `B` be of finite type over a field `k`, and `L` an algebraically closed
extension of `k`. If `b` is not in the radical of the ideal `I`, there is a `k`-algebra homomorphism
`B → L` that vanishes on `I` but not at `b`. -/
theorem IsAlgClosed.exists_algHom_apply_ne_zero {b : B} (hb : b ∉ I.radical) :
    ∃ φ : B →ₐ[k] L, I ≤ RingHom.ker φ ∧ φ b ≠ 0 := by
  -- A residue field is finite over `k`, so it embeds in `L`.
  obtain ⟨𝔪, le, _, notMem, _⟩ := Ideal.exists_isMaximal_notMem_finite k hb
  let := Ideal.Quotient.field 𝔪
  let φ := (IsAlgClosed.lift : B ⧸ 𝔪 →ₐ[k] L).comp (Ideal.Quotient.mkₐ k 𝔪)
  have eq_zero_iff (x : B) : φ x = 0 ↔ x ∈ 𝔪 := by simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨φ, fun x hx ↦ (eq_zero_iff x).2 (le hx), mt (eq_zero_iff b).1 notMem⟩

/-- **Weak Nullstellensatz.** A proper ideal of a finitely generated algebra has a zero with values
in `L`. -/
theorem IsAlgClosed.exists_algHom_le_ker (proper : I ≠ ⊤) :
    ∃ φ : B →ₐ[k] L, I ≤ RingHom.ker φ :=
  have one_notMem : 1 ∉ I.radical := by simpa [← Ideal.eq_top_iff_one]
  (exists_algHom_apply_ne_zero k L one_notMem).imp fun _ ↦ And.left

variable {k L}

instance [Nontrivial B] : Nonempty (B →ₐ[k] L) :=
  (IsAlgClosed.exists_algHom_le_ker k L bot_ne_top).nonempty

/-- In a reduced finitely generated algebra only zero vanishes at all points with values in `L`. -/
theorem IsAlgClosed.eq_zero_of_forall_algHom_eq_zero [IsReduced B] {b : B}
    (hb : ∀ φ : B →ₐ[k] L, φ b = 0) : b = 0 := by
  by_contra ne
  obtain ⟨φ, -, hφ⟩ := exists_algHom_apply_ne_zero k L (I := ⊥) (b := b) (by simpa)
  exact hφ (hb φ)

end Points

/-- Every prime ideal of `ℤ` is an intersection of maximal ideals. -/
instance : IsJacobsonRing ℤ := isJacobsonRing_iff_prime_eq.2 fun P _ ↦ by
  obtain rfl | ne := eq_or_ne P ⊥
  · refine eq_bot_iff.2 fun x hx ↦ show x = 0 from ?_
    obtain one | neg_one :=
      Int.isUnit_iff.1 (Ring.mem_jacobson_iff.1 (Ideal.jacobson_bot.le hx) x) <;> nlinarith
  · have := IsPrime.to_maximal_ideal ne
    exact Ideal.jacobson_eq_self_of_isMaximal

/-- A nonzero element `a` of a finitely generated domain lies outside some ideal of finite index. -/
theorem Ideal.exists_finite_quotient_notMem {A : Type*} [CommRing A] [IsDomain A]
    [Algebra.FiniteType ℤ A] {a : A} (ne : a ≠ 0) : ∃ I : Ideal A, Finite (A ⧸ I) ∧ a ∉ I := by
  -- A residue field is finite over `ℤ`, which is not a field. So it is killed by some `l ≠ 0`.
  obtain ⟨𝔪, -, _, notMem, _⟩ := exists_isMaximal_notMem_finite ℤ (I := ⊥) (b := a) (by simpa)
  let := Ideal.Quotient.field 𝔪
  have maximal := Algebra.ker_algebraMap_isMaximal_of_isIntegral ℤ (A ⧸ 𝔪)
  obtain ⟨l, zero : (l : A ⧸ 𝔪) = 0, l_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (Ring.ne_bot_of_isMaximal_of_not_isField maximal Int.not_isField)
  have torsion : Module.IsTorsion ℤ (A ⧸ 𝔪) := fun _ ↦
    ⟨⟨l, mem_nonZeroDivisors_of_ne_zero l_ne⟩, by simp [zero]⟩
  exact ⟨𝔪, Module.finite_of_fg_torsion _ torsion, notMem⟩
