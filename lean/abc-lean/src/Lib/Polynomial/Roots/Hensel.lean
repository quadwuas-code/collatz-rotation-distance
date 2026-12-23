import Lib.CommAlg.Complete.Approximation

/-!
# Hensel's lemma in a complete ring

This file lifts approximate roots of a polynomial `f`, which need not be monic, over a commutative
ring `A` that is complete for an ideal `I`. If `f a` lies in `f'(a) ^ 2 I`, then `a` is congruent to
a root modulo `I` (`exists_isRoot_add`), found from the fixed point of a contraction. This solves
Weierstrass equations in `Lib.Curve.Weierstrass.Equation` and equations over tilts in
`Lib.Padic.Period.Tilt`.

Let `I` be the kernel of a map `π` onto a field. Then a simple root of the reduction of `f`, its
image under `π`, lifts to a root of `f` (`exists_isRoot_lift`). This is used in `Lib.WittJet.Ball`.
An integer polynomial with a simple root modulo `p` has a root in `ℚ_[p]` (`exists_padic_root`),
which `Lib.NumberField.Prime.Large` and `Lib.NumberField.Prime.PrescribedCompletions` use.

Reference: Hensel's lemma (Eisenbud, Commutative Algebra, 1995, Thm 7.3).
-/

namespace Polynomial

variable {A k : Type*} [CommRing A] [Field k] {f : A[X]}

/-- **Hensel's lemma.** Let `A` be complete for the ideal `I`, and let `d` be a multiple of `f' a`.
If `f a = d ^ 2 c` with `c ∈ I`, then `f` has a root `a + ε` with `ε ∈ I`. For `d = 1` this lifts a
simple root modulo `I`. The polynomial need not be monic. Uniqueness is not stated. -/
theorem exists_isRoot_add (I : Ideal A) [IsAdicComplete I A] {a c d : A} (small : c ∈ I)
    (dvd : f.derivative.eval a ∣ d) (value : f.eval a = d ^ 2 * c) : ∃ ε ∈ I, f.IsRoot (a + ε) := by
  -- Let `b = f' a` and `d = b e`. Taylor's formula gives
  -- `f (a + b c s) = b ^ 2 c (e ^ 2 + s + c h(s))` for a polynomial `h`.
  set b := f.derivative.eval a
  obtain ⟨e, rfl⟩ := dvd
  obtain ⟨h, taylor⟩ : ∃ h : A[X], ∀ s,
      f.eval (a + b * c * s) = b ^ 2 * c * (e ^ 2 + s + c * h.eval s) := by
    obtain ⟨z, taylor⟩ := (f.map C).binomExpansion (C a) (C (b * c) * X)
    refine ⟨z * X ^ 2, fun s ↦ ?_⟩
    let y := b * c * s
    calc f.eval (a + y) = f.eval a + b * y + z.eval s * y ^ 2 := by
          simpa [eval_map, ← comp.eq_1] using congr(eval s $taylor)
      _ = _ := by simp [value, y]; ring
  -- As `c ∈ I`, the map `s ↦ -e ^ 2 - c h(s)` is a contraction. Its fixed point gives a root.
  let T (s : Unit → A) (i : Unit) := -e ^ 2 - c * h.eval (s i)
  have contracts (s s') (m : ℕ) (close : ∀ i, s' i - s i ∈ I ^ m) (i) :
      T s' i - T s i ∈ I ^ (m + 1) := by
    simpa [T, mul_sub, pow_succ'] using neg_mem <|
      Ideal.mul_mem_mul small (Ideal.mem_of_dvd _ (sub_dvd_eval_sub _ _ h) (close i))
  obtain ⟨s, fixed⟩ := IsAdicComplete.exists_isFixedPt I contracts
  exact ⟨_, I.mul_mem_right _ (I.mul_mem_left b small),
    (taylor (s ())).trans (by linear_combination -b ^ 2 * c * congr($fixed ()))⟩

/-- Let `π` map `A` onto a field, with `A` complete for `ker π`. Every simple root of the reduction
of `f` lifts to a root of `f`. -/
theorem exists_isRoot_lift {π : A →+* k} [IsAdicComplete (RingHom.ker π) A]
    (surjective : Function.Surjective π) {b : k} (root : (f.map π).IsRoot b)
    (simple : (f.map π).derivative.eval b ≠ 0) : ∃ α, f.IsRoot α ∧ π α = b := by
  -- An element of `A` with a nonzero image in the field is a unit.
  have := (π.isLocalHom_iff_ker_le_jacobson surjective).2 (IsAdicComplete.le_jacobson _)
  obtain ⟨a, rfl⟩ := surjective b
  obtain ⟨ε, small, zero⟩ := f.exists_isRoot_add (RingHom.ker π) (a := a) (d := 1)
    (by simpa using root) (IsUnit.of_map π _ (by simpa using simple)).dvd (by simp)
  exact ⟨_, zero, by simpa using small⟩

/-- **Hensel's lemma for integer polynomials.** If `f` has a simple root modulo `p`, then it has a
root in `ℚ_[p]`. The statement does not say that it lifts the given root. -/
theorem exists_padic_root {p : ℕ} [Fact p.Prime] {f : ℤ[X]} {r : ℤ} (dvd : ↑p ∣ f.eval r)
    (simple : ¬ ↑p ∣ f.derivative.eval r) : ∃ z : ℚ_[p], aeval z f = 0 := by
  have lt_iff (g : ℤ[X]) : ‖aeval (r : ℤ_[p]) g‖ < 1 ↔ ↑p ∣ g.eval r := by
    rw [← PadicInt.norm_int_lt_one_iff_dvd, ← eval_map_algebraMap, eval_intCast_map, eq_intCast,
      Int.cast_id]
  obtain ⟨z, root, -⟩ := hensels_lemma (F := f) (a := (r : ℤ_[p])) <| by
    rwa [(PadicInt.norm_le_one _).eq_of_not_lt ((lt_iff _).not.2 simple), one_pow, lt_iff]
  exact ⟨algebraMap ℤ_[p] _ z, by rw [aeval_algebraMap_apply, root, map_zero]⟩

end Polynomial
