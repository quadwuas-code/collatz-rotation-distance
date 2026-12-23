import Mathlib

/-!
# Maps from fields to quotients of the ring of all algebraic integers

This file extends homomorphisms with values in a quotient `𝓞 Ω ⧸ I`, as if that ring were an
algebraically closed field. Here `Ω` is an algebraically closed field, `𝓞 Ω` is the integral closure
of `ℤ` in it, and `I` is an ideal, not necessarily prime.

Let `k` be a field that is integral over `ℤ`, that is, algebraic over a finite field. A homomorphism
`O → 𝓞 Ω ⧸ I` that vanishes on the kernel of `v : O → k` extends to `k` along `v`
(`RingHom.exists_extension_quotient_ringOfIntegers`). The idea is that every monic polynomial of
positive degree has a root in the quotient, so that a maximal partial extension is defined on all
of `k`. The result is used to reduce lattices at a prime of a number field: `O` is its ring of
integers and `k` an algebraic closure of the residue field.
-/

open Polynomial NumberField

/-- A monic polynomial of positive degree has a root along any homomorphism `q` to a quotient of
the ring of integers of an algebraically closed field. -/
theorem Polynomial.Monic.exists_eval₂_eq_zero_quotient {R Ω : Type} [CommRing R]
    [Field Ω] [IsAlgClosed Ω] {I : Ideal (𝓞 Ω)} {P : R[X]} (monic : P.Monic) (ne : P.degree ≠ 0)
    (q : R →+* 𝓞 Ω ⧸ I) : ∃ a, P.eval₂ q a = 0 := by
  nontriviality 𝓞 Ω ⧸ I
  obtain ⟨Q, lifts, degree_eq, Q_monic⟩ : ∃ Q : (𝓞 Ω)[X],
      Q.map (Ideal.Quotient.mk I) = P.map q ∧ Q.degree = (P.map q).degree ∧ Q.Monic :=
    lifts_and_degree_eq_and_monic (mem_lifts_of_surjective Ideal.Quotient.mk_surjective _)
      (monic.map q)
  obtain ⟨z, root⟩ : ∃ z : Ω, aeval z Q = 0 :=
    IsAlgClosed.exists_aeval_eq_zero Ω Q (by rwa [degree_eq, monic.degree_map])
  have integral : IsIntegral (𝓞 Ω) z := ⟨Q, Q_monic, root⟩
  obtain ⟨a, rfl⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 Ω)).1 integral
  have isRoot : Q.IsRoot a := by simpa [aeval_algebraMap_apply] using root
  exact ⟨Ideal.Quotient.mk I a, by rw [← eval_map, ← lifts, isRoot.map]⟩

/-- Let the field `k` be integral over `ℤ`, and let `I` be an ideal of the ring of integers of an
algebraically closed field `Ω`. A homomorphism `f : O → 𝓞 Ω ⧸ I` that vanishes on the kernel of
`v : O → k` extends to `k` along `v`. -/
theorem RingHom.exists_extension_quotient_ringOfIntegers {O k Ω : Type} [CommRing O] [Field k]
    [Field Ω] [IsAlgClosed Ω] {I : Ideal (𝓞 Ω)} (over_int : Algebra.IsIntegral ℤ k) {v : O →+* k}
    {f : O →+* 𝓞 Ω ⧸ I} (ker_le : ker v ≤ ker f) : ∃ g : k →+* 𝓞 Ω ⧸ I, g.comp v = f := by
  -- A partial extension is given by its graph in `k × A`. A maximal one is defined on all of `k`.
  set A := 𝓞 Ω ⧸ I
  let graphs := {G : Subring (k × A) | ∀ a, (0, a) ∈ G → a = 0}
  -- Two maps from one ring trace out a graph if the second vanishes where the first does.
  have trace {E : Type} [CommRing E] {φ : E →+* k} {ψ : E →+* A} (le : ker φ ≤ ker ψ) :
      (φ.prod ψ).range ∈ graphs := by
    rintro a ⟨c, eq⟩
    obtain ⟨zero, rfl⟩ := Prod.mk.inj eq
    exact le zero
  -- The union of a chain of graphs is a graph, so Zorn's lemma applies.
  obtain ⟨G, above, hG⟩ : ∃ G, (v.prod f).range ≤ G ∧ Maximal (· ∈ graphs) G := by
    refine zorn_le_nonempty₀ graphs ?_ _ (trace ker_le)
    refine fun C subset chain G₀ mem₀ ↦ ⟨sSup C, fun a ha ↦ ?_, fun _ ↦ le_sSup⟩
    obtain ⟨G, mem, ha⟩ := (Subring.mem_sSup_of_directedOn ⟨G₀, mem₀⟩ chain.directedOn).1 ha
    exact subset mem a ha
  -- The projection `p` of `G` to `k` is injective; the partial extension is `q ∘ p⁻¹`.
  let p := (fst k A).domRestrict G
  let q := (snd k A).domRestrict G
  have injective : Function.Injective p := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨⟨x, a⟩, mem⟩ (rfl : x = 0)
    simp [hG.prop a mem]
  -- The domain of the partial extension is a field, as `k` is integral over it.
  let := p.toAlgebra
  have : Algebra.IsIntegral G k := .tower_top ℤ
  let : Field G := (isField_of_isIntegral_of_isField injective (Field.toIsField k)).toField
  -- Send `x` to a root `a` of its minimal polynomial. With `(x, a)`, `G` generates a graph `G'`.
  have surjective : Function.Surjective p := fun x ↦ by
    have integral := Algebra.IsIntegral.isIntegral (R := G) x
    obtain ⟨a, root⟩ : ∃ a, (minpoly G x).eval₂ q a = 0 :=
      (minpoly.monic integral).exists_eval₂_eq_zero_quotient (minpoly.degree_pos integral).ne' q
    let G' := ((eval₂RingHom p x).prod (eval₂RingHom q a)).range
    have graph : G' ∈ graphs := trace fun F hF ↦
      eval₂_eq_zero_of_dvd_of_eval₂_eq_zero q a (minpoly.dvd G x hF) root
    have le : G ≤ G' := fun y hy ↦ ⟨C ⟨y, hy⟩, by simp [p, q]⟩
    have mem : (x, a) ∈ G := hG.le_of_ge graph le ⟨X, by simp⟩
    exact ⟨⟨(x, a), mem⟩, rfl⟩
  let e : G ≃+* k := .ofBijective p ⟨injective, surjective⟩
  refine ⟨q.comp e.symm, ext fun c ↦ ?_⟩
  exact congrArg q (e.symm_apply_apply ⟨(v c, f c), above ⟨c, rfl⟩⟩)
