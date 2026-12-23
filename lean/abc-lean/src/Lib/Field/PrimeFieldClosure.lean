import Mathlib

/-!
# Frobenius on the algebraic closure of a prime field

The algebraic closure `𝔽̄_p` of `𝔽_p` is written `𝔽̄_[p]`. Each element lies in a finite field
`𝔽_{p ^ f}`, so it is fixed by `x ↦ x ^ p ^ f`. Since `f` divides `n!` for large `n`, each point
of the projective line over `𝔽̄_p` is fixed by `x ↦ x ^ p ^ n!` for all large `n`
(`OnePoint.eventually_map_pow_factorial_eq_self`). This is used for Harder–Narasimhan filtrations
of parabolic bundles, to pull back by powers of Frobenius that fix the marked points.
-/

open Filter IntermediateField

/-- The algebraic closure `𝔽̄_p` of the field with `p` elements. -/
notation "𝔽̄_[" p "]" => AlgebraicClosure (ZMod p)

/-- Each point of the projective line over the algebraic closure of `𝔽_p` is fixed by
`x ↦ x ^ p ^ n!` for all sufficiently large `n`. -/
theorem OnePoint.eventually_map_pow_factorial_eq_self {p : ℕ} [Fact p.Prime] (s : OnePoint 𝔽̄_[p]) :
    ∀ᶠ n : ℕ in atTop, s.map (· ^ p ^ n.factorial) = s := by
  obtain _ | s := s
  · exact .of_forall fun _ => rfl
  -- The element `s` lies in a finite field, which Frobenius permutes. So `s` has a period `f`.
  have : Finite (ZMod p)⟮s⟯ := Module.finite_of_finite (ZMod p)
  obtain ⟨f, pos, periodic⟩ :=
    (frobenius (ZMod p)⟮s⟯ p).injective.mem_periodicPts (AdjoinSimple.gen (ZMod p) s)
  filter_upwards [eventually_ge_atTop f] with n le
  have fixed := (periodic.trans_dvd (Nat.dvd_factorial pos le)).eq
  rw [iterate_frobenius] at fixed
  exact congr(OnePoint.some $(fixed).1)
