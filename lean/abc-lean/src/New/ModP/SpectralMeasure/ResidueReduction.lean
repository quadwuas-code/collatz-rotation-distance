import Lib.Probability.Independent

/-!
# Reduction of residues modulo `p ^ n`

This file has elementary facts on `ℤ / p ^ n` for the mod `p` part of the proof (step 5, *Digits*),
where a residue is read digit by digit in base `p`. The *reduction* (`ZMod.cast`) keeps the `j`
lowest digits of a residue; it is not the reduction modulo large primes
of step 6. For `j ≤ n` it is the surjective homomorphism `ℤ / p ^ n → ℤ / p ^ j` (`reductionHom`).
So it is *balanced*, that is, its fibres have one size, and it keeps uniform distribution
(`isBalanced_reduction`). Its kernel is `p ^ j ℤ / p ^ n` (`exact_nsmul_reductionHom`).
`SpectralMeasure.Defs` and `SpectralMeasure.Laws` use it to compare constructions for `n` and `j`
digits.
-/

open Function Discrete

/-- For `l ∣ m`, reducing a residue modulo `m` and then modulo `l` is reducing it modulo `l`. -/
theorem ZMod.cast_cast_of_dvd {q m l : ℕ} (h : l ∣ m) (x : ZMod q) :
    ((x.cast : ZMod m).cast : ZMod l) = x.cast := by
  rw [← intCast_cast x, cast_intCast h, intCast_cast]

namespace ModP

variable {p j n : ℕ}

/-- The reduction `ℤ / p ^ n → ℤ / p ^ j`, for `j ≤ n`, as an additive homomorphism. For `p = 2`,
`j = 2` it sends `13 mod 16` to `1 mod 4`. -/
abbrev reductionHom (h : j ≤ n) : ZMod (p ^ n) →+ ZMod (p ^ j) :=
  (ZMod.castHom (pow_dvd_pow p h) _).toAddMonoidHom

/-- For `j ≤ n` all fibres of the reduction have the same size (`IsBalanced`), so it takes uniform
random variables to uniform ones. -/
theorem isBalanced_reduction (h : j ≤ n) : IsBalanced (reductionHom (p := p) h) :=
  .of_surjective_addMonoidHom _ (ZMod.castHom_surjective (pow_dvd_pow p h))

/-- For `j ≤ n` the kernel of the reduction consists of the multiples of `p ^ j`. -/
theorem exact_nsmul_reductionHom (h : j ≤ n) :
    Exact (nsmulAddMonoidHom (p ^ j)) (reductionHom (p := p) h) := fun d => by
  constructor
  · -- An integer that represents `d` is divisible by `p ^ j`.
    obtain ⟨d, rfl⟩ := ZMod.intCast_surjective d
    intro zero
    obtain ⟨m, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd d (p ^ j)).1 (by simpa using zero)
    exact ⟨m, by simp⟩
  · rintro ⟨e, rfl⟩
    exact (map_nsmul ..).trans (ZModModule.char_nsmul_eq_zero ..)

end ModP
