import Lib.Field.PrimeFieldClosure

/-!
# The points of the projective line over the prime field

This file embeds `ℙ¹(𝔽_p)` in `ℙ¹(𝔽̄_p)` (`OnePoint.primeFieldPoint`). The projective line over a
field `K` is written `OnePoint K`, that is, `K ∪ {∞}`.

By Fermat's little theorem, the `p + 1` points of the image are fixed by every power `t ↦ t ^ p ^ f`
of Frobenius (`map_pow_primeFieldPoint`). They serve as the marked points of `ℙ¹` in `New.ModP`.
The first two lemmas, on families indexed by `ι ∪ {∞}`, serve for sums over these points.
-/

open OnePoint in
/-- A sum over `ι ∪ {∞}` is the term at `∞` plus the sum over `ι`. -/
theorem OnePoint.sum_eq_apply_infty_add_sum {ι A : Type*} [Fintype ι] [AddCommMonoid A]
    (f : OnePoint ι → A) :
    ∑ v, f v = f ∞ + ∑ a : ι, f a :=
  Fintype.sum_option f

/-- The type `ι ∪ {∞}` has one element more than `ι`. -/
theorem OnePoint.card_eq {ι : Type*} [Fintype ι] : Fintype.card (OnePoint ι) = Fintype.card ι + 1 :=
  Fintype.card_option

namespace OnePoint

variable {p : ℕ} [Fact p.Prime]

variable (p) in
/-- The inclusion of `ℙ¹(𝔽_p)` in `ℙ¹(𝔽̄_p)`. -/
noncomputable def primeFieldPoint : OnePoint (ZMod p) ↪ OnePoint 𝔽̄_[p] :=
  ⟨OnePoint.map (ZMod.castHom (dvd_refl p) _),
    Option.map_injective (ZMod.castHom (dvd_refl p) _).injective⟩

/-- The points of `ℙ¹(𝔽_p)` are fixed by the power `t ↦ t ^ p ^ f` of Frobenius. -/
theorem map_pow_primeFieldPoint (f : ℕ) (s : OnePoint (ZMod p)) :
    (primeFieldPoint p s).map (· ^ p ^ f) = primeFieldPoint p s :=
  s.rec rfl fun a => congrArg OnePoint.some ((map_pow ..).symm.trans (by rw [ZMod.pow_card_pow]))

end OnePoint
