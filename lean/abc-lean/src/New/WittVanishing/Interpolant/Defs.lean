import Lib.Polynomial.Multivariate.Taylor
import New.WittVanishing.DigitHeight.SmallIntegers
import New.Model.Adelic.Pencil.FarPoint

/-!
# Hermite interpolants of numbers by polynomials over `ℤ`

This folder writes integers and fractions of a number field `F` as values of small polynomials over
`ℤ` with vanishing derivatives, for the fraction height bound (`FractionHeight.Main`, step 6(b) of
the overview). A polynomial `P` *interpolates* `y` at a point `τ`, the centre, if `P - y` vanishes
to order `n` at `τ` (`Interpolates`, the notion to remember). The use: for a small random integer
`G` the Taylor coefficients of `G P` at `τ` of order below `n` are `G y` and zeros. Their lowest `n`
digits in a large prime base define a limit of filtrations over `F`, which has a height. At small
integer centres this height is negligible if `P` is small, and interpolation on `ℙ¹` carries the
bound to a centre such as `τ = 1 / q` at the cost of a local term at the primes of `q`. Order `n` is
needed, as `n` digits of a value can be moved along `ℙ¹` only together with `n - k` digits of the
Taylor coefficient of order `k` (`isInterlacedWithSmallGaps_low`). Read this file, then `Fractions`,
which interpolates fractions `m x / t₀ ^ r` with a fixed factor `m` (`IsCentre.hasInterpolant_div`,
the main theorem of the folder), then `Subrings`, which gives a sufficient condition for a ring to
have small interpolants.

Besides the bounds on an interpolant (`HasInterpolant`) this file gives the condition `IsFarChain`
on a centre `(t i / q i)` under which `FractionHeight.Jets` moves an expansion to it. It is also
read by `FractionHeight.TaylorCoefficients`.
-/

open NumberField Discrete DigitHeight Finset Function Matrix ParabolicBundle MvPolynomial

noncomputable section

namespace FractionHeight

variable {R ι : Type} [CommRing R] {n k : ℕ} {τ : ι → R} {y : R} {B : ℝ}

variable (n k τ y B) in
/-- The number `y` has an interpolant over `ℤ` at `τ` to order `n`, of total degree at most `k` with
coefficients of absolute value at most `B`. Critical values (`IsCriticalValue`) are the integers of
`F` that have an interpolant at an integral point. -/
def HasInterpolant : Prop :=
  ∃ P : MvPolynomial ι ℤ, (P.map (Int.castRingHom R)).Interpolates τ n y ∧ P.totalDegree ≤ k ∧
    ∀ e, |(P.coeff e : ℝ)| ≤ B

theorem HasInterpolant.mono (h : HasInterpolant n k τ y B) {k' B'} (hk : k ≤ k') (hB : B ≤ B') :
    HasInterpolant n k' τ y B' :=
  h.imp fun _ => .imp_right (.imp (·.trans hk) fun le e => (le e).trans hB)

end FractionHeight

namespace DigitHeight.HeightScales

variable {F ι : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n)

/-- A *far chain*: a centre with coordinates `t i / q i`, all conjugates of absolute value at most
`1 / 2` and so far from `-1, -2, …`, whose denominators are bounded and share a base `ℓ`. A height
bound for Taylor coefficients is moved to such a centre one variable at a time. The move of the
variable `i` interpolates on `ℙ¹` from the points `∞, -1, …, -K` to `t i / q i`
(`lipschitzHeight_farFibre_le`). The earlier moves have left local terms at the primes of their
denominators. These primes must divide `q i`, so that there the fraction is near `∞` and away from
the finite points; one denominator may have further primes, and its variable is moved last. An
example is `(1 / 10, 1 / 2, 3 / 8)` with `ℓ = 2`. The scales of `S` are `W ≪ U ≪ J`: `W` for
degrees, `U` for weights, `J` the unit of height. It is unrelated to vanishing chains. -/
structure IsFarChain (t : ι → 𝓞 F) (q : ι → ℕ) : Prop where
  /-- `q i > 0` is prime to `t i` and at least twice its house. -/
  far i : HasDominantDenominator (t i) (q i)
  /-- A base `ℓ` divides all denominators, and all but one, `q o`, are powers of it. -/
  exists_base : ∃ ℓ o, (∀ i, ℓ ∣ q i) ∧ ∀ j ≠ o, q j ∈ Submonoid.powers ℓ
  /-- The denominators are at most `e ^ (W³ J)`. -/
  log_le i : Real.log (q i) ≤ S.W ^ 3 * S.J

variable {S} in
/-- The variables of a far chain can be moved in an order in which the denominators met so far
divide a power of the next one. -/
@[elab_as_elim]
theorem IsFarChain.induction [DecidableEq ι] {t q} (h : S.IsFarChain t q) {p : Finset ι → Prop}
    (empty : p ∅)
    (insert : ∀ i I, i ∉ I → (∃ m : ℕ, ∏ l ∈ I, q l ∣ q i ^ m) → p I → p (insert i I)) (I) :
    p I := by
  -- The variable `o` whose denominator may have further primes comes last, so it is not in `I`,
  -- and the denominators met so far are powers of `ℓ`.
  obtain ⟨ℓ, o, dvd, mem⟩ := h.exists_base
  refine I.induction_on_max_value (fun l => if l = o then 1 else 0) empty
    fun i I notMem last => insert i I notMem ?_
  obtain ⟨m, eq⟩ : ∏ l ∈ I, q l ∈ Submonoid.powers ℓ :=
    prod_mem fun l hl => mem l (by grind [last l hl])
  exact ⟨m, eq.symm.dvd.trans (pow_dvd_pow_of_dvd (dvd i) m)⟩

end DigitHeight.HeightScales
