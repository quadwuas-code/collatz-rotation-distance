import New.Lift.Pencil.Profiles

/-!
# Conditions for the pairs `(X + s Y, Y)`

Let `A` be the filtration cone over a number field `F`, and `X`, `Y` random vectors over `𝓞 F`.
Weigh the digits in a large prime base, the `i`-th digit of `X + s Y` by `aᵢ(μ)` and that of `Y` by
`cᵢ(μ)`, with `a₀ ≥ c₀ ≥ a₁ ≥ ⋯`. This gives digit points `x_s` of `A`, a *pencil*. Their
counterparts for uniform residues modulo the large prime are the fibres of a filtration by
subbundles on `ℙ¹`, of degree at most `d = ∑ ∫ (a - c) dμ`. A *condition* `(s, y, b)`
(`IsLocalDegreeCondition`) says that the point `y`, as a weighted flag at `s`, adds at least `b` to
the parabolic degree of this filtration. This file of `New.Lift.Pencil` (step 6, *Lift*) finds
conditions.

Main result (`isCondition_smul_of_eq_one`): let `y` *absorb* `X + s Y` (beside `y`, translation by
it is not seen) in weights of compact support that are one where `a ≠ 0`; example, for weights at
most one and `X`, `Y` that depend on finitely many sites: `info A (X + s Y)`, of squared norm the
entropy. Then
`t y` is a condition at `s` with `b = t ∑ ∫ c dμ / μ + ∑ ∫ (min t μ) (a - c) dμ / μ`, less an error
that is zero at full norm; `isCondition_of_absorbsTranslation` allows other weights. Used in
`Residue.OneDigit`, `FullNorm.Shear`, `Zeta.FixedPrime.Swap` and
`Zeta.HeightUpperBound.Tree.FourLines`. There `a - c` may be one digit over a short interval about
`μ`: the degree is `μ` for each unit of `dμ / μ`.
-/

open NumberField Function Discrete CatZeroCone ModP DigitProfile ParabolicBundle
  MeasureTheory LimitBundleFiltration Filter
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

namespace FiltrationCone.IsPencilProfile

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a c : κ → DigitProfile} {W : SampleSpace → κ ⊕ κ → 𝓞 F}
  {s : OnePoint (𝓞 F)} {y : A} {t ε : ℝ≥0} (ha : IsPencilProfile a c)
include ha

/-- **Absorbing points are conditions.** The *first member* (`line`) at `s` of `W = (X, Y)` is
`T = X + s Y`, or `Y` at infinity. Let `x(E)` weigh the digits of a uniform residue `E` by weights
`e` of compact support, and let `x(E + T) ∔ y = x(E) ∔ y` modulo large primes (`AbsorbsTranslation`)
for a point `y`. Then `y` acts as the weight `e` on the first member. Let `b ≤ min e μ` where
`a ≠ c`. Then `y` is a condition at `s` (as a weighted flag there it adds `β` to the parabolic
degree) for every `β ≤ ⟨c, e⟩ + ⟨a - c, b⟩ - ε ‖e‖`, where the pairs `(X + u Y, Y)` at integers `u`
have full norm up to `ε` (`HasFullNorm`). -/
theorem isCondition_of_absorbsTranslation {e b : κ → DigitProfile}
    (compact : IsCompactlySupported e)
    (absorbs : A.AbsorbsTranslation e (line s ∘ W) (A.reduce y))
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ e x i μ ∧ b x i μ ≤ μ) {β}
    (le : β + ε * profileNorm e ≤ profileInner c e + ha.gapIntegral b) :
    IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s β y ε := by
  -- Take the weights `C = (e, 0)`, which vanish on the second members and have the norm of `e`.
  let C := Sum.elim e (0 : κ → _)
  have top : A.AbsorbsTranslation C (taylorCoordsAt s ∘ W) (A.reduce y) :=
    absorbs.of_forall_eq (Sum.rec (fun x _ => ⟨x, rfl, rfl⟩) (by simp [C]))
  have value : (linearPolynomialCoords κ).ForcesLocalParabolicDegree (Sum.elim a c) C
      (profileInner c e + ha.gapIntegral b) := ha.forcesLocalParabolicDegree gap
  have norm_eq : profileNorm C = profileNorm e := by simp [C, profileNorm]
  exact ⟨C, _, compact.sumElim (compact.of_le zero_le), top, value.mono (by simpa [norm_eq])⟩

/-- The case of the weights `t e`, where `e` is one wherever `a ≠ 0` (`IsSupportedIn`) and `y`
absorbs the first member in `e`. Then `t y` is a condition with every bound
`β ≤ t profileMass c + g - t ε ‖e‖`, where `profileMass c = ∑ ∫ c dμ / μ` and
`g = ∑ ∫ min t μ (a - c) dμ / μ` (`gapWeight`). -/
theorem isCondition_smul_of_eq_one {e : κ → DigitProfile}
    (compact : IsCompactlySupported e) (one : ∀ x, (a x).IsSupportedIn (e x))
    (absorbs : A.AbsorbsTranslation e (line s ∘ W) (A.reduce y)) {β}
    (le : β + t * (ε * profileNorm e) ≤ t * profileMass c + ha.gapWeight t) :
    IsLocalDegreeCondition (linearPolynomialCoords κ) (Sum.elim a c) W s β (t • y) ε := by
  -- The point `t y` absorbs in `t e`, which is `t` on the gaps. So `b = min t μ` serves.
  have scaled : A.AbsorbsTranslation (t • e) (line s ∘ W) (A.reduce (t • y)) :=
    A.isConeEmbedding_reduce.map_smul .. ▸ absorbs.smul t
  let b := onAllDigits (.ramp t)
  have gap (x i μ) (ne : a x i μ ≠ c x i μ) : b i μ ≤ (t • e) x i μ ∧ b i μ ≤ μ := by
    simp [b, one x (ha.ne_zero ne), Profile.ramp, (ha.pos_of_ne ne).le]
  have mass_eq : profileInner c e = profileMass c :=
    profileInner_eq_profileMass fun x => (one x).of_le (ha.le x)
  refine ha.isCondition_of_absorbsTranslation (compact.smul t) scaled gap ?_
  rwa [profileNorm_smul, profileInner_smul_right, mass_eq, mul_left_comm]

end FiltrationCone.IsPencilProfile
