import New.Lift.DigitPoint.ParabolicDegree
import New.ModP.DigitProfile.Window

/-!
# Profiles of a pencil and their local parabolic degrees

This file of `New.Lift.Pencil` computes, with integrals alone, the values of the conditions that
`Pencil.Pairs` finds. Let `X`, `Y` be random vectors of integers of a number field, with coordinates
indexed by `κ`. A *digit profile* `a₀ ≥ a₁ ≥ ⋯ ≥ 0` of functions of a real `μ > 0` weighs the digits
of one coordinate in a large prime base `P`; `a`, `c`, `e` are families of them, one for each
coordinate. Put `⟨a, b⟩ = ∑ ∫ a b dμ / μ` and `profileMass a = ∑ ∫ a dμ / μ`. For uniform residues,
`a` on `X + s Y` and `c` on `Y` with `a₀ ≥ c₀ ≥ a₁ ≥ ⋯` give the fibres at `s` of a filtration by
subbundles on `ℙ¹` modulo `P`. On the *gaps*, the coordinates, digits and `μ` with `a ≠ c`, it acts
like the line subbundle spanned by `(1, T ^ μ)`, with a quotient of degree `μ`, on which a weight
`t` on the fibre at `0` gains `min t μ`.

Main result (`IsPencilProfile.forcesLocalParabolicDegree`): for `a` of compact support, `e` on
`X + s Y`, as a parabolic weight at `s`, has local parabolic degree at least `⟨c, e⟩ + ⟨a - c, b⟩`
if `b ≤ min e μ`. Here this is an inequality of integrals (`ForcesLocalParabolicDegree`):
`e = e' + e''` with `e' ≤ μ` and the bound at most `⟨a, e'⟩ + ⟨c, e''⟩`;
`ForcesLocalParabolicDegree.mul_le_localParabolicDegree` turns it into a bound
for a degree. The last term integrates over the gaps (`gapIntegral`); for constant `e = t` and
`b = min t μ` it is `gapWeight t`.
-/

open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile ParabolicBundle Filter MeasureTheory
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  {a c : κ → DigitProfile}

namespace FiltrationCone

/-! ### Coordinates at a point -/

section TaylorCoords

omit [NumberField F]

export SpectralMeasure (linearPolynomialCoords)

/-- The passage to the coordinates at the point `s` of the projective line. It sends a pair of
vectors `(X, Y)` to `(X + s Y, Y)`, the Taylor coefficients at `s` of the polynomial `X + Y T`
(`linearPolynomialCoords`), and to `(Y, X)` at infinity. -/
abbrev taylorCoordsAt (s : OnePoint (𝓞 F)) : (κ ⊕ κ → 𝓞 F) ≃ₗ[𝓞 F] κ ⊕ κ → 𝓞 F :=
  (linearPolynomialCoords κ).chart s

/-- The line `X + s Y` of a pair `(X, Y)`, or `Y` for `s = ∞`: the first member of the pair in the
coordinates at `s`. -/
abbrev line (s : OnePoint (𝓞 F)) : (κ ⊕ κ → 𝓞 F) →ₗ[𝓞 F] κ → 𝓞 F :=
  .funLeft _ _ .inl ∘ₗ (taylorCoordsAt s).toLinearMap

end TaylorCoords

/-! ### The profiles of a pencil -/

variable (a c) in
/-- The profiles `a` and `c` that may be put on the two members of the pairs `(X + s Y, Y)` to form
a pencil: they interlace, so `c` lies between `a` and its shift by one digit, and `a` has compact
support. Example: `a` is one on the digit `0` over `(1, 2]` and zero elsewhere, and `c = 0`. -/
structure IsPencilProfile : Prop where
  compact : IsCompactlySupported a
  /-- The weights satisfy `a₀ ≥ c₀ ≥ a₁ ≥ c₁ ≥ ⋯`. -/
  interlaced : ∀ x, Interlaced (a x) (c x)

namespace IsPencilProfile

variable (h : IsPencilProfile a c)
include h

section

omit [Fintype κ]

theorem le : c ≤ a := fun x => (h.interlaced x).le

theorem compact_right : IsCompactlySupported c := h.compact.of_le h.le

/-- Where `a` and `c` differ, the larger weight `a` is not zero. -/
theorem ne_zero {x i μ} (ne : a x i μ ≠ c x i μ) : a x i μ ≠ 0 :=
  (((h.interlaced x).le i μ).lt_of_ne' ne).ne_bot

/-- The profiles `a` and `c` differ only at positive parameters. -/
theorem pos_of_ne {x i μ} (ne : a x i μ ≠ c x i μ) : 0 < μ :=
  let ⟨pos, inside⟩ := h.compact
  let ⟨_, lo_lt, _⟩ := (inside x).mem_box (h.ne_zero ne)
  pos.trans lo_lt

end

theorem isCompactlySupported : IsCompactlySupported (Sum.elim a c) :=
  h.compact.sumElim h.compact_right

/-! ### Integration over the gaps -/

/-- Integration over the gaps: the linear form `G b = ⟨a - c, b⟩`, the sum over `κ` and the digits
of `∫ b (a - c) dμ / μ`. It is monotone and sees `b` only where `a ≠ c`. The degree bound of a
pencil is a value of `G`, and the bounds for its local parabolic degrees are `⟨c, e⟩ + G b`. -/
def gapIntegral : (κ → DigitProfile) →ₗ[ℝ≥0] ℝ where
  toFun b := profileInner a b - profileInner c b
  map_add' b b' := by
    rw [profileInner_add_right h.compact, profileInner_add_right h.compact_right]
    ring
  map_smul' t b := by simp [profileInner_smul_right, NNReal.smul_def, mul_sub]

theorem gapIntegral_one : h.gapIntegral 1 = profileMass a - profileMass c := rfl

/-- If `b ≤ b'` wherever `a ≠ c`, then `G b ≤ G b'`. -/
theorem gapIntegral_mono {b b' : κ → DigitProfile}
    (le : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ b' x i μ) : h.gapIntegral b ≤ h.gapIntegral b' :=
  profileInner_sub_le_sub h.compact h.le le

/-- The gap weight `G (min t μ)`, what a constant weight `t` gains on the gaps.
(`onAllDigits (.ramp t)` is the rising profile `min t μ` on every digit.) Below the gaps it is
`t (profileMass a - profileMass c)`, and above them `∑ ∫ (a - c) dμ`, the degree bound of the
pencil. If `a - c` is one on one digit over `(l, l']`, then it is `t log (l' / l)` for `t ≤ l` and
`l' - l` for `t ≥ l'`. -/
abbrev gapWeight (t : ℝ≥0) : ℝ := h.gapIntegral fun _ => onAllDigits (.ramp t)

/-- If `a ≠ c` only at `μ ≥ t`, the weight `t` gains at least `t` times the mass of `a - c`. -/
theorem mul_profileMass_le_add_gapWeight {t : ℝ≥0} (below : ∀ x i μ, a x i μ ≠ c x i μ → t ≤ μ) :
    t * profileMass a ≤ t * profileMass c + h.gapWeight t := by
  -- On the gaps `t ≤ min t μ`. Integrate this.
  have le : h.gapIntegral (t • 1) ≤ h.gapWeight t := h.gapIntegral_mono fun x i μ ne => by
    simp [Profile.ramp, ← NNReal.coe_le_coe, below x i μ ne]
  rwa [map_smul, gapIntegral_one, smul_sub, sub_le_iff_le_add'] at le

/-- If `a` and `c` differ only at parameters `μ ≤ t`, the degree bound `∑ ∫ (a - c) dμ` of the
pencil is at most `∑ ∫ min t μ * (a - c) dμ / μ` (`gapWeight`). -/
theorem orbitDegreeBound_le_gapWeight {t : ℝ≥0}
    (above : ∀ x i μ, a x i μ ≠ c x i μ → μ ≤ t) :
    (linearPolynomialCoords κ).orbitDegreeBound (Sum.elim a c) ≤ h.gapWeight t := by
  obtain @⟨n, l, T, pos, inside⟩ := h.isCompactlySupported
  -- On the support `min T μ = μ`, so products with this weight are integrals for `dμ`.
  calc
    _ = h.gapWeight T.toNNReal := by
      rw [SpectralMeasure.PolynomialCoords.orbitDegreeBound_eq (ω := onAllDigits (.ramp _))
        fun x => (inside x).ramp_eq pos]
      simp [gapWeight, gapIntegral, profileInner, logInner_smul_right]
    _ ≤ h.gapWeight t := h.gapIntegral_mono fun x i μ ne => by
      simp [Profile.ramp, Real.toNNReal_le_iff_le_coe.2 (above x i μ ne)]

/-- **The local parabolic degree of a profile.** Let the filtration have the weights `a` on
`X + s Y` and `c` on `Y`, interlaced and of compact support (`IsPencilProfile`). Then the parabolic
weight with the profiles `e` on `X + s Y` and zero on `Y` has local parabolic degree
(`ForcesLocalParabolicDegree`) at least `⟨c, e⟩ + ⟨a - c, b⟩` for every `b` that
is at most `min e μ` on the gaps; the last term is `gapIntegral`. -/
theorem forcesLocalParabolicDegree {e b : κ → DigitProfile}
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → b x i μ ≤ e x i μ ∧ b x i μ ≤ μ) :
    (linearPolynomialCoords κ).ForcesLocalParabolicDegree (Sum.elim a c) (Sum.elim e 0)
      (profileInner c e + h.gapIntegral b) := by
  -- Let `b ≤ t`. Split `e` into its part `low` up to `min t μ` and the excess `high`. The pair
  -- `(low, 0)` has small gaps, and `(high, 0)` is the reversal of the rising `(0, high)`. This
  -- gives the bound `⟨a, low⟩ + ⟨c, high⟩`.
  obtain ⟨t, bounded⟩ := exists_le_smul_one b
  let low (x) := e x ⊓ onAllDigits (.ramp t)
  let high (x) := (e x).excessOver (.ramp t)
  have split : e = low + high := funext fun x => (inf_add_excessOver ..).symm
  have small : (linearPolynomialCoords κ).HasSmallGaps (Sum.elim low 0) :=
    .linear fun x i μ pos => by simp [low, Profile.ramp, pos.le]
  have le (x i μ) (ne : a x i μ ≠ c x i μ) : b x i μ ≤ low x i μ := by
    simpa [low, Profile.ramp, gap x i μ ne, Real.le_toNNReal_iff_coe_le (h.pos_of_ne ne).le]
      using bounded x i μ
  have value := calc profileInner c e + h.gapIntegral b
    _ ≤ profileInner c e + (profileInner a low - profileInner c low) :=
        add_le_add_right (h.gapIntegral_mono le) _
    _ = profileInner a low + profileInner c high := by
        rw [split, profileInner_add_right h.compact_right]
        ring
    _ = profileInner (Sum.elim a c) (Sum.elim low 0) +
        profileInner (Sum.elim a c) (Sum.elim 0 high) := by simp
  refine ⟨Sum.elim low 0, Sum.elim 0 high, ?_, small, .linear fun _ => zero_le, value⟩
  ext1 (x | x) <;> simp [split]

end IsPencilProfile

variable {t : ℝ≥0}

/-! ### Dropping a strip of the gaps -/

variable (a c t) in
/-- The cut at `t`: the profiles equal to `a` at the parameters `μ > t` and to `c` at `μ ≤ t`, so
that they differ from `c` only above `t`. In use `p` is the fixed prime, `a ≠ c` only on an interval
`(l, p l]` and `t > l`; the cut differs from `c` only on `(t, p l]`, of ratio less than `p`, as
`NarrowPencil` asks. As `t` decreases to `l`, digit points of vectors of full norm tend to those
for `a` (`tendsto_digitPoint_cutBelow`). -/
def cutBelow (x : κ) : DigitProfile :=
  Profile.indicator 1 (Set.Ioi t) measurableSet_Ioi • a x +
    Profile.indicator 1 (Set.Iic t) measurableSet_Iic • c x

section Cut

omit [Fintype κ]

theorem cutBelow_apply (x i μ) : cutBelow a c t x i μ = if t < μ then a x i μ else c x i μ := by
  cases lt_or_ge (t : ℝ) μ <;> simp [cutBelow, *]

/-- The cut at `t` differs from `c` only where `a` does, above `t`. -/
theorem lt_and_ne_of_cutBelow_ne {x i μ} (ne : cutBelow a c t x i μ ≠ c x i μ) :
    t < μ ∧ a x i μ ≠ c x i μ := by grind [cutBelow_apply]

theorem cutBelow_mem_Icc (le : c ≤ a) : cutBelow a c t ∈ Set.Icc c a := by
  constructor <;> intro x i μ <;> grind [cutBelow_apply, le x i μ]

end Cut

/-- Let the random vector `V` have full norm for `a`: its limit digit filtration has the `L²` norm
of `a`, the largest possible (`HasFullNorm`). Let `c ≤ a`, with `a ≠ c` only at parameters `μ > t`.
Then the digit point of `V` for the cut of `a` at `s` (`cutBelow a c s`) tends to the digit point
for `a` as the variable `s` decreases to the fixed `t`. -/
theorem HasFullNorm.tendsto_digitPoint_cutBelow {V} (h : A.HasFullNorm a V) (le : c ≤ a)
    (gap : ∀ x i μ, a x i μ ≠ c x i μ → t < μ) :
    Tendsto (fun s => A.digitPoint (cutBelow a c s) V) (𝓝[>] t) (𝓝 (A.digitPoint a V)) := by
  -- The cuts tend to `a` pointwise, as they equal `a` at `μ` once `s < μ`.
  refine h.tendsto_digitPoint (fun _ => (cutBelow_mem_Icc le).2) le_rfl
    (.of_forall fun μ x i => ?_)
  obtain eq | ne := eq_or_ne (a x i μ) (c x i μ)
  · simp [cutBelow_apply, eq]
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [NNReal.continuous_coe.continuousWithinAt.eventually_lt_const (gap x i μ ne)]
      with s lt using by simp [cutBelow_apply, lt]

end FiltrationCone
