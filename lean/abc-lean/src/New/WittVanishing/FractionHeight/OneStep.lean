import New.WittVanishing.DigitHeight.FarPencilLaw
import New.WittVanishing.DigitHeight.DigitUniformTuple
import New.Lift.FullNorm.Interpolation

/-!
# One step of interpolation, from small integers to a fraction

This file is the basic move of the fraction height bound: it carries a bound for heights of digit
points from small integer centres to one fraction `t / Q` with `2 house t ≤ Q`. For an integer `u`
of mean log norm `ν`, the pairing `b_u(y, η)` is the fall in the height of `y` when the lattice at
the primes of `u` becomes `∑ u ^ (-a) η_a`; the excess is `e_u = b_u - ν ⟪y, η⟫` and the defect
`δ_u = ν (‖y‖² + ‖η‖²) / 2 - b_u`. The scales are `U ≪ J` (`HeightScales`); `K = U ^ 38` counts the
marked points `-1, …, -K` of `ℙ¹`, and `θ = J / U⁸` is the error.

Let `ξ s` be the digit points, for the same weights `A`, of random tuples `E s`, such as the Taylor
coefficients at `s` of a random polynomial. For certain weights `C` let all `E s` have the same
digit point `ω`. Let the Harder–Narasimhan fibre at `t / Q` of `z v = ω, ξ (-1), …, ξ (-K)` be
`w = K x` with `x = ξ (t / Q) ∔ ω / K`. Let `t / Q` be reduced, with `log Q ≤ U J`, let `ω` have
negligible height, and let the weights be moderate (all this is `IsInterpolable`). Main result
(`htSubExcess_add_defect_le`): if the `ξ N`, `N ∈ ℤ`, `|N| ≤ exp U`, have height at most `b` for the
Lipschitz constant `(c + U ^ 11) Λ ≤ U ^ 13 Λ`, then `x` has height at most
`b + e_Q(x, ω) + θ` for `c Λ`; a denominator `a` left by earlier steps, which divides a power of `Q`
and has `log a ≤ U J`, becomes `a Q`. For the pencil law says, up to an error,
`ht w + log Q ‖w‖² ≤ ∑ ht (z v) + ∑ b_{u v}(w, z v)` for `u v = Q, t + Q, …, t + K Q`, and the term
`log Q ‖w‖²` cancels the pairings up to that excess. Nothing is left over for defects, so if the
`ξ N` have negligible height, the centres `t / Q` and `-1`, congruent modulo `t + Q`, give nearly
the same lattices at `t + Q` (`defect_le`). Read by `Jets` and `Main`; `defect_le` is used in
`FiltrationLiouville.Fractions`.
-/

open NumberField Discrete CatZeroCone Finset ParabolicBundle FiltrationCone Subring
  ModP SpectralMeasure DigitHeight.DigitWeight
open scoped NNReal RealInnerProductSpace

noncomputable section

/-- The defect of a pairing is Lipschitz in its first argument on bounded sets. -/
theorem CatZeroCone.BusemannPairing.defect_sub_defect_le {X : Type*} [CatZeroCone X] {ν : ℝ}
    (P : BusemannPairing X ν) (y y' x : X) :
    P.defect y x - P.defect y' x ≤ ν * (‖y‖ + ‖x‖) * dist y y' := by
  have weight_nonneg := P.weight_nonneg
  unfold defect
  rw [dist_comm]
  linear_combination ν / 2 * norm_sq_sub_norm_sq_le y y' + P.pair_sub_pair_le_mul_dist_left y' y x

namespace DigitHeight.HeightScales

variable {F σ : Type} [Field F] [NumberField F] [Fintype σ] {n : ℕ} {S : HeightScales F n}
  {t : 𝓞 F} {c : ℝ≥0} {Q a : ℕ} {E : 𝓞 F → S.DigitUniformTuple σ} {A C : σ → DigitWeight n}
  {ω y : S.toFiltrationCone}

/-! ### Height less excess -/

variable (c a ω y) in
/-- The height of `y` for the Lipschitz constant `c Λ`, less its excess with `ω` at the primes of
`a`: the part of the height that denominators `a` along `ω` leave unexplained. For `c = 1` it is the
`residualHeight` of `FiltrationLiouville.Main` without its term in the norm. -/
def htSubExcess : ℝ := lipschitzHeight (c * S.Λ) y - (S.divisorPairing a).excess y ω

/-- For a point of height at most `J / U ^ 24` the height less excess is at most `θ = J / U⁸`, also
when the Lipschitz constant is raised by a factor up to `U ^ 13`. -/
theorem htSubExcess_le_θ (low : HasNegligibleHeight y) (le : c ≤ S.U ^ 13) :
    htSubExcess c a ω y ≤ S.θ :=
  calc _ ≤ lipschitzHeight (c * S.Λ) y :=
        sub_le_self _ (sub_nonneg.2 (BusemannPairing.inner_le ..))
    _ ≤ (S.U ^ 13 : ℝ≥0) * S.ht y :=
        lipschitzHeight_le_mul (S.scales.le_monomial (x := 1) (y := S.U ^ 13)) (by grw [le])
    _ ≤ S.θ := by
        grw [low.ht_le]
        exact S.scales.le_monomial (x := S.U ^ 13 * _)

/-- **General position**: the pairing of a short point `y` with a low point `ω` at the primes of `a`
exceeds `log a ⟪y, ω⟫` by at most the height of `y` plus the error `θ = J / U⁸`. Here `ω` has height
at most `J / U ^ 24` and norm at most `U²`, `‖y‖ ≤ U³`, `log a ≤ U J`, and the Lipschitz constant of
the height is at least `Λ`. -/
theorem neg_θ_le_htSubExcess (log_le : Real.log a ≤ S.U * S.J) (low : HasNegligibleHeight ω)
    (one_le : 1 ≤ c) (short : ‖y‖ ≤ S.U ^ 3) : -S.θ ≤ htSubExcess c a ω y := by
  have lipschitz : S.U ^ 4 * S.J ≤ (c * S.Λ : ℝ≥0) := by
    grw [← one_le, one_mul]
    exact S.scales.le_monomial
  have J_pos := S.J_pos
  rw [htSubExcess, neg_le_sub_iff_le_add]
  calc _ ≤ lipschitzHeight (c * S.Λ) y + S.J / S.U ^ 11 * ‖y‖ := low.excess_le (by simpa) lipschitz
    _ ≤ lipschitzHeight (c * S.Λ) y + S.J / S.U ^ 11 * S.U ^ 3 := by grw [short]
    _ ≤ _ := add_le_add_right S.scales.le_monomial _

/-- Let `⟪s, ω⟫ ≤ ⟪x, ω⟫ + ⟪y, ω⟫` and `log a · ‖ω‖ ≤ Λ`. Then the height less excess of `s` is at
most the sum of those of `x` and `y`, plus `4 Λ` times the distance from `s` to the sum `x ∔ y`.
This is the product formula `IsLocalSum.lipschitzHeight_coneAdd_sub_le` for denominators `a` along
`ω`, which raises the Lipschitz constant of the height from `3 Λ` to `5 Λ`. -/
theorem htSubExcess_le_add {s x : S.toFiltrationCone} (le : Real.log a * ‖ω‖ ≤ S.Λ)
    (product : ⟪s, ω⟫ ≤ ⟪x, ω⟫ + ⟪y, ω⟫) : htSubExcess 3 a ω s ≤
      htSubExcess 5 a ω x + htSubExcess 5 a ω y + 4 * S.Λ * dist s (x ∔ y) := by
  let P := S.divisorPairing a
  have moved : IsLocalSum S.Λ (P.pair · ω) := isLocalSum_divisorPairing (by simpa)
  -- Move from `s` to `x ∔ y`: the height is `3 Λ`-Lipschitz and the pairing is `Λ`-Lipschitz.
  have split := calc lipschitzHeight (3 * S.Λ) s - P.pair s ω
    _ ≤ lipschitzHeight (3 * S.Λ) (x ∔ y) - P.pair (x ∔ y) ω + 4 * S.Λ * dist s (x ∔ y) := by
        grw [lipschitzHeight_le_add_dist (y := x ∔ y),
          moved.lipschitzWith.le_add_mul (x ∔ y) s, dist_comm (x ∔ y)]
        push_cast
        linarith
    _ ≤ lipschitzHeight (5 * S.Λ) x - P.pair x ω + (lipschitzHeight (5 * S.Λ) y - P.pair y ω) +
          4 * S.Λ * dist s (x ∔ y) := by
        grw [moved.lipschitzHeight_coneAdd_sub_le, show 3 * S.Λ + 2 * S.Λ = 5 * S.Λ by ring]
  unfold htSubExcess BusemannPairing.excess
  linear_combination split + mul_le_mul_of_nonneg_left product P.weight_nonneg

/-! ### Families of points that can be interpolated -/

/-- The number of finite marked points. It is large so that `ω / K` is short, and small enough that
`U ^ 11 Λ` bounds the Lipschitz constants, about `K U³ · U J`, of the terms of the pencil law. -/
local notation "K" => HeightScales.U S ^ 38

variable (Q ω) in
/-- The *marked-point weights*: the points of the cone placed at the marked points of `ℙ¹` to define
the Harder–Narasimhan fibre `farFibre`, namely `ω` at `∞` and `ζ (-v Q)` at `-v = -1, …, -K` (index
`i = v - 1`). In use `ζ s` belongs to the centre `s / Q`, hence the factor `Q`. -/
def markedPointWeights (ζ : 𝓞 F → S.toFiltrationCone) (v : Option (Fin K)) : S.toFiltrationCone :=
  v.elim ω fun i => ζ (Q * -(i + 1))

-- The points `ξ s` of the weights `A`, the data `z` at the marked points, and the point `𝐱` with
-- the further weights `C / K`.
local notation "ξ" s:max => DigitUniformTuple.point (E s) A
local notation "z" => markedPointWeights Q ω fun s => ξ s
local notation "𝐱" => DigitUniformTuple.point (E t) (A + (K : ℝ≥0)⁻¹ • C)

/-- **Interpolation at a fraction.** Let `t`, `Q` be coprime with `2 house t ≤ Q`. Let `ζ s` be the
digit point, for weights `a`, of the Taylor coefficients at `s` of random polynomials `W`; let these
act like uniform residues for `a` (`HasFullNorm`), and let `a` fall slowly with the order
(`IsInterlacedWithSmallGaps`). Let weights `b` rise with the order at least as fast as `a` can fall
(`IsDegreeBalancedBy`), let adding the reduction of `ω` make the digit filtrations of `b` invariant
under translation by `W` (`AbsorbsTranslation`), and let `⟪ζ t, ω⟫ ≤ ⟨a, b⟩`. Put `ω` at `∞` and
`ζ (-v Q)` at `-v`, `1 ≤ v ≤ K`. Then the Harder–Narasimhan fibre at `t / Q` is `ω ∔ K • ζ t`. -/
theorem farFibre_eq_coneAdd (far : HasDominantDenominator t Q) {κ : Type} [Fintype κ]
    {P : PolynomialCoords κ} {W : SampleSpace → κ → 𝓞 F} {a b : κ → DigitWeight n}
    {ζ : 𝓞 F → S.toFiltrationCone} (eq : ∀ s : 𝓞 F, S.digitPoint (a ·) (P.chart s ∘ W) = ζ s)
    (full : ∀ s : 𝓞 F, S.HasFullNorm (a ·) (P.chart s ∘ W))
    (ha : P.IsInterlacedWithSmallGaps (a ·)) (hb : P.IsDegreeBalancedBy (a ·) (b ·))
    (absorbs : S.AbsorbsTranslation (b ·) W (S.reduce ω))
    (product : ⟪ζ t, ω⟫ ≤ profileInner (a ·) (b ·)) :
    farFibre t Q (markedPointWeights Q ω ζ) = ω ∔ (K : ℝ≥0) • ζ t := by
  -- This is `fibre_hnFiltration_eq_coneAdd` with the coordinate divided by `Q`.
  classical
  obtain rfl := funext eq
  -- Multiplication `γ` by `Q` takes the marked points to `ν = ∞, -Q, …, -K Q` and `t / Q` to `t`.
  -- It does not change the fibre.
  have ne : (Q : F) ≠ 0 := mod_cast far.pos.ne'
  let γ : GL (Fin 2) F := .mkOfDetNeZero !![Q, 0; 0, 1] (by simpa using ne)
  let ν : Option (Fin K) ↪ OnePoint F :=
    (negMarkedPoints F _).trans ⟨(γ • ·), MulAction.injective γ⟩
  let node (i : Fin K) : 𝓞 F := Q * -(i + 1)
  have integral (v) : ν v = (v.elim .infty (node ·) : OnePoint (𝓞 F)).map (algebraMap _ F) := by
    cases v <;>
      simp [ν, γ, node, negMarkedPoints_apply, OnePoint.smul_infty_eq_ite,
        OnePoint.smul_some_eq_ite]
  have moved : γ • (((t : F) / Q : F) : OnePoint F) = (t : F) := by
    simp [γ, OnePoint.smul_some_eq_ite, mul_div_cancel₀, ne]
  have off : ↑(t : F) ∉ Set.range ν := fun ⟨v, eq⟩ =>
    far.notMem_range_negMarkedPoints ⟨v, MulAction.injective γ (eq.trans moved.symm)⟩
  rw [farFibre, fibre_hnFiltration_mobius ν _ _ γ fun _ => rfl, moved]
  exact (fibre_hnFiltration_eq_coneAdd full ha hb (isCompactlySupported b) absorbs
    product integral off).trans (by simp)

-- The pairing at the integer modulo which `t / Q` meets `-(v + 1)`.
local notation "P" v:max => divisorPairing (toFiltrationCone S) (t + (Fin.val v + 1) * Q)

variable (t Q E A C ω) in
/-- A family of random tuples `E s`, `s ∈ 𝓞 F`, whose digit points `ξ s` for the weights `A` behave
like the values at `s / Q` of a polynomial: `ξ t` is recovered from `ξ (-Q), …, ξ (-K Q)` and a
point `ω` of negligible height that bounds the pole at `∞`. Example: the Taylor coefficients at
`s / Q` of random polynomials, with the filtration by degree for `ω` (`farFibre_eq_coneAdd`). -/
structure IsInterpolable : Prop extends HasNegligibleHeight ω where
  /-- `Q > 0` is prime to `t` and at least twice its house. -/
  far : HasDominantDenominator t Q
  log_le : Real.log Q ≤ S.U * S.J
  /-- For the weights `C` all tuples have the same point `ω`. -/
  point_eq s : (E s).point C = ω
  isModerate : S.IsModerate A
  isModerate_flag : S.IsModerate C
  /-- The Harder–Narasimhan fibre at `t / Q` has moved from `ω` towards `ξ t` as far as it can. -/
  farFibre_eq : farFibre t Q z = ω ∔ (K : ℝ≥0) • ξ t

namespace IsInterpolable

variable (h : IsInterpolable t Q E A C ω)
include h

theorem norm_point_le (s) : ‖ξ s‖ ≤ S.U ^ 2 := (E s).norm_point_le h.isModerate

theorem point_add_smul (s) : (E s).point (A + c • C) = ξ s ∔ c • ω := by
  rw [DigitUniformTuple.point_add, DigitUniformTuple.point_smul, h.point_eq]

/-- The inner product of the fibre with `ω` is the sum of those of the data, as all `ξ s` have the
same. -/
theorem inner_farFibre : ⟪farFibre t Q z, ω⟫ = ∑ v, ⟪z v, ω⟫ := by
  have same (s) : ⟪ω, ξ s⟫ = profileInner (C ·) (A ·) := by rw [← (E s).inner_point, h.point_eq]
  simp [h.farFibre_eq, markedPointWeights, inner_comm _ ω, inner_self_coneAdd,
    CatZeroCone.inner_smul_right, same, inner_self]

/-- A family that is interpolable for the weights `A` is so for the weights `A + c • C`, with the
same `C` and `ω`, if these weights are still moderate (`IsModerate`). -/
theorem add_smul (moderate : S.IsModerate (A + c • C)) : IsInterpolable t Q E (A + c • C) C ω := by
  -- The points `ξ s` become `ξ s ∔ c • ω`. Adding `c ω` at the `K` finite points adds `K c ω` to
  -- the fibre.
  refine { h with isModerate := moderate, farFibre_eq := ?_ }
  let τ (v : Option (Fin K)) := v.elim 0 fun _ => c
  have data : ∀ v, markedPointWeights Q ω (E · |>.point (A + c • C)) v = z v ∔ τ v • ω
    | none => by simp [τ, markedPointWeights]
    | some _ => h.point_add_smul ..
  calc _ = farFibre t Q fun v => z v ∔ τ v • ω := by rw [funext data]
    _ = farFibre t Q z ∔ (∑ v, τ v) • ω :=
        fibre_hnFiltration_coneAdd_smul_of_inner_le _ _ h.inner_farFibre.le τ
    _ = (E t).point (C + (K : ℝ≥0) • A + (K * c) • C) := by
        simp [τ, h.farFibre_eq, (E t).point_add, (E t).point_smul, h.point_eq]
    _ = _ := by rw [add_assoc, mul_smul, ← smul_add, (E t).point_add, (E t).point_smul, h.point_eq]

/-! ### One step -/

theorem norm_point_add_le : ‖𝐱‖ ≤ S.U ^ 3 := by
  grw [h.point_add_smul, norm_coneAdd_le, CatZeroCone.norm_smul, h.norm_le, h.norm_point_le]
  exact S.scales.le_monomial (x := S.U ^ 2 + (K : ℝ)⁻¹ * S.U ^ 2)

/-- **The gain of the pencil law pays for its local terms.** For `𝐱 = ξ t ∔ ω / K`, the pairings
`b_u` at `u v = t + Q, …, t + K Q` and the defect `δ` we have
`∑ b_{u v}(𝐱, z v) + δ_{t + Q}(𝐱, ξ (-Q)) ≤ log Q (K ‖𝐱‖² - ⟪𝐱, ω⟫) + θ / 2`. -/
theorem sum_pair_add_defect_le :
    ∑ v : Fin K, (P v).pair 𝐱 (z v) + (S.divisorPairing (t + Q)).defect 𝐱 (ξ (-Q)) ≤
      Real.log Q * (K * ‖𝐱‖ ^ 2 - ⟪𝐱, ω⟫) + S.θ / 2 := by
  -- The pairing is its weight, at most `ν + K`, times the mean `N` of the squared
  -- norms, less the defect `δ v`.
  set ν := Real.log Q
  let N := (‖𝐱‖ ^ 2 + ‖ξ t‖ ^ 2) / 2
  let δ (v : Fin K) := (P v).defect 𝐱 (z v)
  have finite (v : Fin K) : (P v).pair 𝐱 (z v) + δ v ≤ (ν + K) * N := by
    have weight : normalizedLogAbsNorm ((t + (v + 1) * Q :) : F) ≤ ν + K :=
      mod_cast (h.far.normalizedLogAbsNorm_mem_Icc v).2
    grw [← weight]
    simp [δ, N, markedPointWeights, BusemannPairing.defect, DigitUniformTuple.norm_point_sq]
  have U_pos := S.U_pos
  have first : (S.divisorPairing (t + Q)).defect 𝐱 (ξ (-Q)) ≤ ∑ v, δ v := by
    convert single_le_sum (f := δ) (fun _ _ => BusemannPairing.defect_nonneg ..)
      (mem_univ ⟨0, pow_pos U_pos _⟩) <;> simp [markedPointWeights]
  -- The point `𝐱` has the distance `‖ξ t‖` from `ω / K`. By the law of cosines the main terms
  -- cancel.
  have cosines : ‖ξ t‖ ^ 2 = ‖𝐱‖ ^ 2 + (‖ω‖ / K) ^ 2 - 2 * (⟪𝐱, ω⟫ / K) := by
    rw [← dist_coneAdd_self (ξ t) ((K : ℝ≥0)⁻¹ • ω), ← h.point_add_smul, dist_sq_eq]
    simp [CatZeroCone.norm_smul, CatZeroCone.inner_smul_right, inv_mul_eq_div]
  have errors : ν * ‖ω‖ ^ 2 / 2 / K + K ^ 2 * N ≤ S.θ / 2 := by
    have J_pos := S.J_pos
    unfold N ν
    grw [h.norm_le, h.norm_point_add_le, h.norm_point_le, h.log_le]
    · exact S.scales.le_monomial
    all_goals exact norm_nonneg _
  calc _ ≤ K * ((ν + K) * N) := by
        grw [first, ← sum_add_distrib, finite]
        simp
    _ = ν * (K * ‖𝐱‖ ^ 2 - ⟪𝐱, ω⟫) + (ν * ‖ω‖ ^ 2 / 2 / K + K ^ 2 * N) := by
        linear_combination (norm := field) K * ν / 2 * cosines
    _ ≤ _ := by grw [errors]

theorem farFibre_eq_smul : farFibre t Q z = (K : ℝ≥0) • 𝐱 := by
  rw [h.point_add_smul, smul_coneAdd, smul_inv_smul₀ (by positivity [S.U_pos]), coneAdd_comm,
    h.farFibre_eq]

variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include dvd

/-- A bound for the terms of the pencil law besides the heights (`farTerms`), in which the large
terms in `log Q` have cancelled. The weights `z v` are `ω` at `∞` and `ξ (-v Q)` at `-v`, and their
fibre at `t / Q` is `K 𝐱` for the sum of filtrations `𝐱 = ξ t ∔ ω / K`. Let the *excess* `e_c(y)` be
the pairing of `y` with `ω` at the primes of `c`, less `log c ⟪y, ω⟫`. Let the *defect* `δ` be the
amount by which the pairing of `𝐱` with `ξ (-Q)` at `t + Q` falls short of its largest value. Then
the terms come to at most `K (e_{a Q}(𝐱) - δ + θ / 2) - ∑ e_a(z v)`, where `θ` is the error of the
head. -/
theorem farTerms_le : letI e (c : ℕ) (y) := (S.divisorPairing c).excess y ω
    farTerms t Q a z ≤
      K * (e (a * Q) 𝐱 - (S.divisorPairing (t + Q)).defect 𝐱 (ξ (-Q)) + S.θ / 2) -
        ∑ v, e a (z v) := by
  -- Write each pairing `b c` with `ω` through its excess `e c`.
  let b (c : ℕ) (y) := (S.divisorPairing c).pair y ω
  let e (c : ℕ) (y) := (S.divisorPairing c).excess y ω
  have b_eq (c y) : b c y = e c y + Real.log c * ⟪y, ω⟫ := by simp [b, e, BusemannPairing.excess]
  have weight : Real.log (a * Q : ℕ) = Real.log a + Real.log Q :=
    Nat.cast_mul (α := ℝ) a Q ▸
      Real.log_mul (mod_cast (h.far.pos_of_dvd dvd).ne') (mod_cast h.far.pos.ne')
  -- The inner products of the `z v` with `ω` add up to that of the fibre `K 𝐱`.
  have inner_sum : ∑ v, ⟪z v, ω⟫ = K * ⟪𝐱, ω⟫ := by
    simp [← h.inner_farFibre, h.farFibre_eq_smul, CatZeroCone.inner_smul_left]
  -- So `log a` cancels, and the gain in `log Q` pays for the pairings `p` at the finite points.
  let p := ∑ v : Fin K, (P v).pair 𝐱 (z v)
  calc farTerms t Q a z
    _ = K * (b (a * Q) 𝐱 + p) - ∑ v, b a (z v) - Real.log Q * (K * ‖𝐱‖) ^ 2 := by
        -- Pairings and norm are homogeneous in the fibre.
        simp only [farTerms, h.farFibre_eq_smul, BusemannPairing.smul_left, ← mul_sum,
          CatZeroCone.norm_smul]
        rw [Fintype.sum_option]
        rfl
    _ = K * (e (a * Q) 𝐱 + (Real.log a + Real.log Q) * ⟪𝐱, ω⟫ + p) -
          (∑ v, e a (z v) + Real.log a * (K * ⟪𝐱, ω⟫)) - Real.log Q * (K * ‖𝐱‖) ^ 2 := by
        simp only [b_eq, weight, sum_add_distrib, ← mul_sum, inner_sum]
    _ = K * (e (a * Q) 𝐱 + p - Real.log Q * (K * ‖𝐱‖ ^ 2 - ⟪𝐱, ω⟫)) - ∑ v, e a (z v) := by
        ring
    _ ≤ _ := by linear_combination (K : ℝ) * h.sum_pair_add_defect_le

variable (a_le : Real.log a ≤ S.U * S.J) (c_le : c + S.U ^ 11 ≤ S.U ^ 13)
include a_le c_le

/-- The pencil law (`lipschitzHeight_farFibre_le`) for digit points, where all its errors are small.
The scales are `U ≪ J`, and `Λ` is the Lipschitz constant of the height. Let `a` divide a power of
`Q`, with `log a ≤ U J`. Then the height of the Harder–Narasimhan fibre at `t / Q`, for the
Lipschitz constant `c Λ`, is at most the sum of the heights of the `z v` for
`(c + U ^ 11) Λ ≤ U ^ 13 Λ`, plus the local terms `farTerms`, plus `θ = J / U⁸`. -/
theorem lipschitzHeight_farFibre_le_add : lipschitzHeight (c * S.Λ) (farFibre t Q z) ≤
    ∑ v, lipschitzHeight ((c + S.U ^ 11) * S.Λ) (z v) +
      (farTerms t Q a z + S.θ) := by
  -- The data are points of moderate weights, so they are short and near their truncations.
  have norm_le : ∀ v, ‖z v‖ ≤ S.U ^ 2
    | none => h.norm_le
    | some _ => h.norm_point_le _
  have short (v) : ‖z v‖ ≤ (S.U ^ 3 : ℕ) := by
    grw [norm_le, Nat.cast_pow]
    exact S.scales.le_monomial
  have tail : ∀ v, dist (z v) ((z v).truncate (S.U ^ 3)) ≤ 4 * S.U * Real.exp (-S.U)
    | none => h.point_eq t ▸ (E t).dist_point_truncate_le h.isModerate_flag
    | some _ => (E _).dist_point_truncate_le h.isModerate
  have J_pos := S.J_pos
  -- As `Λ = U ^ 32 J`, the number `U ^ 11 Λ` bounds the Lipschitz constant of the local terms.
  have lipschitz := calc 6 * ((Real.log a + Real.log Q + K) * ((K + 1) * S.U ^ 3))
    _ ≤ 6 * ((S.U * S.J + S.U * S.J + K) * ((K + 1) * S.U ^ 3)) := by grw [a_le, h.log_le]
    _ ≤ S.U ^ 11 * S.Λ := S.scales.le_monomial
  -- The errors are small since `J ≥ U ^ 4096` and `exp (-U) ≤ 1 / J²`.
  let error : ℝ := 47 * (K + 1) ^ 4 * (S.U ^ 3) ^ 2 +
    (c + S.U ^ 11 : ℝ≥0) * S.Λ * ∑ v, dist (z v) ((z v).truncate (S.U ^ 3))
  have error_le := calc error
    _ ≤ 47 * (K + 1) ^ 4 * (S.U ^ 3) ^ 2 +
          S.U ^ 13 * S.Λ * ((K + 1) * (4 * S.U * (S.J ^ 2)⁻¹)) := by
        unfold error
        grw [tail, c_le, Real.exp_neg, ← S.sq_le_exp (y := S.U) S.scales.le_monomial]
        simp
    _ ≤ S.θ := S.scales.le_monomial
  -- Apply the law with `R = U³` and `G = U ^ 11 Λ`.
  calc _ ≤ ∑ v, lipschitzHeight ((c + S.U ^ 11) * S.Λ) (z v) + (farTerms t Q a z + error) := by
        grw [lipschitzHeight_farFibre_le h.far dvd short (mod_cast lipschitz), add_mul c]
        simp [error, add_mul]
    _ ≤ _ := by grw [error_le]

/-- **One step of interpolation**: a bound for height less excess passes from small integers to the
fraction `t / Q`, at the price of the denominator `Q`. Let `a` divide a power of `Q`, with
`log a ≤ U J`. For all rational integers `|N| ≤ exp U` let `ξ (Q N)` have height at most `b` plus
its excess with `ω` at `a`. Then `𝐱 = ξ t ∔ ω / K` has height at most `b + θ` plus its excess at
`a Q`, less the defect at `t + Q` of `𝐱` and `ξ (-Q)`. The Lipschitz constant of the height falls
from `(c + U ^ 11) Λ ≤ U ^ 13 Λ` to `c Λ`. -/
theorem htSubExcess_add_defect_le {b : ℝ}
    (near : ∀ N ∈ logHouseBall (⊥ : Subring (𝓞 F)) S.U,
      htSubExcess (c + S.U ^ 11) a ω (ξ (Q * N)) ≤ b) :
    htSubExcess c (a * Q) ω 𝐱 + (S.divisorPairing (t + Q)).defect 𝐱 (ξ (-Q)) ≤ b + S.θ := by
  -- The finite marked points are small integers, and `ω` is low.
  have finite (v : Fin K) : htSubExcess (c + S.U ^ 11) a ω (z v) ≤ b := by
    refine near _ (neg_mem_logHouseBall (mod_cast natCast_mem_logHouseBall (k := v + 1) ?_))
    grw [Nat.add_one_le_of_lt v.2, Nat.cast_pow]
    exact (S.sq_le_exp S.scales.le_monomial).trans' S.scales.le_monomial
  have infty : htSubExcess (c + S.U ^ 11) a ω (z none) ≤ S.θ :=
    htSubExcess_le_θ h.toHasNegligibleHeight c_le
  -- Multiply by `K`, and apply the pencil law to the fibre `K 𝐱`.
  let e := (S.divisorPairing (a * Q : ℕ)).excess 𝐱 ω
  set δ := (S.divisorPairing (t + Q)).defect 𝐱 (ξ (-Q))
  refine le_of_mul_le_mul_left (a := (K : ℝ)) ?_ S.scales.pos_of_isMonomial
  calc K * (htSubExcess c (a * Q) ω 𝐱 + δ)
    _ = lipschitzHeight (c * S.Λ) (farFibre t Q z) - K * (e - δ) := by
        rw [htSubExcess, h.farFibre_eq_smul, lipschitzHeight_smul]
        push_cast
        ring
    _ ≤ ∑ v, htSubExcess (c + S.U ^ 11) a ω (z v) + (K * (S.θ / 2) + S.θ) := by
        grw [h.lipschitzHeight_farFibre_le_add dvd a_le c_le, h.farTerms_le dvd]
        simp only [htSubExcess, sum_sub_distrib]
        linarith
    _ ≤ S.θ + K * b + (K * (S.θ / 2) + S.θ) := by
        grw [Fintype.sum_option, infty, finite]
        simp
    _ ≤ K * (b + S.θ) := by linarith [(S.scales.le_monomial : 4 * S.θ ≤ K * S.θ)]

omit dvd a_le c_le in
/-- **Congruence.** As `t ≡ -Q` modulo `t + Q`, the points `ξ t` and `ξ (-Q)` span nearly the same
lattices at the primes of `t + Q`: the defect, by which their pairing falls short of its largest
value, is at most `J / U⁷`, if the points `ξ (Q N)` for rational integers `|N| ≤ exp U` have
negligible height. -/
theorem defect_le
    (low : ∀ N ∈ logHouseBall (⊥ : Subring (𝓞 F)) S.U, HasNegligibleHeight (ξ (Q * N))) :
    (S.divisorPairing (t + Q)).defect (ξ t) (ξ (-Q)) ≤ S.J / S.U ^ 7 := by
  -- Take the step from `a = 1`. The height of `𝐱` pays for its excess, and the defect remains.
  set b := S.divisorPairing (t + Q)
  have ⟨J_pos, weight_nonneg⟩ := And.intro S.J_pos b.weight_nonneg
  have c_le : (1 + S.U ^ 11 : ℝ≥0) ≤ S.U ^ 13 :=
    S.scales.le_monomial (x := 1 + S.U ^ 11) (y := S.U ^ 13)
  have step : htSubExcess 1 (1 * Q) ω 𝐱 + b.defect 𝐱 (ξ (-Q)) ≤ S.θ + S.θ :=
    h.htSubExcess_add_defect_le (dvd := ⟨0, one_dvd _⟩) (a_le := by simpa using by positivity)
      c_le fun N mem => htSubExcess_le_θ (low N mem) c_le
  -- As `ω` is low and `log Q ≤ U J`, the height less excess is almost nonnegative.
  have general : -S.θ ≤ htSubExcess 1 (1 * Q) ω 𝐱 :=
    neg_θ_le_htSubExcess (by simpa using h.log_le) h.toHasNegligibleHeight le_rfl
      h.norm_point_add_le
  -- The point `ξ t` is near `𝐱 = ξ t ∔ ω / K`, so it has nearly the same defect.
  let ν := normalizedLogAbsNorm ((t + Q : 𝓞 F) : F)
  have weight : ν ≤ Real.log Q + 1 := by
    simpa [ν] using (h.far.normalizedLogAbsNorm_mem_Icc (0 : Fin 1)).2
  have close : dist (ξ t) 𝐱 ≤ S.U ^ 2 / K := by
    grw [h.point_add_smul, dist_self_coneAdd, CatZeroCone.norm_smul, h.norm_le]
    simp [inv_mul_eq_div]
  have moved := calc b.defect (ξ t) (ξ (-Q)) - b.defect 𝐱 (ξ (-Q))
    _ ≤ ν * (‖ξ t‖ + ‖ξ (-Q)‖) * dist (ξ t) 𝐱 := b.defect_sub_defect_le ..
    _ ≤ (S.U * S.J + 1) * (S.U ^ 2 + S.U ^ 2) * (S.U ^ 2 / K) := by
        grw [h.norm_point_le, h.norm_point_le, weight, h.log_le, close]
    _ ≤ S.θ := S.scales.le_monomial
  calc b.defect (ξ t) (ξ (-Q)) ≤ 4 * S.θ := by linarith [step, general, moved]
    _ ≤ S.J / S.U ^ 7 := S.scales.le_monomial

end IsInterpolable

end DigitHeight.HeightScales
