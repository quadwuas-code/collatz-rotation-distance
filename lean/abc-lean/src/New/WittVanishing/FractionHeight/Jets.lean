import New.WittVanishing.FractionHeight.OneStep
import New.WittVanishing.FractionHeight.Basic
import New.WittVanishing.FractionHeight.TaylorCoefficients

/-!
# The height of Taylor coefficients at a far centre

This file proves the fraction height bound at a single centre `t / q`, with a local term at all its
denominators; `Main` removes all but one factor. The `t i / q i` are reduced fractions with
conjugates at most `1 / 2` whose denominators share a base (`IsFarChain`); `IsSmallSystem`
lists the bounds on all sizes. Let `F` be a number field with scales `W ≪ U ≪ J`, `K = U ^ 38`,
`θ = J / U⁸` (words: `FractionHeight.Basic`). Take small polynomials `Ψ β` over `ℤ` and small random
integers `T = (a, G)`: the coefficients of a polynomial `a` of total degree below `j`, the noise,
and numbers `G β`. Let `ω` be the flag that filters the polynomials `a + ∑ G β Ψ β` by degree. The
model: at `t / q` a polynomial over `ℤ` of degree `κ` has a small value with the denominator
`(∏ q i) ^ κ`.

At small integer centres the Taylor coefficients are small integers, so their digit point has
negligible height (`hasNegligibleHeight_jetsAt`). The centre moves to `t / q` one variable at a
time, and by `OneStep` the move of the variable `i` multiplies the denominator allowed along `ω` by
`q i` (`htSubExcess_jetsAt_le`). Main result (`htSubExcess_pointWithNoise_le`, read by `Main`): if
`Ψ β` interpolates `y β` at `t / q`, then a digit point of `a + ∑ y β G β`, which does not depend on
the centre, has height at most `J / U²` plus its excess with `ω` at `∏ q i`.
-/

open NumberField Discrete CatZeroCone DigitHeight.DigitWeight Finset Function Matrix
  Subring FractionHeight FiltrationCone ModP SpectralMeasure
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F ι γ : Type} [Field F] [NumberField F] {n j : ℕ} {S : HeightScales F n} [Fintype ι]
  [DecidableEq ι] [Fintype γ] [DecidableEq γ] {c : ℝ≥0}

/-! ### Weights

Two weights on the digits of the Taylor coefficient `e` occur. For one variable, `n = j = 3`:

| order `e` | `jetWeight` | `flagWeight` | their sum |
| --- | --- | --- | --- |
| `0` | `(1, 1, 1)` | `(0, 0, 0)` | `(1, 1, 1)` |
| `1` | `(1, 1, 0)` | `(1, 1, 1)` | `(2, 2, 1)` |
| `2` | `(1, 0, 0)` | `(2, 2, 2)` | `(3, 2, 2)` |

The first falls with `e` and is interpolated in the centre, and the second saturates it. Their sum
rises with `e`. A Taylor coefficient `e` involves only coefficients of degree at least `|e|`, so for
rising weights a Taylor shift keeps the digit point.
-/

variable {t : ι → 𝓞 F} {q : ι → ℕ} {Ψ : γ → MvPolynomial ι ℤ} {κ : γ → ℝ≥0}
  {T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ)} {D : 𝓞 F} {z : γ → 𝓞 F}

/-- Weights on the base-`p` digits of the Taylor coefficients `c e` of a polynomial `f` at a centre
`g`, for a large prime `p`: the weight one on the `j - |e|` lowest digits of `c e`. To know these
digits, that is, each `c e` modulo `p ^ (j - |e|)`, is to know `f` modulo `(p, T - g) ^ j`. The
entries `G β` of the tuple have the weight zero. -/
def jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n := Sum.elim (low n <| j - degree ·.1) 0

/-- Weights that record degrees. A tuple `(a, G)` stands for the polynomial `a + ∑ G β Ψ β`. All `n`
digits of the coefficient `a e` have the weight `|e|`, the degree of its monomial, and those of
`G β` the weight `κ β`, in use a bound for the degree of `Ψ β`. The limit of filtrations defined by
these weights (`DigitUniformTuple.point`) is called the *flag*; it plays the filtration of
polynomials by total degree, which Taylor shifts preserve. -/
def flagWeight (κ : γ → ℝ≥0) (x : LowExponent ι S.U j ⊕ γ) : DigitWeight n :=
  x.elim (fun e => (degree e.1 : ℝ≥0)) κ • low n n

local notation "A" => (jetWeight : LowExponent ι S.U j ⊕ γ → DigitWeight n)
local notation "C" => (flagWeight : _ → LowExponent ι S.U j ⊕ γ → DigitWeight n)

section

omit [DecidableEq ι] [Fintype γ] [DecidableEq γ]

/-- The weights of the flag are those on the numbers `G β` plus those on the coefficients of `a`. -/
theorem flagWeight_eq_add (κ) : C κ = rightWeight κ + C 0 :=
  funext (by simp [flagWeight, rightWeight])

/-- On the coefficient `e` both weights together are at most `1 + |e|`. -/
theorem jetWeight_add_flagWeight_inl_le {k : ℕ} (e : LowExponent ι S.U j) (lt : degree e.1 < k) :
    (A + C κ) (.inl e) ≤ (k : ℝ≥0) • low n n :=
  calc _ ≤ (1 + degree e.1 : ℝ≥0) • low n n :=
        (add_le_add_left (low_le_smul le_rfl) _).trans_eq (add_smul ..).symm
    _ ≤ _ := smul_mono (mod_cast by omega) le_rfl

/-- Both weights together are at most `c`, if `c` bounds `j` and `κ`. -/
theorem jetWeight_add_flagWeight_le (hj : j ≤ c) (hκ : ∀ β, κ β ≤ c) (x) :
    (A + C κ) x ≤ c • low n n := by
  obtain e | β := x
  · exact (jetWeight_add_flagWeight_inl_le e e.2).trans (smul_mono hj le_rfl)
  · exact (zero_add _).trans_le (smul_mono (hκ β) le_rfl)

/-- The sum of the two weights rises with the degree: a higher degree adds the weight one on all
digits. -/
theorem jetWeight_add_flagWeight_mono (e e' : LowExponent ι S.U j) (le : degree e.1 ≤ degree e'.1) :
    (A + C κ) (.inl e) ≤ (A + C κ) (.inl e') := by
  obtain eq | lt := le.eq_or_lt
  · simp [jetWeight, flagWeight, eq]
  · exact (jetWeight_add_flagWeight_inl_le e lt).trans (le_add_of_nonneg_left zero_le)

end

omit [DecidableEq γ] in
/-- In inner products with the weights on `j - |e|` digits only the orders below `j` count. -/
theorem profileInner_jetWeight {b : BoxExponent ι S.U → _} {B : LowExponent ι S.U j ⊕ γ → _}
    (eq : ∀ e, B (.inl e) = b e.1) :
    profileInner (low n <| j - degree ·) b = profileInner (A ·) B :=
  calc _ = ∑ e : LowExponent ι S.U j, logInner (low n (j - degree e.1)) (b e) :=
        (Fintype.sum_of_injective _ Subtype.val_injective _ _ (by simp +contextual [logInner])
          fun _ => rfl).symm
    _ = _ := by simp [profileInner, jetWeight, logInner, eq]

variable {B : LowExponent ι S.U j ⊕ γ → DigitWeight n}

/-- For `T = (a, G)` and `D ≠ 0`, the tuple of the coefficients of the polynomial `D a + ∑ z β G β`
and the numbers `G β`. -/
abbrev DigitUniformTuple.addConstant (T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ))
    (hD : D ≠ 0) (z : γ → 𝓞 F) :=
  T.mapLeft (fromCols (D • 1) (of fun e β => if e.1 = 0 then z β else 0)) (by simp [hD])

/-- The sum `∑ z β G β` is added to the constant term of `D a`. -/
theorem DigitUniformTuple.addConstant_inl (hD : D ≠ 0) (o e) : T.addConstant hD z o (.inl e) =
    D * T o (.inl e) + if e.1 = 0 then ∑ β, z β * T o (.inr β) else 0 := by
  simp [mapLeft_inl, Matrix.one_apply]

/-- Weights that vanish on the constant term of `a`, like those of the flag, see neither a change
of this term nor a common factor. -/
theorem point_addConstant {hD : D ≠ 0} (zero : ∀ e, e.1 = 0 → B (.inl e) = 0) :
    (T.addConstant hD z).point B = T.point B := by
  apply T.point_mapLeft
  rintro e (e' | β) <;> simp +contextual [Matrix.one_apply, zero]

/-- For `T = (a, G)` and `D ≠ 0`, the digit point (`DigitUniformTuple.point`) of the coefficients of
the polynomial `D a + ∑ z β G β`. The coefficient `e` has the weight one on its `j - |e|` lowest
digits (`A = jetWeight`) plus `|e|` on all `n` digits (`C 0 = flagWeight 0`); the `G β` themselves
have none. So it records, modulo `p ^ j`, the sum `∑ z β G β` plus the random term `D a 0`, the
*noise*. These weights rise with `|e|`, so the Taylor coefficients of `a + ∑ G β Ψ β` give the same
point at a centre where the `Ψ β` interpolate the `z β / D` (`point_jetsAt_eq`). -/
abbrev DigitUniformTuple.pointWithNoise (T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ))
    (hD : D ≠ 0) (z : γ → 𝓞 F) : S.toFiltrationCone := (T.addConstant hD z).point (A + C 0)

/-- For `T = (a, G)` and positive `q i`, the random tuple `(c, G)`, where `c` lists the Taylor
coefficients of order below `j` of `a + ∑ G β Ψ β` at `g / q`, multiplied by powers of the `q i` to
make them integers. Its digits are as uniform as those of `T`, of which it is an invertible linear
image. -/
abbrev DigitUniformTuple.jetsAt (T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ))
    (Ψ : γ → MvPolynomial ι ℤ) (pos : ∀ i, 0 < q i) (g : ι → 𝓞 F) :=
  T.mapLeft _ (det_jets_ne_zero q Ψ g pos)

variable (t q Ψ κ T D z) in
/-- The standing hypotheses on a random polynomial `a + ∑ G β Ψ β` and a centre `t / q` of
expansion. The coordinates `t i / q i` are reduced fractions with conjugates at most `1 / 2`, whose
denominators share a base (`IsFarChain`). The `Ψ β` are few polynomials over `ℤ` with small
coefficients and total degree at most `κ β`, which interpolate fractions `z β / D` at `t / q`. The
tuple `T` of small random integers lists the coefficients of `a`, of total degree below `j`, and the
numbers `G β`. Here `L ≪ W ≪ U` are the scales of `S`. -/
structure IsSmallSystem : Prop extends S.IsFarChain t q where
  /-- The order `j` of the expansion is at most the number of digits. -/
  order_le : j ≤ n
  /-- There are at most `L⁵` variables, so at most `W` monomials of degree below `j`. -/
  card_variable_le : (Fintype.card ι : ℝ) ≤ S.L ^ 5
  /-- There are at most `W` polynomials `Ψ β`. -/
  card_le : Fintype.card γ ≤ S.W
  /-- Their coefficients are at most `U`. -/
  abs_le β e : |((Ψ β).coeff e : ℝ)| ≤ S.U
  /-- The total degree of `Ψ β` is at most `κ β`. -/
  degree_le β : (Ψ β).totalDegree ≤ κ β
  /-- The bounds for the degrees are at most `U`. -/
  weight_le β : κ β ≤ S.U
  /-- The polynomial `Ψ β - z β / D` vanishes to order `j` at `t / q`. -/
  interpolates β : ((Ψ β).map (Int.castRingHom F)).Interpolates (fun i => t i / q i) j (z β / D)
  /-- The entries of `T` are rational integers of absolute value at most `e ^ U`. -/
  mem ω x : T ω x ∈ logHouseBall ⊥ S.U

namespace IsSmallSystem

variable (h : IsSmallSystem t q Ψ κ T D z)
include h

omit [DecidableEq γ] in
theorem pos (i) : 0 < q i := (h.far i).pos

-- The tuples `E g`, the flag `ω`, and the number `K` of finite marked points in `OneStep`
local notation "E" => DigitUniformTuple.jetsAt T Ψ (IsSmallSystem.pos h)
local notation "ω" => DigitUniformTuple.point T (C κ)
local notation "K" => HeightScales.U S ^ 38

/-! ### Size estimates

All weights in use are moderate (`IsModerate`), the denominators have a product at most
`e ^ (W⁴ J)`, and flags have small height. These lemmas can be skipped at a first reading. -/

section

omit [DecidableEq γ]

theorem card_le_two_mul : Fintype.card (LowExponent ι S.U j ⊕ γ) ≤ 2 * S.W := by
  have few := S.scales.boundedBy_of_nonneg_of_le h.card_variable_le
  have pow_le : (Fintype.card ι + 1) ^ n ≤ S.W :=
    mod_cast S.pow_le_W (y := Fintype.card ι + 1) S.scales.le_monomial
  grw [Fintype.card_sum, card_lowExponent_le, h.order_le, pow_le, h.card_le, two_mul]

/-- Weights `B` that are at most the sum of `A = jetWeight` and `C κ = flagWeight κ` are moderate
(`IsModerate`): there are at most `U` entries, and each digit has weight at most `U`. -/
theorem isModerate (le : B ≤ A + C κ) : S.IsModerate B where
  card_le := by
    have scale : (2 * S.W : ℝ) ≤ S.U := S.scales.le_monomial
    exact h.card_le_two_mul.trans (mod_cast scale)
  le x := by
    -- Both `j ≤ n` and the `κ β` are at most `U`.
    have scale : (n : ℝ) ≤ S.U := S.scales.le_monomial
    have order_le : (j : ℝ≥0) ≤ S.U := mod_cast h.order_le.trans (mod_cast scale)
    exact (le x).trans (jetWeight_add_flagWeight_le order_le h.weight_le x)

/-- The box of exponents, of side `U`, holds the polynomials `Ψ β`. -/
theorem totalDegree_le (β) : (Ψ β).totalDegree ≤ S.U :=
  mod_cast (h.degree_le β).trans (h.weight_le β)

theorem log_prod_le (I : Finset ι) : Real.log (∏ i ∈ I, q i : ℕ) ≤ S.W ^ 4 * S.J := by
  have J_pos := S.J_pos
  -- There are at most `L⁵` factors, each of logarithm at most `W³ J`, and `L ≪ W`.
  calc _ ≤ S.L ^ 5 * (S.W ^ 3 * S.J) := by
        grw [Nat.cast_prod, Real.log_prod (by simp [(h.pos _).ne']), h.log_le, sum_const,
          nsmul_eq_mul, card_le_univ, h.card_variable_le]
    _ ≤ _ := S.scales.le_monomial

/-- Points of the small integers `T` whose weights are at most the sum of `jetWeight` and
`flagWeight κ`, such as the flag, have negligible height. -/
theorem hasNegligibleHeight (le : B ≤ A + C κ) : HasNegligibleHeight (T.point B) :=
  hasNegligibleHeight_point (h.isModerate le) fun x o =>
    logHouseBall_mono _ S.scales.le_monomial (h.mem o x)

/-- At a centre `N` whose coordinates are rational integers of absolute value at most `e ^ U`, the
Taylor coefficients of `a + ∑ G β Ψ β` are rational integers of absolute value at most
`e ^ (U³)`. -/
theorem jets_mulVec_mem_logHouseBall {N : ι → 𝓞 F} (hN : ∀ i, N i ∈ logHouseBall ⊥ S.U) (o)
    (e : BoxExponent ι S.U) : (jets 1 Ψ N *ᵥ T o) e ∈ logHouseBall ⊥ (S.U ^ 3) := by
  -- The monomials and the `Ψ β` are few and have small coefficients.
  have U_le : (S.U : ℝ) ≤ Real.exp S.U := by linarith [Real.add_one_le_exp (S.U : ℝ)]
  have coeff : ∀ (x : LowExponent ι S.U j ⊕ γ) e, (generators Ψ x e : 𝓞 F) ∈ logHouseBall ⊥ S.U
    | .inl _, _ => intCast_mem_logHouseBall_of_le_exp <| le_trans
        (by simp [Pi.single_apply, apply_ite abs, ite_le_one]) (Real.one_le_exp (by positivity))
    | .inr β, _ => intCast_mem_logHouseBall_of_le_exp ((h.abs_le β _).trans U_le)
  have few : (Fintype.card (LowExponent ι S.U j ⊕ γ) : ℝ) ≤ Real.exp S.U := by
    grw [(h.isModerate le_rfl).card_le, U_le]
  -- So the coefficients `f` of `a + ∑ G β Ψ β` are small, and then its Taylor coefficients at `N`.
  let f (e) := ∑ x, generators Ψ x e * T o x
  have polynomial (e) : f e ∈ logHouseBall ⊥ (S.U + S.U + S.U) :=
    sum_mem_logHouseBall (fun x => mul_mem_logHouseBall _ (coeff x e) (h.mem o x)) few
  have expand : jets 1 Ψ N *ᵥ T o = taylorMatrix N *ᵥ f := by
    simp only [jets, jetDenominator_one, Nat.cast_one, one_mul, ← mulVec_mulVec]
    rfl
  have budget : (S.U + S.U + S.U + Fintype.card ι * S.U * (S.U + 2) : ℝ) ≤ S.U ^ 3 := by
    grw [h.card_variable_le]
    exact S.scales.le_monomial
  rw [expand]
  exact logHouseBall_mono _ budget (taylorMatrix_mulVec_mem_logHouseBall (by simp) hN polynomial e)

end

/-! ### Moving the centre -/

omit [DecidableEq γ] in
/-- The Taylor coefficient `e` involves only polynomials of weight at least `|e|` in the flag. -/
theorem smul_le_flagWeight {g : ι → 𝓞 F} (e : BoxExponent ι S.U) (x) (ne : jets q Ψ g e x ≠ 0) :
    (degree e : ℝ≥0) • low n n ≤ C κ x := by
  have le := Nat.cast_le (α := ℝ≥0).2 (degree_le_of_jets_ne_zero ne)
  obtain e' | β := x
  · exact smul_mono le le_rfl
  · exact smul_mono (le.trans (h.degree_le β)) le_rfl

/-- The flag does not depend on the centre of the expansion. -/
theorem point_flagWeight (g) : (E g).point (C κ) = ω :=
  T.point_mapLeft fun e => h.smul_le_flagWeight e.1

/-- **Small centres.** Let the coordinates of the centre `g / q` be rational integers of absolute
value at most `e ^ U`. The Taylor coefficients of `a + ∑ G β Ψ β` there are integers of absolute
value at most `e ^ (U³)`, so the limit of filtrations that records their digits has negligible
height. -/
theorem hasNegligibleHeight_jetsAt {g} (hg : ∀ i, ∃ N ∈ logHouseBall ⊥ S.U, g i = q i * N) :
    HasNegligibleHeight ((E g).point A) := by
  -- The tuple `E'` for the centre `N = g / q` and the denominators one has small entries.
  choose N hN eq using hg
  let E' := T.jetsAt Ψ (q := 1) (fun _ => one_pos) N
  have small : ∀ x o, E' o x ∈ logHouseBall ⊥ (S.U ^ 3)
    | .inl e, o => h.jets_mulVec_mem_logHouseBall hN o e.1
    | .inr β, o => by simpa [E'] using logHouseBall_mono _ S.scales.le_monomial (h.mem o (.inr β))
  -- The Taylor coefficients in `E g` are multiples of those in `E'`, and the `G β` have the weight
  -- zero. So both tuples have the same point.
  have multiple (e o) : E g o (.inl e) = jetDenominator q e.1 * E' o (.inl e) := by
    have entry (x) : jets (n := j) q Ψ g e.1 x = jetDenominator q e.1 * jets 1 Ψ N e.1 x :=
      map_jets (.id _) eq
    simp [E', DigitUniformTuple.mapLeft_inl, entry, mul_sum, mul_assoc, -Fintype.sum_sum_type]
  have scaled : (E g).point A = E'.point A := by
    apply DigitUniformTuple.point_congr
    rintro (e | β) ne
    · exact ⟨_, mod_cast (jetDenominator_pos q h.pos e.1).ne', multiple e⟩
    · exact absurd rfl ne
  rw [scaled]
  exact hasNegligibleHeight_point (h.isModerate (by simp)) small

/-- The Taylor coefficients of all orders, weighed like those in `E g`, have the same digit point,
as the orders from `j` on have the weight zero. -/
theorem digitPoint_jets (g) :
    S.digitPoint (low n <| j - degree ·) ((jets q Ψ g).toLin' ∘ T) = (E g).point A := by
  rw [← S.digitPoint_comp
    (.subtype (degree · < j)) (T.dependsOnFinite.comp _) (by simp +contextual),
    ← (E g).point_restrict_comp .inl (Sum.rec (by simp) fun _ _ => rfl)]
  rfl

/-- **Interpolation in the variable `i`.** Fix all coordinates `g l / q l` of the centre but the
`i`-th, and write this one as `s / q i`, `s ∈ 𝓞 F`. Let `ξ s` be the digit point that records the
Taylor coefficients `e` of `a + ∑ G β Ψ β` there (the tuple `E`, `jetsAt`) modulo `p ^ (j - |e|)`
(the weights `A = jetWeight`), and `ω` the filtration by degree (`C κ = flagWeight κ`). Then `ξ` is
interpolable at `t i / q i` (`IsInterpolable`): put `ω` at `∞` and `ξ (-v q i)` at `-v`, for
`1 ≤ v ≤ K = U ^ 38`, as parabolic weights on `ℙ¹`; the fibre at `t i / q i` of their
Harder–Narasimhan filtration (`farFibre`) is the sum `ω ∔ K • ξ (t i)` in the cone of filtrations.
The other clauses say that `C κ` gives `ω` for every `s`, and bound sizes. -/
theorem isInterpolable (g i) : IsInterpolable (t i) (q i) (E <| update g i ·) A (C κ) ω := by
  -- The main field, the far fibre, comes from `farFibre_eq_coneAdd`. Read the Taylor coefficients
  -- `W` of all orders as polynomials in the variable `i`, with the weights `a`, `b` that extend
  -- `A`, `C`. Expanding `W` at `s` moves the centre (`member`). The weights `a` fall slowly with
  -- the order (`interlaced`), `b` rise as fast (`saturated`), and `ω` determines the digits that
  -- `b` weighs (`absorbs`).
  let P := coordsAt S.U i
  let W := (jets q Ψ (update g i 0)).toLin' ∘ T
  let a (e : BoxExponent ι S.U) := low n (j - degree e)
  let b (e : BoxExponent ι S.U) := (degree e : ℝ≥0) • low n n
  have shift (s : 𝓞 F) : P.chart s ∘ W = (jets q Ψ (update g i s)).toLin' ∘ T := by
    -- In `jets` only the Taylor matrix, the left factor, depends on the centre.
    funext o
    simp only [W, jets, Function.comp_apply, toLin'_apply, ← mulVec_mulVec]
    exact chart_taylorMatrix_mulVec g i s _
  let ξ (s : 𝓞 F) := (E (update g i s)).point A
  have member (s : 𝓞 F) : S.digitPoint (a ·) (P.chart s ∘ W) = ξ s := by
    rw [shift, h.digitPoint_jets]
  -- The next order has one more degree, so at most one digit less.
  have interlaced : P.IsInterlacedWithSmallGaps (a ·) :=
    isInterlacedWithSmallGaps_low fun x => by grind [degree_coord]
  have saturated : P.IsDegreeBalancedBy (a ·) (b ·) :=
    isDegreeBalancedBy_of_eq_smul_low degree fun x => by rw [← Nat.cast_add, ← degree_coord]
  -- The flag absorbs `T` in `C`, and the coefficient `e` reads only entries of weight `≥ b e`.
  have flag : S.AbsorbsTranslation (C κ ·) T (S.reduce ω) :=
    (T.hasFullNorm_weight _).absorbsTranslation
  have graded : DependsOnHeavier (jets q Ψ (update g i 0)).toLin' (b ·) (C κ ·) := by
    simpa using! h.smul_le_flagWeight
  have absorbs : S.AbsorbsTranslation (b ·) W (S.reduce ω) := flag.comp _ graded
  -- Norms and inner products of points of `E g` are those of the weights, and in products with `a`
  -- only the orders below `j` count.
  have full (s : 𝓞 F) : S.HasFullNorm (a ·) (P.chart s ∘ W) := by
    refine (hasFullNorm_and_reduce_eq (isCompactlySupported a)
      ((T.dependsOnFinite.comp _).comp _) ?_).1
    rw [member, DigitUniformTuple.norm_point_sq]
    exact (profileInner_jetWeight fun _ => rfl).le
  have product : ⟪ξ (t i), ω⟫ = profileInner (a ·) (b ·) := by
    rw [← h.point_flagWeight (update g i (t i)), DigitUniformTuple.inner_point]
    exact (profileInner_jetWeight fun _ => rfl).symm
  have fibre : farFibre (t i) (q i) (markedPointWeights (q i) ω ξ) = ω ∔ (K : ℝ≥0) • ξ (t i) :=
    farFibre_eq_coneAdd (h.far i) member full interlaced saturated absorbs product.le
  -- The size bounds hold for all weights up to `A + C κ`.
  exact
    { toHasNegligibleHeight := h.hasNegligibleHeight (by simp)
      far := h.far i
      log_le := (h.log_le i).trans S.scales.le_monomial
      point_eq _ := h.point_flagWeight _
      isModerate := h.isModerate (by simp)
      isModerate_flag := h.isModerate (by simp)
      farFibre_eq := fibre }

/-- **Moving the centre.** Let the centre `g / q` have the coordinates `t i / q i` for `i ∈ I` and
rational integers `|N| ≤ e ^ U` otherwise, and put `v = ∏ q i`, `i ∈ I`. Let `x` be the limit of
filtrations that records the digits of the Taylor coefficients there, for `jetWeight` plus the small
multiple `#I / K` of the weights of the filtration by degree `ω`. Let `b_v(x, ω)` be the fall in its
height `H x` when polynomials of degree `k` are allowed the denominator `v ^ k`. Then
`H x - (b_v(x, ω) - log v ⟪x, ω⟫) ≤ (#I + 1) J / U⁸` (`htSubExcess`). The parameter `c` of the
height is raised by `U ^ 11` for each variable in the induction, whence the hypothesis
`c + #I U ^ 11 ≤ U ^ 13`. -/
theorem htSubExcess_jetsAt_le (I : Finset ι) {g} (moved : ∀ i ∈ I, g i = t i)
    (small : ∀ i ∉ I, ∃ N ∈ logHouseBall ⊥ S.U, g i = q i * N)
    (le : c + #I * S.U ^ 11 ≤ S.U ^ 13) :
    htSubExcess c (∏ i ∈ I, q i) ω ((E g).point (A + (#I / K : ℝ≥0) • C κ)) ≤ (#I + 1) * S.θ := by
  induction I using h.toIsFarChain.induction generalizing g c with
  | empty =>
    simpa using htSubExcess_le_θ (h.hasNegligibleHeight_jetsAt (small · (notMem_empty _)))
      (le_self_add.trans le)
  | insert i I notMem a_dvd ih =>
    -- Move the coordinate `i` of the centre from small integers `s` to `t i / q i`.
    have budget : c + S.U ^ 11 + #I * S.U ^ 11 ≤ S.U ^ 13 := by
      simpa [notMem, add_mul, add_assoc, add_comm] using le
    let E' (s) := E (update g i s)
    let a := ∏ l ∈ I, q l
    let B := A + (#I / K : ℝ≥0) • C κ
    -- With `q i * s` in the place `i` only the variables in `I` have moved.
    have near (s : 𝓞 F) (hs : s ∈ logHouseBall ⊥ S.U) :
        htSubExcess (c + S.U ^ 11) a ω ((E' (q i * s)).point B) ≤ (#I + 1) * S.θ := by
      have small' : ∀ l ∉ I, ∃ N ∈ logHouseBall ⊥ (S.U : ℝ),
          update g i (q i * s) l = q l * (N : 𝓞 F) := by grind
      exact ih (moved := by grind) small' budget
    -- The weights `B` are moderate, as `#I ≤ K`.
    have share_le : (#I / K : ℝ) ≤ 1 := by
      grw [card_le_univ, h.card_variable_le]
      exact S.scales.le_monomial
    have family : IsInterpolable (t i) (q i) E' B (C κ) ω :=
      (h.isInterpolable g i).add_smul <| h.isModerate fun x =>
        add_le_add_right ((smul_mono share_le le_rfl).trans_eq (one_smul ..)) _
    -- The step bounds the new point `x`, with a defect `≥ 0` to spare.
    let x := (E' (t i)).point (B + (K : ℝ≥0)⁻¹ • C κ)
    have step : htSubExcess c (a * q i) ω x +
        (S.divisorPairing (t i + q i)).defect x ((E' (-q i)).point B) ≤ (#I + 1) * S.θ + S.θ :=
      family.htSubExcess_add_defect_le a_dvd ((h.log_prod_le I).trans S.scales.le_monomial)
        (le_self_add.trans budget) near
    have weights : A + (#(insert i I) / K : ℝ≥0) • C κ = B + (K : ℝ≥0)⁻¹ • C κ := by
      simp [B, notMem, add_div, add_smul, add_assoc]
    calc _ = htSubExcess c (a * q i) ω x := by
          simp only [x, E', a, prod_insert notMem, mul_comm (q i), weights,
            ← moved i (mem_insert_self ..), update_eq_self]
      _ ≤ (#I + 1) * S.θ + S.θ :=
          (le_add_of_nonneg_right (BusemannPairing.defect_nonneg ..)).trans step
      _ = _ := by simp [notMem, add_mul]

/-- Let `Ψ β` interpolate `y β / d` at a centre `g / q`. For weights `B` that rise with the degree,
the Taylor coefficients of `a + ∑ G β Ψ β` at `g / q` have the same digit point as the coefficients
of `d a + ∑ y β G β`. -/
theorem point_jetsAt_eq {g} {d : 𝓞 F} {y : γ → 𝓞 F} (hd : d ≠ 0)
    (values : ∀ β, ((Ψ β).map (Int.castRingHom F)).Interpolates (fun i => g i / q i) j (y β / d))
    (mono : ∀ e e', degree e.1 ≤ degree e'.1 → B (.inl e) ≤ B (.inl e')) :
    (E g).point B = (T.addConstant hd y).point B := by
  -- Expand the polynomial `T'` at `g / q`. This keeps the point and gives `d` times `E g`.
  set T' := T.addConstant hd y
  let expanded := T'.jetsAt 0 h.pos g
  have multiple (e o) : expanded o (.inl e) = d * E g o (.inl e) := by
    -- Let `c x` be the coefficient `e` of the polynomial `x`. On the left only the monomials count,
    -- and `∑ y β G β` is added at the monomial `u = 1`.
    let c := jets (n := j) q Ψ g e.1
    let u : LowExponent ι S.U j := ⟨0, by simpa using e.2.pos⟩
    have constant (x : LowExponent ι S.U j) : x.1 = 0 ↔ x = u := (Subtype.ext_iff (a2 := u)).symm
    have value (β) : d * c (.inr β) = c (.inl u) * y β :=
      mul_jets_inr_of_interpolates (values β) h.pos hd (h.totalDegree_le β) e.2 rfl
    calc expanded o (.inl e)
      _ = ∑ x, c (.inl x) * T' o (.inl x) := by
          simp [expanded, DigitUniformTuple.mapLeft_inl, c, jets_inl, jets_zero_inr]
      _ = d * ∑ x, c (.inl x) * T o (.inl x) + c (.inl u) * ∑ β, y β * T o (.inr β) := by
          simp [T', T.addConstant_inl, mul_add, sum_add_distrib, mul_sum _ _ d, mul_left_comm d,
            constant]
      _ = d * ∑ x, c x * T o x := by simp [mul_add, mul_sum, ← mul_assoc, value]
  -- The numbers `G β` are the same in both tuples.
  have scaled : expanded.point B = (E g).point B := by
    apply DigitUniformTuple.point_congr
    rintro (e | β) -
    · exact ⟨d, hd, multiple e⟩
    · exact ⟨1, by simp [expanded, T']⟩
  -- The Taylor coefficient `e` of `T'` reads only monomials `e'` of degree at least `|e|`.
  have kept : expanded.point B = T'.point B := by
    apply T'.point_mapLeft
    rintro e (e' | β) ne
    · exact mono e e' (degree_le_of_jets_ne_zero ne)
    · simp [jets_zero_inr] at ne
  rw [← scaled, kept]

/-- **Heights at a far centre.** The `Ψ β - z β / D` vanish to order `j` at `t / q`; put
`v = ∏ q i`. Let `s` be the limit of filtrations that records the digits of the polynomial
`D a + ∑ z β G β` (`pointWithNoise`); it does not depend on the centre. Let `ω` be the filtration by
degree, and `b_v(s, ω)` the fall in the height `H s` when polynomials of degree `k` are allowed the
denominator `v ^ k`. Then `H s - (b_v(s, ω) - log v ⟪s, ω⟫) ≤ J / U²` (`htSubExcess`). -/
theorem htSubExcess_pointWithNoise_le (hD : D ≠ 0) :
    htSubExcess 3 (∏ i, q i) ω (T.pointWithNoise hD z) ≤ S.J / S.U ^ 2 := by
  -- All points below are points of the tuple `E t`, where sums and inner products are those of the
  -- weights. Up to the short point `r ω`, `s` is the sum of two points `x`, `y` of small height
  -- less excess.
  let s := (E t).point (A + C 0)
  have s_eq : s = T.pointWithNoise hD z :=
    h.point_jetsAt_eq hD h.interpolates jetWeight_add_flagWeight_mono
  have ω_eq : ω = (E t).point (C κ) := (h.point_flagWeight t).symm
  let r : ℝ≥0 := Fintype.card ι / K
  let x := (E t).point (A + r • C κ)
  let y := (E t).point (C 0)
  -- The point `x` is reached by moving all coordinates of the centre.
  have few := S.scales.boundedBy_of_nonneg_of_le h.card_variable_le
  have x_le : htSubExcess 5 (∏ i, q i) ω x ≤ (Fintype.card ι + 1) * S.θ := by
    simpa using h.htSubExcess_jetsAt_le univ (fun _ _ => rfl) (by simp)
      (S.scales.le_monomial (x := 5 + Fintype.card ι * S.U ^ 11) (y := S.U ^ 13))
  -- The weights `C 0` rise with the degree and vanish on the constant term. So `y` is a point of
  -- the small integers `T`, of negligible height.
  have y_eq := calc y
    _ = (T.addConstant hD z).point (C 0) :=
        h.point_jetsAt_eq hD h.interpolates fun _ _ le => smul_mono (Nat.cast_le.2 le) le_rfl
    _ = T.point (C 0) := point_addConstant (by simp +contextual [flagWeight])
  have y_low : HasNegligibleHeight y :=
    y_eq ▸ h.hasNegligibleHeight (by simp [flagWeight_eq_add κ, ← add_assoc])
  have y_le : htSubExcess 5 (∏ i, q i) ω y ≤ S.θ :=
    htSubExcess_le_θ y_low (S.scales.le_monomial (x := 5) (y := S.U ^ 13))
  -- Both sums have the weights `A + C 0 + r • C κ`, which are at least those of `s`.
  have sum : x ∔ y = s ∔ r • ω := by
    simp only [x, y, s, ω_eq, ← DigitUniformTuple.point_smul, ← DigitUniformTuple.point_add,
      add_right_comm]
  have product : ⟪s, ω⟫ ≤ ⟪x, ω⟫ + ⟪y, ω⟫ := by
    simp only [s, x, y, ω_eq, (E t).inner_point]
    rw [← profileInner_add_left (isCompactlySupported fun x => _ + _)]
    exact profileInner_mono (isCompactlySupported fun x => _ + _) (by simp [Pi.le_def]) le_rfl
  have ω_le : ‖ω‖ ≤ S.U ^ 2 := T.norm_point_le (h.isModerate (by simp))
  have near : dist s (x ∔ y) ≤ Fintype.card ι / K * S.U ^ 2 := by
    grw [sum, dist_self_coneAdd, CatZeroCone.norm_smul, ω_le]
    simp [r]
  have weight_le : Real.log (∏ i, q i : ℕ) * ‖ω‖ ≤ S.Λ := by
    grw [ω_le, h.log_prod_le]
    exact S.scales.le_monomial
  rw [← s_eq]
  calc _ ≤ htSubExcess 5 _ ω x + htSubExcess 5 _ ω y + 4 * S.Λ * dist s (x ∔ y) :=
        htSubExcess_le_add weight_le product
    _ ≤ (Fintype.card ι + 1) * S.θ + S.θ + 4 * S.Λ * (Fintype.card ι / K * S.U ^ 2) := by
        grw [x_le, y_le, near]
    _ ≤ S.J / S.U ^ 2 := S.scales.le_monomial

end IsSmallSystem

end DigitHeight.HeightScales
