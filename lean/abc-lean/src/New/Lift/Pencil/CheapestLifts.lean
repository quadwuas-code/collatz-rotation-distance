import New.Lift.Pencil.Conditions
import New.Lift.DigitPoint.ParabolicDegree
import New.Lift.Height.Lipschitz

/-!
# A mean of cheapest lifts

This file builds, over a number field `F`, a limit `ξ` of filtrations by subbundles on `ℙ¹` with
lower bounds for its parabolic degrees, from data given modulo large primes. Points of the cone `A`
(`FiltrationCone`) are limits of weighted flags over `F`. They have a `Λ`-Lipschitz Arakelov height
`H Λ ≥ 0` (`lipschitzHeight`) and an isometric reduction `ŵ` modulo large primes (`reduce`). Fix
`χ ≥ 0` and call `χ H Λ w` the *price* of `w`. The *cheapest lift* of a limit `τ` modulo primes
minimises the price plus `d(τ, ŵ)² / 2` among centered `w` (`cheapestLift`). For `χ = 0` it is
the nearest centered lift, the digit point, and the height drops out; this case gives full norm
(`Residue.Main`), and `χ > 0` serves step 6(b) only.
Let `W` be random polynomials over `𝓞 F`, let `τ u` weigh by `a` the base-`P`
digits (`P` the large prime) of their Taylor coefficients at the integer `u`
(`limitDigitFiltration`), and let `y u` be its cheapest lift. A point of `A`, put at `s` as a
parabolic weight, is a *condition* of value `b` if a criterion on digit weights predicts that it
raises the degree by at least `b` (`IsLocalDegreeCondition`).

Main result (`exists_meetsConditions`): let the weights `c`, `c'` of consecutive orders satisfy
`c₀ ≥ c'₀ ≥ c₁ ≥ ⋯` (*interlaced*) and `r (c - c') ≤ μ` for some `r > 0` (`HasSmallGaps`), and let
`‖a‖² ≤ ‖τ u‖² + ε²` (*full norm up to* `ε`). Then some mean `ξ` of the `y u` has parabolic degree
at least `∑ b - d`, with `d` explicit in `r`, `ε` and the other parameters, for centered conditions
of bounded norm at distinct listed points whose values are `b - e` plus price, for a fixed allowance
`e ≥ 0` (`IsLightCondition`). Idea: `ξ` is
the Harder–Narasimhan filtration of small multiples `t y u` at `m` integers, divided by `m t`. To
first order `t y u` has the value `t ‖y u‖²` plus price, and the prices cancel between the lower
bound for degrees and the upper bound for the height of a fibre (`sum_sub_le_norm_mul_norm`). Used
in `Residue.OneDigit`, with `χ = 0` for residues and `χ > 0` for bounds on heights.
-/

open NumberField Discrete CatZeroCone ModP DigitProfile ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace House

namespace FiltrationCone

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {P : SpectralMeasure.PolynomialCoords κ} {a : κ → DigitProfile} {W : SampleSpace → κ → 𝓞 F}
  {ε r t Λ χ R e : ℝ≥0} {N m n : ℕ} {d : ℝ} {T : List (OnePoint (𝓞 F))}

@[simp] theorem nnnorm_natCast (k : ℕ) : ‖(k : 𝓞 F)‖₊ = k := by simp [← NNReal.coe_inj, house]

/-! ### Cheapest lifts -/

section CheapestLift

variable {τ : A.LimitFiltrationModP} {x : A}

local notation "H" => @lipschitzHeight _ _ _ _

variable (χ Λ τ) in
/-- The *cheapest lift* of a limit `τ` of filtrations modulo large primes: among centered points
`w` of `A` (`IsCentered`, the analogue of mean zero) it minimises `χ H Λ w + d(τ, ŵ) ^ 2 / 2`, where
`H Λ` is the height and `ŵ` the reduction, as in Moreau's proximal map. It is defined as the
gradient of `w ↦ ⟪τ, ŵ⟫ - χ H Λ w` (`isGradientOn_cheapestLift`). For `χ = 0` it is the centered
point with the reduction nearest to `τ`. For `χ > 0` a lower bound for its norm gives an upper
bound for a height (`two_mul_lipschitzHeight_le`). -/
noncomputable def cheapestLift : A :=
  gradientOn (EntropyCone.centered A) fun w => ⟪τ, A.reduce w⟫ - χ * H Λ w

local notation "y" => cheapestLift Λ χ τ

/-- One has `⟪τ, ŵ⟫ - χ H Λ w ≤ ‖τ‖ ‖w‖` for every point `w` with the reduction `ŵ`, as heights are
nonnegative and reduction preserves norms. -/
theorem inner_reduce_sub_le (w : A) : ⟪τ, A.reduce w⟫ - χ * H Λ w ≤ ‖τ‖ * ‖w‖ := by
  grw [← lipschitzHeight_nonneg, mul_zero, sub_zero, inner_le_norm_mul_norm,
    A.isConeEmbedding_reduce.norm_map]

/-- The cheapest lift `y` has `⟪τ, ŵ⟫ - χ H Λ w ≤ ⟪y, w⟫` for all centered `w`, with equality at
`w = y`. Such a point exists because the left side is homogeneous and superadditive. -/
theorem isGradientOn_cheapestLift :
    IsGradientOn (EntropyCone.centered A) (fun w => ⟪τ, A.reduce w⟫ - χ * H Λ w) y := by
  have embeds := A.isConeEmbedding_reduce
  have := embeds.isometry.continuous
  refine EntropyCone.isSubcone_centered.isGradientOn_gradientOn (by fun_prop) inner_reduce_sub_le
    (fun t w => ?homogeneous) fun w w' => ?superadditive
  case homogeneous =>
    simp only [embeds.map_smul, CatZeroCone.inner_smul_right, lipschitzHeight_smul]
    ring
  case superadditive =>
    grw [lipschitzHeight_coneAdd_le, embeds.map_coneAdd, ← inner_add_inner_le]
    exact le_of_eq (by ring)

instance : IsCentered y := ⟨isGradientOn_cheapestLift.mem⟩

/-- The norm of the cheapest lift of `τ` is at most that of `τ`. -/
theorem norm_cheapestLift_le : ‖y‖ ≤ ‖τ‖ :=
  isGradientOn_cheapestLift.norm_le (inner_reduce_sub_le y) (CatZeroCone.norm_nonneg τ)

/-- **A point with a long cheapest lift has small height**: if `y` is the cheapest lift of the
reduction of `x`, then `2 χ H Λ x ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 + (χ Λ) ^ 2`. -/
theorem two_mul_lipschitzHeight_le (lifts : A.reduce x = τ) :
    2 * (χ * H Λ x) ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 + (χ * Λ) ^ 2 := by
  -- The point `y` is near `x` and has small height.
  have value : ‖y‖ ^ 2 ≤ ⟪x, y⟫ - χ * H Λ y := by
    rw [← A.isConeEmbedding_reduce.map_inner, lifts]
    exact isGradientOn_cheapestLift.norm_sq_le
  have near : dist x y ^ 2 + 2 * (χ * H Λ y) ≤ ‖x‖ ^ 2 - ‖y‖ ^ 2 := by linarith [dist_sq_eq x y]
  -- The cost of `x` exceeds that of `y` by at most `χ Λ d`, and `2 χ Λ d ≤ d ^ 2 + (χ Λ) ^ 2`.
  grw [← near, show H Λ x ≤ H Λ y + Λ * dist x y from lipschitzHeight_le_add_dist]
  linarith [two_mul_le_add_sq (χ * Λ : ℝ) (dist x y)]

end CheapestLift

/-- For `χ = 0` the cheapest lift of the limit digit filtration of `W` for the weights `a` is the
digit point of `W`, as both are the nearest lift. -/
theorem cheapestLift_zero : cheapestLift Λ 0 (A.limitDigitFiltration a W) = A.digitPoint a W := by
  -- Without a price the cheapest lift is the gradient of `w ↦ ⟪τ, ŵ⟫` on centered points. The
  -- digit point `ζ` has `⟪τ, ŵ⟫ ≤ ⟪ζ, w⟫`, with equality at `w = ζ`.
  simp only [cheapestLift, NNReal.coe_zero, zero_mul, sub_zero]
  exact IsGradientOn.gradientOn_eq
    { mem := IsCentered.mem
      le_inner w mem := have := IsCentered.mk mem
        A.inner_limitDigitFiltration_le_inner_digitPoint w
      norm_sq_le := A.inner_reduce_digitPoint.ge }

/-! ### Means of cheapest lifts -/

variable (P a W ε Λ χ) in
/-- The parabolic weight `z` at `s` is a *priced condition* of value `b`: it is centered, like the
cheapest lifts it is compared with, and it is a condition (`IsLocalDegreeCondition`, with the error
`ε` of full norm) of value `b` plus its price `χ H Λ z`. The examples are small multiples of
cheapest lifts, and multiples of the point `𝓘(Z)` of squared norm the entropy of a random variable
`Z` (`info`), whose price is zero (`lipschitzHeight_info`). -/
structure IsPricedCondition (s : OnePoint (𝓞 F)) (z : A) (b : ℝ) : Prop where
  condition : IsLocalDegreeCondition P a W s (b + χ * lipschitzHeight Λ z) z ε
  centered : IsCentered z

variable (P a W ε Λ χ R e T) in
/-- The triple `(s, z, b)` is a *light condition*, light because such weights are few and of
bounded norm: `s` is one of the points listed in `T`, and `z` is a priced condition of norm at most
`R` whose value falls short of `b` by at most `e`. At distinct points these weights have total norm
at most `|T| R` and fall short by at most `|T| e`, which bounds the errors in
`exists_meetsConditions`. -/
structure IsLightCondition (s : OnePoint (𝓞 F)) (z : A) (b : ℝ) : Prop
    extends IsPricedCondition P a W ε Λ χ s z (b - e) where
  /-- The point `s` is one of the listed points. -/
  mem : s ∈ T
  /-- The weight has norm at most `R`. -/
  short : ‖z‖ ≤ R

/-- Light conditions at distinct points are few and short: there are at most `|T| ≤ n` of them, and
their weights have total norm at most `n R`. -/
theorem IsLightCondition.card_le_and_sum_norm_le {C : Type} [Fintype C] {s b : C → _} {z : C → A}
    (tests : ∀ w, IsLightCondition P a W ε Λ χ R e T (s w) (z w) (b w)) (apart : s.Injective)
    (few : T.length ≤ n) : (Fintype.card C : ℝ) ≤ n ∧ ∑ w, ‖z w‖ ≤ n * R := by
  classical
  have card_le : (Fintype.card C : ℝ) ≤ n := mod_cast (card_le_card_of_injOn s
    (fun w _ => by simpa using (tests w).mem) apart.injOn).trans (T.toFinset_card_le.trans few)
  exact ⟨card_le, by grw [(tests _).short, sum_const, card_univ, nsmul_eq_mul, card_le]⟩

-- The limit digit filtration of the Taylor coefficients at `s`, its bound, and the cheapest lift.
local notation "τ" s:max =>
  limitDigitFiltration A a (SpectralMeasure.PolynomialCoords.chart P s ∘ W)
local notation "ρ" => profileNorm a
local notation "y" u:max => cheapestLift Λ χ (τ (OnePoint.some u))

/-- For compactly supported weights `a`, the multiple `t y u` of the cheapest lift at `u` has norm
at most `t ‖a‖`. -/
theorem norm_smul_cheapestLift_le {u : 𝓞 F} (compact : IsCompactlySupported a) :
    ‖t • y u‖ ≤ t * ρ := by
  grw [CatZeroCone.norm_smul, norm_cheapestLift_le, A.norm_limitDigitFiltration_le compact]

/-- Let the Taylor coefficients at the integer `u` have full norm for `a` up to `ε`. The weights are
functions of a real `μ > 0`; let those of `r • a` drop by at most `μ` from one order to the next
(`HasSmallGaps`). Then `r t y u`, for the cheapest lift `y u`, is a priced condition
(`IsPricedCondition`) at `u` of value `r t ‖y u‖² - r ((t ρ)² / 2 + ε ρ)`, where `ρ = ‖a‖` is
`profileNorm a`. The error is of second order in `t`, up to the loss `ε`. -/
theorem isPricedCondition_smul_cheapestLift {u : 𝓞 F}
    (loss : A.HasFullNorm a (P.chart u ∘ W) ε) (gaps : P.HasSmallGaps (r • a)) :
    IsPricedCondition P a W ε Λ χ u ((r * t) • y u)
      (r * t * ‖y u‖ ^ 2 - r * ((t * ρ) ^ 2 / 2 + ε * ρ)) := by
  have compact := loss.isCompactlySupported
  -- The pairing with `τ u` covers the squared norm and the price, and `‖t y u‖ ≤ t ‖a‖`.
  have value : ‖y u‖ ^ 2 ≤ ⟪τ u, A.reduce (y u)⟫ - χ * lipschitzHeight Λ (y u) :=
    isGradientOn_cheapestLift.norm_sq_le
  have short : ‖t • y u‖ ^ 2 ≤ (t * ρ) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg (norm_smul_cheapestLift_le compact) 2
  refine ⟨?_, inferInstance⟩
  rw [lipschitzHeight_smul, mul_smul, NNReal.coe_mul]
  refine isLocalDegreeCondition_smul compact loss.dependsOnFinite gaps ?_
  rw [A.isConeEmbedding_reduce.map_smul, CatZeroCone.inner_smul_right]
  linear_combination (r * t : ℝ) * value + (r / 2 : ℝ) * short

variable (interlaced : P.IsChain Interlaced a)
include interlaced

/-- **Conditions make the Harder–Narasimhan filtration long.** Let `a` be interlaced. Take at most
`k` distinct points `s v` and a further integer `u`, each `∞` or of house at most `M ≥ 1`, and let
the Taylor coefficients at `u` have full norm for `a` up to `ε`. Let the weights `x v`, of total
norm at most `L`, be priced conditions of values `b v` (`IsPricedCondition`), and let `h` be their
Harder–Narasimhan filtration. Then `∑ b v - Δ - χ E ≤ ‖y u‖ ‖h‖`. Here `y u` is the
cheapest lift, `Δ = orbitDegreeBound a` bounds the degree of the osculating curve of `a`, and
`E = 4 (k + 1)² log (2 M) L²` bounds the excess of the height of a fibre of `h` over
`∑ H Λ (x v)` (`lipschitzHeight_fibre_hnFiltration_le`). -/
theorem sum_sub_le_norm_mul_norm {ι : Type} [Fintype ι] {s b : ι → _} {x : ι → A} {u : 𝓞 F}
    {M : ℝ≥0} {k L : ℝ} (loss : A.HasFullNorm a (P.chart u ∘ W) ε)
    (tests : ∀ v, IsPricedCondition P a W ε Λ χ (s v) (x v) (b v))
    (apart : s.Injective) (off : ∀ v, s v ≠ u) (one_le : 1 ≤ M)
    (small : ∀ v : Option ι, ‖(v.elim (.some u) s).elim 0 id‖₊ ≤ M)
    (few : Fintype.card ι ≤ k) (total : ∑ v, ‖x v‖ ≤ L) :
    ∑ v, b v - P.orbitDegreeBound a - χ * (4 * (k + 1) ^ 2 * Real.log (2 * M) * L ^ 2) ≤
      ‖y u‖ * ‖hnFiltration (markedPointEmbedding apart) x‖ := by
  replace off := notMem_range_markedPointEmbedding apart off
  -- The fibre `f` of `h` at `u` pairs well with `τ u` and has small height.
  set h := hnFiltration (markedPointEmbedding apart) x
  let f := h.fibre (u : F)
  have degree : ∑ v, b v + χ * ∑ v, lipschitzHeight Λ (x v) - P.orbitDegreeBound a ≤
      ⟪τ u, A.reduce f⟫ := by
    rw [mul_sum, ← sum_add_distrib]
    exact le_inner_reduce_fibre_hnFiltration (fun _ => rfl) off interlaced loss
      (tests · |>.condition)
  have height : lipschitzHeight Λ f ≤
      ∑ v, lipschitzHeight Λ (x v) + 4 * (k + 1) ^ 2 * Real.log (2 * M) * L ^ 2 :=
    lipschitzHeight_fibre_hnFiltration_le (fun _ => rfl) off one_le small few total
  -- The prices cancel. Test `y u` with `f`, which is centered.
  have centered (v) : IsCentered (x v) := (tests v).centered
  calc _ ≤ ⟪τ u, A.reduce f⟫ - χ * lipschitzHeight Λ f := by
        linear_combination degree + (χ : ℝ) * height
    _ ≤ ⟪y u, f⟫ := isGradientOn_cheapestLift.le_inner f (isCentered_fibre_hnFiltration off).mem
    _ ≤ ‖y u‖ * ‖h‖ := by
        grw [inner_le_norm_mul_norm, LimitBundleFiltration.norm_fibre_le]
        exact CatZeroCone.norm_nonneg _

/-- **A mean of cheapest lifts nearly meets the light conditions.** Let `a` be interlaced, let the
Taylor coefficients at every integer `u` have full norm for `a` up to `ε`, and let `y u` be the
cheapest lift at `u`. Then some limit bundle filtration `ξ` has finite degree and parabolic degree
at least `∑ b - d` for light conditions `(s, z, b)` at distinct points (`IsLightCondition`). Like a
mean of the `y u`, it is, for each `o`, at most as far from the constant filtration `const o` as
some `y u` is from `o`, and a lower bound for all `⟪y u, o⟫` holds for `⟪ξ, const o⟫`.

Here `r • a` has small gaps (`HasSmallGaps`), `r t ≠ 0` is the factor of the `m < N` lifts that are
averaged, and `T` lists at most `n` points, each `∞` or an integer of house at most `N`. The number
`d` exceeds the degree bound `orbitDegreeBound a` by four errors: `r ((t ‖a‖)² / 2 + ε ‖a‖)` for
each lift, `e` for each light condition, `(n R)² / (m r t)` for passing to the mean, and `χ` times
the excess height of a fibre for `m + n` points of house at most `2 N`. -/
theorem exists_meetsConditions (loss : ∀ u : 𝓞 F, A.HasFullNorm a (P.chart u ∘ W) ε)
    (gaps : P.HasSmallGaps (r • a)) (ne : r * t ≠ 0) [NeZero m] (lt : m < N)
    (few : T.length ≤ n) (near : ∀ s ∈ T, ‖s.elim 0 id‖₊ ≤ N)
    (le : P.orbitDegreeBound a + (m * (r * ((t * ρ) ^ 2 / 2 + ε * ρ)) + n * e +
      (n * R) ^ 2 / (m * (r * t)) +
      χ * (4 * (m + n + 1) ^ 2 * Real.log (4 * N) * (m * (r * t * ρ) + n * R) ^ 2)) ≤ d) :
    ∃ ξ : LimitBundleFiltration A, ξ.MeetsConditions (IsLightCondition P a W ε Λ χ R e T) d ∧
      (∀ o, ∃ u : 𝓞 F, dist ξ (.const o) ≤ dist (y u) o) ∧
      ∀ o b, (∀ u : 𝓞 F, b ≤ ⟪y u, o⟫) → b ≤ ⟪ξ, .const o⟫ := by
  -- Take `m + 1` numbers `u k` above `N`. Drop the number `u j` with the shortest lift, and take
  -- the mean `ξ` of the others, the nodes. By `sum_sub_le_norm_mul_norm` at `u j` the filtration
  -- of the nodes and the light conditions is long, which bounds the parabolic degree of `ξ`.
  let u (k : Fin (m + 1)) : 𝓞 F := (N + 1 + k : ℕ)
  have distinct : Function.Injective fun k => (u k : OnePoint (𝓞 F)) :=
    natCast_injective.comp ((add_right_injective _).comp Fin.val_injective)
  obtain ⟨j, least⟩ := Finite.exists_min fun k => ‖y (u k)‖
  let node (i : Fin m) := u (j.succAbove i)
  have nodes := distinct.comp (Fin.succAbove_right_injective (p := j))
  let ξ := meanHNFiltration (fun i => y (node i)) (markedPointEmbedding nodes) (r * t)
  have finite : ξ.HasFiniteDegree := ⟨_, (isGradientOn_hnFiltration ..).mem.degreeLE.smul _⟩
  refine ⟨ξ, ⟨finite, fun C _ s z b tests apart => ?meets⟩, fun o => ?dist,
    fun o b lower => le_inner_meanHNFiltration ne fun _ => lower _⟩
  case dist =>
    obtain ⟨i, farthest⟩ := Finite.exists_max fun i => dist (y (node i)) o
    exact ⟨node i, dist_meanHNFiltration_const_le ne farthest⟩
  -- Let `(s w, z w, b w)` be light conditions at distinct points. Join their points to the nodes.
  -- All marked points `σ` and `u j` are distinct and have house at most `2 N`.
  let σ := Sum.elim (fun i => (node i : OnePoint (𝓞 F))) s
  have far (k w) : ↑(u k) ≠ s w := fun eq => by
    have absurd : N + 1 + k ≤ N := by simpa [← eq, u, -Nat.cast_add] using near _ (tests w).mem
    omega
  have all : σ.Injective := .sumElim nodes apart fun _ => far _
  have off : ∀ v, σ v ≠ u j :=
    Sum.forall.2 ⟨fun i => distinct.ne (j.succAbove_ne i), fun w => (far j w).symm⟩
  have small (k) : ‖u k‖₊ ≤ 2 * N := (nnnorm_natCast _).trans_le (mod_cast by omega)
  have small_σ : ∀ v, ‖(σ v).elim 0 id‖₊ ≤ 2 * N :=
    Sum.forall.2 ⟨fun _ => small _, fun w => (near _ (tests w).mem).trans (by simp [two_mul])⟩
  -- The weights `x`, the `r t y i` and the `z w`, are priced conditions of values `β`.
  let x := Sum.elim (fun i => (r * t) • y (node i)) z
  set e' := r * ((t * ρ) ^ 2 / 2 + ε * ρ)
  let β := Sum.elim (fun i => r * t * ‖y (node i)‖ ^ 2 - e') (b · - e)
  have conditions : ∀ v, IsPricedCondition P a W ε Λ χ (σ v) (x v) (β v) :=
    Sum.forall.2 ⟨fun _ => isPricedCondition_smul_cheapestLift (loss _) gaps, (tests · |>.1)⟩
  -- They are few and short, so their filtration is long.
  obtain ⟨card_le : (Fintype.card C : ℝ) ≤ n, light : ∑ w, ‖z w‖ ≤ n * R⟩ :=
    IsLightCondition.card_le_and_sum_norm_le tests apart few
  have values : ∑ i, r * t * ‖y (node i)‖ ^ 2 - m * e' + (∑ w, b w - n * e) ≤ ∑ v, β v := by
    grw [← card_le]
    simp [β]
  set L := m * (r * t * ρ) + n * R
  have total : ∑ v, ‖x v‖ ≤ L := by
    unfold L
    grw [Fintype.sum_sum_type, ← light, ← nsmul_eq_mul, ← Fin.sum_const]
    exact add_le_add_left
      (sum_le_sum fun _ _ => norm_smul_cheapestLift_le (loss 0).isCompactlySupported) _
  set δ : ℝ := (n * R) ^ 2 / (m * (r * t))
  have long := calc ∑ i, r * t * ‖y (node i)‖ ^ 2 + (∑ w, b w - d + δ)
    _ ≤ ∑ v, β v - P.orbitDegreeBound a -
        χ * (4 * (m + n + 1) ^ 2 * Real.log (2 * (2 * N : ℝ≥0)) * L ^ 2) := by
        push_cast [show (2 * (2 * N) : ℝ) = 4 * N by ring]
        linarith only [le, values]
    _ ≤ ‖y (u j)‖ * ‖hnFiltration (markedPointEmbedding all) x‖ :=
        sum_sub_le_norm_mul_norm interlaced (loss _) conditions all off (mod_cast by omega)
          (Option.forall.2 ⟨small j, small_σ⟩) (by simpa using card_le) total
  -- As `y (u j)` is the shortest lift, this bounds the parabolic degree of the mean for the `z w`.
  calc ∑ w, b w - d
    _ ≤ ∑ w, b w - d + δ - (∑ w, ‖z w‖) ^ 2 / (Fintype.card (Fin m) * (r * t)) := by
        grw [Fintype.card_fin, light, add_sub_cancel_right]
        exact sum_nonneg fun _ _ => dist_nonneg
    _ ≤ parabolicDegree (markedPointEmbedding apart) z ξ :=
        le_parabolicDegree_meanHNFiltration (ν := markedPointEmbedding all) ne
          (fun _ => least _) long

end FiltrationCone
