import Lib.Polynomial.ProjectiveLine.JetFamily
import Lib.WittJet.Teichmuller
import New.ModP.SpectralMeasure.Orbit.Scalars
import New.ModP.DigitProfile.Integral

/-!
# The osculating curve of interlaced digit weights

This file of step 5 of the overview (Digits) gives a lower bound for Harder–Narasimhan (HN) fibres
of digit filtrations, from which `Lift.DigitPoint.ParabolicDegree` starts. Step 6 needs it as
follows: the curve `η` below lives modulo `p` only, but the bound does not mention it, so it passes
to the number field, where it yields a substitute for `η` that can be reduced at a fixed prime
(`Lift.Pencil`). Take a uniform random polynomial `E₀ + E₁ X` over `ℤ / p ^ n` and digit profiles
`A = (a, c)` that are interlaced, `a₀ ≥ c₀ ≥ a₁ ≥ ⋯`. Up to scaling, the *Taylor flags*
`x_s(A) = ζ(a)(E₀ + s E₁) ∔ ζ(c)(E₁)` (`taylorFlag`) are the fibres at `s mod p` of one limit `η` of
filtrations by subbundles on `ℙ¹`. Like the osculating flags of a rational normal curve they move
with `s`, and `η` is called the *osculating curve* (in names: `orbitHNFiltration`,
`orbitDegreeBound`; the jets are Taylor coefficients in `s`, not Witt jets). Its degree (that of the
quotients, hence at least zero) is at most `𝔥 d`, where `d = ∑ⱼ ∫ (aⱼ - cⱼ) dμ` and `𝔥` is the unit
of `S`.

Main result (`le_inner_taylorFlag_fibre_hnFiltration`): place the `𝔥 x_{sᵢ}(Cᵢ)` as parabolic
weights at distinct points `sᵢ mod p`, for pairs `Cᵢ` whose first weight exceeds the second by at
most `μ`. Their HN fibre at `t`, divided by `𝔥`, is a `y` with `⟪x_t(A), y⟫ ≥ ∑ᵢ ⟨A, Cᵢ⟩ - d`: the
local parabolic degrees of `η` minus its degree, in the unit `𝔥`. The theorem allows tuples of
polynomials of degree `≤ r` and other `Cᵢ`. Idea: `η` is the orbit of `x_1(A)` under
`f(X) ↦ f([t] X)` (`Orbit.Scalars`). By the interlacing, images of `ζ(A)` under `GL₂(W(K))` depend
only on a point of `ℙ¹(K)` (`formAction_smul_subset`); this gives the fibres and the degrees of `η`.

Why Witt vectors: to join the `x_s(A)`, `s ∈ 𝔽_p`, by a curve one needs `X ↦ t X` for all
`t ∈ K = 𝔽̄_p`, while only `ℤ / p ^ n` acts on residues. The substitute is an HN fibre: on `K²`, for
the two axes at `0`, `∞` and the line of slope `c` at `1`, the fibre at `t` is the line of slope
`t c` (`Orbit.Splitting`). On characters these maps are multiplicative in `t` and additive up to
nilpotents, like Teichmüller lifts `[t]`, so they generate an action of `W(K)`
(`exists_isTeichmullerAction`).

## Notation

* `W` alone is the Gaussian model and `W(K)` the ring of Witt vectors; `𝔥` is the unit, not a
  filtration; the local notations `G`, `u`, `τ t` are a splitting, its weights at `∞`, and `[t]`.
  The letter `P` is not a prime.
* `P : PolynomialCoords σ` (`Lib.Polynomial.ProjectiveLine.JetFamily`) reads the coordinates `σ` as
  the coefficients of polynomials of degree `≤ r`. `P.chart s` is the Taylor expansion at `s`, and
  `frame s` the Möbius map `u ↦ u + s`, or `u ↦ 1 / u` for `s = ∞`.
* `⟨A, C⟩` (`profileInner`) is the sum of the `∫ A C dμ / μ` over all coefficients and digits;
  `⟪·, ·⟫` is the inner product of filtrations. `lebesgueWeight a` is `∑ⱼ ∫ aⱼ dμ`.
* All weights vanish off the digits below `n` and the interval `1 < 𝔥 μ ≤ p` (`IsInRange`; the
  `window` is the weight `1` there). `parameter p 𝔥` is the weight `μ` on this interval.
-/

open Function Set Discrete CatZeroCone ParabolicBundle LimitBundleFiltration
  MeasureTheory RealFiltration ModP
open DigitProfile FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

variable {p : ℕ} {𝔥 : ℝ≥0} {n : ℕ}

local notation "K" => 𝔽̄_[p]

namespace ModP.SpectralMeasure

open CenteredFamily

variable (p 𝔥 n) in
/-- The weight `θ j μ` vanishes unless the digit `j` is below `n` and `μ` lies in `(1 / 𝔥, p / 𝔥]`
(`window` is the indicator of this box). These are the digits of a residue modulo `p ^ n` and the
interval that carries the measure `dμ / μ` of a spectral measure with the unit `𝔥`
(`periodMeasure`). So the digit filtration has the full `L²` norm (`norm_piFiltration_eq`). -/
abbrev IsInRange (θ : DigitProfile) : Prop := θ.IsSupportedIn (window n (1 / 𝔥) (p / 𝔥))

variable (p 𝔥) in
/-- The spectral parameter as a weight: the profile that is `μ` on the interval `(1 / 𝔥, p / 𝔥]` and
zero elsewhere. It stands in for `μ`, which is unbounded, on the interval over which a spectral
measure with the unit `𝔥` cuts the characters. In this file `μ` is always the real variable. -/
def parameter : Profile := (Profile.ramp (p / 𝔥)).indicator (Ioc (1 / 𝔥) (p / 𝔥))

theorem parameter_apply {μ : ℝ} (mem : μ ∈ Ioc (1 / 𝔥 : ℝ) (p / 𝔥)) :
    (parameter p 𝔥 μ : ℝ) = μ := by
  have nonneg : 0 ≤ μ := mem.1.le.trans' (by positivity)
  simp [parameter, Profile.ramp, mem, mem.2, nonneg, -mem_Ioc, -one_div]

/-- Let `c` exceed `c'` by at most `μ`, and vanish unless `1 < 𝔥 μ ≤ p`. Then `c` exceeds `c'` by at
most the spectral parameter, at every real `μ`. -/
theorem IsInRange.le_add {c c' : DigitProfile} (hc : IsInRange p 𝔥 n c)
    (le : ∀ j, ∀ μ > (0 : ℝ), (c j μ : ℝ) ≤ c' j μ + μ) :
    c ≤ c' + onAllDigits (parameter p 𝔥) :=
  le_of_forall_ne_zero fun j μ ne =>
    have mem := (hc.mem_box ne).2
    calc (c j μ : ℝ) ≤ c' j μ + μ := le j μ (mem.1.trans_le' (by positivity))
      _ = c' j μ + parameter p 𝔥 μ := by rw [parameter_apply mem]

variable [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {S : SpectralMeasure W 𝔥}
  {σ : Type} [Fintype σ] {a d A : σ → DigitProfile} {E : SampleSpace → σ → ZMod (p ^ n)}

-- Digit filtrations of tuples (`piFiltration`).
local notation "ζ" => S.piFiltration n

/-- For weights in the range of `S`, products of digit filtrations are `L²` products over `μ > 0`.
-/
theorem inner_piFiltration_eq (h : ∀ x, IsInRange p 𝔥 n (A x)) :
    ⟪ζ A, ζ a⟫ = profileInner A a := by
  simp only [inner_piFiltration, inner_filtration, profileInner, (h _).logInner_eq_sum]

/-- For weights in the range of `S`, the norm of a digit filtration is the `L²` norm. -/
theorem norm_piFiltration_eq (h : ∀ x, IsInRange p 𝔥 n (A x)) :
    ‖ζ A‖ = profileNorm A := by
  rw [← Real.sqrt_sq (CatZeroCone.norm_nonneg _), ← inner_self, inner_piFiltration_eq h]

namespace PolynomialCoords

-- `P` reads the coordinates as coefficients of polynomials of degree `≤ r`. `P.IsChain rel a` says
-- that `rel` relates the values of `a` at the coefficients of `X ^ l` and `X ^ (l + 1)` of each
-- polynomial; `P.order` is the exponent `l`, and `P.rev` is the reversal `l ↦ r - l`.
variable {P : PolynomialCoords σ} {C : σ → DigitProfile} {β : ℝ}

/-! ### Conditions on the weights -/

section Weights

section Order

omit [Fintype σ]

variable (P)

/-- Let `a (b, l) i` be the weight of the digit `i` of the coefficient of `X ^ l` in the polynomial
`b`, and let `a (b, l) 0 ≥ a (b, l + 1) 0 ≥ a (b, l) 1 ≥ ⋯` for all `l` (`Interlaced`). Then
`a (b, l) i ≤ a (b, m) i` for `m ≤ l`, and `a (b, l) (i + m - l) ≤ a (b, m) i` for `l < m`. -/
theorem apply_add_sub_le_of_interlaced (h : P.IsChain Interlaced a) (b)
    (l m : Fin (P.r + 1)) (i) : a (P.coord (b, l)) (i + (m - l)) ≤ a (P.coord (b, m)) i := by
  obtain low | high := le_or_gt m l
  · have antitone : Antitone fun m => a (P.coord (b, m)) :=
      Fin.antitone_iff_succ_le.2 fun m => (h (b, m)).le
    simpa [Nat.sub_eq_zero_of_le low] using antitone low i
  -- Induction on `m`.
  obtain ⟨m, rfl⟩ := m.eq_succ_of_ne_zero high.ne_bot
  calc _ = a (P.coord (b, l)) (i + 1 + (m.castSucc - l)) := congrArg _ (by grind)
    _ ≤ a (P.coord (b, m.castSucc)) (i + 1) := apply_add_sub_le_of_interlaced h b l m.castSucc _
    _ ≤ _ := (h (b, m)).succ_le i

end Order

variable (P C) in
/-- The digit profiles `C` have *small gaps*: at every parameter `μ > 0` and every digit, the weight
drops by at most `μ` from a coefficient of a polynomial to the next one. Then the weights `𝔥 C` add
at least `𝔥 ⟨a, C⟩` to the parabolic degree of the osculating curve of `a`
(`HasSmallGaps.forcesLocalParabolicDegree`). -/
def HasSmallGaps : Prop := P.IsChain (fun c c' => ∀ j, ∀ μ > (0 : ℝ), (c j μ : ℝ) ≤ c' j μ + μ) C

variable (P a C β) in
/-- The coordinates `σ` are read by `P` as the coefficients of polynomials of degree `≤ r = P.r`,
and `a`, `C` weigh their digits by functions of a real `μ > 0`: `a` defines the osculating curve,
and `C` a filtration on the Taylor coefficients at a point of `ℙ¹`. That `C` *forces the local
parabolic degree* `β` is a sufficient condition, on the weights alone, for the filtration with the
weights `𝔥 C` to add at least `𝔥 β` to the parabolic degree of the curve
(`ForcesLocalParabolicDegree.mul_le_localParabolicDegree`). It asks for weights `C'`, `D` such that
* `C = C' + D ∘ rev`, where `rev` reverses the orders, `l ↦ r - l`;
* `C'` drops by at most `μ` from one coefficient to the next (`HasSmallGaps`);
* `D` rises with the order of the coefficient;
* `β ≤ ⟨a, C'⟩ + ⟨a, D⟩` for the `L²` product of weights (`profileInner`).

The part `C'` adds its whole inner product with the fibre of the curve at that point. The part
`D ∘ rev` may drop too fast for that; it is certain only of its product with a fibre at another
point, and osculating flags at two points are opposite, which reverses the orders. Example: for
`r = 1`, `a = (a', a'')` and `C = (e, 0)` take `C' = (min e μ, 0)`. Then
`β = ⟨a', min e μ⟩ + ⟨a'', (e - μ)₊⟩`: the excess of `e` over `μ` counts only against the weight of
`X`. -/
def ForcesLocalParabolicDegree : Prop :=
  ∃ C' D,
    C = C' + D ∘ P.rev ∧
    P.HasSmallGaps C' ∧
    P.IsChain (· ≤ ·) D ∧
    β ≤ profileInner a C' + profileInner a D

/-- For digit profiles with small gaps one may take the bound `β = profileInner a C`. -/
theorem HasSmallGaps.forcesLocalParabolicDegree (h : P.HasSmallGaps C) :
    P.ForcesLocalParabolicDegree a C (profileInner a C) :=
  ⟨C, 0, by simp, h, fun _ => le_rfl, by simp⟩

/-- The bound scales with the weights of the curve. -/
theorem ForcesLocalParabolicDegree.smul (h : P.ForcesLocalParabolicDegree a C β) (c : ℝ≥0) :
    P.ForcesLocalParabolicDegree (c • a) C (c * β) :=
  let ⟨C', D, split, gaps, rises, le⟩ := h
  ⟨C', D, split, gaps, rises, by
    grw [le, profileInner_smul_left, profileInner_smul_left, mul_add]⟩

variable (P a) in
/-- An upper bound for the degree of the osculating curve on `ℙ¹` whose fibres give the base-`p`
digit `j` of the Taylor coefficient `x` the weight function `a x j` of the real parameter `μ`. It is
the sum over `x` and `j` of `(r - 2 l) ∫ a x j dμ` (Lebesgue measure on `μ > 0`), where `l` is the
order of `x` and `r` bounds the degrees. The degree is at most `𝔥` times this number
(`degree_orbitHNFiltration_le`). For one polynomial with `r = 1` and the weights `B`, `C` on the
coefficients of `1`, `X` it is `∑ⱼ ∫ (Bⱼ - Cⱼ) dμ`.

The factor is that of the Plücker formula: the Taylor coefficients of order `≤ l` at a moving point
span a subbundle of degree `-(l + 1) (r - l)`, so the order `l` lowers the degree by `r - 2 l`. -/
def orbitDegreeBound : ℝ := ∑ x, (P.order (P.rev x) - P.order x) * lebesgueWeight (a x)

omit [Fact p.Prime] in
/-- The degree bound scales with the weights. -/
theorem orbitDegreeBound_smul (c : ℝ≥0) :
    P.orbitDegreeBound (c • a) = c * P.orbitDegreeBound a := by
  simp [orbitDegreeBound, lebesgueWeight, tsum_mul_left, MeasureTheory.integral_const_mul,
    Finset.mul_sum, mul_left_comm (c : ℝ)]

/-- If the digit profile `ω` is `μ` wherever `a ≠ 0`, the degree bound is the product of `a` with
the weights `(r - l) ω` minus that with the weights `l ω`. -/
theorem orbitDegreeBound_eq {ω : DigitProfile} (eq : ∀ x j μ, a x j μ ≠ 0 → (ω j μ : ℝ) = μ) :
    P.orbitDegreeBound a = profileInner a (fun x => (P.order (P.rev x) : ℝ≥0) • ω) -
      profileInner a fun x => (P.order x : ℝ≥0) • ω := by
  simp [orbitDegreeBound, profileInner, logInner_smul_right, logInner_eq_lebesgueWeight (eq _),
    sub_mul]

end Weights

/-! ### The flags `x_s(A)` -/

variable (S P) in
/-- The *Taylor flag* at `s`, a residue modulo `p ^ n` or `∞`, written `x_s(A)`; it is the
analogue of the flag of vanishing orders at `s`. It takes a uniform random tuple `E` of polynomials
over `ℤ / p ^ n` to a filtration of `W`: expand `E` at `s` (`chart`), and give the base-`p` digit
`j` of the coefficient `x` the weight function `A x j` (`piFiltration`). For `E = E₀ + E₁ X` and
`A = (a, c)` it is `ζ(a)(E₀ + s E₁) ∔ ζ(c)(E₁)`, and `ζ(a)(E₁) ∔ ζ(c)(E₀)` at `∞`. -/
abbrev taylorFlag (A : σ → DigitProfile) (s : OnePoint (ZMod (p ^ n))) :=
  (ζ A).comap (P.chart s) (.of_bijective (P.chart s).bijective)

/-- At zero `x_0(A)` is `ζ(A)`. -/
theorem taylorFlag_zero : P.taylorFlag S A (.some 0) = ζ A :=
  ext fun E hE => by simp [hE, comp_def, chart_zero]

/-- At infinity `x_∞(A)` is `ζ(A ∘ rev)`. -/
theorem taylorFlag_infty : P.taylorFlag S A .infty = ζ (A ∘ P.rev) := by
  rw [← S.piFiltration_comp_comap P.rev.toEmbedding (by simp)]
  exact ext fun E hE => by simp [hE, comp_def]

open Classical in
/-- If `a` rises with the order, translations fix `ζ(a)`. So it has the same product with all flags
`x_s(A)` at finite points. -/
theorem inner_taylorFlag_of_le (ha : P.IsChain (· ≤ ·) a) (s : ZMod (p ^ n)) :
    ⟪P.taylorFlag S A s, ζ a⟫ = ⟪ζ A, ζ a⟫ := by
  have fixed : P.taylorFlag S a s = ζ a := IsSelfAbsorbing.comap_eq_self_of_leAlong
    (piFiltration_leAlong (P.chart _).toLinearMap (P.le_of_chart_ne_zero s ha)) _
  nth_rw 1 [← fixed]
  exact inner_comap ..

/-! ### The points of the orbit

Here `ζ(A)` is read as a subspace `Z` of the module of characters below a profile `δ`
(`Orbit.Subspaces`). The orbit maps are shown to be Teichmüller scalars for degrees divisible by
`p ^ n`. So the degree of `X ^ l` is `p ^ n l`, in the unit `δ`. The ring `W(K)` acts on the
module (`h`), so
substitutions by matrices over `W(K)` move the points of `Z`. The other standing hypotheses are that
`Z` has the family `ζ(A)` (`hZ`) and that the weights of consecutive coefficients are `interlaced`.
-/

open ValuedModule Matrix Matrix.Module WittVector Classical Pointwise

variable {t t' : 𝔽̄_[p]ˣ} (interlaced : P.IsChain Interlaced A)
  (s : OnePoint (ZMod (p ^ n))) (hE : Uniform E)

section Points

variable {δ : Profile} {Z : (S.characters n δ).Sub σ}

-- `P.formAction γ` is the transposed matrix of the substitution `F ↦ F ∘ γ` in binary forms; it
-- acts on characters. `𝐜 s` is that of the Taylor expansion `c_s` at `s`, where `frame s` is the
-- translation by `s`, or the inversion for `s = ∞`. `τ t` is the Teichmüller lift `[t]`, and `res`
-- is reduction modulo `p`.
local notation "𝐜" s:max => P.formAction (Units.val (frame s))
local notation "τ" t:max => teichmuller p (t : K)
local notation "res" => GeneralLinearGroup.map constantCoeff

variable (P Z) in
/-- The family of the image of `Z` under `c_sᵀ` is the pull-back `E ↦ Z(c_s E)`. -/
theorem family_map_chart :
    (Z.map (𝐜 s)).family = Z.family.comap (P.chart s) (.of_bijective (P.chart s).bijective) := by
  have same : ⇑(P.chart s) = (𝐜 s).vecMulLinear.toAddMonoidHom := funext (by simp [chart_apply])
  simp only [same, ← family_map_eq_comap]

-- The subspace `Z₁` of `x_1(A)`, and the orbit maps `N t` for the grading by the order.
local notation "Z₁" => Z.map (𝐜 (OnePoint.some 1))
local notation "N" => orbitMap (p ^ n • P.order)

variable [Module (WittVector p 𝔽̄_[p]) (S.characters n δ).Carrier]

-- The image `g ⋆ Z` of the points of `Z` under the substitution `g`, a matrix over `W(K)`.
local notation g:max " ⋆ " Z:max => P.formAction (R := WittVector p K) g • SetLike.coe Z

variable (P Z) in
/-- The Taylor expansion at an integral point has a matrix of integers, so it may be read over the
Witt vectors. -/
theorem coe_map_chart (s : OnePoint ℤ) :
    Z.map (𝐜 (s.map (Int.castRingHom _))) = (frame (s.map (Int.castRingHom _))).1 ⋆ Z := by
  simp [← map_frame, ← formAction_map, Set.ext_iff, Sub.mem_map, Set.mem_smul_set, funext_iff,
    onTuples_apply, Int.cast_smul_eq_zsmul, -Int.coe_castRingHom]

variable (h : S.IsTeichmullerAction n δ) (hZ : Z.family = S.piFiltration n A)
include h hZ

/-- Let `Z` belong to a digit filtration of the coefficients of polynomials, and move it by the
substitution `X ↦ X + 1`, the Taylor expansion at `1` (`chart`). The orbit map at `t` acts as the
substitution `X ↦ [t] X`, where `[t]` is the Teichmüller lift. It gives the image of `Z` under
`X ↦ X + [t]`, the Taylor expansion at `[t]`. -/
theorem coe_orbitMap_map_chart : N t Z₁ = (frame (.some (τ t))).1 ⋆ Z := by
  -- The orbit map is the substitution `D : X ↦ [t] X`. It fixes `Z`, and `[t] (X + 1) = D X + [t]`.
  let D := !![τ t, 0; 0, 1]
  have scale (x : (S.characters n δ).Sub σ) : N t x = D ⋆ x := by
    simp [h.coe_orbitMap, D, formAction_diagonal, -nsmul_eq_mul]
  have one : Z₁ = (frame (.some 1)).1 ⋆ Z := by simpa using P.coe_map_chart Z (.some 1)
  have swap : D * (frame (.some 1)).1 = (frame (.some (τ t))).1 * D := by simp [D, val_frame]
  rw [scale, one, smul_smul, ← map_mul, swap, map_mul, mul_smul, ← scale, orbitMap_of_family_eq hZ]

include interlaced

/-- **Images of `Z` depend on a point of `ℙ¹(K)` only.** Let `Z` be the subspace of characters that
belongs to the filtration with the digit weights `A`, and let the weights `Bⱼ`, `B'ⱼ` of the digit
`j` of consecutive coefficients satisfy `B₀ ≥ B'₀ ≥ B₁ ≥ ⋯`. Let `g, g' ∈ GL₂(W(K))` take `0` to the
same point modulo `p`. Then the image of `Z` under the transposed matrix of the substitution `g`
lies in that for `g'`. Indeed the Iwahori group, which fixes `0` modulo `p`, keeps `Z`. -/
theorem formAction_smul_subset {g g' : GL (Fin 2) (WittVector p K)}
    (eq : res g • ((0 : K) : OnePoint K) = res g' • ((0 : K) : OnePoint K)) :
    g.1 ⋆ Z ⊆ g'.1 ⋆ Z := by
  -- Write `g = g' u`. Then `u` fixes `0` modulo `p`, so it keeps `Z`.
  obtain ⟨u, rfl⟩ : ∃ u, g = g' * u := ⟨_, (mul_inv_cancel_left g' g).symm⟩
  have fixes : res u • ((0 : K) : OnePoint K) = (0 : K) := by
    rwa [map_mul, mul_smul, smul_left_cancel_iff] at eq
  have dvd : ↑p ∣ u.1 0 1 := by
    -- Modulo `p` the image of `0` is `u₀₁ / u₁₁` or `∞`; as it is `0`, so is `u₀₁`.
    rw [OnePoint.smul_some_eq_ite] at fixes
    rw [natCast_dvd_iff_coeff_zero_eq_zero]
    split_ifs at fixes <;> simp_all
  have keeps : u.1 ⋆ Z ⊆ Z := by
    -- A nonzero entry joins the orders `l`, `m` of one polynomial `b`, and `p ^ (m - l)` divides
    -- it; by interlacing, a shift of the digits by `m - l` pays for the change of order.
    refine h.smul_subset hZ hZ (P.coord.surjective.forall₂.2 fun (b, m) (b', l) ne => ?_)
    obtain rfl : b' = b := by_contra fun apart => ne (by simp [formAction_coord, apart])
    exact ⟨m - l, by simpa [formAction_coord] using pow_sub_dvd_substMatrix dvd l m,
      P.apply_add_sub_le_of_interlaced interlaced _ l m⟩
  grw [Units.val_mul, map_mul, mul_smul, keeps]

/-- **Taylor expansion permutes the points of the orbit.** Let `Z` be the subspace of characters
that belongs to the filtration `ζ(A)` with interlaced digit weights `A`, and `Z₁` its image under
the Taylor expansion at `1`. For `t ∈ Kˣ` the orbit map `N t` (`orbitMap`) acts as the substitution
`X ↦ [t] X`. Let `s ∈ ℤ / p ^ n ∪ {∞}`, and let the Möbius map `u ↦ u + s`, or `u ↦ 1 / u` for
`s = ∞`, take `t` to `t' ∈ Kˣ` modulo `p`. Then the expansion at `s` takes `N t Z₁` to `N t' Z₁`. -/
theorem map_chart_orbitMap
    (eq : frame (s.map ZMod.cast : OnePoint K) • ((t : K) : OnePoint K) = (t' : K)) :
    (N t Z₁).map (𝐜 s) = N t' Z₁ := by
  -- Lift `s` to an integral point `k`, with the frame `F` over `W(K)`. Let `α t` be the translation
  -- by `[t]`. Modulo `p` both `F α_t` and `α_t'` take `0` to `t'`.
  let k := s.map fun c => (c.val : ℤ)
  let F := frame (k.map (Int.castRingHom (WittVector p K)))
  let α (t : Kˣ) := frame (.some (τ t))
  have lift : s = k.map (Int.castRingHom _) := by cases s <;> simp [k]
  have residue (w : OnePoint (WittVector p K)) : res (frame w) = frame (w.map constantCoeff) :=
    Units.ext (map_frame ..)
  have res_F : res F = frame (s.map ZMod.cast) := by
    cases s <;> simp [F, k, residue, ← ZMod.natCast_val]
  have res_α (t : Kˣ) : res (α t) • ((0 : K) : OnePoint K) = (t : K) := by
    simp [α, residue, frame_smul_zero, teichmuller_coeff_zero]
  have same : res (F * α t) • ((0 : K) : OnePoint K) = res (α t') • ((0 : K) : OnePoint K) := by
    rw [map_mul, mul_smul, res_α, res_α, res_F, eq]
  -- The two sides are the images of `Z` under these matrices.
  have left : (N t Z₁).map (𝐜 s) = (F * α t).1 ⋆ Z := by
    rw [lift, coe_map_chart, coe_orbitMap_map_chart h hZ, smul_smul, ← map_mul, Units.val_mul]
  have right : N t' Z₁ = (α t').1 ⋆ Z := coe_orbitMap_map_chart h hZ
  rw [← SetLike.coe_set_eq, left, right]
  exact (formAction_smul_subset interlaced h hZ same).antisymm
    (formAction_smul_subset interlaced h hZ same.symm)

end Points

/-! ### The orbit is the osculating curve

From here on the main statements are about filtrations only. The grading is to give `X ^ l` the
weight `l 𝔥 μ`, so the unit
is `δ = 𝔥 μ / p ^ n`. The weights are interlaced and `small`, that is `A ≤ δ`, which
makes `ζ(A)` a subspace `Z`. The main theorem scales `A` down to this size.
-/

local notation "δ" => (𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥

/-- The degree `p ^ n`, in the unit `δ`, is the weight `𝔥 μ`. -/
theorem pow_smul_unit : p ^ n • δ = 𝔥 • parameter p 𝔥 := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, Nat.cast_pow, smul_smul, mul_div_cancel₀ _ (NeZero.ne _)]

variable (S n) in
/-- The Witt vectors act on the characters below `δ`, as `p ^ n δ` is zero or `𝔥 μ` at each `μ`. -/
theorem exists_isTeichmullerAction_unit [NeZero n] :
    ∃ _ : Module (WittVector p K) (S.characters n δ).Carrier, S.IsTeichmullerAction n δ := by
  refine S.exists_isTeichmullerAction n pow_smul_unit fun μ => ?_
  -- Here `p ^ n δ` is `𝔥` times the parameter, which is `μ` on its interval and zero off it.
  show 𝔥 * parameter p 𝔥 μ = 0 ∨ (𝔥 * parameter p 𝔥 μ : ℝ) = 𝔥 * μ
  by_cases mem : μ ∈ Ioc (1 / 𝔥 : ℝ) (p / 𝔥)
  · exact .inr (by rw [parameter_apply mem])
  · exact .inl (by simp [parameter, mem, -mem_Ioc, -one_div])

/-- Let the weights `A` vanish off the digits below `n` and the interval `1 < 𝔥 μ ≤ p`. Then some
positive multiple `c A` is at most `δ` on every digit (`onAllDigits`), where the profile `δ` is the
function `μ ↦ 𝔥 μ / p ^ n` on that interval and zero elsewhere. -/
theorem exists_smul_le_unit [NeZero 𝔥] (hA : ∀ x, IsInRange p 𝔥 n (A x)) :
    ∃ c > (0 : ℝ≥0), ∀ x, (c • A) x ≤ onAllDigits δ := by
  -- A multiple `r A` is at most `μ`. It vanishes off the interval, so it is at most the parameter.
  obtain ⟨r, r_pos, le⟩ := exists_smul_le ⟨one_div_pos.2 (NeZero.pos 𝔥), hA⟩
  have below (x) : r • A x ≤ onAllDigits (parameter p 𝔥) := by
    simpa using IsInRange.le_add (c' := 0) ((hA x).smul r) (by simpa using le x)
  -- Multiply by `ε = 𝔥 / p ^ n`.
  let ε := 𝔥 / (p : ℝ≥0) ^ n
  refine ⟨ε * r, by positivity [NeZero.pos 𝔥, NeZero.pos p], fun x => ?_⟩
  calc (ε * r) • A x = ε • r • A x := mul_smul ..
    _ ≤ ε • onAllDigits (parameter p 𝔥) := by grw [below]
    _ = onAllDigits δ := rfl

-- The flags `x_s`, and the splitting by the order.
local notation "𝐱" => P.taylorFlag S
local notation "G" => S.splitting δ (p ^ n • P.order)

section Orbit

-- The weight `𝐦 = 𝔥 μ` on all digits, the weights `u` at `∞` of the splitting, and the orbit `η` of
-- `x_1(A)`: the Harder–Narasimhan filtration for `x_1(A)` at `1` and the splitting at `0` and `∞`.
local notation "𝐦" => 𝔥 • onAllDigits (parameter p 𝔥)
local notation "u" => ζ fun x => (P.order x : ℝ≥0) • 𝐦
local notation "η" => Splitting.orbitHNFiltration (G hE) (𝐱 A (OnePoint.some 1) E)

/-- The upper end of the splitting gives the coefficient of `X ^ l` the weight `l 𝔥 μ`. -/
theorem splitting_up : (G hE).up = u E := by
  simp only [splitting, Pi.smul_apply, smul_eq_mul, mul_comm (p ^ n), mul_smul, pow_smul_unit,
    Nat.cast_smul_eq_nsmul]
  rfl

variable [NeZero n] (small : ∀ x, A x ≤ onAllDigits ((𝔥 / (p : ℝ≥0) ^ n) • parameter p 𝔥))
include small

/-- The flag `x_1(A)` has an orbit, since the Witt vectors act. -/
theorem hasOrbit : (G hE).HasOrbit (𝐱 A (.some 1) E) := by
  -- As `A ≤ δ`, a subspace `Z` has the family `ζ(A)` (`hZ`); and the Witt vectors act (`h`).
  obtain ⟨Z, hZ⟩ := exists_family_eq (S.piFiltration_mono (n := n) small)
  obtain ⟨_, h⟩ := exists_isTeichmullerAction_unit n S
  -- The flag is the family of the image of `Z` under `c_1ᵀ`, and every subspace has an orbit.
  rw [taylorFlag, ← hZ, ← family_map_chart]
  exact (h.hasOrbit _).splitting hE

include interlaced

/-- The theorem `map_chart_orbitMap`, read on filtrations. Let the Möbius map `u ↦ u + s`, or
`u ↦ 1 / u` for `s = ∞`, take `t` to `t'` modulo `p`. Let `E` be uniform random polynomials and
`c_s E` their Taylor coefficients at `s` (`chart`). Write `G(E)` for the grading that gives the
coefficient of `X ^ l` in `E` the weight `l 𝔥 μ` (`splitting`, `splitting_up`); its orbit map at
`t` (`Splitting.orbitMap`) imitates `X ↦ [t] X`. The orbit map of `G(c_s E)` at `t` takes
`x_1(A)(c_s E)` to the same filtration as that of `G(E)` at `t'` takes `x_1(A)(E)`. -/
theorem orbitMap_chart
    (eq : frame (s.map ZMod.cast : OnePoint K) • ((t : K) : OnePoint K) = (t' : K)) :
    (G (hE.comp_equiv (P.chart s))).orbitMap t (𝐱 A (.some 1) (P.chart s ∘ E)) =
      (G hE).orbitMap t' (𝐱 A (.some 1) E) := by
  -- As `A ≤ δ`, a subspace `Z` has the family `ζ(A)` (`hZ`); and the Witt vectors act (`h`).
  obtain ⟨Z, hZ⟩ := exists_family_eq (S.piFiltration_mono (n := n) small)
  obtain ⟨_, h⟩ := exists_isTeichmullerAction_unit n S
  -- Let `Z₁` be the subspace of `x_1(A)`. Both sides are values of points of its orbit, and the
  -- substitution `c_sᵀ` maps the point at `t` to the point at `t'`.
  let Z₁ := Z.map (P.formAction (frame (.some 1)).val)
  let N (t) := orbitMap (p ^ n • P.order) t Z₁
  have flag : 𝐱 A (.some 1) = Z₁.family := by rw [family_map_chart, hZ]
  have moved : (N t).map (P.formAction (frame s).val) = N t' :=
    map_chart_orbitMap interlaced s h hZ eq
  calc _ = (N t).family (P.chart s ∘ E) := by rw [flag, family_orbitMap_apply]
    _ = (N t').family E := by rw [← moved, family_map_chart, comap_apply _ _ _ hE]
    _ = _ := by rw [flag, family_orbitMap_apply]

/-- Write `ζ(c)` for the filtration that weighs the base-`p` digits of the coefficients by `c`, and
`x_1(A)` for the flag that weighs the Taylor coefficients at `1` by `A` (`taylorFlag`). Let `a` and
`d` rise with the order `l`, and let `rev` be `l ↦ r - l`. Then
`⟪ζ(A), ζ(a + d)⟫ ≤ ⟪x_1(A), ζ(a + d ∘ rev)⟫`: the flag meets the rising weights `a` as `ζ(A)` does,
and the falling weights `d ∘ rev` as `ζ(A)` meets `d`. -/
theorem inner_le_inner_taylorFlag_one (ha : P.IsChain (· ≤ ·) a) (hd : P.IsChain (· ≤ ·) d) :
    ⟪ζ A, ζ (a + d)⟫ ≤ ⟪𝐱 A (.some 1), ζ (a + d ∘ P.rev)⟫ := by
  -- The inversion fixes the point `1` and so `y = x_1(A)`. Hence `y` sees `d` as it sees `d ∘ rev`.
  set y := 𝐱 A (.some 1)
  have fixed : y.comap (P.chart .infty) (.of_bijective (P.chart _).bijective) = y :=
    ext fun E hE => by
      rw [comap_apply _ _ _ hE, ← hasOrbit hE small, ← hasOrbit (hE.comp_equiv _) small]
      exact orbitMap_chart interlaced .infty hE small
        (by simp [OnePoint.smul_some_eq_ite, val_frame])
  have reversed : ⟪y, ζ (d ∘ P.rev)⟫ = ⟪y, ζ d⟫ := by
    nth_rw 1 [← fixed, ← taylorFlag_infty]
    exact inner_comap ..
  calc _ = ⟪y, ζ a⟫ + ⟪y, ζ (d ∘ P.rev)⟫ := by
        rw [reversed, inner_taylorFlag_of_le ha, inner_taylorFlag_of_le hd, inner_piFiltration_add]
    _ ≤ _ := by grw [inner_add_inner_le, piFiltration_add]

/-- **Local parabolic degrees of the osculating curve.** Let `η` be the limit of filtrations by
subbundles swept out by `x_1(A)` under `f(X) ↦ f([t] X)`, and write `ζ(c)` for the filtration that
weighs the digits of the coefficients by `c`. Let `a` drop by at most `𝐦 = 𝔥 μ` from
`X ^ l` to `X ^ (l + 1)`, and let `d` rise with `l`. The flag with the weights `a + d ∘ rev` on the
Taylor coefficients at `s`, placed as a parabolic weight at `s mod p`, adds at least
`⟪ζ(A), ζ(a + d)⟫` to the parabolic degree of `η`. Here `rev` is `l ↦ r - l`. -/
theorem le_localParabolicDegree_orbitHNFiltration (ha : P.IsChain (· ≤ · + 𝐦) a)
    (hd : P.IsChain (· ≤ ·) d) :
    ⟪ζ A, ζ (a + d)⟫ ≤ localParabolicDegree (s.map ZMod.cast) (𝐱 (a + d ∘ P.rev) s E) η := by
  -- The grading has the weights `b = l 𝐦`. Both `b` and `a + b` rise: in each step `b` rises by
  -- `𝐦`, and `a` drops by at most `𝐦`.
  set b := fun x => (P.order x : ℝ≥0) • 𝐦
  have rise (c) (l : Fin P.r) : b (P.coord (c, l.succ)) = b (P.coord (c, l.castSucc)) + 𝐦 := by
    simp [b, add_smul]
  have hb : P.IsChain (· ≤ ·) b := fun i => by simp [rise]
  have increasing : P.IsChain (· ≤ ·) (a + b) := fun i =>
    (add_le_add (ha i) le_rfl).trans_eq (by rw [Pi.add_apply, rise, add_assoc, add_comm (b _)])
  -- The orbit for the variable `L = c_s E` is `η`, moved by the Möbius map that takes `0` to `s`.
  -- Apply the torus-orbit bound of `Orbit.Splitting` to it.
  let L := P.chart s ∘ E
  have hL : Uniform L := hE.comp_equiv _
  set c := a + d ∘ P.rev
  set y := 𝐱 A (.some 1)
  let g := frame (s.map ZMod.cast : OnePoint K)
  calc _ = ⟪ζ A, ζ (a + b + d)⟫ - ⟪ζ A, ζ b⟫ := by simp [inner_piFiltration_add, add_right_comm]
    _ ≤ ⟪y, ζ (c + b)⟫ - ⟪y, ζ b⟫ := by
        -- Pass from `ζ(A)` to `y`. The first product grows, as `c + b = (a + b) + d ∘ rev` with
        -- rising `a + b` and `d`. The second stays, as `b` rises.
        grw [inner_le_inner_taylorFlag_one interlaced small increasing hd, add_right_comm,
          inner_taylorFlag_of_le hb]
    _ = ⟪ζ c L ∔ (G hL).up, y L⟫ - ⟪(G hL).up, y L⟫ := by
        -- Read the products at `L`, where `ζ(b)` is the upper end of the splitting and
        -- `ζ(c + b) = ζ(c) ∔ ζ(b)`.
        rw [splitting_up, ← CenteredFamily.add_apply, inner_apply, inner_apply, piFiltration_add,
          inner_comm y, inner_comm y]
    _ ≤ localParabolicDegree (g • ((0 : K) : OnePoint K)) (ζ c L) η :=
        (hasOrbit hL small).inner_sub_inner_le_localParabolicDegree _
          (fun _ _ => orbitMap_chart interlaced s hE small) (splits_piFiltration ..)
    _ = _ := by
        -- Here `g 0 = s mod p` and `ζ(c)(c_s E) = x_s(c)(E)`.
        simp [g, frame_smul_zero, L, y, hE]

/-- Let `C = C' + D ∘ rev`, where `C'` drops by at most `μ` from one coefficient to the next and `D`
rises, and let `β ≤ ⟨A, C'⟩ + ⟨A, D⟩` (`ForcesLocalParabolicDegree`). Let `A` and `C` vanish off the
digits below `n` and the interval `1 < 𝔥 μ ≤ p`. The flag with the weights
`𝔥 C` on the Taylor coefficients at `s`, placed at `s mod p`, adds at least `𝔥 β` to the parabolic
degree of `η`. -/
theorem ForcesLocalParabolicDegree.mul_le_localParabolicDegree
    (touches : P.ForcesLocalParabolicDegree A C β) (hA : ∀ x, IsInRange p 𝔥 n (A x))
    (hC : ∀ x, IsInRange p 𝔥 n (C x)) :
    𝔥 * β ≤ localParabolicDegree (s.map ZMod.cast) ((𝔥 • 𝐱 C s) E) η := by
  obtain ⟨C', D, rfl, gaps, rises, le⟩ := touches
  have inside (x) : IsInRange p 𝔥 n (C' x) := (hC x).of_le (by simp)
  -- Multiply the conditions on `C'` and `D` by `𝔥`.
  have drops : P.IsChain (· ≤ · + 𝐦) (𝔥 • C') := fun i =>
    (smul_le_smul_of_nonneg_left ((inside _).le_add (gaps i)) zero_le).trans_eq (smul_add ..)
  have grows : P.IsChain (· ≤ ·) (𝔥 • D) := fun i j μ => mul_le_mul_right (rises i j μ) _
  calc _ ≤ 𝔥 * (⟪ζ A, ζ C'⟫ + ⟪ζ A, ζ D⟫) := by
        grw [le, inner_piFiltration_eq hA, inner_piFiltration_eq hA]
    _ = ⟪ζ A, ζ (𝔥 • C' + 𝔥 • D)⟫ := by
        rw [← smul_add, piFiltration_smul, CatZeroCone.inner_smul_right, inner_piFiltration_add]
    _ ≤ localParabolicDegree (s.map ZMod.cast) (𝐱 (𝔥 • C' + (𝔥 • D) ∘ P.rev) s E) η :=
        le_localParabolicDegree_orbitHNFiltration interlaced s hE small drops grows
    _ = _ := by rw [Pi.smul_comp, ← smul_add, taylorFlag, piFiltration_smul, comap_smul]

/-- **Fibres of the osculating curve.** The fibre at `s mod p` of the orbit `η` is the flag `x_s(A)`
that weighs by `A` the digits of the Taylor coefficients at `s`. -/
theorem fibre_orbitHNFiltration : (η).fibre (s.map ZMod.cast) = 𝐱 A s E := by
  -- The local degree for `x_s(A)` is as large as the norms allow; only the fibre achieves this.
  -- The weights are at most `δ ≤ p ^ n δ = 𝔥 μ`, so they drop by at most `𝔥 μ` in each step.
  have low (x j μ) : A x j μ ≤ (𝔥 • parameter p 𝔥) μ :=
    calc _ ≤ (δ) μ := small x j μ
      _ ≤ (p ^ n • δ) μ := le_self_nsmul zero_le (NeZero.ne (p ^ n))
      _ = _ := by rw [pow_smul_unit]
  have gaps : P.IsChain (· ≤ · + 𝐦) A := fun _ j μ => (low _ j μ).trans le_add_self
  -- Take `a = A` and `d = 0` in the bound for local degrees.
  have full : ⟪ζ A, ζ A⟫ ≤ localParabolicDegree (s.map ZMod.cast) (𝐱 A s E) η := by
    simpa using le_localParabolicDegree_orbitHNFiltration interlaced s hE small gaps (d := 0)
      fun _ => le_rfl
  -- All flags `x_t(A)` have the norm of `ζ(A)`, and the orbit `η` of `x_1(A)` is no longer.
  have length (t) : ‖𝐱 A t E‖ = ‖ζ A‖ := by rw [norm_apply, norm_comap]
  have short : ‖η‖ ≤ ‖𝐱 A s E‖ := by grw [Splitting.norm_orbitHNFiltration_le, length, length]
  exact fibre_eq_of_le_localParabolicDegree short (by rwa [length, ← inner_self])

/-- **Degree of the osculating curve.** Let `A` vanish off the digits below `n` and the interval
`1 < 𝔥 μ ≤ p`. The degree of `η`, a limit of degrees of filtrations by
subbundles, is at most `𝔥 ∑ (r - 2 l) ∫ A dμ`, summed over the digits of the coefficients of
all `X ^ l`, `l ≤ r` (`orbitDegreeBound`). -/
theorem degree_orbitHNFiltration_le (hA : ∀ x, IsInRange p 𝔥 n (A x)) :
    (η).degree ≤ 𝔥 * P.orbitDegreeBound A := by
  -- Where `A` is not zero, the spectral parameter `ω` is `μ`. So the bound is a difference of two
  -- products with the weights `b = l ω`.
  let ω := onAllDigits (parameter p 𝔥)
  let b (x) := (P.order x : ℝ≥0) • ω
  have linear (x j μ) (ne : A x j μ ≠ 0) : (ω j μ : ℝ) = μ := parameter_apply ((hA x).mem_box ne).2
  have bound : P.orbitDegreeBound A = profileInner (A ∘ P.rev) b - profileInner A b := by
    -- The first product is `⟨A, b ∘ rev⟩`; renumber its terms by the involution `rev`.
    rw [orbitDegreeBound_eq linear, profileInner, ← Equiv.sum_comp P.rev]
    simp [profileInner, b]
  -- The fibres at `0` and `∞` bound the degree. The splitting splits the first one.
  have at_zero : (η).fibre (0 : K) = ζ A E := by
    simpa [taylorFlag_zero] using fibre_orbitHNFiltration interlaced (.some 0) hE small
  have at_infty : (η).fibre .infty = ζ (A ∘ P.rev) E := by
    simpa [taylorFlag_infty] using fibre_orbitHNFiltration interlaced .infty hE small
  calc _ ≤ localParabolicDegree (0 : K) (G hE).down η + localParabolicDegree .infty (G hE).up η :=
        (Splitting.degreeLE_add_localParabolicDegree (hasOrbit hE small)).degree_le
    _ ≤ -⟪ζ A E, (G hE).up⟫ + ⟪ζ (A ∘ P.rev) E, (G hE).up⟫ := by
        -- A local degree is at most the product with the fibre, and `⟪ζ(A), down⟫ = -⟪ζ(A), up⟫`.
        grw [localParabolicDegree_le_inner_fibre, localParabolicDegree_le_inner_fibre, at_zero,
          at_infty, (splits_piFiltration hE A).inner_eq_neg (G hE).isOpposite]
    _ = ⟪ζ (A ∘ P.rev), ζ (𝔥 • b)⟫ - ⟪ζ A, ζ (𝔥 • b)⟫ := by
        -- The upper end has the weights `l 𝔥 ω = 𝔥 b`.
        simp only [splitting_up, inner_apply, neg_add_eq_sub, smul_comm _ 𝔥]
        rfl
    _ = _ := by
        -- These are `L²` products of weights; take out the factor `𝔥`.
        rw [inner_piFiltration_eq hA, inner_piFiltration_eq (A := A ∘ P.rev) fun _ => hA _,
          profileInner_smul_right, profileInner_smul_right, bound, mul_sub]

end Orbit

/-- **The osculating curve bounds Harder–Narasimhan fibres from below.** Let the weights `Bⱼ`, `B'ⱼ`
(functions of a real `μ`) that `A` gives the base-`p` digit `j` of consecutive coefficients be
interlaced, `B₀ ≥ B'₀ ≥ B₁ ≥ ⋯`. Write `x_s(C)` for the flag that weighs by `C` the digits of the
Taylor coefficients at `s`, and let all weights vanish off the digits below `n` and the interval
`1 < 𝔥 μ ≤ p`. Place the flags `𝔥 x_{s i}(C i)` as parabolic weights at
distinct points `s i mod p`, and let `C i` satisfy `ForcesLocalParabolicDegree` with the bound `b
i`: for weights that drop by at most `μ` from one coefficient to the next, `b i` may be the product
`⟨A, C i⟩`. The fibre at `t mod p` of their Harder–Narasimhan filtration, divided by `𝔥`
(`hnFibreInUnit`), has inner product at least `∑ᵢ b i - ∑ (r - 2 l) ∫ A dμ` with `x_t(A)`: local
parabolic degrees minus degree. The second sum runs over the digits of the coefficients of all
`X ^ l`, `l ≤ r` (`orbitDegreeBound`). -/
theorem le_inner_taylorFlag_fibre_hnFiltration [NeZero n] [NeZero 𝔥]
    (interlaced : P.IsChain Interlaced A)
    (hA : ∀ x, IsInRange p 𝔥 n (A x)) {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint K}
    {s : ι → OnePoint (ZMod (p ^ n))} (nodes : ∀ i, ν i = (s i).map ZMod.cast) {C b : ι → _}
    (touches : ∀ i, P.ForcesLocalParabolicDegree A (C i) (b i))
    (hC : ∀ i x, IsInRange p 𝔥 n (C i x)) (t) :
    ∑ i, b i - P.orbitDegreeBound A ≤ ⟪P.taylorFlag S A t,
      hnFibreInUnit 𝔥 ν (fun i => P.taylorFlag S (C i) (s i)) (t.map ZMod.cast)⟫ := by
  -- Both sides scale with `A` and `b`, so we may assume `A ≤ δ = 𝔥 μ / p ^ n`.
  wlog small : ∀ x, A x ≤ onAllDigits δ generalizing A b with claim
  · obtain ⟨c, c_pos, scaled_small⟩ := exists_smul_le_unit hA
    set y := hnFibreInUnit 𝔥 ν (fun i => P.taylorFlag S (C i) (s i)) (t.map ZMod.cast)
    refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 c_pos)
    calc _ = ∑ i, c * b i - P.orbitDegreeBound (c • A) := by
          rw [orbitDegreeBound_smul, mul_sub, Finset.mul_sum]
      _ ≤ ⟪P.taylorFlag S (c • A) t, y⟫ :=
          claim (fun i => (interlaced i).smul c) (fun x => (hA x).smul c)
            (fun i => (touches i).smul c) scaled_small
      _ = c * ⟪P.taylorFlag S A t, y⟫ := by
          rw [taylorFlag, piFiltration_smul, comap_smul, CatZeroCone.inner_smul_left]
  -- Multiply by the unit `𝔥`, and test the Harder–Narasimhan filtration of the `𝔥 x_{s i}(C i)`
  -- with the orbit `η` for uniform polynomials `E`.
  rw [CatZeroCone.inner_smul_right, NNReal.coe_inv, le_inv_mul_iff₀ (mod_cast NeZero.pos 𝔥)]
  let E := uniformVariable (σ → ZMod (p ^ n))
  have hE : Uniform E := uniform_uniformVariable _
  let grading := S.splitting δ (p ^ n • P.order) hE
  let η := grading.orbitHNFiltration (P.taylorFlag S A (.some 1) E)
  set m := fun i => 𝔥 • P.taylorFlag S (C i) (s i)
  have contacts (i) : 𝔥 * b i ≤ localParabolicDegree (ν i) (m i E) η :=
    nodes i ▸ (touches i).mul_le_localParabolicDegree interlaced (s i) hE small hA (hC i)
  have degree : η.degree ≤ 𝔥 * P.orbitDegreeBound A :=
    degree_orbitHNFiltration_le interlaced hE small hA
  calc 𝔥 * (∑ i, b i - P.orbitDegreeBound A) ≤ parabolicDegree ν (m · E) η := by
        grw [parabolicDegree, ← contacts, degree, ← Finset.mul_sum, mul_sub]
    _ ≤ ⟪η, hnFiltration ν (m · E)⟫ :=
        parabolicDegree_le_inner_hnFiltration _ _ (isGradientOn_hnFiltration _ _).mem
    _ ≤ ⟪η.fibre (t.map ZMod.cast), (hnFiltration ν (m · E)).fibre (t.map ZMod.cast)⟫ := by
        grw [inner_hnFiltration_le_inner_fibre]
    _ = _ := by
        -- The fibre of `η` at `t` is `x_t(A)`.
        rw [fibre_orbitHNFiltration interlaced t hE small, ← fibre_hnFiltration_apply _ _ _ hE,
          inner_apply]

end PolynomialCoords

end ModP.SpectralMeasure
