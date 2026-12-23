import New.Lift.Residue.OneDigit

/-!
# Weighted digits that record a residue class

This is the main file of `New.Lift.Residue`, the local fact behind step 6 (*Lift*): at a fixed prime
over `p`, suitably weighted digits of a random integer record exactly its residue class. It gives
the first vectors of full norm (`FullNorm.Criterion`) and the local terms at `p` in `New.Zeta`. Read
`BoxPair` (large boxes), `Supermodular` (from classes of sums to residues), `OneDigit` (the estimate
for one more digit) and this file.

A random integer `V` has a *digit point* `ζ` in the filtration cone `A` over a number field `F`,
made from weights, functions of `μ > 0`, on the digits of uniform residues `E` modulo powers of a
prime `P → ∞`, by comparing `E + V` with `E` (`DigitPoint.DigitFiltration`). Being defined over the
field, `ζ` has a reduction `ζ̄` at any fixed prime over `p`. Let `𝓘(Z) = info A Z` be the point of
squared norm the entropy of `Z`. Main result (`IsPeriodSum.red_digitPoint_eq_red_info`): fix
`r` *periods* `(t, p t]`, and at `μ` give weight one to as many low digits as there are periods
containing `μ`. If `V` in `ℤ` depends on finitely many sites and `E = V mod p ^ r` is uniform, then
`ζ̄ = 𝓘̄(E)`. The same holds
for `V` in `𝓞 F` and `E = V mod 𝔭 ^ r` if the prime `𝔭` of reduction is unramified of degree one.
The setting is a Dedekind ring `R` with a map `ι` to `𝓞 F` and ring maps to the `ℤ / p ^ j` whose
kernels are the powers `𝔮 ^ j` of the prime of `R` below `𝔭`. Vectors are treated in
`FullNorm.Criterion`.

Why, for `V ∈ ℤ` and one digit over `(t, p t]`, of squared norm `α = log p`. Spread `V` to `V + X`
with a large random `X`, and take a large independent `Y`. The points of `V + X + s Y` lie nearly on
a limit `ξ` of filtrations by subbundles on `ℙ¹` over `F`, whose part at `μ` acts like `𝒪(-μ)`, at
the cost of the degree `μ`, and on which a parabolic weight `u` gains `min u μ`
(`DigitPoint.DigitFiltration`). Put `t 𝓘(V + X + s Y)` at `s = 0, …, p - 1` and `p t 𝓘(Y)` at `∞`,
like the zeros and the pole of `T ^ p - T`. Per unit of `dμ / μ` the parabolic degree is

`p min t μ + min (p t) μ - μ ≤ p t`, with equality if and only if `t ≤ μ ≤ p t`.

So it is `p t α` in all, and it does not drop under reduction, as these points stay distinct. Then:
1. Modulo `p` let `g = ⟪ξ̄, 𝓘̄(Y)⟫`. The term at `∞` less the degree is at most `p t g`.
2. As `V + X + s Y` and `Y` are nearly independent, the pairings of a fibre of `ξ̄` with their two
   points add up to at most its mass `α`: it pairs to at least `-α` with the point that serves as
   `-𝓘̄(V + X + s Y, Y)` (`oppositeInfo`). The pairing with `𝓘̄(Y)` is at least `g`. So a finite
   term is at most `t (α - g)`.
3. Lower the weight at `∞` a little, to `p t'`. The count reads `p t α ≤ p t' g + p t (α - g)`
   nearly, so `g ≤ 0`: the term at `∞` only pays for the degree, and no finite term can lose
   anything (`MeetsConditions.le_localParabolicDegree`). Hence the fibre `w` of `ξ̄` at `0` pairs to
   `α` with `𝓘̄(V + X + s Y)` for each marked `s ≡ 0 mod p` (`profileMass_le_inner_fibre`).
4. Put `φ Z = ⟪w, 𝓘̄(Z)⟫ ≤ α`. It is *supermodular* on classes of `(V + X, Y)` modulo lattices:
   `φ Z + φ Z' ≤ φ Z₀ + α`, where `Z₀` is the class modulo the sum of the two lattices, if the pair
   is uniform modulo their intersection. Take `s = 0` and
   `s = p`. The pairs `(x, y)` with `x = 0` and those with `x + p y = 0` span `p ℤ × ℤ`, so
   `Z₀ = V + X mod p`. Hence `φ Z₀ ≥ α + α - α`, and `w` is near `𝓘̄(Z₀)`, as both have squared norm
   at most `α`. In `Supermodular` and `OneDigit` the `V + X + s Y` are replaced by their *fine
   classes*, modulo a high power of `p`, which are uniform and nearly determine them. The pair is
   not uniform modulo the intersection for `s = 0, p`, so a third point `s = q ^ 3` is used too.
5. Once `𝓘̄(X, Y)` is added, `w` is near `ζ̄` and `V + X` may be replaced by `V`; then `𝓘̄(X, Y)`
   cancels (this file).

In general induct on `r`, with `Y` read on `r - 1` periods; then `w` has the further summand
`𝓘̄(Y mod p ^ (r - 1))`, a part of `𝓘̄(X, Y)`.

## Glossary

* *Weights* `a i μ`, decreasing in `i`, for the base-`P` digit `i` at a parameter `μ > 0`
  (`DigitProfile`), with the `L²(dμ / μ)` norm `‖a‖` and the *mass* `∑ ∫ a dμ / μ` (`profileMass`).
  A *period* is an interval `(t, p t]` of `μ`, of measure `log p`.
* *Digit filtration mod `P`* `x = ζ_P(a)` (`digitFiltrationModP`): a filtration `x(E)` of a vector
  space in characteristic `P`, in which the digits of the random residue `E` have the weights `a`.
* *Full norm up to* `η` (`HasFullNorm`): the limit of the digit filtrations of `V` has squared norm
  at least `‖a‖ ^ 2 - η ^ 2`. It is asked of the pairs `(X + u Y, Y)` (`taylorCoordsAt`), the Taylor
  coefficients of `X + Y T` at `u`.
* `info A Z`, in prose `𝓘(Z)`: the point whose squared norm is the entropy of a variable `Z` on
  finitely many coordinates of `SampleSpace` (`DependsOnFinite`).
* *Box* of side `q`: the points of `R` with coordinates in `[0, q)`. `coordMod ω q` is the class
  modulo `q`, `CoordLE` bounds coordinates. A variable *fills* a box with the *margin* `r` if it is
  uniform modulo the side and within `r` of the box (`FillsBox`).
* `UniformMod m V Z`: the class of `V` modulo `m` is uniform, and independent of `Z` if `Z` is
  given.
* `y` *absorbs* `V` if `x(E + V) ∔ y = x(E) ∔ y` for an independent uniform `E`. `V` is *nearly
  uniform for* `x` (`NearlyUniform`) if every such `y` is nearly as long as `x(E)`, as for a uniform
  `V`. This gives full norm up to a small `η`.
-/

open NumberField Function Discrete CatZeroCone ModP Filter ParabolicBundle LatticeBox
open scoped NNReal RealInnerProductSpace Topology House

noncomputable section

open Ideal in
/-- An ideal `𝔮` of a Dedekind domain that contains `x ≠ 0` has one generator modulo all powers of
`x` at once. -/
theorem IsDedekindDomain.exists_forall_span_pow_pair_eq {R : Type*} [CommRing R]
    [IsDedekindDomain R] {𝔮 : Ideal R} {x : R} (ne : x ≠ 0) (mem : x ∈ 𝔮) :
    ∃ ϖ, ∀ k ≠ 0, span {x ^ k, ϖ} = 𝔮 := by
  -- Take `ϖ` with `𝔮 = x 𝔮 + (ϖ)`. As `x` is nilpotent modulo `x ^ k`, Nakayama's lemma gives
  -- `𝔮 = x ^ k 𝔮 + (ϖ)`.
  obtain ⟨ϖ, eq⟩ : ∃ ϖ, span {x} * 𝔮 ⊔ span {ϖ} = 𝔮 := exists_sup_span_eq mul_le_right (by aesop)
  refine ⟨ϖ, fun (k : ℕ) ne => ?_⟩
  have nilpotent : span {x} ≤ (span {x} ^ k).jacobson := by
    grw [← radical_le_jacobson, radical_pow _ ne, ← le_radical]
  have nakayama : span {ϖ} ⊔ 𝔮 = span {ϖ} ⊔ span {x} ^ k * 𝔮 :=
    Submodule.sup_eq_sup_smul_of_le_smul_of_le_jacobson (IsNoetherian.noetherian 𝔮)
      nilpotent (eq.ge.trans_eq (sup_comm ..))
  rw [span_insert, ← span_singleton_pow]
  apply le_antisymm
  · exact sup_le ((pow_le_self ne).trans (by simpa)) (le_sup_right.trans eq.le)
  · calc 𝔮 ≤ span {ϖ} ⊔ span {x} ^ k * 𝔮 := le_sup_right.trans_eq nakayama
      _ ≤ span {x} ^ k ⊔ span {ϖ} := by grw [mul_le_left, sup_comm]

/-- The residue maps of `ℤ` have the powers of `(p)` as kernels. -/
theorem ZMod.ker_intCastRingHom_pow (p j : ℕ) :
    RingHom.ker (Int.castRingHom (ZMod (p ^ j))) = .span {(p : ℤ)} ^ j := by
  rw [ZMod.ker_intCastRingHom, Ideal.span_singleton_pow, Nat.cast_pow]

namespace FiltrationCone

variable {β F R δ : Type} [Field F] [NumberField F] [CommRing R] [Algebra R (𝓞 F)]
  [Fintype δ] {A : FiltrationCone F}
  {ω : Module.Basis δ ℤ R} {𝔭 : IsDedekindDomain.HeightOneSpectrum (𝓞 F)}
  {a c : Unit → DigitProfile} {𝔮 : Ideal R}
  {r : ℕ} {ε : ℝ} {lo η : ℝ≥0} {V X Y : SampleSpace → R}

local notation "red" => IsDedekindDomain.HeightOneSpectrum.red 𝔭
local notation "𝓘" => info A
local notation "ι" => algebraMap R (Unit → 𝓞 F)
local notation "ζ" a:max V:max => digitPoint (A := A) a (ι ∘ V)

variable (δ) in
/-- For `p > 1` and large `k` the conditions `HasScales` of the estimate for one more digit hold
with the bound `B = k` for `10 + p + r + #δ` (`r` periods, rank `#δ`), boxes of the scale
`q = p ^ k`, the accuracy `1 / i` with `i = k ^ 21`, the loss of norm `η = 1 / i ^ 8` and the factor
`χ = 0` of the height. As `χ = 0`, the lower end `lo` of the new period is arbitrary. The exponent
`21` makes the error `B ^ 20 / i` of the estimate (`HasScales.exists_dist_sq_le`) tend to zero. -/
theorem eventually_hasScales {p : ℕ} (one_lt : 1 < p) (r : ℕ) (lo : ℝ≥0) :
    ∀ᶠ k : ℕ in atTop, HasScales δ p r lo (p ^ k) (k ^ 21) k ((k : ℝ≥0)⁻¹ ^ (21 * 8)) 0 := by
  have large : ∀ᶠ k : ℕ in atTop, ‖2 * (k : ℝ) ^ (21 * 8)‖ ≤ ‖(p : ℝ) ^ k‖ :=
    ((isLittleO_pow_const_const_pow_of_one_lt _ (mod_cast one_lt)).const_mul_left 2).eventuallyLE
  filter_upwards [eventually_gt_atTop 0, large, eventually_ge_atTop _] with k pos large sizes
  exact
    { sizes
      eq_pow := rfl
      pos := by positivity
      large := by simpa [← pow_mul] using large
      small := by simp [← pow_mul]
      cheap := by simp }

namespace IsOneDigitExtension

/-! The induction step. The weights `c` belong to `r` periods and `a` to one more, `(lo, p lo]`. The
ring maps `π`, `ρ` take residues in `ℤ / p ^ r`, `ℤ / p ^ (r + 1)`, and the claim is assumed for `c`
and `π`. We want `ζ̄ = 𝓘̄(ρ V)`, where `ζ` weighs the digits of `V` by `a`. Spread `V` by a noise
`B` that contains the residue `π Y` of an independent `Y`, and add the point `𝓘(B)` to both sides
(the sum in the cone is `∔`). Then both reduce to nearly the same point, a fibre `w` plus the rest
of the noise, and `𝓘(B)` can be cancelled. The pairs `(X + s Y, Y)` have full norm up to `η` only
(`loss`), which costs `η ‖(a, c)‖`. -/

variable {ρ : R →+* ZMod (𝔭.p ^ (r + 1))} {π : R →+* ZMod (𝔭.p ^ r)}

local notation "𝐚" => Sum.elim a c
local notation "𝐖" s:max => taylorCoordsAt s ∘ concat (ι ∘ (V + X)) (ι ∘ Y)
local notation "𝐳" X:max Y:max => red (𝓘 (pair (ρ ∘ X) (π ∘ Y)))

variable (h : IsOneDigitExtension 𝔭.p r lo a c)
include h

/-! `OneDigit` finds a point `w` that is near `𝐳 (V + X) Y = 𝓘̄(ρ (V + X), π Y)` and lies in the
reduction of every ball that holds the digit points of all pairs `𝐖 s`. The next two lemmas name
such a ball and conclude that `ζ̄` is near `𝓘̄(ρ V)`. -/

omit [Fintype δ] in
/-- The points that weigh the digits of the pairs `(V + X + s Y, Y)` by `(a, c)`, for all integers
`s`, lie in one ball. Let the random variable `B` be independent of `V` and determine `X` and `Y`.
Let `ζ` be the digit point of `V` for the weights `a`. The ball has the centre `ζ ∔ 𝓘(B)` and the
squared radius `‖𝓘(B)‖ ^ 2 - ‖c‖ ^ 2 + 2 η ‖(a, c)‖`, where the pairs have full norm up to `η`. -/
theorem dist_digitPoint_sq_le {B : SampleSpace → β} (fresh : Independent B V)
    (known : (pair X Y).FactorsThrough B)
    {s : 𝓞 F} (loss : A.HasFullNorm 𝐚 (𝐖 s) η) :
    dist (A.digitPoint 𝐚 (𝐖 s)) (ζ a V ∔ 𝓘 B) ^ 2 ≤
      ‖𝓘 B‖ ^ 2 - profileInner c c + 2 * (η * profileNorm 𝐚) := by
  -- The two points are the nearest lifts of limits `τ` and `σ` modulo large primes, so they are no
  -- farther apart than these.
  classical
  set W := concat (ι ∘ (V + X)) (ι ∘ Y)
  replace fresh : Independent B (ι ∘ V) := fresh.comp id ι
  set f := 𝓘 B
  let τ := A.limitDigitFiltration 𝐚 (taylorCoordsAt s ∘ W)
  let σ := A.limitDigitFiltration a (ι ∘ V) ∔ A.reduce f
  have lift : A.nearestLift σ = ζ a V ∔ f := by
    simpa using A.nearestLift_coneAdd_info (ϱ := 1) fresh
  have near : dist (A.digitPoint 𝐚 (taylorCoordsAt s ∘ W)) (ζ a V ∔ f) ≤ dist τ σ := by
    rw [← lift, FiltrationCone.digitPoint]
    exact dist_nearestLift_le ..
  -- The digits of `V` undo translation by `T V = (V, 0)`, and `𝓘(B)` undoes translation by the rest
  -- `N` (`AbsorbsTranslation`). So `σ` pairs almost fully with `τ`, by the absorption bound.
  let T : (Unit → 𝓞 F) →ₗ[𝓞 F] Unit ⊕ Unit → 𝓞 F := .pi (Sum.elim .proj 0)
  let N := taylorCoordsAt s ∘ concat (ι ∘ X) (ι ∘ Y)
  have split : taylorCoordsAt s ∘ W = T ∘ ι ∘ V + N := by simp [W, T, N, funext_iff, add_assoc]
  have by_digits : A.AbsorbsTranslation 𝐚 (T ∘ ι ∘ V) (A.limitDigitFiltration a (ι ∘ V)) :=
    (A.absorbsTranslation_limitDigitFiltration fresh.right).comp T (by simp +contextual [T])
  have by_info : A.AbsorbsTranslation 𝐚 N (A.reduce f) := by
    -- The rest is a function of `B`, and all weights are at most one.
    have on_B : N.FactorsThrough B :=
      (known.comp_left fun x => Sum.elim (ι x.1) (ι x.2)).comp_left _
    simpa using A.absorbsTranslation_info (ϱ := 1) fresh.left on_B
      (by rintro (k | k) <;> simp [(h.left k).le_one, (h.right k).le_one])
  have absorbs : A.AbsorbsTranslation 𝐚 (taylorCoordsAt s ∘ W) σ :=
    split ▸ by_digits.coneAdd by_info
  have compact := h.isCompactlySupported
  have law : profileInner a a + profileInner c c ≤ ⟪τ, σ⟫ + η * profileNorm 𝐚 := by
    simpa using absorbs.profileInner_le_inner compact loss
  -- The two terms of `σ` are orthogonal.
  have orthogonal : ⟪A.reduce f, A.limitDigitFiltration a (ι ∘ V)⟫ = 0 := by
    simpa using A.inner_limitDigitFiltration_info (ϱ := 1) fresh
  have norm_σ : ‖σ‖ ^ 2 ≤ profileInner a a + ‖f‖ ^ 2 := by
    grw [norm_coneAdd_sq, inner_comm, orthogonal, mul_zero, add_zero,
      A.norm_limitDigitFiltration_sq_le h.compact, A.isConeEmbedding_reduce.norm_map]
  have norm_τ : ‖τ‖ ^ 2 ≤ profileInner a a + profileInner c c := by
    simpa using A.norm_limitDigitFiltration_sq_le compact
  calc _ ≤ ‖τ‖ ^ 2 + ‖σ‖ ^ 2 - 2 * ⟪τ, σ⟫ := by grw [near, dist_sq_eq]
    _ ≤ _ := by linarith only [law, norm_σ, norm_τ]

omit [Fintype δ] in
/-- **If `w` is near `𝓘̄(ρ (V + X), π Y)`, then `ζ̄` is near `𝓘̄(ρ V)`.** Here `ρ`, `π` take
residues in `ℤ / p ^ (r + 1)`, `ℤ / p ^ r`, the point `ζ` weighs the digits of `V` by `a`, and a bar
is reduction at `𝔭`. Let `(X, Y)` be independent of `V`, let `ρ V`, `π Y` be uniform, and let all
pairs `(V + X + u Y, Y)` have full norm for `(a, c)` up to `η`. Let `w` be a point modulo `𝔭` with
`dist (w, 𝓘̄(ρ (V + X), π Y)) ^ 2 ≤ 2 ε` (`close`), with `⟪w, 𝓘̄(E)⟫ ≤ ε` whenever
`(E, ρ (V + X), π Y)` is uniform (`blind`), and, for each `o`, no farther from `ō` than the digit
point of some pair is from `o` (`mean`). Then
`dist (ζ̄, 𝓘̄(ρ V)) ^ 2 ≤ 4 (2 ε + η ‖(a, c)‖)`, whatever the size of the noise `(X, Y)`. -/
theorem dist_red_digitPoint_sq_le (noise : Independent (pair X Y) V)
    (uniform : Uniform (ρ ∘ V)) (flat : Uniform (π ∘ Y))
    (loss : ∀ u : 𝓞 F, A.HasFullNorm 𝐚 (𝐖 u) η) {w} (close : dist w (𝐳 (V + X) Y) ^ 2 ≤ 2 * ε)
    (blind : ∀ {β} {E : SampleSpace → β},
      Uniform (pair E (pair (ρ ∘ (V + X)) (π ∘ Y))) → ⟪w, red (𝓘 E)⟫ ≤ ε)
    (mean : ∀ o, ∃ u : 𝓞 F, dist w (red o) ≤ dist (A.digitPoint 𝐚 (𝐖 u)) o) :
    dist (red (ζ a V)) (red (𝓘 (ρ ∘ V))) ^ 2 ≤ 4 * (2 * ε + η * profileNorm 𝐚) := by
  -- The noise is a function of `B` and `V` of `G`, where `(B, G)` is uniform. The variable `B`
  -- consists of `π Y` and an independent rest `g B`, whose point is `φ`. We show that `w ∔ φ̄` is
  -- near the reductions `y` of `ζ ∔ 𝓘(B)` and `y'` of `𝓘(ρ V) ∔ 𝓘(B)`, and cancel `𝓘(B)`.
  obtain ⟨β, _, B, G, n, u, joint, on_B, eq⟩ := noise
  have known : (pair X Y).FactorsThrough B := on_B ▸ .comp_left .rfl n
  have on_G : V.FactorsThrough G := eq ▸ .comp_left .rfl u
  have fresh : Independent B V := joint.independent.mono .rfl on_G
  obtain ⟨e, f, rfl, rfl⟩ : ∃ e f, X = e ∘ B ∧ Y = f ∘ B :=
    ⟨Prod.fst ∘ n, Prod.snd ∘ n, congr(Prod.fst ∘ $on_B), congr(Prod.snd ∘ $on_B)⟩
  obtain ⟨_, g, coords : Bijective fun b => (π (f b), g b)⟩ :=
    joint.fst.isBalanced_of_comp (f := π ∘ f) flat
  -- The uniform pair `(ρ V, B)` consists of `E = (ρ (V + X), π Y)` and the rest.
  set E := pair (ρ ∘ (V + e ∘ B)) (π ∘ f ∘ B)
  have both : Uniform (pair (ρ ∘ V) B) :=
    (fresh.symm.comp ρ id).uniform_pair uniform joint.fst
  let regroup (x : _ × β) := ((x.1 + ρ (e x.2), π (f x.2)), g x.2)
  have bijective : Bijective regroup :=
    ((Equiv.prodAssoc ..).symm.bijective.comp (bijective_id.prodMap coords)).comp
      (bijective_shear (ρ ∘ e))
  have parts : pair E (g ∘ B) = regroup ∘ pair (ρ ∘ V) B := by simp [E, regroup, funext_iff]
  have rest : Uniform (pair E (g ∘ B)) := parts ▸ both.comp (.of_bijective bijective)
  set z := red (𝓘 E)
  let y := red (ζ a V ∔ 𝓘 B)
  let y' := red (𝓘 (ρ ∘ V) ∔ 𝓘 B)
  let φ := 𝓘 (g ∘ B)
  have reads : DependsOnVar (ζ a V) V := dependsOnVar_digitPoint_comp
  have part : (g ∘ B).FactorsThrough B := .comp_left .rfl g
  have pythagoras : ‖𝓘 B‖ ^ 2 = profileInner c c + ‖φ‖ ^ 2 := by
    have apart : Independent (π ∘ f ∘ B) (g ∘ B) := rest.independent.symm.of_pair_right.symm
    rw [← info_comp_of_injective coords.injective,
      ← A.norm_info_sq_eq_profileInner h.right flat (by simp)]
    exact apart.norm_info_pair_sq
  -- The digit points of the pairs lie in a ball about `ζ ∔ 𝓘(B)`, so `w` lies in the reduced ball.
  have ball : dist w y ^ 2 ≤ ‖φ‖ ^ 2 + 2 * (η * profileNorm 𝐚) := by
    obtain ⟨s, le⟩ := mean (ζ a V ∔ 𝓘 B)
    calc _ ≤ ‖𝓘 B‖ ^ 2 - profileInner c c + 2 * (η * profileNorm 𝐚) := by
          grw [le, h.dist_digitPoint_sq_le fresh known (loss s)]
      _ = _ := by rw [pythagoras, add_sub_cancel_left]
  -- The centre `y` pairs fully with `φ̄`, and `w` hardly. So adding `φ̄` to `w` cancels `‖φ‖ ^ 2`
  -- in the radius.
  have little : ⟪w, red φ⟫ ≤ ε := blind rest.swap
  have orthogonal : ⟪φ, ζ a V⟫ = 0 := fresh.inner_eq_zero (dependsOnVar_info.mono part) reads
  have centre : ‖φ‖ ^ 2 ≤ ⟪y, red φ⟫ :=
    calc ‖φ‖ ^ 2 ≤ ⟪φ, ζ a V⟫ + ⟪φ, 𝓘 B⟫ := by
          grw [orthogonal, zero_add, inner_comm,
            norm_sq_le_inner_info joint.fst.dependsOnFinite part]
      _ ≤ ⟪φ, ζ a V ∔ 𝓘 B⟫ := inner_add_inner_le ..
      _ ≤ ⟪y, red φ⟫ := by grw [𝔭.inner_le_inner_red, inner_comm]
  have near : dist y (w ∔ red φ) ^ 2 ≤ 2 * (ε + η * profileNorm 𝐚) :=
    calc _ ≤ dist w y ^ 2 + ‖φ‖ ^ 2 - 2 * (⟪y, red φ⟫ - ⟪w, red φ⟫) := by
          grw [dist_coneAdd_sq_le, dist_comm, 𝔭.norm_red, inner_comm _ y, inner_comm _ w]
      _ ≤ _ := by linarith only [ball, centre, little]
  have sum := calc y'
    _ = red (𝓘 (pair (ρ ∘ V) B)) := by rw [info_pair both.independent]
    _ = red (𝓘 (pair E (g ∘ B))) := by rw [parts, info_comp_of_injective bijective.injective]
    _ = z ∔ red φ := 𝔭.red_info_pair rest
  -- Adding a point `v` undoes the addition of `𝓘(B)`, and increases no distance.
  let v := red (𝓘 G ∔ oppositeInfo A (pair B G))
  have triangle := calc dist (red (ζ a V)) (red (𝓘 (ρ ∘ V)))
    _ = dist (y ∔ v) (y' ∔ v) := by
        rw [𝔭.red_coneAdd_info_coneAdd joint (reads.mono on_G),
          𝔭.red_coneAdd_info_coneAdd joint (dependsOnVar_info.mono (on_G.comp_left ρ))]
    _ ≤ dist y (z ∔ red φ) := by grw [dist_coneAdd_right_le, sum]
    _ ≤ dist y (w ∔ red φ) + dist w z := by
        grw [dist_triangle y (w ∔ red φ), dist_coneAdd_right_le w]
  calc _ ≤ 2 * (dist y (w ∔ red φ) ^ 2 + dist w z ^ 2) := by grw [triangle, add_sq_le]
    _ ≤ _ := by linarith only [near, close]

/-- **The induction step: one more digit.** The claim passes from `c` and `π` (the hypothesis `ih`)
to `a` and `ρ`. Let the kernel of `ρ` be that of `π` times the prime `𝔮` below `𝔭`. If `V` depends
on finitely many sites and its residue `ρ V` is uniform, two points of the cone `A` have the same
reduction at the prime `𝔭`: the digit point of `V` for the weights `a` (`digitPoint`), and `𝓘(ρ V)`,
whose squared norm is the entropy of `ρ V`. -/
theorem red_digitPoint_eq_red_info [IsDedekindDomain R] (ω : Module.Basis δ ℤ R)
    [𝔭.asIdeal.LiesOver 𝔮] (ker : 𝔮 * RingHom.ker π = RingHom.ker ρ)
    (ih : ∀ {Y}, DependsOnFinite Y → Uniform (π ∘ Y) → red (ζ c Y) = red (𝓘 (π ∘ Y)))
    (hV : DependsOnFinite V) (uniform : Uniform (ρ ∘ V)) :
    red (ζ a V) = red (𝓘 (ρ ∘ V)) := by
  -- Add to `V` a point `T` of a box of the scale `q = p ^ k`, and take an independent `Y` in a
  -- smaller one. Then the squared distance of the two points is at most a constant over `k`.
  suffices ∀ᶠ k : ℕ in atTop,
      dist (red (ζ a V)) (red (𝓘 (ρ ∘ V))) ^ 2 ≤ 4 * (2 * 3 + profileNorm 𝐚) / k by
    simpa using ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) this
  -- Let `ϖ` generate `𝔮` modulo all powers of `p`. Let `q` exceed a bound `B` for `V`, a bound `B'`
  -- for the multiplication by `ϖ`, and `ϖ` itself. Box pairs have full norm up to
  -- `1 / k ^ (21 * 8)`, as the scales ask (`eventually_hasScales`).
  have ne : (𝔭.p : R) ≠ 0 := ne_zero_of_map (f := algebraMap R (𝓞 F)) (by simp [𝔭.prime_p.ne_zero])
  have mem : ↑𝔭.p ∈ 𝔮 := by simp [Ideal.mem_of_liesOver 𝔭.asIdeal, 𝔭.natCast_mem_iff]
  obtain ⟨ϖ, span_eq : ∀ k ≠ 0, Ideal.span {(𝔭.p ^ k : R), ϖ} = 𝔮⟩ :=
    IsDedekindDomain.exists_forall_span_pow_pair_eq ne mem
  let ϖ' := algebraMap R (𝓞 F) ϖ
  obtain ⟨B, bounded : CoordLE ω V B⟩ := exists_coordLE ω hV.finite_range
  obtain ⟨B', scaled : ∀ {Y n}, CoordLE ω Y n → CoordLE ω (ϖ • Y) (B' * n)⟩ :=
    exists_coordLE_comp ω (.mulLeft ϖ)
  have exceeds (n) : ∀ᶠ k in atTop, n ≤ 𝔭.p ^ k :=
    (tendsto_pow_atTop_atTop_of_one_lt 𝔭.prime_p.one_lt).eventually_ge_atTop n
  filter_upwards [eventually_hasScales δ 𝔭.prime_p.one_lt r lo,
    exceeds B, exceeds B', exceeds ⌈‖ϖ'‖₊⌉₊,
    A.eventually_hasFullNorm_taylorCoordsAt (ω := ω) 𝔭.prime_p.one_lt
      h.isCompactlySupported (21 * 8)]
    with k scales B_le B'_le ϖ'_le loss
  -- A box pair has sides `q ^ 6` and `q ^ 4`, and what is added to the larger box is at most
  -- `q ^ 5`.
  let q := 𝔭.p ^ k
  obtain ⟨T, Y, box : IsBoxPair ω q (V + T) Y, fresh : Independent (pair T Y) V⟩ :=
    exists_isBoxPair hV <| bounded.mono <| B_le.trans (Nat.le_self_pow (by simp) _)
  have short : CoordLE ω (ϖ • Y) (q ^ 5) :=
    (scaled box.right.coordLE).mono (show B' * q ^ 4 ≤ q ^ 5 by grw [B'_le, pow_succ' q 4])
  have near : ‖ϖ'‖₊ ≤ q ^ 3 :=
    (Nat.le_ceil _).trans (mod_cast ϖ'_le.trans (Nat.le_self_pow (by simp) _))
  have lt : r < k := scales.lt
  have flat : Uniform (π ∘ Y) :=
    box.uniformMod_right.uniform_zmod ((scales.pow_dvd r.le_succ).pow four_ne_zero)
  have generate : Ideal.span {(q ^ 3 : R), ϖ} = 𝔮 := by
    rw [Nat.cast_pow, ← pow_mul, span_eq _ (by omega)]
  -- The estimate for one more digit gives `w`. Height costs nothing, so the cheapest lifts are the
  -- digit points `x u`, and the error is `3 k ^ 20 / k ^ 21`.
  let x (u : 𝓞 F) := A.digitPoint 𝐚 (taylorCoordsAt u ∘ concat (ι ∘ (V + T)) (ι ∘ Y))
  let Z := pair (ρ ∘ (V + T)) (π ∘ Y)
  let θ := (k : ℝ≥0)⁻¹
  have error : (k ^ 20 / ↑(k ^ 21) : ℝ) = θ := by simp [θ, field]
  obtain ⟨w, ⟨u, close⟩, blind, mean⟩ : ∃ w,
      (∃ u, dist w (red (𝓘 Z)) ^ 2 ≤ ‖x u‖ ^ 2 - profileNorm 𝐚 ^ 2 + 2 * (3 * θ)) ∧
      (∀ {β} {E : SampleSpace → β}, Uniform (pair E Z) → ⟪w, red (𝓘 E)⟫ ≤ 3 * θ) ∧
      ∀ o, ∃ u, dist w (red o) ≤ dist (x u) o := by
    simpa only [cheapestLift_zero, error, NNReal.coe_zero, zero_mul, zero_add] using
      scales.exists_dist_sq_le (Λ := 0) h box ker generate short near (loss box) ih
  -- Digit points are no longer than their weights, so `w` is near the reduction of `𝓘(Z)`.
  have short_point : ‖x u‖ ^ 2 ≤ profileNorm 𝐚 ^ 2 := by
    grw [A.norm_digitPoint_sq_le, A.norm_limitDigitFiltration_sq_le h.isCompactlySupported,
      profileNorm_sq]
  replace close : dist w (red (𝓘 Z)) ^ 2 ≤ 2 * (3 * θ) := by linarith only [close, short_point]
  have small : θ ^ (21 * 8) ≤ θ := pow_le_of_le_one zero_le k.cast_inv_le_one (by simp)
  calc _ ≤ 4 * (2 * (3 * θ) + ↑(θ ^ (21 * 8)) * profileNorm 𝐚) :=
        h.dist_red_digitPoint_sq_le fresh uniform flat (loss box) close blind mean
    _ ≤ 4 * (2 * (3 * θ) + θ * profileNorm 𝐚) := by gcongr
    _ = 4 * (2 * 3 + profileNorm 𝐚) / k := by simp [θ, field]

end IsOneDigitExtension

open DigitProfile in
/-- **Digits record residues.** Let `R` be a Dedekind ring, free of finite rank over `ℤ`, with a map
to `𝓞 F`. Let the ring maps `π j` to `ℤ / p ^ j` take the classes modulo `𝔮 ^ j`, for the prime `𝔮`
of `R` below `𝔭`. Fix `r` periods `(t, p t]`, and let `θ` be one at `μ` on as many low digits as
there are periods that contain `μ` (`IsPeriodSum`). If `V` depends on finitely many sites and its
residue `E = π r V` is uniform, two points of `A` have the same reduction at the prime `𝔭`: the
digit point that weighs the digits (in a large prime base) of the image of `V` by `θ`, and `𝓘(E)`,
whose squared norm is the entropy of `E`. For `F = ℚ`, `r = 1` and `V` uniform in `[0, p)` the two
points are even equal (`IsPeriodSum.digitPoint_eq_info` in `FullNorm.Rules`). -/
theorem IsPeriodSum.red_digitPoint_eq_red_info [IsDedekindDomain R] [Module.Free ℤ R]
    [Module.Finite ℤ R] [𝔭.asIdeal.LiesOver 𝔮] {θ} (h : IsPeriodSum 𝔭.p r θ)
    {π : ∀ j : ℕ, R →+* ZMod (𝔭.p ^ j)} (ker : ∀ j : ℕ, RingHom.ker (π j) = 𝔮 ^ j)
    (hV : DependsOnFinite V) (uniform : Uniform (π r ∘ V)) :
    red (ζ (fun _ => θ) V) = red (𝓘 (π r ∘ V)) := by
  obtain @⟨_, s, t, prime, pos⟩ := h
  induction s using Finset.cons_induction generalizing V with
  | empty =>
    -- The profile is zero and the residue is constant, so both points are the apex.
    have : Subsingleton (ZMod (𝔭.p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero _)
    have profile : (fun _ : Unit => ofCount 0 measurable_zero) = 0 := by ext; simp [ofCount_apply]
    rw [Finset.card_empty, info_const fun _ _ => Subsingleton.elim ..]
    simp [profile, A.digitPoint_zero]
  | cons i s new ih =>
    -- One more period raises the count of digits by one on this period, and nowhere else.
    let θ (s : Finset _) :=
      ofCount (∑ i ∈ s, (Set.Ioc (t i) (𝔭.p * t i)).indicator 1) (by measurability)
    have windows (s) : IsPeriodSum 𝔭.p s.card (θ s) := .mk s prime pos
    have step : IsOneDigitExtension 𝔭.p s.card ⟨t i, (pos i).le⟩
        (fun _ : Unit => θ (s.cons i new)) fun _ => θ s :=
      { left _ := Finset.card_cons new ▸ windows _
        right _ := windows s
        lo_pos := pos i
        interlaced _ := interlaced_ofCount fun μ => by
          simpa [add_comm] using! Set.indicator_le_self _ 1 μ
        gap _ j μ differ := by_contra fun off : μ ∉ Set.Ioc (t i) (𝔭.p * t i) =>
          differ (by simp [θ, ofCount_apply, off]) }
    rw [Finset.card_cons] at uniform ⊢
    exact step.red_digitPoint_eq_red_info (Module.finBasis ℤ R) (by rw [ker, ker, pow_succ'])
      ih hV uniform

end FiltrationCone
