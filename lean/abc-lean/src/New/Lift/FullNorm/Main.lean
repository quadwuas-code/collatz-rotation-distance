import Lib.Analysis.Integral.StepApproximation
import New.Lift.FullNorm.Criterion

/-!
# Limit digit filtrations of full norm lift

This is the main file of the part `Lift`, step 6(a) of the overview: filtrations by weighted digits,
which are defined modulo large primes, are reductions of points over a number field `F`, where they
have heights.

## The argument of the part

1. Limits of filtrations of the adelic model over `F` form a cone `A` with a sum `∔` and an inner
   product. Reduction modulo primes `P → ∞` embeds it isometrically (`FiltrationCone`).
2. Let `V` be a random vector of integers, and `a` weights on its digits, functions of `μ > 0`. The
   digit filtration `x` modulo `P` is defined at uniform residues `E` only. So project
   `x E ∔ x (E + V)` to what depends on the sites of `V`, and let `τ a V` be the limit. No expansion
   of `V` in base `P` is taken, and "weighs the digits of `V` by `a`" is short for this
   construction; `DigitPoint.DigitFiltration` explains digits and `μ`.
3. The *digit point* `ζ a V` is the centered point of `A` whose reduction is nearest to `τ a V`. For
   weights of compact support `‖ζ a V‖ ≤ ‖τ a V‖ ≤ ‖a‖`, and `V` has *full norm* if `‖τ a V‖ = ‖a‖`.
4. For uniform residues and interlaced weights the filtrations of the pairs `(X + s Y, Y)` are
   fibres of one filtration by
   subbundles on `ℙ¹`. The inequalities that this gives pass to `F` and have a near solution there,
   which can be reduced at a *fixed* prime over `p` (`Pencil`). That folder allows a cost `χ ≥ 0` of
   height, for `WittVanishing`; points 5 and 6 take `χ = 0`, where the height of point 7 drops out.
5. A count over `ℙ¹(𝔽_p)` shows that the weight one on `r` intervals `(t, p t]` records
   `V mod p ^ r` at this prime, if the residue is uniform (`Residue`). As reduction keeps norms,
   `‖ζ a V‖ = ‖a‖`, so `ζ a V` reduces to `τ a V` (`Criterion`).
6. This file extends this to all weights and all `V` of full norm. Then the rules of calculation
   modulo `P` hold over `F` (`Rules`; then `Curve`, `Shear` and `Interpolation`).
7. Limits of definable filtrations have an Arakelov height. Its Lipschitz envelope `H` is defined on
   all of `A` and obeys laws that replace the product formula (`FibreHeight`, `Height`).

Taken from `Model`: `AdelicModel` (a degree of subspaces, lattices at all primes), its reduction
`AdelicModel.fibre`, the supermodularity of the degree up to a constant (`slope_inequality_row`) and
Bost's slope method on discs (`capacity_bound`). Taken from `ModP`: squared norm is entropy
(`norm_info_sq`), digit filtrations and their laws (`exists_spectralMeasure`, `inner_piFiltration`,
`piFiltration_leAlong`), their values at variables that are not uniform
(`LeAlong.inner_le_inner_restrict`), Harder–Narasimhan (HN) filtrations
(`isGradientOn_hnFiltration`) and the inequality of point 4
(`le_inner_taylorFlag_fibre_hnFiltration`).

## What `WittVanishing` and `Zeta` take from `Lift`

* *Reduction*: `A.reduce` keeps inner products (`isConeEmbedding_reduce`).
* *Lifting*: at full norm `A.reduce (ζ a V) = τ a V` (`HasFullNorm.reduce_digitPoint`).
* *Supply*: let `V` be uniform modulo `p ^ r` and let `a` be a sum of `r` periods. Then the vector
  of the conjugates of `V` has full norm (`IsPeriodSum.hasFullNorm_hom`), and so has `V` if an
  unramified prime of degree one lies over `p` (`hasFullNorm_and_reduce_eq_of_isPeriodSum`).
* *Isometry*: at full norm for `a + b`, `⟪ζ a V, ζ b V⟫ = ⟨a, b⟩` and `ζ (a + b) V = ζ a V ∔ ζ b V`
  (`HasFullNorm.inner_digitPoint`, `HasFullNorm.digitPoint_add`).
* *Absorption*: `ζ a (V + V') ∔ ϱ 𝓘(Z) = ζ a V ∔ ϱ 𝓘(Z)` if `a ≤ ϱ`, `V` has full norm and is
  independent of `Z`, and `Z` determines `V'` (`HasFullNorm.digitPoint_add_coneAdd_info`).
* *Residues*: at a prime over `p` the digit point of `r` periods on all conjugates of `V` reduces
  like `𝓘(V mod p ^ r)`, if the residue is uniform (`IsPeriodSum.red_digitPoint`).
* *Interpolation*: at full norm and for slowly falling weights, the HN fibre at an unmarked integer
  `s` of digit points of Taylor coefficients at `m` integers, with a weight `u` at `∞` that pays for
  the degree, is `u` plus `m` times the point at `s`
  (`fibre_hnFiltration_eq_coneAdd`).
* *Height*: `H ≥ 0`, `H 𝓘(Z) = 0` and `H (x ∔ y) ≤ H x + H y` (`lipschitzHeight_nonneg`,
  `lipschitzHeight_info`, `lipschitzHeight_coneAdd_le`). The *product formula*: the last holds
  also for `H - T`, with a larger Lipschitz constant on the right, where `T` is a sum of local
  pairings `β` with the weights `log N𝔭 / [F : ℚ]` (`IsLocalSum.lipschitzHeight_coneAdd_sub_le`).
  Projections do not raise `H` (`lipschitzHeight_condProj_le`).
* *Pencil law for discs*: the height of an HN fibre at an integer is at most the sum of the heights
  of the parabolic weights, plus capacity terms (`lipschitzHeight_fibre_hnFiltration_le`).
* For `WittVanishing` only: `H` is submodular, with a larger Lipschitz constant on the right
  (`lipschitzHeight_inf_add_sup_le`), and the estimate for one more digit allows a cost of height
  (`HasScales.exists_dist_sq_le`).
* For `Zeta` only: `⟪y, x⟫ ≤ β(y, x) ≤ ⟪ȳ, x̄⟫` (`FiltrationCone.LocalPairing`). Beside `ζ c U`
  the shear `V ↦ V - p U` in `ζ a V` keeps `β`, for interlaced weights `a`, `c` with `a - c ≤ μ` and
  `a` on `m` digits over one period, if `(V, U)` is uniform modulo `p ^ m`
  (`SplittingHoms.samePairing_shear`).

## Standing letters

* `F` is the number field and `A` the cone (in some files `L`, and `X` or `G`); `𝓘(Z) = info A Z` is
  the information point, of squared norm the entropy of `Z`.
* `P` is the large prime, the base of digits (`p` in `ModP`, `SmallIntegers` and `WittVanishing`).
  The letter `p` is a fixed prime, and `v` or `𝔭` a prime over it, with a ring map from `𝓞 F` to
  `𝔽̄_p` or `ℤ_[p]`. `A.reduce` lets `P → ∞`, while `v.red`, or a bar, reduces at this prime. In
  code `P.red` is
  `v.red` in two files, and in `P.chart` it is a `PolynomialCoords`. The letter `q` is a scale of
  boxes or a ratio, and in `FiltrationCone` a stage `(k, P)`. In formulas `k` is the exponent in
  `P ^ k` and `k!`; in code `k : Stage F` is the pair, with the exponent `k.1`, and in `a k`,
  `d k` it is a coordinate.
* `x = ζ_P(a)` is the digit filtration modulo `P`, `τ a V` the limit and `ζ a V` the digit point; no
  zeta function is meant. `ξ` is a point or a limit of filtrations by subbundles, and `ν` marks
  points of `ℙ¹`.
* *Weights* `a i j μ` are numbers, for the coordinate `i` and the digit `j`; a *parabolic weight* is
  a point of `A` placed at a marked point. Put `⟨a, b⟩ = ∑ ∫ a b dμ / μ`. The *mass* `∑ ∫ a dμ / μ`
  is a dimension, and `∑ ∫ a dμ` (`lebesgueWeight`) a degree. A *window* is an interval of `μ`, or
  the weight one on low digits over it; a *period* is a window `(t, p t]`.
* *Degree* on `ℙ¹` is counted on quotients (`LimitBundleFiltration.degree`): it is `≥ 0`, the
  subbundle `𝒪(-m)` counts `m`, and a parabolic degree is the sum of the local gains less this
  number. `Λ` is a Lipschitz constant next to `H`; in some files it is a lattice or a ring.
* *Local* means on finitely many sites in `DependsOnFinite` and `LocalPerm`, at `𝔭` in
  `LocalPairing` and `IsLocalSum`, and at a point of `ℙ¹` in `localParabolicDegree`.

## This file

Say that `a` *lifts at* `V` if `τ a V` is the reduction of a centered point, which is then `ζ a V`.
Main result (`HasFullNorm.reduce_digitPoint`): at full norm `a` lifts at `V`.

Fix an unramified prime of degree one over `p`. At *uniform vectors*, those uniform modulo an
`m ≠ 0` chosen for the claim at hand (`uniformVectors`), the weight one over a period `(l, p l]`
has full norm and lifts (`Criterion`);
as `p` may be large, all weights of compact support have full norm there (`eventually_hasFullNorm`).
The tool is cutting at a number `s` (`lifts_of_cut`): if `c` lifts at uniform vectors, then
`(c - s)₊` lifts at every `V` of full norm for it; add independent uniform noise to `V` and remove
it again. For `hi ≤ p lo` the cut at `s = 1` of the sum for `(hi / p, hi]` and `(lo, p lo]` leaves
their intersection `(lo, hi]`. The lifts form a closed cone, step functions are dense, and `a` is a
sum of profiles times windows. So `a` lifts at uniform vectors (`eventually_lifts`), and the cut at
`s = 0` gives the theorem. Used by `Rules`.
-/

open NumberField Function Discrete CatZeroCone ModP DigitProfile AdelicModel Set
  MeasureTheory LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {κ : Type} [Fintype κ]
  {a b : κ → DigitProfile} {V H : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α}
  {d : κ → ℕ} {lo hi : ℝ}

local notation "τ" => limitDigitFiltration A
local notation "ζ" => digitPoint (A := A)

-- The reductions of centered points. A limit *lifts* if it lies in this set.
local notation "𝓛" => range fun ξ : EntropyCone.centered A => reduce A (Subtype.val ξ)

theorem lifts_zero : τ (0 : κ → DigitProfile) V ∈ 𝓛 := by
  simpa using A.isConeEmbedding_reduce_centered.isSubcone_range.zero_mem

namespace HasFullNorm

/-- If `V` has full norm for `a + b` and the limits for `a` and `b` lift, so does that for
`a + b`. -/
theorem lifts_add (h : A.HasFullNorm (a + b) V) (ha : τ a V ∈ 𝓛)
    (hb : τ b V ∈ 𝓛) : τ (a + b) V ∈ 𝓛 :=
  h.limitDigitFiltration_add ▸ A.isConeEmbedding_reduce_centered.isSubcone_range.coneAdd_mem
    _ ha _ hb

/-- Full norm for a weight `γ` gives full norm for all weights supported in `γ`. -/
theorem of_isSupportedIn {γ} (h : A.HasFullNorm (fun _ => γ) V)
    (inside : ∀ k, (a k).IsSupportedIn γ) : A.HasFullNorm a V :=
  h.of_le_smul (exists_le_smul_of_isSupportedIn inside).choose_spec

/-! ### Cutting weights at a number `s` -/

/-- **Absorption of a translation.** Let `V` have full norm for `a`, and let `H` depend on finitely
many sites (`DependsOnFinite`). Let the limit `ξ` be obtuse to `τ a V` and absorb `H` in `a`: once
it is added, the filtration by the digits of uniform residues does not change under translation by
`H` (`AbsorbsTranslation`). Then `V + H` has full norm too, and `τ a (V + H) ∔ ξ = τ a V ∔ ξ`. -/
theorem add_and_coneAdd_eq_of_absorbsTranslation (h : A.HasFullNorm a V) {ξ}
    (absorbs : A.AbsorbsTranslation a H ξ) (hH : DependsOnFinite H) (obtuse : ⟪ξ, τ a V⟫ ≤ 0) :
    A.HasFullNorm a (V + H) ∧ τ a (V + H) ∔ ξ = τ a V ∔ ξ := by
  -- The left side `w` absorbs `V = (V + H) - H`, so it pairs fully with `τ a V`. Hence the squared
  -- distance of the two sides is at most `‖τ a (V + H)‖ ^ 2 - ‖a‖ ^ 2 ≤ 0`.
  have finite := h.dependsOnFinite.add hH
  set w := τ a (V + H) ∔ ξ
  have difference : A.AbsorbsTranslation a V w := by
    simpa using (A.absorbsTranslation_limitDigitFiltration finite).coneAdd absorbs.neg
  have bound := calc dist w (ξ ∔ τ a V) ^ 2
    _ ≤ dist w ξ ^ 2 + ‖τ a V‖ ^ 2 - 2 * (⟪τ a V, w⟫ - ⟪τ a V, ξ⟫) := dist_coneAdd_sq_le ..
    _ ≤ ‖τ a (V + H)‖ ^ 2 - profileInner a a := by
        rw [dist_coneAdd_self, h.norm_limitDigitFiltration_sq, inner_comm _ ξ]
        linarith [h.profileInner_le_inner difference]
  have full : A.HasFullNorm a (V + H) :=
    ⟨h.isCompactlySupported, finite, by simpa using (sq_nonneg _).trans bound⟩
  exact ⟨full, by simpa [full.norm_limitDigitFiltration_sq, coneAdd_comm ξ] using bound⟩

/-- **A criterion for lifting.** Let `V` have full norm for `a`, and write `ζ` for the digit point
`ζ a V`. Let the points `x`, `y` be within `‖a‖`, and let the inner product with `ζ` gain at least
`‖a‖ ^ 2` from `y` to `x`. Then `ζ` reduces to `τ a V`, and `x = y ∔ ζ`. -/
theorem lifts_and_eq_coneAdd (h : A.HasFullNorm a V) {x y : A}
    (near : dist x y ^ 2 ≤ profileInner a a) (gain : ⟪ζ a V, y⟫ + profileInner a a ≤ ⟪ζ a V, x⟫) :
    A.reduce (ζ a V) = τ a V ∧ x = y ∔ ζ a V := by
  -- Expand `‖x - y - ζ‖ ^ 2` as in a Euclidean space: it is at most `‖ζ‖ ^ 2 - ‖a‖ ^ 2 ≤ 0`. So
  -- `‖ζ‖ = ‖a‖`, and the distance vanishes.
  have bound := calc dist x (y ∔ ζ a V) ^ 2
    _ ≤ dist x y ^ 2 + ‖ζ a V‖ ^ 2 - 2 * (⟪ζ a V, x⟫ - ⟪ζ a V, y⟫) := dist_coneAdd_sq_le ..
    _ ≤ ‖ζ a V‖ ^ 2 - profileInner a a := by linarith
  have long : profileInner a a ≤ ‖ζ a V‖ ^ 2 := sub_nonneg.1 ((sq_nonneg _).trans bound)
  have short : ‖ζ a V‖ ^ 2 ≤ profileInner a a :=
    h.norm_limitDigitFiltration_sq ▸ A.norm_digitPoint_sq_le
  exact ⟨(hasFullNorm_and_reduce_eq h.isCompactlySupported h.dependsOnFinite long).2,
    by simpa using bound.trans (sub_nonpos.2 short)⟩

variable (h : A.HasFullNorm a V) (hb : A.HasFullNorm b H)
    (sum : A.HasFullNorm (b + a) (V + H)) {s : ℝ≥0}
  (level : ∀ k, b k = (b k + a k) ⊓ s • 1)
include h hb sum level

/-- **Cutting at `s`.** Let the weights `c = b + a` be at most the number `C`, and let
`b = min c s` (`level`), so that `a = (c - s)₊`. Let the random variable `(G, Z)` be uniform
(`Uniform`; so `G` and `Z` are independent), `V` a function of `G` and `H` one of `Z`. Let `V`, `H`
and `V + H` have full norm for `a`, `b` and `c` (`h`, `hb`, `sum`), and let the centered point `x`
reduce to `τ c (V + H)`. Put `f = s 𝓘(G)` and `g = C 𝓘(Z)`, multiples of information points
(`info`). Then `ζ a V` reduces to `τ a V`, and `x ∔ f ∔ g = (ζ a V ∔ f) ∔ (ζ b H ∔ g)`. For `s = 0`,
`b = 0` the equation says `x ∔ g = ζ a V ∔ g`. -/
theorem lifts_and_coneAdd_info_eq {C : ℝ≥0} (le : b + a ≤ C • 1) {β : Type}
    {G : SampleSpace → β} (joint : Uniform (pair G Z)) (hV : V.FactorsThrough G)
    (hH : H.FactorsThrough Z) {x : A} [IsCentered x]
    (lifts : A.reduce x = τ (b + a) (V + H)) :
    A.reduce (ζ a V) = τ a V ∧
      x ∔ s • info _ G ∔ C • info _ Z = (ζ a V ∔ s • info _ G) ∔ (ζ b H ∔ C • info _ Z) := by
  -- Think of `x` as `ζ b (V + H) ∔ ζ a (V + H)`. Beside `f` weights at most `s` do not see
  -- functions of `G`, so the first term becomes `ζ b H`; beside `g` weights at most `C` do not see
  -- functions of `Z`, so the second becomes `ζ a V`.
  -- Apply the criterion `lifts_and_eq_coneAdd` to the points `x ∔ f ∔ g` and `ζ b H ∔ f ∔ g`.
  have embeds := A.isConeEmbedding_reduce
  have indep : Independent Z G := joint.swap.independent
  set f : A := s • info _ G
  set g : A := C • info _ Z
  have on_G : DependsOnVar f G := dependsOnVar_info.nnreal_smul s
  have on_Z : DependsOnVar g Z := dependsOnVar_info.nnreal_smul C
  have on_H : DependsOnVar (ζ b H) Z := dependsOnVar_digitPoint.mono hH
  have on_V : DependsOnVar (ζ a V) G := dependsOnVar_digitPoint.mono hV
  have apart : Independent G H := indep.symm.mono .rfl hH
  -- Information about `G` absorbs `V` in weights at most `s`, and that about `Z` absorbs `H`.
  have b_le : b ≤ s • 1 := fun k i μ => congr($(level k) i μ).trans_le (min_le_right ..)
  have hf : A.AbsorbsTranslation b V (A.reduce f) := A.absorbsTranslation_info indep.right hV b_le
  have hg : A.AbsorbsTranslation (b + a) H (A.reduce g) :=
    A.absorbsTranslation_info indep.left hH le
  -- The three terms of the first point absorb `V + H`, `0` and `-H`, so it absorbs their sum `V`.
  have hx : A.AbsorbsTranslation (b + a) (V + H) (A.reduce x) :=
    lifts ▸ A.absorbsTranslation_limitDigitFiltration sum.dependsOnFinite
  have absorbs : A.AbsorbsTranslation (b + a) V (A.reduce (x ∔ f ∔ g)) := by
    have terms : A.AbsorbsTranslation (b + a) (V + H + 0 + -H)
        (A.reduce x ∔ A.reduce f ∔ A.reduce g) := (hx.coneAdd hf.zero).coneAdd hg.neg
    simpa [embeds.map_coneAdd] using terms
  -- Beside `f`, which absorbs `V` and is orthogonal to `τ b H`, the limits for `b` at `V + H` and
  -- at `H` agree. Nearest lifts are no farther apart than limits, so the two points are within
  -- `‖a‖`.
  have moved : τ b (V + H) ∔ A.reduce f = τ b H ∔ A.reduce f := by
    have orthogonal : ⟪A.reduce f, τ b H⟫ = 0 := A.inner_limitDigitFiltration_info apart
    exact add_comm V H ▸
      (hb.add_and_coneAdd_eq_of_absorbsTranslation hf h.dependsOnFinite orthogonal.le).2
  have dist_le := calc dist (x ∔ f ∔ g) (ζ b H ∔ f ∔ g)
    _ ≤ dist (x ∔ f) (ζ b H ∔ f) := dist_coneAdd_right_le ..
    _ = dist (A.nearestLift (A.reduce (x ∔ f))) (A.nearestLift (τ b H ∔ A.reduce f)) := by
        rw [nearestLift_reduce, A.nearestLift_coneAdd_info apart]
    _ ≤ dist (A.reduce (x ∔ f)) (τ b H ∔ A.reduce f) := dist_nearestLift_le ..
    _ = dist (τ (b + a) (V + H) ∔ A.reduce f) (τ b (V + H) ∔ A.reduce f) := by
        rw [embeds.map_coneAdd, lifts, moved]
    _ ≤ dist (τ (b + a) (V + H)) (τ b (V + H)) := dist_coneAdd_right_le ..
    _ = ‖τ a (V + H)‖ := by rw [sum.limitDigitFiltration_add, coneAdd_comm, dist_coneAdd_self]
  have near : dist (x ∔ f ∔ g) (ζ b H ∔ f ∔ g) ^ 2 ≤ profileInner a a := by
    grw [dist_le, A.norm_limitDigitFiltration_sq_le h.isCompactlySupported]
  -- Of the second point, `ζ a V` sees only `f`; and `b = s` wherever `a ≠ 0`.
  have regroup : ζ b H ∔ f ∔ g = ζ b H ∔ g ∔ f := indep.coneAdd_right_comm on_H on_G on_Z
  have inner_le := calc ⟪ζ a V, ζ b H ∔ f ∔ g⟫
    _ = ⟪ζ a V, f⟫ := by
        rw [regroup, inner_comm, indep.inner_coneAdd_left (on_H.coneAdd on_Z) on_G on_V, inner_comm]
    _ = profileInner a (s • 1) := by
        rw [CatZeroCone.inner_smul_right, h.inner_digitPoint_info joint.fst hV,
          profileInner_smul_right, profileInner_one_right]
    _ ≤ profileInner a b := profileInner_le_profileInner_of_le_on_support h.isCompactlySupported
        fun k i μ ne => by simpa [ne] using congr($(level k) i μ).ge
  -- Of the first point it sees at least `⟨a, b + a⟩`, by the absorption bound.
  have gain := calc ⟪ζ a V, ζ b H ∔ f ∔ g⟫ + profileInner a a
    _ ≤ profileInner a (b + a) := by grw [inner_le, profileInner_add_right h.isCompactlySupported]
    _ ≤ ⟪ζ a V, x ∔ f ∔ g⟫ := h.profileInner_le_inner_digitPoint absorbs
  obtain ⟨reduces, eq : x ∔ f ∔ g = ζ b H ∔ f ∔ g ∔ ζ a V⟩ := h.lifts_and_eq_coneAdd near gain
  -- Sort the terms of the sum by the variable on which they depend.
  exact ⟨reduces, calc x ∔ f ∔ g
    _ = (ζ b H ∔ g) ∔ f ∔ ζ a V := by rw [eq, regroup]
    _ = (ζ b H ∔ g) ∔ (f ∔ ζ a V) := indep.coneAdd_assoc (on_H.coneAdd on_Z) on_G on_V
    _ = (ζ a V ∔ f) ∔ (ζ b H ∔ g) := by rw [coneAdd_comm, coneAdd_comm f]⟩

end HasFullNorm

/-! ### Uniform vectors -/

variable (F κ) in
/-- The filter of *sufficiently uniform* random vectors: a property holds eventually if there is
`m ≠ 0` such that it holds for all vectors whose class modulo `m` is uniform (`UniformMod`).
For two properties take the product of the moduli. -/
def uniformVectors : Filter (SampleSpace → κ → 𝓞 F) where
  sets := {S | ∃ m ≠ 0, ∀ V, UniformMod m V → V ∈ S}
  univ_sets := ⟨1, by simp⟩
  sets_of_superset := fun ⟨m, ne, mem⟩ subset => ⟨m, ne, fun V hV => subset (mem V hV)⟩
  inter_sets := fun ⟨m, ne, mem⟩ ⟨m', ne', mem'⟩ => ⟨m * m', mul_ne_zero ne ne', fun V hV =>
    ⟨mem V (hV.mono (by simp)), mem' V (hV.mono (by simp))⟩⟩

/-- **Noise.** Let `V` depend on finitely many sites, and let all sufficiently uniform vectors have
the property `P`. Then `H` and `V + H` have it, for some `H` independent of `V`. -/
theorem exists_independent_of_eventually {P : (SampleSpace → κ → 𝓞 F) → Prop}
    (hV : DependsOnFinite V)
    (hP : ∀ᶠ W in uniformVectors F κ, P W) : ∃ H, Independent H V ∧ P H ∧ P (V + H) := by
  -- If uniformity modulo `m` suffices, take `H` uniform modulo `m` given `V`. Then so is `H + V`.
  obtain ⟨m, ne, uniform⟩ := hP
  have := NeZero.mk ne
  obtain ⟨H, noise : UniformMod m H V, fresh⟩ :=
    hV.exists_uniformMod m (Module.finBasis ℤ (κ → 𝓞 F))
  have shifted : UniformMod m (H + V) V := noise.add .rfl
  exact ⟨H, fresh, uniform _ noise.unconditional, add_comm V H ▸ uniform _ shifted.unconditional⟩

-- The weight one on the `d k` lowest digits of each coordinate `k`, for parameters in `(lo, hi]`.
local notation "θ" lo:max hi:max => fun k => window (d k) lo hi

variable (A d) in
/-- **Periods lift at uniform vectors.** Let `v` be an unramified prime of degree one over `p`, and
let `w` be the weight one on the `d k` lowest digits of each coordinate `k` over a period
`(lo, p lo]`. For sufficiently uniform `V` the limit digit filtration has `‖τ w V‖ = ‖w‖` (full
norm), and it lifts: it is the reduction of a centered point of `A`. -/
theorem eventually_hasFullNorm_and_lifts_period (v : PadicIntPoint F) (pos : 0 < lo) :
    ∀ᶠ V in uniformVectors F κ,
      A.HasFullNorm (θ lo (v.p * lo)) V ∧ τ (θ lo (v.p * lo)) V ∈ 𝓛 := by
  -- Let `V` be uniform modulo `p ^ n`, where `d ≤ n`. The residues modulo the `v ^ d k` kill
  -- `p ^ n`, so they are jointly uniform.
  classical
  obtain ⟨n, le⟩ := Finite.exists_le d
  refine ⟨v.p ^ n, NeZero.ne _, fun V hV => ?_⟩
  let π (k) := v.toZModPow (d k)
  have kills (k) : (v.p : ZMod (v.p ^ d k)) ^ n = 0 :=
    mod_cast (ZMod.natCast_eq_zero_iff ..).2 (pow_dvd_pow _ (le k))
  have residues : Uniform fun o k => π k (V o k) :=
    (hV.uniform_comp (.piMap fun k => (π k).toAddMonoidHom)
      (.piMap fun k => ZMod.ringHom_surjective (π k)) fun x => funext fun k => by simp [kills]).1
  obtain ⟨full, reduces⟩ := hasFullNorm_and_reduce_eq_of_isPeriodSum A v
    (fun k => isPeriodSum_period v.prime_p pos (d k)) hV.dependsOnFinite residues
  exact ⟨full, ⟨_, IsCentered.mem⟩, reduces⟩

/-- Any interval `(lo, hi]` with `lo > 0` has ratio at most `p` for some unramified prime of degree
one over `p`. -/
theorem exists_le_p_mul (pos : 0 < lo) (hi : ℝ) : ∃ v : PadicIntPoint F, hi ≤ v.p * lo :=
  (PadicIntPoint.exists_lt_p F ⌈hi / lo⌉₊).imp fun v lt => by
    grw [← div_le_iff₀ pos, Nat.le_ceil (hi / _), lt]

/-- **Uniform vectors have full norm.** For weights `a` of compact support, `‖τ a V‖ = ‖a‖` for all
sufficiently uniform `V`. -/
theorem eventually_hasFullNorm (compact : IsCompactlySupported a) :
    ∀ᶠ V in uniformVectors F κ, A.HasFullNorm a V := by
  -- The weights lie in a box of `n` digits and one period of a prime of degree one over a large
  -- `p`.
  obtain @⟨n, lo, hi, pos, inside⟩ := compact
  obtain ⟨v, up⟩ := exists_le_p_mul (F := F) pos hi
  filter_upwards [A.eventually_hasFullNorm_and_lifts_period (fun _ => n) v pos] with V ⟨box, _⟩
  exact box.of_isSupportedIn fun k => (inside k).mono le_rfl le_rfl up

/-- **It suffices to lift at uniform vectors.** Cut the digit weights `c = b + a` of compact support
at a number `s`, into `b = min c s` and `a = (c - s)₊`. Suppose that at all sufficiently uniform
vectors `W` (`uniformVectors`) the limit digit filtration `τ c W` lifts, that is, it is the
reduction of a centered point. Then for every `V` of full norm for `a` the digit point `ζ a V`
reduces to `τ a V`. -/
theorem HasFullNorm.lifts_of_cut (h : A.HasFullNorm a V) {s : ℝ≥0}
    (level : ∀ i, b i = (b i + a i) ⊓ s • 1) (compact : IsCompactlySupported (b + a))
    (lifts : ∀ᶠ W in uniformVectors F κ, τ (b + a) W ∈ 𝓛) : A.reduce (ζ a V) = τ a V := by
  -- Add independent noise `H` such that `H` and `V + H` have full norm, and `b + a` lifts at
  -- `V + H` to a centered point `x`.
  obtain ⟨H, fresh : Independent H V, ⟨noise : A.HasFullNorm (b + a) H, -⟩,
      sum : A.HasFullNorm (b + a) (V + H), x, reduces : A.reduce x.1 = τ (b + a) (V + H)⟩ :=
    exists_independent_of_eventually h.dependsOnFinite
      ((eventually_hasFullNorm compact).and lifts)
  have hb : A.HasFullNorm b H := noise.of_le (by simp)
  -- Independence means that `H` and `V` are functions of the members of a uniform pair `(E, G)`.
  obtain ⟨_, _, E, G, e, u, joint : Uniform (pair E G), on_E, on_G⟩ := fresh
  have hH : H.FactorsThrough E := on_E ▸ .comp_left .rfl e
  have hV : V.FactorsThrough G := on_G ▸ .comp_left .rfl u
  -- Cut at `s`, with any bound `C` for the weights: this removes the noise again.
  obtain ⟨C, le : b + a ≤ C • 1⟩ := exists_le_smul_one (b + a)
  exact (h.lifts_and_coneAdd_info_eq hb sum level le joint.swap hV hH reduces).1

/-! ### Windows lift -/

namespace HasFullNorm

/-- **Windows of full norm lift.** Let `θ lo hi` give the `d k` lowest digits of each coordinate the
weight one over an interval `(lo, hi]`, `lo > 0`. If `V` has full norm for this weight, the limit
`τ (θ lo hi) V` modulo large primes is the reduction of a centered point of `A`. -/
theorem lifts_window (h : A.HasFullNorm (θ lo hi) V) (pos : 0 < lo) :
    τ (θ lo hi) V ∈ 𝓛 := by
  obtain empty | le := le_total hi lo
  · rw [show (θ lo hi) = 0 by ext; simp [window_apply, empty]]
    exact lifts_zero
  -- Take a prime `v` over a large `p`, and put `hi = p t`, so that `t ≤ lo ≤ p t ≤ p lo`.
  obtain ⟨v, up⟩ := exists_le_p_mul (F := F) pos hi
  have p_pos : (0 : ℝ) < v.p := mod_cast v.prime_p.pos
  obtain ⟨t, rfl⟩ : ∃ t, hi = v.p * t := ⟨_, (mul_div_cancel₀ _ p_pos.ne').symm⟩
  have t_pos : 0 < t := pos_of_mul_pos_right (pos.trans_le le) p_pos.le
  have t_le : t ≤ lo := le_of_mul_le_mul_left up p_pos
  -- The sum of the periods at `t` and `lo` is `b + a`, with their union `b` and their intersection
  -- `a`, the given window. These are the parts below and above the level one.
  let a := θ lo (v.p * t)
  let b := θ t (v.p * lo)
  have periods : b + a = (θ t (v.p * t)) + θ lo (v.p * lo) :=
    funext fun _ => window_add_window t_le le up
  have level (k) : b k = (b k + a k) ⊓ (1 : ℝ≥0) • 1 := window_eq_add_inf t_le up
  -- At uniform vectors the sum has full norm and each period lifts, so the sum lifts.
  have compact : IsCompactlySupported (b + a) := .of_forall fun k => ⟨_, t, t_pos, _,
    (isSupportedIn_window ..).add ((isSupportedIn_window ..).mono le_rfl t_le up)⟩
  have lifts : ∀ᶠ W in uniformVectors F κ, τ (b + a) W ∈ 𝓛 := by
    rw [periods] at compact ⊢
    filter_upwards [eventually_hasFullNorm compact,
      A.eventually_hasFullNorm_and_lifts_period d v t_pos,
      A.eventually_hasFullNorm_and_lifts_period d v pos] with W sum ⟨_, first⟩ ⟨_, second⟩
    exact sum.lifts_add first second
  -- Cut at the level one.
  exact ⟨⟨_, IsCentered.mem⟩, h.lifts_of_cut level compact lifts⟩

/-! ### All weights lift -/

open Filter Topology in
/-- Let `0 < lo`, and let `V` have full norm (`h`) for the weight one on the `n` lowest digits of
each coordinate over `(lo, hi]` (`window`). Multiply this weight, in the coordinate `k`, by a
bounded measurable function `γ k ≥ 0` of `μ` (`Profile`). Then the limit digit filtration `τ` of `V`
for the product is the reduction of a centered point of `A`. -/
theorem lifts_smul_window {n} (h : A.HasFullNorm (fun _ => window n lo hi) V) (pos : 0 < lo)
    (γ : κ → MeasureTheory.Profile) : τ (γ • fun _ => window n lo hi) V ∈ 𝓛 := by
  classical
  set box : κ → DigitProfile := fun _ => window n lo hi
  have full (δ : κ → MeasureTheory.Profile) : A.HasFullNorm (δ • box) V :=
    h.of_isSupportedIn fun k => isSupportedIn_smul_window le_rfl _
  have cone := A.isConeEmbedding_reduce_centered.isSubcone_range
  -- The `γ` that lift contain the intervals and form a cone closed under bounded limits.
  induction γ using Profile.induction_on_Ioc with
  | zero => simpa only [zero_smul] using lifts_zero
  | interval k s t =>
    -- An interval meets `(lo, hi]` in an interval, and windows lift.
    let w (k') := window (if k' = k then n else 0) (max lo s) (min hi t)
    have eq : (Pi.single k (.indicator 1 (Ioc s t)) : κ → Profile) • box = w := by
      ext k'
      by_cases same : k' = k <;> simp [w, box, same, window_apply, Set.indicator_apply, ← ite_and,
        and_assoc, and_left_comm, and_comm]
    have full_w : A.HasFullNorm w V := eq ▸ full _
    rw [eq]
    exact full_w.lifts_window (lt_max_of_lt_left pos)
  | add γ δ hγ hδ =>
    have sum : A.HasFullNorm (γ • box + δ • box) V := add_smul γ δ box ▸ full _
    rw [add_smul]
    exact sum.lifts_add hγ hδ
  | smul s γ hγ =>
    rw [smul_assoc, limitDigitFiltration_smul]
    exact cone.smul_mem s _ hγ
  | @limit γ δ C hδ δ_le γ_le lim =>
    -- Let `δ m → γ` almost everywhere, all at most `C`. Below the weight `C` on the box, which has
    -- full norm, `τ` is continuous in the weight; and the cone is closed.
    have bounded {δ : κ → Profile} (le : δ ≤ C • 1) : δ • box ≤ (C • 1 : κ → Profile) • box :=
      fun k i μ => mul_le_mul_left (le k μ) _
    have weights : ∀ᵐ μ, ∀ k i,
        Tendsto (fun m => (δ m • box) k i μ) atTop (𝓝 ((γ • box) k i μ)) :=
      lim.mono fun μ lim k i => (lim k).mul_const _
    have limit : Tendsto (fun m => τ (δ m • box) V) atTop (𝓝 (τ (γ • box) V)) :=
      (full (C • 1)).tendsto_limitDigitFiltration (fun m => bounded (δ_le m)) (bounded γ_le) weights
    exact cone.isClosed.mem_of_tendsto limit (.of_forall hδ)

end HasFullNorm

/-- **All weights lift at uniform vectors.** For weights `a` of compact support and all sufficiently
uniform `V`, the limit digit filtration `τ a V` is the reduction of a centered point of `A`. -/
theorem eventually_lifts (compact : IsCompactlySupported a) :
    ∀ᶠ V in uniformVectors F κ, τ a V ∈ 𝓛 := by
  -- Induction on the number `n` of digits of a box that holds the weights.
  obtain @⟨n, lo, hi, pos, inside⟩ := compact
  induction n generalizing a with
  | zero => exact .of_forall fun _ => eq_zero_of_isSupportedIn inside ▸ lifts_zero
  | succ n ih =>
    -- Take off the weight `γ` of the last digit; the rest `c` lies in a smaller box.
    obtain ⟨c, γ, lower, rfl⟩ := exists_eq_add_smul_window inside
    filter_upwards [ih lower, eventually_hasFullNorm ⟨pos, fun _ => isSupportedIn_window ..⟩]
      with V rest (box : A.HasFullNorm (fun _ => window (n + 1) lo hi) V)
    exact (box.of_isSupportedIn inside).lifts_add rest (box.lifts_smul_window pos γ)

/-- **Limit digit filtrations of full norm lift to characteristic zero.** Modulo large primes `P`,
let `x` be the digit filtration with the weights `a`, and compare `x (E + V)` with `x E` for uniform
residues `E` independent of the random vector `V`; the limit is `τ a V` (`limitDigitFiltration`).
Let `a` have compact support and `V` depend on finitely many sites. If the limit has the `L²` norm
of `a` (`HasFullNorm`), it is the reduction of a centered point of the cone `A` over `F`, hence
of the one, `ζ a V`, whose reduction is nearest to it. -/
theorem HasFullNorm.reduce_digitPoint (h : A.HasFullNorm a V) : A.reduce (ζ a V) = τ a V := by
  -- The weights lift at uniform vectors. Cut at `s = 0`.
  have compact : IsCompactlySupported (0 + a) := by simpa using h.isCompactlySupported
  exact h.lifts_of_cut (s := 0) (fun _ => by ext; simp) compact (eventually_lifts compact)

end FiltrationCone
