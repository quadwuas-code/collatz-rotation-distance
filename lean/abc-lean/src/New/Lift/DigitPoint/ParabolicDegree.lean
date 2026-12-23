import New.ModP.SpectralMeasure.OsculatingCurve
import New.ModP.Saturation.HNFamily
import New.Lift.DigitPoint.Basic

/-!
# The parabolic degree inequality for digits of random polynomials

This file, in step 6 (Lift) of the overview, gives the lower bound for inner products of digit
points with Harder–Narasimhan (HN) values from which the pencils (`Lift.Pencil`), interpolation
(`FullNorm.Interpolation`) and the height bounds start. The model: let `η` be a filtration of a
trivial bundle on `ℙ¹` by subbundles, and put weighted flags `y i` at distinct points. The *local
parabolic degree* `b i` is the gain in the degree of `η` when the bundle is modified along `y i`.
Then `∑ b i - deg η ≤ ⟪η(u), HN(y)(u)⟫` at any other point `u`. Here `deg η ≥ 0` is a degree of
quotient bundles, the negative of the degree of the subbundles, and the gain is that of the latter.

Here `η = η_a` exists modulo large primes, for uniform random polynomials
(`SpectralMeasure.OsculatingCurve`); its value at `s` weighs by `a` the digits of the Taylor
coefficients at `s`. For one linear polynomial `B + D X` this is the pair `(B + s D, D)` with
interlaced weights `a₀`, `a₁` for the two orders, and `deg η_a ≤ ∫ (a₀ - a₁) dμ`, summed over the
digits (`orbitDegreeBound`). Fixed random polynomials `W` over `𝓞 F` have no such `η`. Instead, a
point `y` of the cone `A` is a *condition of value* `b` at `s` if its reduction absorbs the Taylor
coefficients `V` of `W` at `s` in weights `C` of local degree at least `b`, up to errors
(`IsLocalDegreeCondition`). *Absorbs* means `x (E + V) ∔ y = x E ∔ y` for the digit filtration `x`
of `C` and independent uniform `E`; `𝓘(V)` does so for `C ≤ 1`. Main result
(`le_inner_reduce_fibre_hnFiltration`): let `a` be interlaced, and let the Taylor coefficients at an
unmarked integer `u` have full norm for `a` (`HasFullNorm`), up to the error that the conditions
allow. Then `∑ b i - orbitDegreeBound a ≤ ⟪τ, f̂⟫` for their limit digit filtration `τ` and the
reduction `f̂` of `HN(y)(u)`; `FullNorm.Rules` reads it over `F`, for digit points of full norm.
Absorption passes to HN values, and the absorption bound (`DigitFiltration`) carries the bound from
uniform polynomials to `W`.
-/

open NumberField Function Discrete CatZeroCone CatZeroCone.Ultralimit ModP
  DigitProfile ParabolicBundle Filter FiltrationCone
open scoped NNReal RealInnerProductSpace Topology

noncomputable section

variable {F : Type} [Field F] {κ ι : Type} [Fintype κ] [Fintype ι]
  {P : SpectralMeasure.PolynomialCoords κ} {n : ℕ} {a C : κ → DigitProfile}
  {W : SampleSpace → κ → 𝓞 F} {s : OnePoint (𝓞 F)} {b : ℝ}

namespace ModP.SpectralMeasure.PolynomialCoords

/-! ### Taylor coefficients and local parabolic degrees

In the code `P` is not a prime: it reads an index in `κ` as a pair (polynomial, order `≤ r`).
`P.IsChain` compares the orders `l`, `l + 1`, `P.rev` takes the order `l` to `r - l`, and
`P.chart s` is the Taylor shift `f(X) ↦ f(X + s)`, or `f(X) ↦ X ^ r f(1 / X)` if `s = ∞`, not a
chart of an atlas. So `P.chart s ∘ W` is the random vector of Taylor coefficients at `s`; weighing
its digits gives the analogue of the flag of vanishing orders at `s`.

Three notions of `ModP.SpectralMeasure.OsculatingCurve` depend on the weights alone. `C`
has *small gaps* (`HasSmallGaps`) if it drops by at most `μ` from one order to the next; the part of
`η_a` at `μ` then meets `C` as it meets its own value. `ForcesLocalParabolicDegree a C b` says that
`C = C' + D ∘ rev`, where `C'` has small gaps, `D` rises with the order and `b ≤ ⟨a, C'⟩ + ⟨a, D⟩`;
it gives the local parabolic degree at least `b`. The part `D ∘ rev` is only certain of its product
with the value of `η_a` at another point, and flags of vanishing orders at two points are opposite,
whence `rev`. For one linear polynomial and `C = (ω, 0)` take `C' = (min ω μ, 0)`: the rest
`(ω - μ)⁺` is paired with `a₁` in place of `a₀`. And `orbitDegreeBound a` is `∑ (r - 2 l) ∫ a dμ`
over coefficients of order `l` and digits, which bounds `deg η_a`. -/

theorem residue_comp_chart [NumberField F] (k : Stage F) {α : Type} (w : α → κ → 𝓞 F) :
    k.residue ∘ P.chart s ∘ w = P.chart (s.map (k.2.toZModPow k.1)) ∘ k.residue ∘ w :=
  funext fun o => P.map_chart (w o) (k.2.toZModPow k.1) s

/-- Some positive multiple of compactly supported profiles has small gaps (drops by at most `μ` from
one order to the next). -/
theorem exists_hasSmallGaps (compact : IsCompactlySupported a) :
    ∃ r > (0 : ℝ≥0), P.HasSmallGaps (r • a) :=
  -- Weights that are at most `μ` drop by at most `μ`.
  let ⟨r, pos, le⟩ := exists_smul_le compact
  ⟨r, pos, fun _ j μ pos => le_add_of_nonneg_of_le (by positivity) (le _ j μ pos)⟩

/-- A multiple `r • a` with small gaps has the bound `r ‖a‖ ^ 2` against `a`. -/
theorem HasSmallGaps.forcesLocalParabolicDegree_smul {r : ℝ≥0} (small : P.HasSmallGaps (r • a)) :
    P.ForcesLocalParabolicDegree a (r • a) (r * profileNorm a ^ 2) := by
  simpa only [profileInner_smul_right, profileNorm_sq] using
    small.forcesLocalParabolicDegree (a := a)

theorem ForcesLocalParabolicDegree.mono {b'} (h : P.ForcesLocalParabolicDegree a C b)
    (le : b' ≤ b) :
    P.ForcesLocalParabolicDegree a C b' :=
  let ⟨C', D, split, small, rises, le'⟩ := h
  ⟨C', D, split, small, rises, le.trans le'⟩

end ModP.SpectralMeasure.PolynomialCoords

namespace FiltrationCone

open SpectralMeasure PolynomialCoords

variable [NumberField F] {A : FiltrationCone F} {y : A} {ε : ℝ≥0}

/-! ### Local degree conditions -/

variable (P a W s y b) in
/-- The point `y`, as a parabolic weight at `s`, may be counted with the local parabolic degree `b`
against `η_a`, although the polynomials `W` are not uniform modulo primes; we call `y` a *condition
of value* `b`. Exact case: the reduction of `y` absorbs the Taylor coefficients of `W` at `s` in
weights `C` (`AbsorbsTranslation`) of local degree at least `b` (`ForcesLocalParabolicDegree`); it
is read where the Taylor coefficients have full norm for `a`. Simplest instance: for `W = X + Y T`
on finitely many sites, with the weights `a₀`, `0` of compact support on the two orders,
`t 𝓘(X + s Y)` has the value `∑ ∫ a₀ min t μ dμ / μ` (`Pencil.Pairs`). Example: if the Taylor
coefficients at `s` have full norm for `a` and `a` has small gaps,
take `C = a`; the digit point of `a` at `s` has the value `‖a‖ ^ 2`
(`HasFullNorm.isLocalDegreeCondition_digitPoint`). In general there are two errors: the reduction of
`y` is at a distance `d` from the absorbing `ξ`, and the Taylor coefficients have full norm only up
to `ε`. Then `C` must have local degree at least `b + ‖a‖ d + ε ‖C‖`. In all cases `C` must
have compact support. -/
def IsLocalDegreeCondition (ε : ℝ≥0 := 0) : Prop :=
  ∃ C ξ, IsCompactlySupported C ∧ A.AbsorbsTranslation C (P.chart s ∘ W) ξ ∧
    P.ForcesLocalParabolicDegree a C (b + profileNorm a * dist (A.reduce y) ξ + ε * profileNorm C)

/-- A point at distance `d` from a condition of value `b` is a condition of every value at most
`b - ‖a‖ d`. -/
theorem IsLocalDegreeCondition.of_dist_le {y' b'} (h : IsLocalDegreeCondition P a W s b y ε)
    (le : b' + profileNorm a * dist y' y ≤ b) : IsLocalDegreeCondition P a W s b' y' ε := by
  obtain ⟨C, ξ, compact, absorbs, touches⟩ := h
  refine ⟨C, ξ, compact, absorbs, touches.mono ?_⟩
  grw [← le, dist_triangle _ (A.reduce y), A.isConeEmbedding_reduce.isometry.dist_eq, mul_add,
    ← add_assoc]

/-- **A lower bound for the local parabolic degree of any weight.** Let the weights `a` have compact
support, and let `τ` be the limit of their digit filtrations at the Taylor coefficients of `W` at
`s`, a function of finitely many coordinates (`DependsOnFinite`). Let `r • a` drop by at most its
parameter `μ` from one order to the next (`HasSmallGaps`). Then for every point `y`, with the
reduction `ŷ`, the multiple `r y` may be counted at `s` with the local parabolic degree
`r (⟪τ, ŷ⟫ - ‖y‖ ^ 2 / 2 - ε ‖a‖)` (`IsLocalDegreeCondition`, with the error `ε`). Heuristically, if
`W` has full norm at `s` and `y = t x` is a small multiple of the digit point, this is
`r t ‖x‖ ^ 2`, the best one can expect, up to `O(t ^ 2 + ε)`; that is not part of the statement. -/
theorem isLocalDegreeCondition_smul (compact : IsCompactlySupported a)
    (hV : DependsOnFinite (P.chart s ∘ W)) {r : ℝ≥0} (small : P.HasSmallGaps (r • a))
    (le : b ≤ r * (⟪A.limitDigitFiltration a (P.chart s ∘ W), A.reduce y⟫ - ‖y‖ ^ 2 / 2 -
      ε * profileNorm a)) : IsLocalDegreeCondition P a W s b (r • y) ε := by
  -- The point `r τ` absorbs the translation, so it has the value `r ‖a‖ ^ 2`. Move it to `r ŷ`.
  set τ := A.limitDigitFiltration a (P.chart s ∘ W)
  have embeds := A.isConeEmbedding_reduce
  have absorbs : A.AbsorbsTranslation (r • a) (P.chart s ∘ W) (r • τ) :=
    (A.absorbsTranslation_limitDigitFiltration hV).smul r
  set N := profileNorm a
  let d := dist (A.reduce y) τ
  have near := calc 2 * N * d
    _ ≤ N ^ 2 + d ^ 2 := two_mul_le_add_sq ..
    _ ≤ N ^ 2 + (‖y‖ ^ 2 + N ^ 2 - 2 * ⟪τ, A.reduce y⟫) := by
        grw [dist_sq_eq, embeds.norm_map, inner_comm, A.norm_limitDigitFiltration_sq_le compact,
          profileNorm_sq]
  -- The local degree `r N ^ 2` pays for the value claimed, the distance and the loss `ε`.
  have pays := calc b + N * dist (A.reduce (r • y)) (r • τ) + ε * profileNorm (r • a)
    _ = b + N * (r * d) + ε * (r * N) := by rw [profileNorm_smul, embeds.map_smul, dist_smul_smul]
    _ ≤ r * (⟪τ, A.reduce y⟫ - ‖y‖ ^ 2 / 2 + N * d) := by linarith only [le]
    _ ≤ r * N ^ 2 := mul_le_mul_of_nonneg_left (by linarith only [near]) r.2
  exact ⟨r • a, r • τ, compact.smul r, absorbs,
    small.forcesLocalParabolicDegree_smul.mono pays⟩

variable {node : ι → OnePoint (𝓞 F)} {ν : ι ↪ OnePoint F} {u : 𝓞 F}

open CenteredFamily in
/-- The parabolic degree bound at one stage `k` (an exponent and a large prime `P`), for random
polynomials `w T` over `𝓞 F` whose residues need not be uniform; `T` is uniform in `Θ`. Let the
weights `c, c'` that `a` gives consecutive orders satisfy `c 0 ≥ c' 0 ≥ c 1 ≥ ⋯`, and let `a` and
the `C i` vanish outside the digits and parameters of the stage (`IsInRange`). Let the points
`node i` have distinct residues `ν' i` modulo `P`, and let `C i` have local parabolic degree at
least `b i` against `η_a`. Let `z i` absorb the Taylor coefficients at `node i` in the weights
`C i`: beside `z i`, the digit filtration of `C i` does not see translation by their residues
(`LeAlong`). Then the Harder–Narasimhan value of the `z i` at `u` absorbs the Taylor coefficients at
`u` in a family `m` with `‖m‖ ≤ ∑ ‖C i‖`, whose product with the digit filtration of `a` is at least
`∑ b i - orbitDegreeBound a`. -/
theorem exists_leAlong_hnFibreInUnit {k : Stage F} [NeZero k.1]
    (interlaced : P.IsChain Interlaced a) (ha : ∀ x, IsInRange k.2.p k.1.factorial k.1 (a x))
    {ν' : ι ↪ OnePoint 𝔽̄_[k.2.p]} (reduced : ∀ i, ν' i = (node i).map k.2.toResidue)
    {C b : ι → _} (touches : ∀ i, P.ForcesLocalParabolicDegree a (C i) (b i))
    (hC : ∀ i x, IsInRange k.2.p k.1.factorial k.1 (C i x))
    {Θ : Type} [Finite Θ] [Nonempty Θ] {w : Θ → κ → 𝓞 F}
    {z : ι → _} (absorbs : ∀ i,
      LeAlong (k.residue ∘ P.chart (node i) ∘ w) (A.digitFiltrationModP k (C i)) (z i)) (u : 𝓞 F) :
    ∃ m, LeAlong (k.residue ∘ P.chart u ∘ w) m
        (hnFibreInUnit k.1.factorial ν' z (k.2.toResidue u)) ∧
      ∑ i, b i - P.orbitDegreeBound a ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧
        ‖m‖ ≤ ∑ i, profileNorm (C i) := by
  -- The residues `ρ s` modulo `p ^ k.1` lie over the residues modulo `p`, and reduction commutes
  -- with Taylor shifts.
  let ρ := OnePoint.map (k.2.toZModPow k.1)
  have point_eq (s) : (ρ s).map ZMod.cast = s.map k.2.toResidue := by
    cases s <;> simp [ρ, PadicIntPoint.cast_toZModPow]
  have nodes (i) : ν' i = (ρ (node i)).map ZMod.cast := by rw [reduced, point_eq]
  simp only [residue_comp_chart] at absorbs ⊢
  -- Let `x i` be the flag of `C i` at `node i` for uniform polynomials, and `g` their
  -- Harder–Narasimhan value at `u`. The degree bound for uniform polynomials applies to `g`, and
  -- `m` is `g` read in the Taylor coefficients at `u`.
  let S := A.spectralMeasure k
  let x (i) := P.taylorFlag S (C i) (ρ (node i))
  let g := hnFibreInUnit k.1.factorial ν' x (k.2.toResidue u)
  -- Absorption passes from the flags to their Harder–Narasimhan values.
  have flags (i) : LeAlong (k.residue ∘ w) (x i) (z i) :=
    .comap_left (absorbs i) (P.chart (ρ (node i))).toAddMonoidHom _ rfl
  have fibres : LeAlong (k.residue ∘ w) g (hnFibreInUnit k.1.factorial ν' z (k.2.toResidue u)) :=
    .smul (.fibre_hnFiltration _ _ fun i => (flags i).smul _) _
  have degree : ∑ i, b i - P.orbitDegreeBound a ≤ ⟪P.taylorFlag S a (ρ u), g⟫ := by
    simpa only [point_eq, OnePoint.map_some] using
      le_inner_taylorFlag_fibre_hnFiltration interlaced ha nodes touches hC (ρ u)
  -- Weights in range give filtrations of the expected norm, and `g` is no longer than all `x i`.
  have short : ‖g‖ ≤ ∑ i, profileNorm (C i) := by
    simpa [x, norm_piFiltration_eq (hC _)] using norm_hnFibreInUnit_le k.1.factorial ν' x _
  -- Pass to the Taylor coefficients at `u`. This keeps both bounds.
  let c : (κ → _) →+ κ → _ := (P.chart (ρ u)).toAddMonoidHom
  have onto : IsBalanced c := .of_bijective (P.chart (ρ u)).bijective
  have larger : ⟪g, P.taylorFlag S a (ρ u)⟫ ≤ ⟪g.map c onto, A.digitFiltrationModP k a⟫ :=
    g.inner_comap_le_inner_map ..
  exact ⟨g.map c onto, fibres.map_left c onto, by grw [degree, inner_comm, larger, inner_comm],
    (IsConeEmbedding.norm_nearest_le ..).trans short⟩

variable (nodes : ∀ i, ν i = (node i).map (algebraMap _ F)) (off : ↑(u : F) ∉ Set.range ν)
  (interlaced : P.IsChain Interlaced a) {y : ι → A} {b : ι → ℝ}
  (loss : A.HasFullNorm a (P.chart u ∘ W) ε)
  (test : ∀ i, IsLocalDegreeCondition P a W (node i) (b i) (y i) ε)
include nodes off interlaced loss test

/-- **The parabolic degree bound over `F`.** Let the weights `c, c'` that `a` gives the digits of
consecutive orders satisfy `c 0 ≥ c' 0 ≥ c 1 ≥ ⋯`. Let the points `y i` of `A` be conditions of
values `b i` with the error `ε` at distinct marked points (`IsLocalDegreeCondition`). Let `u` be an
integer that is not marked, at which the Taylor coefficients of `W` have full norm for `a` up to
`ε`. Then their limit digit filtration has inner product at least `∑ b i - orbitDegreeBound a`
with the reduction of the value at `u` of the Harder–Narasimhan filtration of the `y i`. -/
theorem le_inner_reduce_fibre_hnFiltration : ∑ i, b i - P.orbitDegreeBound a ≤
    ⟪A.limitDigitFiltration a (P.chart u ∘ W), A.reduce ((hnFiltration ν y).fibre (u : F))⟫ := by
  -- The condition `y i` gives weights `C i` and a point `ξ i` that absorbs the Taylor coefficients
  -- at the point `i` in these weights. The local degree `b' i` of `C i` exceeds `b i` by two error
  -- terms.
  choose C ξ bounded absorbs touches using test
  have compact := loss.isCompactlySupported
  let δ := ∑ i, dist (A.reduce (y i)) (ξ i)
  let r := ∑ i, profileNorm (C i)
  let b' (i) := b i + profileNorm a * dist (A.reduce (y i)) (ξ i) + ε * profileNorm (C i)
  replace touches (i) : P.ForcesLocalParabolicDegree a (C i) (b' i) := touches i
  have sum_eq : ∑ i, b' i = ∑ i, b i + profileNorm a * δ + ε * r := by
    simp only [b', δ, r, Finset.sum_add_distrib, Finset.mul_sum]
  -- Write the Taylor coefficients of `W` at `u` as those of `w T`, for the word `T` on a large set
  -- of sites `I`, and `ξ i` as the limit of `z i T`, where the families `z i` absorb the Taylor
  -- coefficients of `w`.
  obtain ⟨I, families, reads : (P.chart u ∘ W ∘ ofPattern I) ∘ pattern I = P.chart u ∘ W⟩ :=
    ((eventually_all.2 absorbs).and loss.dependsOnFinite.eventually_comp_pattern).exists
  let w := W ∘ ofPattern I
  replace families (i) : ∃ z : ∀ _, CenteredFamily .., Represents (z · (pattern I)) (ξ i) ∧ ∀ k,
      LeAlong (k.residue ∘ P.chart (node i) ∘ w) (A.digitFiltrationModP k (C i)) (z k) := families i
  choose z limit z_absorbs using families
  have hT : Uniform (pattern I) := uniform_pattern I
  -- Take the values `z'` for the `z i` at the residues `ν' k` of the nodes. The limit `ζ` of `z' T`
  -- is within `δ` of the reduction of the value `y'` for the `y i`.
  obtain ⟨ν', reduced⟩ := exists_reduced_markedPoints nodes
  set y' := (hnFiltration ν y).fibre (u : F)
  let z' (k : Stage F) := hnFibreInUnit k.1.factorial (ν' k) (z · k) (k.2.toResidue u)
  obtain ⟨ζ, limit', near⟩ : ∃ ζ, Represents (z' · (pattern I)) ζ ∧ dist (A.reduce y') ζ ≤ δ := by
    simpa only [z', CenteredFamily.nnreal_smul_apply,
      CenteredFamily.fibre_hnFiltration_apply _ _ _ hT] using!
      exists_dist_reduce_fibre_hnFiltration_le nodes reduced (b := u) rfl off y limit
  -- At almost all stages the weights are in range, so the degree bound modulo `p` holds for `z'`.
  set d := P.orbitDegreeBound a
  have at_stages : ∀ᶠ k in stageUltrafilter F, ∃ m,
      LeAlong (k.residue ∘ P.chart u ∘ w) m (z' k) ∧
      ∑ i, b' i - d ≤ ⟪A.digitFiltrationModP k a, m⟫ ∧ ‖m‖ ≤ r := by
    filter_upwards [reduced, eventually_all.2 fun i => eventually_isInRange (bounded i),
      eventually_isInRange compact, eventually_le_depth F 1] with k reduced hC ha deep
    have : NeZero k.1 := .of_pos deep
    exact exists_leAlong_hnFibreInUnit interlaced ha reduced touches hC (z_absorbs · k) u
  -- By the absorption bound the bound passes to the limit `τ` of the digit filtrations. This costs
  -- the error term `ε r`.
  set V := P.chart u ∘ W
  set τ := A.limitDigitFiltration a V
  have descent : ∑ i, b' i - d ≤ ⟪τ, ζ⟫ + ε * r :=
    loss.le_inner_limitDigitFiltration hT reads limit' at_stages
  -- The other error term pays for the step from `ζ` to `y'`.
  have moved : ⟪τ, ζ⟫ ≤ ⟪τ, A.reduce y'⟫ + δ * profileNorm a := by
    grw [← A.norm_limitDigitFiltration_le compact]
    simpa only [inner_comm τ] using inner_le_inner_add_of_dist_le near τ
  linarith only [sum_eq, descent, moved]

end FiltrationCone

