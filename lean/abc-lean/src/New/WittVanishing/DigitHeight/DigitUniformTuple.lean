import Lib.Probability.SmallCarry
import New.WittVanishing.DigitHeight.ProjectionsAndTails
import New.WittVanishing.DigitHeight.Scales

/-!
# Digit-uniform tuples and their digit points

This file defines the points whose heights step 6(b) (Lift) bounds and whose reductions act on
polynomials in step 8. Let `S` be a cone of limits of filtrations over a number field `F`, with a
number `n` of digits and large numbers `U ≪ J` (`HeightScales`).

*The working definition.* Let `E` be a tuple of random integers of `F` that is *digit-uniform*
(`DigitUniformTuple`), and give each entry `α` numbers `A α 0 ≥ A α 1 ≥ ⋯ ≥ 0` (`DigitWeight`).
The *digit point* `E.point A` is a point of the cone that acts like the random variable
`∑ A α l * g α l` for independent standard Gaussians `g α l`, the *digits*. Three rules are used:
it is additive in `A` (`point_add`), inner products are dot products (`inner_point`), and invertible
changes of `E` that add heavier entries to lighter ones fix it (`point_map`, `point_mapLeft`).
Beside uniform noise `B`, its reduction modulo a large prime `P` is the filtration with weights `A`
on the base-`P` digits of the uniform residues `B + E` (`ReductionWithNoise`), whence the name; a
small `E` is not itself expanded in digits. It is `ζ a V` in `Lift.DigitPoint`. `low n j` has the
numbers `1` on the `j` lowest digits, so `2 • low n 1 + low n 2` has `(3, 1, 0, …)`.

*The parameter `μ`*, which a first reading can forget. By step 5 the weight of a digit is a function
of `μ > 0`, with the measure `dμ / μ`. The numbers `A α l` multiply the *band*, the function `μ` on
`(1 / 2, 3 / 2]`, of norm one (`band`), and `E` is digit-uniform if it has full norm for the weight
one on this interval (`window`, not the window of `JetDuality`). Witt vectors act for weights that
are zero or `μ` at each point (`exists_isTeichmullerAction`): `μ` is an order of contact on `ℙ¹`,
and this weight uses all of it (finite picture in `Lift.DigitPoint.DigitFiltration`).

Small digit-uniform tuples exist (`exists_independent`), and bounded weights (`IsModerate`) give
norm at most `U²` (`norm_point_le`) and thin tails (`dist_point_truncate_le`). That they give small
height on small integers is proved in `SmallIntegers` (`hasNegligibleHeight_point`). Also used by
`FractionHeight` and `FiltrationLiouville.ReductionWithNoise`.
-/

open NumberField Discrete CatZeroCone Finset ModP FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight

namespace HeightScales

open DigitWeight

variable {F : Type} [Field F] [NumberField F] {n : ℕ} (S : HeightScales F n) {σ τ β : Type}
  [Fintype σ] [Fintype τ] {Z : SampleSpace → β}

variable (σ) in
/-- A *digit-uniform* tuple: a random tuple `V` of integers of `F` that acts, for weights on `n`
digits and `1 / 2 < μ ≤ 3 / 2`, like uniform residues modulo `P ^ n` for large primes `P`. The
literal base-`P` digits of a bounded `V ∈ ℕ` are `(V, 0, 0, …)`; they are not meant. The filtration
`x E` by weighted digits is defined for uniform residues `E`, and the one of `V` is what
`x E ∔ x (E + V)` tells about `V`, its projection to the functions of `V` (`limitDigitFiltration`).
A digit of `E` has the entropy `log P`, spread by the spectral measure of step 5 over an interval of
ratio `P` with the measure `dμ / μ`. The interval of ratio `3` holds only `log 3` of it. So the
weight one there on `n` digits has the squared norm `n log 3` for each entry, and *full norm* means
that the filtration of `V` attains it.

Full norm needs the entropy `n log 3` per entry on average, so a constant or a uniform point of a
smaller box fails. A uniform point of the box of side `3 ^ n` has full norm
(`IsPeriodSum.hasFullNorm_val`), since modulo a prime over `3` these weights record its residue
modulo `3 ^ n` (`New.Lift.Residue`). For `n = 1` and `V` uniform in `{0, 1, 2}` the digit point of
the weight one is the information point of `V` (`info`), of squared norm the entropy `log 3`. -/
@[ext] structure DigitUniformTuple where
  /-- The random tuple. -/
  toFun : SampleSpace → σ → 𝓞 F
  /-- The tuple has full norm for the weight one on `n` digits over `1 / 2 < μ ≤ 3 / 2`. -/
  hasFullNorm : S.HasFullNorm (fun _ => .window n 2⁻¹ (3 / 2)) toFun

instance :
    CoeFun (S.DigitUniformTuple σ) fun _ => SampleSpace → σ → 𝓞 F := ⟨DigitUniformTuple.toFun⟩

variable (σ) in
/-- **Noise.** There are small digit-uniform integers `T` independent of any `Z` on finitely many
sites. They are rational integers of absolute value at most `exp U`, and have full norm for
`n` digits even over the interval `1 / 2 < μ ≤ 9 / 2`. This contains all `(l, 3 l]` with
`1 / 2 ≤ l ≤ 3 / 2`, as `ht_digitPoint_window_three_halves_le` needs. -/
theorem exists_independent (hZ : DependsOnFinite Z) : ∃ T : S.DigitUniformTuple σ, Independent T Z ∧
    S.HasFullNorm (fun _ => .window n 2⁻¹ (9 / 2)) T ∧
    ∀ ω x, T ω x ∈ Subring.logHouseBall ⊥ S.U := by
  -- Take a uniform point `T` of the box of side `9 ^ n`; it fills a window of ratio `3 ^ 2`.
  classical
  obtain ⟨B, hB, fresh⟩ := hZ.exists_uniform_independent (σ → ZMod (3 ^ (n * 2)))
  let T ω x : 𝓞 F := (B ω x).val
  have full : S.HasFullNorm (fun _ => .window n 2⁻¹ (9 / 2)) T := by
    rw [show (9 / 2 : ℝ) = (3 : ℕ) ^ 2 * 2⁻¹ by norm_num]
    exact (isPeriodSum_window Nat.prime_three (by norm_num) n 2).hasFullNorm_val hB
  have uniform : S.HasFullNorm (fun _ => .window n 2⁻¹ (3 / 2)) T :=
    full.of_le fun _ => DigitProfile.window_mono le_rfl (by norm_num)
  have independent : Independent T Z := fresh.comp_left fun k x => ((k x).val : 𝓞 F)
  refine ⟨⟨T, uniform⟩, independent, full, fun ω x => Subring.natCast_mem_logHouseBall ?_⟩
  calc ((B ω x).val : ℝ)
    _ ≤ 3 ^ (n * 2) := mod_cast (B ω x).val_le
    _ ≤ S.W := (pow_mul' ..).trans_le (S.pow_le_W S.scales.le_monomial)
    _ ≤ S.U := S.scales.le_monomial
    _ ≤ Real.exp S.U := by linarith [Real.add_one_le_exp S.U]

/-- *Moderate* weights: the number of entries and the weights are at most the scale `U` of `S`,
which is small against the unit `J` of heights. Their digit points have norm at most `U²`
(`norm_point_le`) and thin tails (`dist_point_truncate_le`). -/
structure IsModerate (A : σ → DigitWeight n) : Prop where
  /-- There are at most `U` entries. -/
  card_le : Fintype.card σ ≤ S.U
  /-- Each digit of each entry has weight at most `U` times the profile `band`; `low n n` is the
  band on all `n` digits. -/
  le : ∀ α, A α ≤ (S.U : ℝ≥0) • low n n

namespace DigitUniformTuple

variable {S} (E : S.DigitUniformTuple σ) {A A' : σ → DigitWeight n}

theorem dependsOnFinite : DependsOnFinite E := E.hasFullNorm.dependsOnFinite

/-- The image of `E` under a linear map of nonzero determinant, again digit-uniform. -/
def map (T : (σ → 𝓞 F) →ₗ[𝓞 F] σ → 𝓞 F) (det : T.det ≠ 0) : S.DigitUniformTuple σ :=
  ⟨T ∘ E, E.hasFullNorm.linearMap det⟩

/-- The block triangular change `(a, G) ↦ (N (a, G), G)` of a tuple `E = (a, G)`: the first entries
are replaced by the linear forms `N` in all entries, and the others are kept. The block of `N` that
acts on `a` has nonzero determinant. -/
def mapLeft [DecidableEq σ] [DecidableEq τ] (E : S.DigitUniformTuple (σ ⊕ τ))
    (N : Matrix σ (σ ⊕ τ) (𝓞 F)) (det : N.toCols₁.det ≠ 0) : S.DigitUniformTuple (σ ⊕ τ) :=
  E.map (N.fromRows (.fromCols 0 1)).toLin' <| by
    rw [← N.fromCols_toCols, Matrix.fromRows_fromCols_eq_fromBlocks]
    simpa

section

variable [DecidableEq σ] [DecidableEq τ] {E : S.DigitUniformTuple (σ ⊕ τ)} {N det} (ω : SampleSpace)

theorem mapLeft_inl (α) : E.mapLeft N det ω (.inl α) = ∑ x, N α x * E ω x := rfl

@[simp] theorem mapLeft_inr (β) : E.mapLeft N det ω (.inr β) = E ω (.inr β) := by
  simp [mapLeft, map]

end

/-- The entries of `E` with index in the range of `i`, again a digit-uniform tuple. -/
def restrict (i : τ ↪ σ) : S.DigitUniformTuple τ :=
  ⟨(E · ∘ i), E.hasFullNorm.comp_of_le i.injective le_rfl⟩

variable (A) in
/-- The digit point of `E` for the weights `A`: the point `digitPoint` for the profiles that give
the digit `l` of the entry `α` a multiple `A α l` of the profile `band` of norm one. It is the limit
of filtrations over `F` that reduces modulo large primes to the filtration of `E` by weighted
digits. It imitates the Gaussian variable `∑ A α l * g α l` with independent standard `g α l`. -/
def point : S.toFiltrationCone := S.digitPoint (A ·) E

/-- Digit points are *centered* (`IsCentered`), like random variables of mean zero: centered points
on independent variables are orthogonal. -/
instance : IsCentered (E.point A) := inferInstanceAs (IsCentered (S.digitPoint ..))

variable (A) in
/-- A digit-uniform tuple has full norm for all weights that are multiples of the band on each
digit. -/
theorem hasFullNorm_weight : S.HasFullNorm (A ·) E :=
  E.hasFullNorm.of_isSupportedIn (isSupportedIn <| A ·)

/-- The digit point is homogeneous in the weights. -/
theorem point_smul (t : ℝ≥0) : E.point (t • A) = t • E.point A := S.digitPoint_smul (a := (A ·)) t

theorem point_zero : E.point 0 = 0 := by
  simpa using E.point_smul (A := 0) 0

/-- The digit point is additive in the weights. -/
theorem point_add : E.point (A + A') = E.point A ∔ E.point A' :=
  HasFullNorm.digitPoint_add (a := (A ·)) (b := (A' ·)) (E.hasFullNorm_weight (A + A'))

/-- The inner product of two digit points of a digit-uniform tuple is the `L²` product
`∑ α, ∑ l, ∫ (A α) l μ * (A' α) l μ dμ / μ` of the weights (`profileInner`). As the band has norm
one, this is the dot product of the numbers by which the band is multiplied. -/
theorem inner_point : ⟪E.point A, E.point A'⟫ = profileInner (A ·) (A' ·) :=
  HasFullNorm.inner_digitPoint (E.hasFullNorm_weight (A + A'))

/-- The norm of a digit point is the `L²` norm of its weights. -/
theorem norm_point_sq : ‖E.point A‖ ^ 2 = profileInner (A ·) (A ·) :=
  (E.hasFullNorm_weight A).norm_sq_eq

/-- Entries of weight zero may be left out. -/
theorem point_restrict_comp (i : τ ↪ σ) (zero : ∀ α ∉ Set.range i, A α = 0) :
    (E.restrict i).point (A ∘ i) = E.point A :=
  S.digitPoint_comp (a := (A ·)) i E.dependsOnFinite fun α off => congrArg _ (zero α off)

/-- A linear map of nonzero determinant does not change the digit point if each entry of the image
involves only entries of at least its weight (`DependsOnHeavier`). -/
theorem point_map {T : (σ → 𝓞 F) →ₗ[𝓞 F] σ → 𝓞 F} {det}
    (h : DependsOnHeavier T A A) : (E.map T det).point A = E.point A :=
  S.digitPoint_linearMap E.dependsOnFinite det h

/-- A block triangular change keeps the digit point if each new entry involves only entries of at
least its weight. -/
theorem point_mapLeft [DecidableEq σ] [DecidableEq τ] {E : S.DigitUniformTuple (σ ⊕ τ)} {N det}
    {A : σ ⊕ τ → DigitWeight n} (reads : ∀ α x, N α x ≠ 0 → A (.inl α) ≤ A x) :
    (E.mapLeft N det).point A = E.point A := by
  refine E.point_map (Sum.rec (fun α => ?_) fun β => ?_)
  · simpa using reads α
  · simp +contextual [Matrix.one_apply]

/-- A digit point depends only on the entries of nonzero weight, up to nonzero factors. -/
theorem point_congr {E E' : S.DigitUniformTuple σ}
    (h : ∀ α, A α ≠ 0 → ∃ c ≠ 0, ∀ ω, E ω α = c * E' ω α) : E.point A = E'.point A := by
  -- On these entries `E` is the image of `E'` under a diagonal map `g`.
  classical
  choose c ne eq using h
  let i : {α // A α ≠ 0} ↪ σ := .subtype _
  let g := (Matrix.diagonal fun α : {α // A α ≠ 0} => c α α.2).toLin'
  have det : g.det ≠ 0 := by simpa [g, prod_eq_zero_iff] using ne
  have image : E.restrict i = (E'.restrict i).map g det := DigitUniformTuple.ext <|
    funext₂ fun ω α => (eq α α.2 ω).trans (by simp [map, restrict, g, i, Matrix.mulVec_diagonal])
  rw [← E.point_restrict_comp i (by simp [i]), ← E'.point_restrict_comp i (by simp [i]), image,
    point_map _ (by simp +contextual [g])]

/-- Weights on one entry give the digit point of that entry alone. -/
theorem point_single [DecidableEq σ] (α : σ) (a : DigitWeight n) :
    E.point (Pi.single α a) = (E.restrict (.punit α)).point fun _ => a := by
  rw [← E.point_restrict_comp (.punit α) fun β off => by
    simp [show β ≠ α from fun eq => off ⟨(), eq.symm⟩]]
  simp [Function.comp_def, Function.Embedding.punit]

/-- The digit point depends only on `E`: it is fixed by the permutations of the sample space that
involve finitely many coordinates and leave `E` unchanged. -/
theorem dependsOnVar_point : DependsOnVar (E.point A) E := dependsOnVar_digitPoint

/-- If all weights are at most `t`, the digit point has norm at most `√n #σ t`. -/
theorem norm_point_le_sqrt_mul {t : ℝ≥0} (le : ∀ α, A α ≤ t • low n n) :
    ‖E.point A‖ ≤ √n * (Fintype.card σ * t) := by
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [norm_point_sq, profileInner_self_le_card_mul le,
    Nat.le_self_pow two_ne_zero (Fintype.card σ)]
  simp [mul_pow, mul_left_comm]

/-- The digit point of moderate weights has norm at most `U²`. -/
theorem norm_point_le (h : S.IsModerate A) : ‖E.point A‖ ≤ S.U ^ 2 := by
  refine le_of_sq_le_sq ?_ (by positivity)
  grw [norm_point_sq, profileInner_self_le_card_mul h.le, h.card_le, NNReal.coe_natCast]
  exact S.scales.le_monomial

/-- **Tails.** The digit point of moderate weights is within `4 U exp (-U)` of its truncation, in
which the jumps are moved into `[-U³, U³]`. -/
theorem dist_point_truncate_le (h : S.IsModerate A) :
    dist (E.point A) ((E.point A).truncate (S.U ^ 3)) ≤ 4 * S.U * Real.exp (-S.U) := by
  -- Apply the tail bound with `ϱ = 2 U`, `t = U`. It asks for `2 U (2 ^ 18 |σ| n + 5 + 2 U) ≤ U³`.
  have bounded (x) : (A x).1 ≤ (S.U * 2 : ℝ≥0) • .window n 2⁻¹ (3 / 2) := by
    grw [show (A x).1 ≤ (S.U : ℝ≥0) • (low n n).1 from h.le x, low_le_smul_window, smul_smul]
  refine ((E.hasFullNorm_weight A).dist_truncate_le bounded S.U ?_).trans_eq (by push_cast; ring)
  grw [h.card_le]
  push_cast
  exact S.scales.le_monomial

end DigitUniformTuple

end HeightScales

end DigitHeight
