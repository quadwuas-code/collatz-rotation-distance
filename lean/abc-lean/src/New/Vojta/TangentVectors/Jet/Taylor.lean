import Lib.LinearAlgebra.Determinant.Bounds
import Lib.WittJet.Expansion
import Lib.WittJet.IntegerPower

/-!
# From Taylor coefficients along a basis to an order of vanishing

The folder `Jet` holds three tools from transcendence theory for the short tangent theorem (step 9
of the overview), stated for polynomials in the coordinates of Witt vectors. This file passes from
small Taylor coefficients along a basis to an order of vanishing, `Schwarz` is Schwarz's lemma after
a monomial substitution, and `Elimination` turns a zero of high order into an equation. Read them in
this order; `TangentVectors.Extrapolation` joins them.

Classically, if `G` is an invertible matrix and the coefficients of `Q(x + G Z)` of order below `t`
vanish, so do those of `Q(x + Z)`. Here the entries of `x` and `G` are Witt vectors `(a₀, a₁, …)`
over a `K`-algebra `S` of characteristic `p`, `Q` is a polynomial over the field `K` in the `aᵢ`,
where `aᵢ` counts `p ^ i` in all degrees and orders, and vanishing means being small at a real
valuation `v` of `S` trivial on `K`. In use the columns of `G` are a basis of successive minima of
log lengths at most `γ + ρ a` with `ρ a ≥ 0`. The coefficient of `Z ^ I` then has log size at most
`γ |I| + ρ · I` at infinity, so it is known to be small only if `ρ · I` is not too large.
Main result
(`hasOrderAt_of_light`): if `Q` has degree at most `e` in each vector, the *light* coefficients,
those with `ρ · I ≤ e ∑ ρ a`, suffice.

The proof exchanges the columns for unit vectors, the heaviest first. Example: two columns of
weights `0` and `1`; then `Z ^ I` with `I = (a, b)` is light if `b ≤ e`. Exchange the second column
for a unit vector. The light terms of the new expansion come from light terms along `G`. But now the
second entry of `Z` enters only one variable of `Q`, so all terms are light.
`Corollaries.Subspace.IntegralSlopes` also uses the result; `hasOrderAt_smul_col` there compares its
light terms with these.
-/

open MvPolynomial WittJet WittVector Matrix Valuation Finset Real

namespace LogTangent

/-! ### Notation

`v.ball K r` consists of the elements of value at most `exp r`. A Witt vector has *size* `c`
(`WittSizeLE`) if `v(aᵢ) ≤ exp (p ^ i c)` for `i ≤ m`. `frameExpansion x G Q` is `Q(x + G Z)`, a
polynomial in the coordinates of new Witt vectors `Z a`. If `Z a` has weight `ρ a`, its `i`-th
coordinate has weight `p ^ i ρ a` (`coordWeight`). `v.HasOrderAt x t r Q` says that the coefficients
of `Q(x + Z)` of degree below `t` lie in `v.ball K r`. Throughout, `Q` has degree at most `e` in
each of `N` vectors, and the entries of frames have size `c`. -/

variable {p : ℕ} [Fact p.Prime] {K S ι : Type} [Field K] [Fintype ι] [DecidableEq ι] {m e t : ℕ}
  {c r : ℝ} (hc : 0 ≤ c) {Q : JetRing K ι (m + 1)}
  (hQ : ∀ α ∈ Q.support, ∀ l, multidegree p α l ≤ e)
  [CommRing S] [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K]
  {x : ι → WittVector p S} {G : Matrix ι ι (WittVector p S)} {ρ : ι → ℝ}

local notation "N" => Fintype.card ι

/-- The size of the matrix that leads from one frame to the next. -/
local notation "κ" => ((m + 1) * ((2 * N + 1) * c) : ℝ)

variable (v x G ρ) in
/-- The light terms of `Q` along the frame `G` are small. Give the variable `Z a` the weight `ρ a`,
and call a term of `Q(x + G Z)` *light* if its weight is at most `e ∑ ρ a`, that of `∏ Z a ^ e`.
Then the light terms of order below `t` have coefficients of value at most `exp r`. For `G = 1` and
`ρ = 0` all terms are light, and this is `v.HasOrderAt x t r Q`. With the weights `(1, ρ a)` a term
weighs the pair of its order and its `ρ`-weight. -/
abbrev HasSmallLightTerms (e t : ℕ) (r : ℝ) (Q : JetRing K ι (m + 1)) : Prop :=
  v.HasSmallTerms K p (fun a ↦ (1, ρ a)) (.Iio t ×ˢ .Iic (e • ∑ a, ρ a)) r (frameExpansion x G Q)

omit [DecidableEq ι] in
/-- The definition with the two bounds, for the order and for the `ρ`-weight, written apart. -/
theorem hasSmallLightTerms_iff : HasSmallLightTerms v x G ρ e t r Q ↔
    ∀ I, monomialWeight p I < t → I.weight (coordWeight p _ ρ) ≤ e • ∑ a, ρ a →
      (frameExpansion x G Q).coeff I ∈ v.ball K r := by
  simp [HasSmallTerms, coordWeight_prod, monomialWeight, Pi.one_def]

omit [Fintype ι] in
include hc in
/-- The entries of the identity matrix have every size `c ≥ 0`. -/
theorem wittSizeLE_one_apply (i j : ι) :
    v.WittSizeLE K (m + 1) c ((1 : Matrix ι ι (WittVector p S)) i j) :=
  iteInduction (fun _ ↦ .mono .one hc) fun _ ↦ .zero

/-! ### Exchanging columns

Here `S` is a field, so a Witt vector is a unit if its first coordinate is not zero. -/

section Field

variable {S : Type} [Field S] [Algebra K S] [CharP S p] {v : Valuation S NNReal} [v.IsTrivialOn K]
  {x : ι → WittVector p S} {G G' : Matrix ι ι (WittVector p S)}
  (hG : ∀ i j, v.WittSizeLE K (m + 1) c (G i j))
  (hG' : ∀ i j, v.WittSizeLE K (m + 1) c (G' i j))
include hG

omit [Fact p.Prime] [Fintype ι] [CharP S p] in
include hG' in
theorem wittSizeLE_updateCol (a b i j : ι) :
    v.WittSizeLE K (m + 1) c (G.updateCol a (G'.col b) i j) :=
  updateCol_apply (M := G) ▸ iteInduction (fun _ ↦ hG' i b) fun _ ↦ hG i j

omit [CharP S p] in
/-- A determinant with `N` rows of entries of size `c` has size `N c`. -/
theorem wittSizeLE_det : v.WittSizeLE K (m + 1) (N * c) G.det := by
  simpa using! det_mem_graded_sum_add_sum (isobaricBelow p (m + 1) (v.ball K))
    (r := fun _ ↦ c) (c := 0) (by simpa using! hG)

omit [CharP S p] in
/-- **The pivot.** Each column can be exchanged for a unit vector so that the first coordinate of
the determinant falls by at most the factor `exp (-c)`: take the largest term of Laplace's
expansion. -/
theorem exists_le_det_updateCol (a : ι) :
    ∃ l : ι, v (G.det.coeff 0) ≤ exp c * v ((G.updateCol a (col 1 l)).det.coeff 0) := by
  have laplace : ∑ l, G l a * (G.updateCol a (col 1 l)).det = G.det := by
    simp [G.det_eq_sum_mul_adjugate_col a, ← cramer_apply, cramer_eq_adjugate_mulVec,
      ← col_mul_eq_mulVec_col]
  obtain ⟨l, -, largest⟩ := IsNonarchimedean.finset_image_add_of_nonempty
    (fun l ↦ G l a * (G.updateCol a (col 1 l)).det) (v.comap constantCoeff).map_add ⟨a, mem_univ a⟩
  simp only [laplace, map_mul, Valuation.comap_apply, constantCoeff_apply] at largest
  have entry_le : v ((G l a).coeff 0) ≤ exp c := (hG l a).coeff_zero_mem m.succ_pos
  exact ⟨l, by grw [largest, NNReal.coe_mul, entry_le]⟩

include hc hQ

include hG' in
/-- **Exchanging the heaviest columns keeps coefficients small.** Let `Q` have degree at most `e` in
each of `N` Witt vectors of length `m + 1`, let the entries of `G` and `G'` have size `c ≥ 0`, and
put `κ = (m + 1) (2 N + 1) c`. Give the variable `Z a` the weight `ρ a`, and let `G'` differ from
`G` only in columns `a` where `ρ a` is the maximum of `ρ` (`kept`). Let the first coordinate of
`det G` have value at least `exp (-(N + 1) c)`. If the light terms (`HasSmallLightTerms`) of
`Q(x + G Z)` of order below `t` have coefficients of value at most `exp r`, then those of
`Q(x + G' Z)` have value at most `exp (r + N e κ)`; here `N e` bounds the total degree of `Q`. -/
theorem hasSmallLightTerms_of_exchange
    (large : exp (-((N + 1) * c)) ≤ v (G.det.coeff 0))
    (kept : ∀ a b, ρ a < ρ b → G'.col a = G.col a)
    (small : HasSmallLightTerms v x G ρ e t r Q) :
    HasSmallLightTerms v x G' ρ e t (r + (N * e : ℕ) * κ) Q := by
  -- Write `G' = G ξ`. By Cramer's rule the entries of `ξ` have size `κ`.
  have pos : (0 : ℝ) < v (G.det.coeff 0) := (exp_pos _).trans_le large
  have unit : IsUnit G.det := isUnit_of_coeff_zero_ne_zero _ fun zero ↦ by simp [zero] at pos
  let ξ := G⁻¹ * G'
  have size (a b) : v.WittSizeLE K (m + 1) κ (ξ a b) := by
    have cramer : G.det ^ 1 * ξ a b = (G.updateCol a (G'.col b)).det := by
      simp [ξ, ← cramer_apply, ← det_smul_inv_mulVec_eq_cramer _ _ unit, ← col_mul_eq_mulVec_col]
    have numerator := wittSizeLE_det (wittSizeLE_updateCol hG hG' a b)
    rw [← cramer] at numerator
    refine ((wittSizeLE_det hG).of_pow_mul le_rfl (mod_cast pos.ne') numerator).mono ?_
    grw [← (le_log_iff_exp_le pos).2 large]
    exact le_of_eq (by push_cast; ring)
  -- Each new column is a combination of old ones of no greater weight. So each new term comes from
  -- old ones of no greater order and weight.
  have lighter (b a) (ne : ξ b a ≠ 0) : ρ b ≤ ρ a := by
    -- Otherwise the column `a` is kept, so that of `ξ` is the unit vector `a ≠ b`.
    by_contra! lt
    have column : ξ.col a = col 1 a := by
      rw [col_mul_eq_mulVec_col, kept a b lt, ← col_mul_eq_mulVec_col, nonsing_inv_mul _ unit]
    exact ne ((congrFun column b).trans (one_apply_ne (ne_of_apply_ne ρ lt.ne')))
  have expand : frameExpansion x G' Q = frameExpansion 0 ξ (frameExpansion x G Q) := by
    simp [ξ, frameExpansion_frameExpansion, WittVector.map_id, unit]
  rw [HasSmallLightTerms, expand]
  exact hasSmallTerms_frameExpansion small (.prod (.Iio _) (.Iic _))
    (frameExpansion_mem_totalWeightLE (mem_totalWeightLE_of_multidegree_le hQ)) (by positivity)
    (fun _ ↦ .zero) size (by simp) (by simpa)

omit [CharP S p] hG hc in
/-- **The weight of a unit vector may be lowered.** If the column `a` of the frame is the unit
vector `l`, then `Z a` enters only the variable `l` of `Q`. So a further weight `w ≥ 0` of `Z a`
adds at most `e w` to a term, and a term that is light without it is light with it. -/
theorem HasSmallLightTerms.of_add_single {a l : ι} {w : ℝ} (hw : 0 ≤ w)
    (small : HasSmallLightTerms v x (G.updateCol a (col 1 l)) (ρ + Pi.single a w) e t r Q) :
    HasSmallLightTerms v x (G.updateCol a (col 1 l)) ρ e t r Q := by
  -- Let `ω i` give the variable `i` the weight `w` and no order, and the others nothing.
  let ω (i : ι) : ι → ℕ × ℝ := Pi.single i (0, w)
  have nonneg : 0 ≤ ω l := Pi.single_nonneg.2 ⟨le_rfl, hw⟩
  have weight_le : Q ∈ weightLE K (coordWeight p _ (ω l)) (e • (0, w)) := by
    simpa [ω] using mem_weightLE_smul_sum_of_multidegree_le hQ nonneg
  have enters (i j) (ne : G.updateCol a (col 1 l) i j ≠ 0) : ω a j ≤ ω l i := by
    obtain rfl | ne' := eq_or_ne j a
    · -- The only nonzero entry of the column `a` is in the row `l`.
      obtain rfl : i = l := by simpa [Matrix.one_apply] using ne
      simp [ω]
    · simpa [ω, ne'] using nonneg i
  have weight_eq (i) : (1, (ρ + Pi.single a w : ι → ℝ) i) = (1, ρ i) + ω a i := by
    obtain rfl | ne := eq_or_ne i a <;> simp [ω, *]
  refine small.of_mem_weightLE (.prod (.Iio _) (.Iic _)) weight_eq
    (frameExpansion_mem_weightLE (fun i _ ↦ nonneg i) enters weight_le) ?_
  -- The order is kept, and the bound `e ∑ ρ` for the weight grows by `e w`.
  simp +contextual [sum_add_distrib]

/-- **Over a field, light terms control the order of vanishing.** Let `Q` have degree at most `e` in
each of `N` vectors, let the entries of `G` have size `c`, and put `κ = (m + 1) (2 N + 1) c`. Give
the columns in `s` the weights `ρ a ≥ 0` and the others the weight zero. Let the first coordinate of
`det G` have value at least `exp (-(N + 1 - #s) c)`, which leaves a factor `exp (-c)` for each
exchange of a column in `s`.
If the light terms of `Q(x + G Z)` of order below `t` have coefficients of value at most `exp r`,
then `Q` has order `t` at `x`, up to `exp (r + (#s + 1) N e κ)`. -/
theorem hasOrderAt_of_light_of_field (nonneg : ∀ a, 0 ≤ ρ a) (s : Finset ι)
    (large : exp (-((N + 1 - #s) * c)) ≤ v (G.det.coeff 0))
    (small : HasSmallLightTerms v x G (s.piecewise ρ 0) e t r Q) :
    v.HasOrderAt x t (r + (#s + 1) * ((N * e : ℕ) * κ)) Q := by
  induction s using Finset.induction_on_max_value ρ generalizing G r with
  | empty =>
    -- All terms are light, and all columns may be exchanged.
    have exchanged := hasSmallLightTerms_of_exchange hc hQ hG (wittSizeLE_one_apply hc)
      (by simpa using large) (by simp) small
    intro I low
    simpa [frameExpansion_one] using
      hasSmallLightTerms_iff.1 exchanged I low (by simp [weight_eq_sum_multidegree_smul])
  | insert a s notMem longest ih =>
    -- Exchange the longest column `a` for a unit vector `l` that keeps the determinant large.
    rw [card_insert_of_notMem notMem] at large ⊢
    obtain ⟨l, pivot⟩ := exists_le_det_updateCol hG a
    let G' := G.updateCol a (col 1 l)
    have hG' := wittSizeLE_updateCol hG (wittSizeLE_one_apply hc) a l
    have large' : exp (-((N + 1 - #s) * c)) ≤ v (G'.det.coeff 0) := by
      refine le_of_mul_le_mul_left (.trans (le_of_eq ?_) (large.trans pivot)) (exp_pos c)
      rw [← exp_add]
      push_cast
      ring_nf
    -- The light terms along `G'` are small, for the weights `ρ'` on `insert a s`.
    set ρ' := (insert a s).piecewise ρ 0
    have kept (j i) (lt : ρ' j < ρ' i) : G'.col j = G.col j := by
      -- The column `a` has the greatest weight, by `longest` and `nonneg`.
      have ne : j ≠ a := by
        simp only [ρ', piecewise, Pi.zero_apply] at lt
        grind
      exact funext fun i ↦ by simp [G', ne]
    have exchanged : HasSmallLightTerms v x G' ρ' e t (r + (N * e : ℕ) * κ) Q :=
      hasSmallLightTerms_of_exchange hc hQ hG hG' (large.trans' (by gcongr; bound)) kept small
    -- Drop the weight of `a`, whose column is now a unit vector.
    have weight_eq : ρ' = s.piecewise ρ 0 + Pi.single a (ρ a) := funext fun i ↦ by
      obtain rfl | ne := eq_or_ne i a <;> simp [ρ', piecewise, *]
    have dropped : HasSmallLightTerms v x G' (s.piecewise ρ 0) e t (r + (N * e : ℕ) * κ) Q :=
      .of_add_single hQ (nonneg a) (by rwa [← weight_eq])
    exact (ih hG' large' dropped).mono (le_of_eq (by push_cast; ring))

end Field

/-! ### Light terms -/

include hc hQ in
/-- **Light terms control the order of vanishing.** Give the columns of `G` weights `ρ a ≥ 0`, and
let `Q` have degree at most `e` in each of `N` vectors. Let the entries of `G` have size `c ≥ 0`,
and the first coordinate of `det G` a value of at least `exp (-c)`, as when `det G` has an inverse
of size `c`. Suppose that in `Q(x + G Z)` the monomials of order below `t` and weight at most
`e ∑ ρ a` have coefficients of value at most `exp r` (`HasSmallLightTerms`). Then `Q` has order `t`
at `x`, up to `exp (r + (N + 1) N e (m + 1) (2 N + 1) c)`. -/
theorem hasOrderAt_of_light [CharP S p] (hG : ∀ i j, v.WittSizeLE K (m + 1) c (G i j))
    (nonneg : ∀ a, 0 ≤ ρ a) (small : HasSmallLightTerms v x G ρ e t r Q)
    (large : exp (-c) ≤ v (G.det.coeff 0)) :
    v.HasOrderAt x t (r + (N + 1) * ((N * e : ℕ) * κ)) Q := by
  -- Pass to the field `T` of the valuation, which changes no values. So the hypotheses hold for the
  -- images of `x` and `G`, and the conclusion over `T` gives the one over `S`.
  let T := FractionRing (S ⧸ v.supp)
  obtain ⟨v', _, _, extends_eq : ∀ a, v' (algebraMap S T a) = v a⟩ :=
    v.exists_extends_fractionRing p K
  let φ := WittVector.map (p := p) (algebraMap S T)
  have mem_iff (G : Matrix ι ι _) (J s) :
      (frameExpansion (φ ∘ x) (G.map φ) Q).coeff J ∈ v'.ball K s ↔
        (frameExpansion x G Q).coeff J ∈ v.ball K s := by
    simp [φ, ← map_frameExpansion, coeff_map, mem_ball, extends_eq]
  have size' (i j) : v'.WittSizeLE K (m + 1) c (G.map φ i j) := (hG i j).map extends_eq
  have large' : exp (-c) ≤ v' ((G.map φ).det.coeff 0) := by
    simpa [← RingHom.mapMatrix_apply, ← RingHom.map_det, φ, extends_eq] using large
  have small' : HasSmallLightTerms v' (φ ∘ x) (G.map φ) ρ e t r Q :=
    fun J light ↦ (mem_iff G J r).2 (small J light)
  -- The Taylor expansion is the expansion along the frame `1`, so the goal passes to `T` too.
  intro I low
  rw [← frameExpansion_one, ← mem_iff]
  simpa [frameExpansion_one] using
    hasOrderAt_of_light_of_field hc hQ size' nonneg univ (by simpa) (by simpa) I low

end LogTangent
