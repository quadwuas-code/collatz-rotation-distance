import Lib.WittJet.Ball

/-!
# Expansion of a jet polynomial in a frame

This file bounds the Taylor coefficients of an auxiliary polynomial `Q` along a system of vectors. A
*jet polynomial* is a polynomial in the first `n` coordinates of a tuple of `p`-typical Witt
vectors. Given a point `x` and a matrix `ν` over `W(S)`, whose columns are the *frame*, the
expansion of `Q` is the jet polynomial `Q(x + ν Z)` in new Witt vectors `Z` (`frameExpansion`). In
the short tangent theorem (step 9) the columns are tangent vectors at `x`; in the subspace theorem
`x` is zero or a multiple of a column, and the columns are a basis.

Monomials have *weights*: the `j`-th coordinate of a vector of weight `ω` has the weight `p ^ j ω`
(`coordWeight`). The ring `S` is an algebra over a field `K` of *constants*. At a real valuation `v`
of `S` that is trivial on `K`, Witt vectors have *sizes*: `y` has size at most `c` if
`v yⱼ ≤ exp (p ^ j c)` for all `j < n`, and `v.ball K c` consists of the `a` with `v a ≤ exp c`.

Main results: under conditions on the weights, which hold for `x = 0` and all weights one, the
expansion of a monomial has no lighter terms. Then small coefficients of low weight stay small, up
to a factor from the sizes of `x` and `ν` (`hasSmallTerms_frameExpansion`). Let `ν l k` have size at
most `e l + w' k`, and let `Q` have constant coefficients and weight at most `c` for the weights
`e`. Then the coefficient of `Z ^ I` in `Q(ν Z)` has value at most `exp (c + d)`, where `Z ^ I`
has the weight `d` for `w'` (`coeff_frameExpansion_mem_ball`).
-/

open MvPolynomial WittVector Matrix Valuation

noncomputable section

namespace WittJet

variable {p : ℕ} [Fact p.Prime] {K S T ι κ μ : Type} [Field K] [CommRing S] [CommRing T] [Fintype κ]
  {n : ℕ} (x : ι → WittVector p S) (ν : Matrix ι κ (WittVector p S))

section Algebra

variable {R : Type} [CommRing R] [Algebra R S] {Q : JetRing R ι n}

/-- The expansion `Q(x + ν Z)` of `Q` at the point `x` in the frame formed by the columns of `ν`: a
jet polynomial in new Witt vectors `Z`, one for each column. It is the pull-back along the affine
map `Z ↦ x + ν Z` over `W(S)`; the columns need not be independent. For `n = 1` this is an affine
substitution; for `p = 2` and `ν = 1` the coordinate `X₁` expands to `x₁ + Z₁ - x₀ Z₀`. The frames
of a box (`AdelicBox`) are linear forms, the rows of a matrix `M`; as a polynomial in the forms
`Z = M X`, `Q` is `frameExpansion 0 M⁻¹ Q`. -/
def frameExpansion : JetRing R ι n →ₐ[R] JetRing S κ n :=
  pullback _ fun l ↦ C (x l) + ∑ k, C (ν l k) * X k

/-- The expansion is the value at `x + ν Z`, where `Z` is the tuple of Witt vectors whose
coordinates are the variables. -/
theorem frameExpansion_eq_eval (Q : JetRing R ι n) : frameExpansion x ν Q =
    eval R _ (WittVector.map C ∘ x + ν.map (WittVector.map C) *ᵥ genericWittPoint p S _) Q := by
  simp [frameExpansion, pullback, Pi.add_def, mulVec, dotProduct]

/-- The expansion at `x` in the standard frame is the translate by `x`. -/
theorem frameExpansion_one [Fintype ι] [DecidableEq ι] :
    frameExpansion x 1 Q = translate _ x Q := by
  simp [frameExpansion, translate, Matrix.one_apply, apply_ite C]

variable [Algebra R T] [Algebra S T] [IsScalarTower R S T]

local notation "φ" => WittVector.map (algebraMap S T)

/-- The value at `z` of the expansion of `Q` is `Q(x + ν z)`. -/
theorem eval_frameExpansion (z : κ → WittVector p T) :
    eval S _ z (frameExpansion x ν Q) = eval R _ (φ ∘ x + ν.map φ *ᵥ z) Q := by
  simp [frameExpansion, eval_pullback, Pi.add_def, mulVec, dotProduct]

/-- Substituting `y + ξ Z` into `Q(x + ν Z)` gives the expansion of `Q` at `x + ν y` in the frame
`ν ξ`. -/
theorem frameExpansion_frameExpansion [Fintype μ] (y : κ → WittVector p T)
    (ξ : Matrix κ μ (WittVector p T)) :
    frameExpansion y ξ (frameExpansion x ν Q) = frameExpansion (φ ∘ x + ν.map φ *ᵥ y)
    (ν.map φ * ξ) Q := by
  -- Both sides are the value of `Q` at `x + ν (y + ξ Z) = (x + ν y) + (ν ξ) Z`.
  rw [frameExpansion_eq_eval, eval_frameExpansion, frameExpansion_eq_eval]
  congr! 2
  ext1 l
  simp [mulVec_add, Matrix.map_mul, RingHom.map_mulVec, add_assoc]
  rfl

/-- Expansion commutes with extension of the algebra `S`. -/
theorem map_frameExpansion (Q : JetRing R ι n) :
    map (algebraMap S T) (frameExpansion x ν Q) = frameExpansion (φ ∘ x) (ν.map φ) Q := by
  -- Extension to `T` is evaluation at the point over `T` whose coordinates are the variables.
  rw [← eval_genericWittPoint (p := p), eval_frameExpansion, frameExpansion_eq_eval]
  rfl

variable {x ν}

/-- **Expansion does not raise the weight.** Give the old Witt vectors the weights `ω` and the new
ones the weights `ω'`. Suppose that `0 ≤ ω l` whenever `x l ≠ 0`, and `ω' k ≤ ω l` whenever
`ν l k ≠ 0`. If `Q` has weight at most `c`, then so has `Q(x + ν Z)`. -/
theorem frameExpansion_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {ω' : κ → M} {c : M} (hx : ∀ l, x l ≠ 0 → 0 ≤ ω l)
    (hν : ∀ l k, ν l k ≠ 0 → ω' k ≤ ω l) (hQ : Q ∈ weightLE R (coordWeight p _ ω) c) :
    frameExpansion x ν Q ∈ weightLE S (coordWeight p _ ω') c := by
  -- Each term of `x l + ∑ ν l k * Z k` is zero or a monomial that weighs at most `ω l`.
  have term {l a α} (le : a ≠ 0 → α.weight ω' ≤ ω l) :
      monomial α a ∈ weightLE (WittVector p S) ω' (ω l) :=
    (monomial_mem_restrictSupport _).2 (or_iff_not_imp_right.2 le)
  refine pullback_mem_weightLE (fun l ↦ add_mem (term (hx l)) (sum_mem fun k _ ↦ ?_)) hQ
  rw [C_mul_X_eq_monomial]
  exact term (by simpa [Finsupp.weight_single] using hν l k)

/-- Expansion in a frame does not raise the total weight, for which all Witt vectors have weight
one. -/
theorem frameExpansion_mem_totalWeightLE {e : ℕ} (hQ : Q ∈ totalWeightLE p R _ e) :
    frameExpansion x ν Q ∈ totalWeightLE p S _ e :=
  frameExpansion_mem_weightLE (by simp) (by simp) hQ

end Algebra

/-! ### Sizes on discs -/

variable {x ν} [Algebra K S] {v : Valuation S NNReal} [v.IsTrivialOn K] {e : ι → ℝ} {w' : κ → ℝ}
  {c : ℝ} {F : JetRing S ι n}

/-- **The coefficients of an expansion.** Let the valuation `v` be trivial on `K`, and let `ν l k`
have size at most `e l + w' k`, for real numbers `e l` and `w' k`. Let `Q`, with coefficients in
`K`, have weight at most `c` when the `l`-th vector is given the weight `e l`. Then the coefficient
of `Z ^ I` in `Q(ν Z)` has value at most `exp (c + ∑ I (k, j) p ^ j w' k)`.

So `w' k` is the amount by which the `k`-th column may be larger than `e`; it is made up for by
taking `Z k` of size `-w' k`. -/
theorem coeff_frameExpansion_mem_ball {Q : JetRing K ι n}
    (hQ : Q ∈ weightLE K (coordWeight p _ e) c)
    (hν : ∀ l k, v.WittSizeLE K n (e l + w' k) (ν l k)) (I) :
    (frameExpansion 0 ν Q).coeff I ∈ v.ball K (c + I.weight (coordWeight p _ w')) := by
  -- On the polydisc of radii `exp (-w')` the vector `∑ ν l k * Z k` has size at most `e l`.
  -- Apply Cauchy's estimate.
  suffices norm_le : frameExpansion 0 ν Q ∈ (v.polydiscNorm p n (-w')).ball K c by
    simpa [Finsupp.weight_apply, Finsupp.sum, coordWeight] using mem_ball_polydiscNorm.1 norm_le I
  rw [frameExpansion_eq_eval]
  refine eval_mem_of_isIsobaricBelow ball_mono (fun l ↦ ?_) hQ
  simpa using!
    wittSizeLE_dotProduct polydiscNorm_C wittSizeLE_genericWittPoint (by simpa using hν l)

/-- An auxiliary bound for the coefficients. Let `𝒜` be an increasing multiplicative family in `S`;
for example, `𝒜 c` consists of the elements of degree at most `c` in given generators, or of value
at most `exp c`. Let `c ≥ 0`, and let the entries of `x` and `ν` be isobaric of weight `c`: their
`j`-th coordinates lie in `𝒜 (p ^ j • c)` for `j < n`. If `Q` has coefficients in `K` and total
weight at most `k`, then the coefficients of `Q(x + ν Z)` lie in `𝒜 (k • c)`. -/
theorem coeff_frameExpansion_mem {M : Type} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜)
    {c : M} (hc : 0 ≤ c) {Q : JetRing K ι n} {k : ℕ} (hQ : Q ∈ totalWeightLE p K _ k)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) (hν : ∀ l k, (ν l k).IsIsobaricBelow 𝒜 n c) (I) :
    (frameExpansion x ν Q).coeff I ∈ 𝒜 (k • c) := by
  -- Measure a polynomial in `Z` by its coefficients.
  classical
  let ℬ (c) := coeffsIn (WittIndex κ n) (𝒜 c)
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := one_coeffsIn.2 (SetLike.one_mem_graded 𝒜)
      mul_mem _ _ f g hf hg I :=
        coeff_mul f g I ▸ sum_mem fun _ _ ↦ SetLike.mul_mem_graded (hf _) (hg _) }
  have const {a : WittVector p S} (ha : a.IsIsobaricBelow 𝒜 n c) :
      (a.map C).IsIsobaricBelow ℬ n c := fun j hj ↦ C_mem_coeffsIn.2 (ha j hj)
  have generic (k) : (genericWittPoint p S _ k).IsIsobaricBelow ℬ n 0 :=
    isIsobaricBelow_genericWittPoint (by simp [ℬ, X, SetLike.one_mem_graded])
  rw [frameExpansion_eq_eval]
  exact eval_mem_nsmul_of_mem_totalWeightLE (𝒜 := ℬ) (fun _ _ le _ hf I ↦ mono le (hf I)) hc
    (fun l ↦ (const (hx l)).add (.sum fun k _ ↦ by simpa using (const (hν l k)).mul (generic k)))
    hQ I

/-- **Small terms stay small.** Give the vectors `X l` and `Z a` the weights `ω l` and `ω' a`, with
`ω l ≤ 0` whenever `x l ≠ 0`, and `ω l ≤ ω' a` whenever `ν l a ≠ 0`. Let `F` have total weight at
most `k`, let `x` and `ν` have size at most `c ≥ 0`, and let `A` be a lower set. If the terms of `F`
with weight in `A` have coefficients of value at most `exp r`, then those of `F(x + ν Z)` have value
at most `exp (r + k c)`. For example, in depth one let `F = ε X₁ + X₂ ^ 2`, `x = 0`, and let `ν` be
integral; then the linear terms of `F(ν Z)` have coefficients of value at most `v ε`. -/
theorem hasSmallTerms_frameExpansion {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {ω' : κ → M} {A : Set M} {r : ℝ} {k : ℕ}
    (small : v.HasSmallTerms K p ω A r F) (lower : IsLowerSet A) (hF : F ∈ totalWeightLE p S _ k)
    (hc : 0 ≤ c) (hx : ∀ l, v.WittSizeLE K n c (x l)) (hν : ∀ l a, v.WittSizeLE K n c (ν l a))
    (hx' : ∀ l, x l ≠ 0 → ω l ≤ 0) (hν' : ∀ l a, ν l a ≠ 0 → ω l ≤ ω' a) :
    v.HasSmallTerms K p ω' A (r + k * c) (frameExpansion x ν F) := fun I mem ↦ by
  -- Expand term by term: `E` is the expansion of the monomial `X ^ J`.
  rw [F.as_sum, map_sum, coeff_sum]
  refine sum_mem fun J hJ ↦ ?_
  let E := frameExpansion x ν (monomial J (1 : K))
  have term : frameExpansion x ν (monomial J (F.coeff J)) = C (F.coeff J) * E := by
    simp [E, frameExpansion_eq_eval, eval, aeval_monomial, -aeval_eq_bind₁]
  rw [term, coeff_C_mul]
  by_cases! occurs : I ∉ E.support
  · simp [notMem_support_iff.1 occurs]
  have cofactor_mem : E.coeff I ∈ v.ball K (k • c) := coeff_frameExpansion_mem ball_mono hc
    (weightLE_mono (hF hJ) (monomial_mem_weightLE J _)) hx hν I
  -- Reverse the order of the weights: the expansion of a monomial has no lighter terms.
  have lighter : J.weight (coordWeight p _ ω) ≤ I.weight (coordWeight p _ ω') :=
    frameExpansion_mem_weightLE (M := Mᵒᵈ) hx' hν' (monomial_mem_weightLE J _) occurs
  exact nsmul_eq_mul k c ▸ mul_mem_ball (small J (lower lighter mem)) cofactor_mem

end WittJet
