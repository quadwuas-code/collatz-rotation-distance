import Lib.WittJet.Expansion
import New.Corollaries.Subspace.AuxiliaryParameters
import New.Vojta.AuxiliaryPolynomial.SiegelLemma

/-!
# An auxiliary polynomial with balanced degrees in many bases

This file constructs the auxiliary polynomial for the effective theorems of Roth and Schmidt
(overview and glossary in `AuxiliaryParameters`), the counterpart of Schmidt's index theorem. Let
`K` be a field, `p` a prime and `Z₁, …, Z_N` Witt vectors. A jet polynomial (`JetRing`) is a
polynomial over `K` in the first `m + 1` coordinates `Zᵢⱼ` of the `Zᵢ`. Its degree in `Zᵢ`
(`multidegree`) counts `Zᵢⱼ` as `p ^ j`; so `Z₁₀ ^ 2 Z₁₁` has degree `2 + p` in `Z₁`.

Main result (`AuxiliaryParameters.exists_isBalanced`): let the depth `m + 1` and the degree `B` be
parameters for `N` variables, `q` frames and the margin `1 / X`. Given `q + 1` square matrices `A`
over `W(K)`, some jet polynomial `Q ≠ 0` has, after each substitution `Z ↦ A Z`, only terms whose
degree in each `Zᵢ` lies between `(1 - 2 δ) B p ^ m` and `B p ^ m`, `δ = 1 / (X + 1)`. In the forms
of a box only the upper bound is used (`BoxInequality`): it limits the power of each denominator.
The lower bound is used only for `A = 1`. It makes the total degree nearly constant, in place of
the homogeneity of Schmidt's polynomial (`IsBalanced.mem_weightLE` in `IntegralSlopes`).

Idea: pick a monomial with probability proportional to `exp (-β d)`, `d` its total degree, with
`(m + 1) / β = (1 - δ) B p ^ m`. Its degree in `Zᵢ` is a sum of `m + 1` independent terms, so by
Chernoff's bound it is seldom outside the range. To forbid such a monomial in `Q(A Z)` is one linear
condition on `Q`, and it concerns polynomials of total degree at most `s` only if `d ≤ s`, as
`Z ↦ A Z` does not raise the total degree. The conditions have total probability below one
(`JetCount.CostLE`). As the probability depends on `d` alone, for some `s` they are fewer than the
monomials of degree at most `s` (`CostLE.exists_ne_zero_of_lt_expectedCard`, whose *level* is `d`).
-/

open MvPolynomial Real WittJet JetCount
open Fintype (card)
open ENNReal (ofReal)

/-- Let `n` be geometric with the ratio `exp (-t)`, so that `t n` is a rounded exponential variable
of mean one. If `δ ≥ -1 / 16` and `t ≤ τ`, then the mean of `exp (-δ t n)` is at most
`exp (16 δ² / 15 - δ + |δ| τ)`. The last term is the cost of rounding. -/
theorem tsum_geometricProb_mul_exp_le_exp {t τ δ : ℝ} (ht : 0 < t) (hτ : t ≤ τ)
    (hδ : -(1 / 16) ≤ δ) : ∑' n, geometricProb t n * ofReal (exp (-(δ * t * n))) ≤
      ofReal (exp (16 / 15 * δ ^ 2 - δ + |δ| * τ)) := by
  -- Without rounding the mean is `1 / (1 + δ)`.
  have inv_le : (1 + δ)⁻¹ ≤ exp (16 / 15 * δ ^ 2 - δ) := by
    grw [← add_one_le_exp, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith [mul_nonneg (sq_nonneg δ) (sub_nonneg.2 hδ)]
  have rounding_le : max (δ * t) 0 ≤ |δ| * τ := by bound [le_abs_self δ]
  calc _ ≤ ofReal ((1 + δ)⁻¹ * exp (max (δ * t) 0)) := by
        grw [tsum_geometricProb_mul_exp_le ht (by nlinarith), ← one_add_mul,
          div_mul_cancel_right₀ ht.ne']
    _ ≤ _ := by grw [exp_add, inv_le, rounding_le]

namespace Subspace

variable {p : ℕ} {K ι : Type} [Field K] {m : ℕ}

variable [Fact p.Prime] [Fintype ι]

/-- **Degrees far from the mean are rare**, the count of Roth and Schmidt as a Chernoff bound. Draw
a monomial with probability proportional to `exp (-β * total degree)`, where `β = (m + 1) / (X D)`;
the probability of a set of monomials is then its `expectedCard`. The degree in the `i`-th Witt
vector (`multidegree`) has a mean of about `X D`. Let `X ≥ 8`, and let `D ≥ 15 (m + 1) p ^ m`, so
that the rounding of exponents is negligible. Then this degree is above `X D + D` (for `s = 1`), or
below `X D - D` (for `s = -1`), with probability at most `exp (-(m + 1) / (5 X²))`. -/
theorem expectedCard_far_from_mean_le {X D s : ℝ} (hX : 8 ≤ X) (hD : 15 * (m + 1) * p ^ m ≤ D)
    (hs : |s| = 1) (i : ι) :
    expectedCard (coordWeight p (m + 1) (1 : ι → ℕ)) ((m + 1) / (X * D))
      {a | D < s * (multidegree p a i - X * D)} ≤ ofReal (exp (-((m + 1) / (5 * X ^ 2)))) := by
  -- The exponents are independent and geometric, with the rates `w ≤ τ`. Apply Chernoff's bound to
  -- `exp (-δ β d)`, for the degree `d` and `δ = -s / (2 X)`. This is `exp (-∑ c v * w v * a v)`.
  classical
  have p_pos := (Fact.out : p.Prime).pos
  have D_pos : 0 < D := hD.trans_lt' (by positivity)
  let β := (m + 1) / (X * D)
  let w (v : WittIndex ι (m + 1)) := p ^ (v.2 : ℕ) * β
  let τ := 1 / (15 * X)
  have w_le (v) : w v ≤ τ := by
    unfold w β τ
    grw [pow_le_pow_right₀ (mod_cast p_pos) v.2.is_le, ← hD]
    exact le_of_eq (by field)
  set T := {a : WittIndex ι (m + 1) →₀ ℕ | D < s * (multidegree p a i - X * D)}
  let δ := -s / (2 * X)
  let c (v : WittIndex ι (m + 1)) := if v.1 = i then δ else 0
  have abs_eq : |δ| = 1 / (2 * X) := by simp [δ, abs_div, hs, show 0 ≤ X by positivity]
  have le_c (v) : -(1 / 16) ≤ c v := by
    unfold c
    split_ifs
    · exact neg_le_of_abs_le (by grw [abs_eq, ← hX]; norm_num)
    · norm_num
  have mean_le (v) := tsum_geometricProb_mul_exp_le_exp (by positivity) (w_le v) (le_c v)
  -- Far from the mean `δ β d` is small.
  have sum_le (a) (far : a ∈ T) : ∑ v, c v * w v * a v ≤ (m + 1) * δ - β / (2 * X) * D :=
    calc _ = δ * β * multidegree p a i := by
          simp [multidegree_apply, Fintype.sum_sigma, c, w, Finset.mul_sum, mul_comm,
            mul_left_comm, mul_assoc]
      _ = (m + 1) * δ - β / (2 * X) * (s * (multidegree p a i - X * D)) := by
          simp only [δ, β]
          field
      _ ≤ _ := by grw [← far.out]
  have sum_eq : ∑ v, (16 / 15 * c v ^ 2 - c v + |c v| * τ) =
      (m + 1) * (16 / 15 * δ ^ 2 - δ + |δ| * τ) := by
    rw [Fintype.sum_sigma, Finset.sum_comm]
    simp [c, mul_sub, mul_add, apply_ite abs, Finset.sum_add_distrib]
  calc _ = ∑' a : T, ∏ v, geometricProb (w v) (a.1 v) := by
        simp [expectedCard, gibbsProb, coordWeight, p_pos.ne', w, β]
    _ ≤ ofReal (exp ((m + 1) * δ - β / (2 * X) * D + (m + 1) * (16 / 15 * δ ^ 2 - δ + |δ| * τ))) :=
        sum_eq ▸ tsum_prod_le_exp mean_le sum_le
    _ = _ := by
        simp only [β, τ, ← sq_abs δ, abs_eq]
        congr 2
        field

variable {q X : ℕ} (par : AuxiliaryParameters (card ι) q X)

variable (p) in
/-- Every term of the jet polynomial `Q` has, in each Witt vector, a degree between
`(1 - 2 δ) B p ^ m` and `B p ^ m`, the `j`-th Witt coordinate counting `p ^ j` times. Here
`δ = 1 / (X + 1)`, `m = lastCoord` is the last coordinate and `B = degreeUnit`. So all degrees are
nearly equal. This is the property of the auxiliary polynomial in the proofs of Roth and Schmidt. -/
def AuxiliaryParameters.IsBalanced (Q : JetRing K ι (par.lastCoord + 1)) : Prop :=
  ∀ α ∈ Q.support, ∀ i, (multidegree p α i : ℝ) ∈ Set.Icc
    ((1 - 2 / (X + 1)) * (par.degreeUnit * p ^ par.lastCoord) : ℝ)
    (par.degreeUnit * p ^ par.lastCoord)

/-- **The auxiliary polynomial**, with nearly equal degrees in many bases. Let `Z` be a tuple of `N`
Witt vectors, and let at most `q + 1` square matrices `A f` over `W(K)` be given. Then there is a
polynomial `Q ≠ 0` in the coordinates `0, …, m` of `Z` such that all terms of each `Q(A f · Z)` have
degrees between `(1 - 2 / (X + 1)) B p ^ m` and `B p ^ m` in each vector (`IsBalanced`). The
polynomial `Q(x + A Z)` is `frameExpansion x A Q`, used at `x = 0`. -/
theorem AuxiliaryParameters.exists_isBalanced {φ : Type} [Fintype φ] (hq : card φ ≤ q + 1)
    (A : φ → Matrix ι ι (WittVector p K)) :
    ∃ Q : JetRing K ι (par.lastCoord + 1), Q ≠ 0 ∧
      ∀ f, par.IsBalanced p (frameExpansion 0 (A f) Q) := by
  -- Count monomials by their probability, with the mean degree `X D` in each vector, where
  -- `(X + 1) D = B p ^ m`. For each matrix and vector the degrees far from the mean are forbidden,
  -- and `2 (q + 1) N < exp z` for `z = (m + 1) / (5 X²)`.
  have p_pos := (Fact.out : p.Prime).pos
  have B_pos := par.degreeUnit_pos
  have hX := par.eight_le
  set B := par.degreeUnit
  set m := par.lastCoord
  let z : ℝ := (m + 1) / (5 * X ^ 2)
  let D : ℝ := B / (X + 1) * p ^ m
  let β := (m + 1) / (X * D)
  let ω := coordWeight p (m + 1) (1 : ι → ℕ)
  -- To forbid the degrees further than `D` from `X D` in one vector costs `exp (-z)` on each side.
  have le_D : 15 * (m + 1) * p ^ m ≤ D := by
    unfold D
    grw [← par.le_div]
    gcongr
    norm_num
  have side (i : ι) (s) (hs : |s| = 1) : CostLE ω β (fun Q : JetRing K _ _ ↦
      ∀ a ∈ Q.support, s * (multidegree p a i - X * D) ≤ D) (ofReal (exp (-z))) :=
    (costLE_notMem _).mono (by simp) (expectedCard_far_from_mean_le (mod_cast hX) le_D hs i)
  have tail (i : ι) : CostLE ω β (fun Q : JetRing K _ _ ↦
      ∀ a ∈ Q.support, |(multidegree p a i : ℝ) - X * D| ≤ D) (2 * ofReal (exp (-z))) :=
    ((side i 1 abs_one).and (side i (-1) (by simp))).mono (by grind) (two_mul _).ge
  -- The substitutions do not raise the total degree, so they do not raise the cost.
  have cost : CostLE ω β (fun Q ↦ ∀ f i, ∀ a ∈ (frameExpansion 0 (A f) Q).support,
      |(multidegree p a i : ℝ) - X * D| ≤ D) (∑' _ : φ, ∑' _ : ι, 2 * ofReal (exp (-z))) :=
    .forall fun f ↦ (CostLE.forall tail).comp (Φ := (frameExpansion 0 (A f)).toLinearMap)
      fun _ _ ↦ frameExpansion_mem_totalWeightLE
  -- The total cost is below one, the probability of all monomials.
  have total : expectedCard ω β .univ = 1 := by
    have ne_zero (v) : ω v ≠ 0 := by simp [ω, coordWeight, p_pos.ne']
    rw [← tsum_gibbsProb ne_zero (β := β) (by positivity), ← Finsupp.equivFunOnFinite.tsum_eq,
      ← tsum_univ]
    rfl
  have lt : ∑' _ : φ, ∑' _ : ι, 2 * ofReal (exp (-z)) < 1 :=
    calc _ = ofReal (2 * (card φ * card ι) * exp (-z)) := by
          simp [ENNReal.ofReal_mul, mul_assoc, mul_left_comm]
      _ < 1 := by
          grw [ENNReal.ofReal_lt_one, exp_neg, mul_inv_lt_iff₀ (exp_pos _), one_mul, hq]
          simpa using par.lt_exp
  obtain ⟨Q, -, ne_zero, near⟩ :=
    cost.exists_ne_zero_of_lt_expectedCard (by positivity) (lt.trans_eq total.symm)
  refine ⟨Q, ne_zero, fun f a ha i ↦ ?_⟩
  -- The range of the degrees is `[X D - D, X D + D]`.
  have lower : (1 - 2 / (X + 1)) * (B * p ^ m) = X * D - D := by field
  have upper : B * p ^ m = X * D + D := by field
  rw [lower, upper]
  exact Set.mem_Icc_iff_abs_le.1 ((abs_sub_comm ..).trans_le (near f i a ha))

end Subspace
