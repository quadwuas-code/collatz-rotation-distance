import New.Vojta.AuxiliaryPolynomial.Level
import New.Vojta.AuxiliaryPolynomial.Gibbs

/-!
# Siegel's lemma with expected sizes

This file proves the linear algebra behind the auxiliary polynomials of steps 8 and 9 of the
overview (`AuxiliaryPolynomial.Main`) and of the subspace theorem (`Corollaries.Subspace`): a
homogeneous system with more unknowns than equations has a nonzero solution, when both are counted
with weights. No bound for the solution is claimed or needed. The unknowns are the coefficients of a
polynomial `P` over a field `K`. Each of its finitely many variables `v` has a *level* `ω v ∈ ℕ`,
and levels add in a monomial (`a.weight ω` is the level of `a`). For `β > 0` the *expected size* of
a set of monomials is `C ∑ exp (-β level)`, for a normalising factor `C` (`expectedCard`).

An equation says that a monomial `a` does not occur in `L P`, for a linear map `L` that does not
raise the level, and it counts as the monomial `a`. For abc `L` is a substitution that multiplies
degrees, so the equations can far outnumber the unknowns. But an equation holds trivially for the
polynomials of level below that of `a`. If the equations have a smaller expected size than a set
`S` of monomials, then for some `t` those of level at most `t` are fewer than the members of `S` of
level at most `t`, by Abel summation. A property of `P` *costs* at most `c` (`CostLE`) if equations
of expected size at most `c` imply it. Costs add, and the main result is
`CostLE.exists_ne_zero_of_lt_expectedCard`.

For abc the variables are the coordinates `x₀, …, x_m` of some Witt vectors (`JetRing`), and `x_j`
has the level `j p ^ j`. Then expected sizes are products of means under the Gibbs law
(`expectedCard_forall`). `AuxiliaryPolynomial.Poles` bounds the cost of a pole.
-/

open MvPolynomial WittJet
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

variable {σ : Type} {K : Type*} [Field K] {ω : σ → ℕ} {β : ℝ}

namespace JetCount

variable [Fintype σ]

/-! ### Expected sizes and costs -/

variable (ω β) in
/-- The expected size of a set `B` of monomials, given by their exponents: `C ∑ exp (-β * level)`
over `B` (`gibbsProb_eq`). So the exponents of the variables of positive level are drawn at random;
those of the variables of level zero are not drawn but counted. Example: let `x₀`, `x₁` have the
levels `0`, `p`, and `q = exp (-β p)`. The monomials `x₀ ^ a x₁ ^ b` with `a + p b < t` have the
expected size `∑ (1 - q) q ^ b (t - p b)₊`. It replaces the number of monomials in Siegel's
lemma. -/
def expectedCard (B : Set (σ →₀ ℕ)) : ℝ≥0∞ := ∑' a : B, gibbsProb ω β a.1

variable {Q Q' : MvPolynomial σ K → Prop} {c c' : ℝ≥0∞}

variable (ω β) in
/-- The property `Q` of polynomials costs at most `c`: it follows from conditions "the monomial
`a k` does not occur in `L k P`", where the linear maps `L k` do not raise the level, and the
monomials `a k`, counted with repetition, have expected size at most `c`. The simplest example is
`costLE_notMem`. -/
def CostLE (Q : MvPolynomial σ K → Prop) (c : ℝ≥0∞) : Prop :=
  ∃ (κ : Type) (L : κ → Module.End K (MvPolynomial σ K)) (a : κ → σ →₀ ℕ),
    (∀ k s, Set.MapsTo (L k) (weightLE K ω s) (weightLE K ω s)) ∧ ∑' k, gibbsProb ω β (a k) ≤ c ∧
    ∀ P, (∀ k, a k ∉ (L k P).support) → Q P

/-- Having no monomial in `B` costs at most the expected size of `B`. -/
theorem costLE_notMem (B : Set (σ →₀ ℕ)) :
    CostLE ω β (fun P : MvPolynomial σ K ↦ ∀ a ∈ P.support, a ∉ B) (expectedCard ω β B) :=
  ⟨B, fun _ ↦ .id, (·.1), fun _ _ ↦ Set.mapsTo_id _, le_rfl,
    fun _ absent a ha mem ↦ absent ⟨a, mem⟩ ha⟩

namespace CostLE

/-- A weaker property costs no more. -/
theorem mono (h : CostLE ω β Q c) (imp : ∀ P, Q P → Q' P) (le : c ≤ c') : CostLE ω β Q' c' :=
  have ⟨κ, L, a, keeps, cost, ensures⟩ := h
  ⟨κ, L, a, keeps, cost.trans le, fun P hP ↦ imp P (ensures P hP)⟩

/-- If `Q` costs at most `c` and the linear map `Φ` does not raise the level, then `Q ∘ Φ` costs at
most `c`. -/
theorem comp (h : CostLE ω β Q c) {Φ : Module.End K (MvPolynomial σ K)}
    (hΦ : ∀ s, Set.MapsTo Φ (weightLE K ω s) (weightLE K ω s)) :
    CostLE ω β (fun P ↦ Q (Φ P)) c :=
  have ⟨κ, L, a, keeps, cost, ensures⟩ := h
  ⟨κ, fun k ↦ L k ∘ₗ Φ, a, fun k s ↦ (keeps k s).comp (hΦ s), cost, fun P ↦ ensures (Φ P)⟩

/-- The conjunction of a family of properties costs at most the sum of their costs. -/
protected theorem «forall» {κ : Type} {Q : κ → MvPolynomial σ K → Prop} {c : κ → ℝ≥0∞}
    (h : ∀ k, CostLE ω β (Q k) (c k)) : CostLE ω β (fun P ↦ ∀ k, Q k P) (∑' k, c k) := by
  choose κ' L a keeps cost ensures using h
  exact ⟨Σ k, κ' k, fun k ↦ L k.1 k.2, fun k ↦ a k.1 k.2, fun k ↦ keeps k.1 k.2,
    (tsum_sigma' _).trans_le (tsum_le_tsum cost),
    fun P hP k ↦ ensures k P fun k' ↦ hP ⟨k, k'⟩⟩

/-- The conjunction of two properties costs at most the sum of their costs. -/
protected theorem and (h : CostLE ω β Q c) (h' : CostLE ω β Q' c') :
    CostLE ω β (fun P ↦ Q P ∧ Q' P) (c + c') :=
  (CostLE.forall (Q := ![Q, Q']) (c := ![c, c']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).mono
    (fun _ ↦ Fin.forall_fin_two.1) (by simp)

/-- **Costs add over homogeneous parts.** Let `Q` pass to finite sums, and let it cost at most
`c k` on the polynomials that are homogeneous of degree `deg k` for a grading `w`. On the
polynomials in which only these degrees occur it costs at most `∑ k, c k`. -/
theorem of_isWeightedHomogeneous {Γ κ : Type} [AddCommMonoid Γ] {w : σ → Γ} (deg : κ → Γ)
    {c : κ → ℝ≥0∞}
    (sum : ∀ (s : Finset Γ) (P : Γ → _), (∀ d ∈ s, Q (P d)) → Q (∑ d ∈ s, P d))
    (h : ∀ k, CostLE ω β (fun P ↦ P.IsWeightedHomogeneous w (deg k) → Q P) (c k)) :
    CostLE ω β (fun P ↦ (∀ a ∈ P.support, ∃ k, deg k = a.weight w) → Q P) (∑' k, c k) := by
  -- Impose the conditions for `k` on the component of degree `deg k`. Its monomials are monomials
  -- of the polynomial, so the projection does not raise the level.
  classical
  have keeps (d s) {P} (hP : P ∈ weightLE K ω s) :
      weightedHomogeneousComponent w d P ∈ weightLE K ω s := by
    refine mem_weightLE.2 fun a ha ↦ mem_weightLE.1 hP a ?_
    rw [support_weightedHomogeneousComponent] at ha
    exact Finset.mem_of_mem_filter a ha
  refine (CostLE.forall fun k ↦ (h k).comp (keeps (deg k))).mono (fun P each occurs ↦ ?_) le_rfl
  -- A polynomial is the sum of the components that occur in it.
  let s := P.support.image (Finsupp.weight w)
  have sum_eq : P = ∑ d ∈ s, weightedHomogeneousComponent w d P :=
    (sum_weightedHomogeneousComponent w P).symm.trans <| finsum_eq_sum_of_support_subset _
      fun d hd ↦ not_not.1 (mt (weightedHomogeneousComponent_eq_zero_of_notMem w P d) hd)
  refine sum_eq ▸ sum s _ (Finset.forall_mem_image.2 fun a ha ↦ ?_)
  obtain ⟨k, eq⟩ := occurs a ha
  exact eq ▸ each k (weightedHomogeneousComponent_isWeightedHomogeneous _ P)

end CostLE

/-! ### Siegel's lemma -/

/-- A sum of equal terms `c` is `c` times their number. -/
theorem tsum_ite_eq_mul_encard {A : Type*} (R : A → Prop) [DecidablePred R] (c : ℝ≥0∞) :
    ∑' a, (if R a then c else 0) = c * {a | R a}.encard := by
  rw [mul_comm, ← ENNReal.tsum_set_const, tsum_subtype _ fun _ ↦ c]
  simp [Set.indicator_apply]

/-- Abel summation: for `β > 0` the sum `∑ a, exp (-β) ^ f a` is the mean of `#{a | f a ≤ s}` over a
geometric variable `s` of ratio `exp (-β)`. -/
theorem tsum_pow_eq_tsum_mul_encard {A : Type*} (hβ : 0 < β) (f : A → ℕ) :
    ∑' a, ofReal (Real.exp (-β)) ^ f a = ∑' s, geometricProb β s * {a | f a ≤ s}.encard := by
  -- Both sides are the sum of the probabilities of `s` over the pairs with `f a ≤ s`.
  simp only [← tsum_ite_geometricProb_eq hβ, ← tsum_ite_eq_mul_encard]
  exact tsum_comm

/-- **Siegel's lemma with expected sizes.** Let `β > 0`, let the property `Q` follow from linear
conditions of expected size at most `c` (`CostLE`), and let `c` be less than the expected size of
the set `S` of monomials. Then `Q` is true of some nonzero polynomial with all monomials in `S`.
This is a count of dimensions, with no bound for the coefficients. -/
theorem CostLE.exists_ne_zero_of_lt_expectedCard (h : CostLE ω β Q c) (hβ : 0 < β)
    {S : Set (σ →₀ ℕ)} (lt : c < expectedCard ω β S) : ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ Q P := by
  obtain ⟨κ, L, a, keeps, cost, ensures⟩ := h
  -- Up to some level `t` the exponents in `S` outnumber the conditions, which are then finite in
  -- number.
  obtain ⟨t, fewer⟩ :
      ∃ t, {k | (a k).weight ω ≤ t}.encard < {b : S | b.1.weight ω ≤ t}.encard := by
    contrapose! lt with encard_le
    refine cost.trans' ?_
    simp only [expectedCard, gibbsProb_eq, ENNReal.tsum_mul_left, tsum_pow_eq_tsum_mul_encard hβ]
    gcongr with t
    exact encard_le t
  -- So these conditions hold for some `P ≠ 0` of level at most `t`. A monomial that occurs in
  -- `L k P` has level at most `t`, so the other conditions hold as well.
  obtain ⟨P, mem, ne_zero, solves⟩ := exists_ne_zero_forall_eq_zero_of_card_lt
    (fun k ↦ lcoeff K (a k.1) ∘ₗ L k.1) (fewer.trans_eq (Subtype.val_injective.encard_image _).symm)
  have low : P ∈ weightLE K ω t := restrictSupport_mono K (by simp) mem
  refine ⟨P, restrictSupport_mono K (by simp) mem, ne_zero, ensures P fun k occurs ↦ ?_⟩
  have level_le : (a k).weight ω ≤ t := keeps k t low occurs
  exact mem_support_iff.1 occurs (solves ⟨k, level_le⟩)

/-! ### Expected sizes for jet polynomials

The coordinate `j` of each Witt vector has the level `j p ^ j` (`levelWeight`). -/

variable {p m : ℕ} [NeZero p] {ι : Type} [Fintype ι]

/-- **Independence of the vectors.** Take monomials in the coordinates `0, …, m` of Witt vectors
indexed by `l`; the coordinate `j` has the weight `p ^ j` and the level `j p ^ j`. For each `l` let
`R l c d` be a condition on the exponent `c` of the coordinate `0` and the weight `d` in this vector
(`multidegree`). The expected size of the set of monomials that meet all the conditions is the
product over `l` of the mean number of `c` with `R l c (c + U)`. Here `U` is the weight of a random
monomial in the coordinates `1, …, m`, drawn from the Gibbs law of the level (`gibbsMean`). This
counts both the unknowns (`expectedCard_multidegree_lt`) and the conditions for a pole
(`WittJet.costLE_higherWeight_le`). -/
theorem expectedCard_forall (R : ι → ℕ → ℕ → Prop) :
    expectedCard (levelWeight p (m + 1)) β {a | ∀ l, R l (a ⟨l, 0⟩) (multidegree p a l)} =
      ∏ l, gibbsMean p m β fun n ↦ {c | R l c (c + n)}.encard := by
  -- Split an exponent into its first entry and the others, for each variable. Then each term of
  -- the sum is a product of terms `w l`, and `w l` sums to the `l`-th mean.
  classical
  obtain ⟨E, E_zero, E_succ⟩ : ∃ E : (ι → ℕ × (Fin m → ℕ)) ≃ (WittIndex ι (m + 1) →₀ ℕ),
      (∀ x l, E x ⟨l, 0⟩ = (x l).1) ∧ ∀ x l (j : Fin m), E x ⟨l, j.succ⟩ = (x l).2 j :=
    ⟨(Equiv.piCongrRight fun _ ↦ Fin.consEquiv _).trans
      ((Equiv.piCurry fun _ _ ↦ ℕ).symm.trans Finsupp.equivFunOnFinite.symm),
      fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  have degree_eq (x l) : multidegree p (E x) l = (x l).1 + higherWeight p (x l).2 := by
    simp [multidegree_apply, Fin.sum_univ_succ, E_zero, E_succ, higherWeight, mul_comm]
  let prob (a : WittIndex ι (m + 1) →₀ ℕ) := gibbsProb (levelWeight p _) β a
  let law := gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β
  have prob_eq (x) : prob (E x) = ∏ l, law (x l).2 := by
    simp [prob, law, gibbsProb, Finset.prod_filter, Fintype.prod_sigma, Fin.prod_univ_succ,
      levelWeight, E_succ, NeZero.ne p]
  let w (l : ι) (y : ℕ × (Fin m → ℕ)) :=
    if R l y.1 (y.1 + higherWeight p y.2) then law y.2 else 0
  have mean_eq (l : ι) : (gibbsMean p m β fun n ↦ {c | R l c (c + n)}.encard) = ∑' y, w l y := by
    rw [tsum_prod', tsum_comm]
    exact tsum_congr fun α ↦ (tsum_ite_eq_mul_encard ..).symm
  calc _ = ∑' x : ι → ℕ × (Fin m → ℕ), ∏ l, w l (x l) := by
        rw [expectedCard, tsum_subtype _ prob, ← E.tsum_eq]
        simp [Set.indicator, E_zero, prob_eq, degree_eq, w, Finset.prod_ite_zero]
    _ = _ := by simp only [ENNReal.tsum_pi_prod, mean_eq]

/-- The monomials of weight below `c l` in each vector `l` have the expected size `∏ l, E(c l)`, for
the mean `E(c)` of `(c - U)₊`. This counts the unknowns, and the terms of low weight that are set to
zero, in `WittJet.exists_isAuxiliary`. -/
theorem expectedCard_multidegree_lt (c : ι → ℕ) :
    expectedCard (levelWeight p (m + 1)) β {a | ∀ l, multidegree p a l < c l} =
      ∏ l, meanDeficit p m β (c l) := by
  simp only [expectedCard_forall fun l _ d ↦ d < c l, meanDeficit]
  congr! with l _ n
  simp [← Nat.lt_sub_iff_add_lt, Set.Nat.encard_range]

end JetCount
