import Lib.WittJet.Basic

/-!
# Pull-back of polynomials in Witt coordinates along a polynomial map

This file describes changes of variables for the polynomials in Witt coordinates of the Witt
vanishing theorem: how a polynomial map `Ξ` over the Witt vectors `W(S)` acts on them (the Greenberg
transform of `Ξ`). Here `p` is a prime, `K` a commutative ring and `S` a `K`-algebra. The map `Ξ`
goes from `W ^ ι` to `W ^ κ`, and `n` Witt coordinates are used, so the pull-back `P ↦ P ∘ Ξ` goes
from `JetRing K κ n` to `JetRing S ι n`. Translation (`translate`) and expansion in a frame
(`frameExpansion`) are the cases of affine maps.

To define it (`pullback`), evaluate `Ξ` at the Witt vectors whose coordinates are the variables, and
substitute the coordinates of the result in `P`. For `z = x + y`, `p = 2` and depth two it sends
`z₀` to `x₀ + y₀` and `z₁` to `x₁ + y₁ - x₀ y₀`. Its value at a point `a` is `P(Ξ(a))`
(`eval_pullback`).

The main results are `pullback_mem_weightLE` and `pullback_mem_weightGE`: upper and lower bounds on
the weights of the monomials (`weightLE`, `weightGE`) of `Ξ` and `P` give such bounds for `P ∘ Ξ`.
Here the `j`-th coordinate of a vector has `p ^ j` times the weight of the vector (`coordWeight`),
and the *total weight* is the case where all vectors have weight one.

Reference: Greenberg, Schemata over local rings, Ann. Math. 1961; Buium, Geometry of p-jets, 1996.
-/

open MvPolynomial WittVector

noncomputable section

namespace WittJet

variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K S T : Type*} [CommRing K] [CommRing S]
  [CommRing T] [Algebra K S]

/-- The pull-back `P ↦ P ∘ Ξ` of jet polynomials over `K` along a polynomial map `Ξ` over `W(S)`,
for a `K`-algebra `S`. It sends the coordinate `(c, j)` to the `j`-th Witt coordinate of the value
of `Ξ c` at the generic point (`genericWittPoint`: its coordinates below the depth are the
variables, the others are zero). -/
def pullback (n : ℕ) (Ξ : κ → MvPolynomial ι (WittVector p S)) :
    JetRing K κ n →ₐ[K] JetRing S ι n :=
  eval K n fun c => valueAt (genericWittPoint p S n) (Ξ c)

variable {n : ℕ} {Ξ : κ → MvPolynomial ι (WittVector p S)}

/-! ### Values -/

section Eval

variable [Algebra S T] [Algebra K T] [IsScalarTower K S T]

/-- Values commute with extension of the algebra `S`. -/
theorem map_valueAt (w : ι → WittVector p S) (q) :
    (valueAt (K := K) w q).map (algebraMap S T) = valueAt (WittVector.map (algebraMap S T) ∘ w) q :=
  (eval₂_comp_left ..).trans <| congrArg (eval₂ · _ q) <| by
    ext a j
    simp [← IsScalarTower.algebraMap_apply]

/-- The pull-back of `P` along `Ξ` takes the value `P(Ξ(z))` at `z`. -/
theorem eval_pullback (z : ι → WittVector p T) (P : JetRing K κ n) :
    eval S n z (pullback n Ξ P) = eval K n (fun c => valueAt z (Ξ c)) P := by
  refine apply_eval_of_truncate_eq ((eval S n z).restrictScalars K) (fun c => ?_) P
  -- Both sides are ring homomorphisms in `Ξ c`: compare them on constants and on the variables.
  simp only [eval₂_comp_left]
  congr 1
  · ext a j
    simp
  · ext l j
    simp [genericWittPoint]

end Eval

/-! ### Weights -/

section Weight

variable {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
  {ω' : κ → M} {c : M} {P : JetRing K κ n}

/-- **Pull-back respects upper bounds on weights.** Let each component `Ξ i` have weighted degree at
most `ω' i` for the weights `ω`. If `P` has weighted degree at most `c` for the weights `p ^ j • ω'`
of the Witt coordinates, then so has its pull-back along `Ξ` for the weights `p ^ j • ω`. -/
theorem pullback_mem_weightLE (hΞ : ∀ c, Ξ c ∈ weightLE _ ω (ω' c))
    (hP : P ∈ weightLE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightLE S (coordWeight p n ω) c := by
  -- The `j`-th coordinate of the value of `Ξ i` has weight at most `p ^ j • ω' i` (the vector is
  -- isobaric), and the coefficients of `P` have the weight zero.
  let 𝒜 := weightLE S (coordWeight p n ω)
  have mono : Monotone 𝒜 := weightLE_mono
  have value (i) : (valueAt (genericWittPoint p S n) (Ξ i)).IsIsobaricBelow 𝒜 n (ω' i) :=
    isIsobaricBelow_eval₂ mono (fun l ↦ isIsobaricBelow_genericWittPoint fun j ↦
      X_mem_weightLE (w := coordWeight p n ω) ⟨l, j⟩) (hΞ i)
  have const (a : K) : C (algebraMap K S a) ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 _
  exact eval₂_mem_of_mem_weightLE 𝒜 mono const (fun v ↦ value v.1 v.2 v.2.isLt) hP

/-- A polynomial map of degree at most `k` multiplies a bound for the total weight by `k`. -/
theorem pullback_mem_totalWeightLE {k d : ℕ} (hΞ : ∀ c, (Ξ c).totalDegree ≤ k)
    (hP : P ∈ totalWeightLE p K n d) : pullback n Ξ P ∈ totalWeightLE p S n (d * k) :=
  pullback_mem_weightLE (fun c ↦ mem_weightLE_one_iff_totalDegree_le.2 (hΞ c))
    (mem_weightLE_const_of_mem_totalWeightLE k.zero_le hP)

/-- If `P` has weight at most `d` in each vector, then its pull-back along `Ξ` has weight at most
`d` times the sum of the degrees of the `Ξ c` in `x j`, in the vector `j`. -/
theorem multidegree_pullback_le [Fintype κ] {d : ℕ}
    (hP : ∀ α ∈ P.support, ∀ c, multidegree p α c ≤ d)
    {α} (hα : α ∈ (pullback n Ξ P).support) (j : ι) :
    multidegree p α j ≤ d * ∑ c, (Ξ c).degreeOf j := by
  -- Let `x j` weigh one and the other vectors zero. Then `Ξ c` weighs its degree in `x j`.
  classical
  have degree_le (c) : Ξ c ∈ weightLE _ (Pi.single j 1) ((Ξ c).degreeOf j) :=
    mem_weightLE.2 fun γ hγ ↦ by grw [Finsupp.weight_single_one_apply, monomial_le_degreeOf j hγ]
  rw [← Finsupp.weight_single_one_apply, weight_multidegree]
  exact pullback_mem_weightLE degree_le (mem_weightLE_smul_sum_of_multidegree_le hP bot_le) hα

/-- **Pull-back respects lower bounds on weights.** Let all monomials of each component `Ξ i` have
weight at least `ω' i` for the weights `ω`. If all monomials of `P` have weight at least `c` for the
weights `p ^ j • ω'` of the Witt coordinates, then so have those of its pull-back along `Ξ` for the
weights `p ^ j • ω`. -/
theorem pullback_mem_weightGE (hΞ : ∀ c, Ξ c ∈ weightGE _ ω (ω' c))
    (hP : P ∈ weightGE K (coordWeight p n ω') c) :
    pullback n Ξ P ∈ weightGE S (coordWeight p n ω) c :=
  pullback_mem_weightLE (M := Mᵒᵈ) hΞ hP

end Weight

end WittJet
