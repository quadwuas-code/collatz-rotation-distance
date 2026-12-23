import Lib.WittJet.Isobaric

/-!
# Polynomials in Witt coordinates

This folder sets up the polynomials in Witt coordinates that the Witt vanishing theorem is about,
and estimates them. Over a function field one differentiates: the jet of a function is its class in
`K[t] / tⁿ`, and the auxiliary polynomials are polynomials in its Taylor coefficients. Here the ring
`Wₙ(K)` of truncated `p`-typical Witt vectors takes the place of `K[t] / tⁿ`, and the `j`-th Witt
coordinate that of the `j`-th derivative; hence the name *jet*. Witt arithmetic is homogeneous when
this coordinate has the weight `p ^ j` (`Isobaric`, after `Weight` and `Teichmuller`), and all
estimates come from that. After this file read `Pullback`, `Hasse`, `Normalized`, `Order` and
`PolynomialMap` for the algebra, and `Ball`, `Disc`, `Expansion` and `IntegerPower` for estimates at
a valuation.

This file defines the ring of these polynomials, their weights, and their value at a tuple of Witt
vectors over a `K`-algebra (`eval`). Its main result is `eval_mem_of_isIsobaricBelow`: in a filtered
algebra, if the `j`-th coordinate of the `l`-th vector lies in the piece `p ^ j • ω l`, then a
polynomial of `ω`-weight at most `c` takes its value in the piece `c`.

## Glossary

* depth `n`: the number of coordinates of each Witt vector that are used.
* jet polynomial (`JetRing K ι n`): a polynomial over `K` in variables `(l, j)`, `j < n`
  (`WittIndex`), which stand for the `j`-th coordinate of the `l`-th vector.
* `ω`-weight (`coordWeight`): if the `l`-th vector has the weight `ω l`, the variable `(l, j)` has
  the weight `p ^ j • ω l`. A polynomial has weight at most `c` if all its monomials do.
* total weight (`monomialWeight`, `totalWeightLE`): the `ω`-weight for `ω = 1`.
* multidegree (`multidegree`): the total weight of a monomial in each vector separately. For two
  vectors `x` and `y`, the monomial `x₀² x₁ y₀` has the multidegree `(2 + p, 1)` and the total
  weight `3 + p`.

Reference: Witt, *Zyklische Körper und Algebren der Charakteristik p vom Grad p^n*, 1937; Greenberg,
*Schemata over local rings*, 1961; Buium, *Geometry of p-jets*, 1996, Thm 2.10 of preprint
MPI/94-127.
-/

open MvPolynomial WittVector

noncomputable section

namespace WittJet

variable {ι κ : Type*}

/-- The pairs `(l, j)` with `j < n`. The pair names the `j`-th coordinate of the `l`-th Witt
vector, of which the first `n` coordinates are considered. -/
abbrev WittIndex (ι : Type*) (n : ℕ) : Type _ := Σ _ : ι, Fin n

/-- The ring of jet polynomials: polynomials over `K` in the Witt coordinates `(l, j)`, `j < n`.
It is the coordinate ring of the power `Wₙ ^ ι` of the scheme of truncated Witt vectors. -/
abbrev JetRing (K : Type*) [CommSemiring K] (ι : Type*) (n : ℕ) : Type _ :=
  MvPolynomial (WittIndex ι n) K

/-- The weight `p ^ j • ω l` of the coordinate `(l, j)` when the `l`-th Witt vector has the weight
`ω l`. The polynomials that define Witt multiplication are homogeneous for such weights, and those
that define addition are so if the summands have the same weight. -/
def coordWeight {M : Type*} [AddCommMonoid M] (p : ℕ) (n : ℕ) (ω : ι → M) :
    WittIndex ι n → M :=
  fun v => p ^ (v.2 : ℕ) • ω v.1

/-- The jet polynomials of total weight at most `d`, that is, of weighted degree at most `d` when
the coordinate `(l, j)` has the weight `p ^ j`. -/
abbrev totalWeightLE (p : ℕ) (K : Type*) [CommSemiring K] (n : ℕ) (d : ℕ) :
    Submodule K (JetRing K ι n) :=
  weightLE K (coordWeight p n (1 : ι → ℕ)) d

/-! ### Weights of monomials -/

section Weight

variable {p : ℕ} {n : ℕ} {K M M' : Type*} [CommSemiring K] [AddCommMonoid M]
  [AddCommMonoid M'] {P : JetRing K ι n}

/-- Applying an additive map to the weights of the Witt vectors applies it to the weight of each
monomial. -/
theorem weight_coordWeight_map (φ : M →+ M') (ω : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => φ (ω i)) α =
      φ (Finsupp.weight (coordWeight p n ω) α) := by
  simp only [Finsupp.weight_apply, map_finsuppSum, coordWeight, map_nsmul]

/-- The weight of a monomial for pairs of weights is the pair of its weights. -/
theorem coordWeight_prod (ω : ι → M) (ω' : ι → M') (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => (ω i, ω' i)) α =
      (Finsupp.weight (coordWeight p n ω) α, Finsupp.weight (coordWeight p n ω') α) :=
  Prod.ext (weight_coordWeight_map (.fst M M') _ α).symm
    (weight_coordWeight_map (.snd M M') _ α).symm

/-- The weight of a monomial is additive in the weights of the Witt vectors. -/
theorem weight_coordWeight_add (ω ω' : ι → M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun i => ω i + ω' i) α =
      Finsupp.weight (coordWeight p n ω) α + Finsupp.weight (coordWeight p n ω') α := by
  simp [Finsupp.weight_apply, coordWeight]

variable (p) in
/-- The total weight `∑ p ^ j * I (l, j)` of the monomial with exponents `I`. It also serves as the
weighted order of the Taylor coefficient indexed by `I`, and of the Hasse derivative that gives this
coefficient (`hasseDeriv`, in `Lib.WittJet.Hasse`). -/
abbrev monomialWeight : (WittIndex ι n →₀ ℕ) →+ ℕ := Finsupp.weight (coordWeight p n (1 : ι → ℕ))

/-- If all Witt vectors have the weight `c`, the weight of a monomial is its total weight times
`c`. -/
theorem weight_coordWeight_const (c : M) (α : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n fun _ => c) α = monomialWeight p α • c := by
  simpa using weight_coordWeight_map (p := p) (multiplesHom M c) 1 α

/-- A polynomial of total weight at most `k` has weight at most `k • c` when all Witt vectors are
given the weight `c ≥ 0`. -/
theorem mem_weightLE_const_of_mem_totalWeightLE [PartialOrder M] [IsOrderedAddMonoid M] {k : ℕ}
    {c : M} (hc : 0 ≤ c) (hP : P ∈ totalWeightLE p K n k) :
    P ∈ weightLE K (coordWeight p n fun _ => c) (k • c) :=
  weightLE_le_weightLE_nsmul hc (by simp [coordWeight]) hP

theorem coordWeight_one_ne_zero [NeZero p] (v : WittIndex ι n) :
    coordWeight p n (1 : ι → ℕ) v ≠ 0 := by
  simp [coordWeight, NeZero.ne p]

/-- All coordinates weigh at least one, so the total weight bounds the total degree. -/
theorem totalDegree_le_of_mem_totalWeightLE [NeZero p] {d : ℕ} (hP : P ∈ totalWeightLE p K n d) :
    P.totalDegree ≤ d := by
  simpa using mem_weightLE_one_iff_totalDegree_le.1 <| weightLE_le_weightLE_nsmul zero_le_one
    (by simp [Nat.one_le_iff_ne_zero, coordWeight_one_ne_zero]) hP

theorem monomialWeight_pos [NeZero p] {I : WittIndex ι n →₀ ℕ} (hI : I ≠ 0) :
    0 < monomialWeight p I :=
  have ⟨v, hv⟩ := Finsupp.ne_iff.1 hI
  (Nat.pos_of_ne_zero hv).trans_le (Finsupp.le_weight _ (coordWeight_one_ne_zero v) I)

variable (p) in
/-- The multidegree of the monomial with exponents `I`: for each `l` its weighted degree
`∑ j, p ^ j * I (l, j)` in the coordinates of the `l`-th Witt vector. -/
def multidegree (I : WittIndex ι n →₀ ℕ) : ι →₀ ℕ :=
  Finsupp.weight (coordWeight p n fun l => Finsupp.single l 1) I

/-- The weight of a monomial is the weight of its multidegree. -/
theorem weight_multidegree (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight ω (multidegree p I) = Finsupp.weight (coordWeight p n ω) I := by
  simp only [multidegree, ← weight_coordWeight_map, Finsupp.weight_single, one_smul]

/-- If all monomials of `P` have the multidegree `d`, then `P` is homogeneous of weight
`∑ l, d l • ω l` when the `l`-th Witt vector is given the weight `ω l`. -/
theorem isWeightedHomogeneous_coordWeight {d : ι →₀ ℕ}
    (hP : P.IsWeightedHomogeneous (coordWeight p n (Finsupp.single · 1)) d) (ω : ι → M) :
    P.IsWeightedHomogeneous (coordWeight p n ω) (d.weight ω) := fun I hI ↦ by
  rw [← weight_multidegree, show multidegree p I = d from hP hI]

variable [Fintype ι]

theorem multidegree_apply (I : WittIndex ι n →₀ ℕ) (l : ι) :
    multidegree p I l = ∑ j : Fin n, p ^ (j : ℕ) * I ⟨l, j⟩ := by
  classical
  simp [multidegree, Finsupp.weight_eq_sum, Fintype.sum_sigma, coordWeight, Finsupp.single_apply,
    mul_comm]

theorem weight_eq_sum_multidegree_smul (ω : ι → M) (I : WittIndex ι n →₀ ℕ) :
    Finsupp.weight (coordWeight p n ω) I = ∑ l, multidegree p I l • ω l := by
  rw [← weight_multidegree, Finsupp.weight_eq_sum]

variable {e : ℕ} (hP : ∀ α ∈ P.support, ∀ l, multidegree p α l ≤ e)
include hP

/-- If every monomial of `P` has weighted degree at most `e` in each Witt vector, then `P` has
weight at most `e • ∑ l, ω l` for all nonnegative weights `ω` of the vectors. -/
theorem mem_weightLE_smul_sum_of_multidegree_le [PartialOrder M] [IsOrderedAddMonoid M] {ω : ι → M}
    (hω : 0 ≤ ω) : P ∈ weightLE K (coordWeight p n ω) (e • ∑ l, ω l) :=
  mem_weightLE.2 fun α hα ↦ by
    rw [weight_eq_sum_multidegree_smul, Finset.smul_sum]
    exact Finset.sum_le_sum fun l _ ↦ nsmul_le_nsmul_left (hω l) (hP α hα l)

/-- If every monomial of `P` has weighted degree at most `e` in each Witt vector, then the total
weight of `P` is at most `e` times the number of vectors. -/
theorem mem_totalWeightLE_of_multidegree_le : P ∈ totalWeightLE p K n (Fintype.card ι * e) := by
  simpa [mul_comm] using mem_weightLE_smul_sum_of_multidegree_le hP (ω := (1 : ι → ℕ)) bot_le

end Weight

/-! ### Evaluation -/

variable (p : ℕ) (K : Type*) [CommRing K] (n : ℕ)

/-- The generic tuple of Witt vectors over the jet ring: the `j`-th coordinate of its `l`-th vector
is the variable `(l, j)` for `j < n`, and zero otherwise. -/
def genericWittPoint : ι → WittVector p (JetRing K ι n) := fun l =>
  WittVector.mk p fun j => if h : j < n then X ⟨l, j, h⟩ else 0

variable {p} in
/-- Evaluation of jet polynomials at a tuple `z` of Witt vectors over a `K`-algebra: the variable
`(l, j)` is sent to the `j`-th coordinate of `z l`. -/
def eval {S : Type*} [CommRing S] [Algebra K S] (z : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] S :=
  aeval fun v => (z v.1).coeff v.2

variable {p K n} {S S' : Type*} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']

theorem coeff_genericWittPoint (v : WittIndex ι n) :
    (genericWittPoint p K n v.1).coeff v.2 = X v := by
  simp [genericWittPoint]

@[simp]
theorem eval_X (z : ι → WittVector p S) (v : WittIndex ι n) :
    eval K n z (X v) = (z v.1).coeff v.2 :=
  aeval_X _ v

/-- Evaluation at the generic tuple over `S` extends the coefficients to `S`. -/
theorem eval_genericWittPoint (F : JetRing K ι n) :
    eval K n (genericWittPoint p S n) F = map (algebraMap K S) F := by
  simp only [eval, coeff_genericWittPoint, map_eq_eval₂Hom_C_comp]
  rfl

/-! ### Evaluation at isobaric points -/

section Isobaric

variable {M : Type*} [AddCommMonoid M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜]
  {ω : ι → M} {z : ι → WittVector p S} {P : JetRing K ι n} {c : M}

/-- If each variable `(l, j)` lies in `ℬ (p ^ j • c)`, then the `l`-th generic vector is isobaric of
weight `c` for `ℬ`. -/
theorem isIsobaricBelow_genericWittPoint {ℬ : M → Submodule K (JetRing S ι n)} {l : ι}
    (h : ∀ j : Fin n, X ⟨l, j⟩ ∈ ℬ (p ^ (j : ℕ) • c)) :
    IsIsobaricBelow ℬ n c (genericWittPoint p S n l) :=
  fun j hj ↦ by simpa [genericWittPoint, hj] using h ⟨j, hj⟩

variable [PartialOrder M]

/-- **Evaluation respects weights.** Let `𝒜` be an increasing multiplicative family, and let each
`z l` be isobaric of weight `ω l`: its `j`-th coordinate lies in `𝒜 (p ^ j • ω l)` for `j < n`.
Then a jet polynomial of `ω`-weight at most `c` has its value at `z` in `𝒜 c`. -/
theorem eval_mem_of_isIsobaricBelow (mono : Monotone 𝒜)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n (ω l) (z l))
    (hP : P ∈ weightLE K (coordWeight p n ω) c) :
    eval K n z P ∈ 𝒜 c :=
  aeval_mem_of_mem_weightLE 𝒜 mono (fun v : WittIndex ι n => hz v.1 v.2 v.2.isLt) hP

variable [IsOrderedAddMonoid M]

/-- Let `𝒜` be an increasing multiplicative family and each `z l` isobaric of weight `c ≥ 0` for
`𝒜`. A jet polynomial of total weight at most `k` has its value at `z` in `𝒜 (k • c)`. -/
theorem eval_mem_nsmul_of_mem_totalWeightLE (mono : Monotone 𝒜) (hc : 0 ≤ c)
    (hz : ∀ l, IsIsobaricBelow 𝒜 n c (z l)) {k : ℕ}
    (hP : P ∈ totalWeightLE p K n k) : eval K n z P ∈ 𝒜 (k • c) :=
  eval_mem_of_isIsobaricBelow mono hz (mem_weightLE_const_of_mem_totalWeightLE hc hP)

end Isobaric

/-! ### Evaluation and Witt arithmetic -/

variable [Fact p.Prime]

theorem eval_zero (F : JetRing K ι n) :
    eval K n (0 : ι → WittVector p K) F = MvPolynomial.constantCoeff F := by
  simp [eval]

/-- Every homomorphism of `K`-algebras from the jet ring is the evaluation at a tuple of Witt
vectors. The proof takes the image of the generic tuple. -/
theorem exists_eval_eq (f : JetRing K ι n →ₐ[K] S) : ∃ z : ι → WittVector p S, eval K n z = f :=
  ⟨map f.toRingHom ∘ genericWittPoint p K n, by ext; simp [coeff_genericWittPoint]⟩

/-- Over an infinite field `K`, a jet polynomial is determined by its values at the tuples of Witt
vectors over `K`. -/
theorem eval_injective {K : Type*} [Field K] [Infinite K] :
    Function.Injective fun (P : JetRing K ι n) (ξ : ι → WittVector p K) => eval K n ξ P := by
  refine fun P Q h => MvPolynomial.funext fun a => ?_
  obtain ⟨ξ, hξ⟩ := exists_eval_eq (p := p) (K := K) (aeval a)
  simpa [hξ] using congrFun h ξ

/-- Over an infinite field `K`, a nonzero jet polynomial has a nonzero value at some tuple of Witt
vectors over `K`. -/
theorem exists_eval_ne_zero {K : Type*} [Field K] [Infinite K] {P : JetRing K ι n} (ne : P ≠ 0) :
    ∃ ξ : ι → WittVector p K, eval K n ξ P ≠ 0 := by
  simpa [_root_.funext_iff] using (eval_injective (p := p)).ne ne

/-- Evaluation at `z` depends only on the first `n` coordinates of each vector `z l`. -/
theorem eval_eq_of_truncate_eq {z z' : ι → WittVector p S}
    (h : ∀ l, WittVector.truncate n (z l) = WittVector.truncate n (z' l)) :
    eval K n z = eval K n z' := by
  ext ⟨l, j⟩
  simpa using congrArg (TruncatedWittVector.coeff j) (h l)

/-- If a homomorphism `f` of `K`-algebras maps the first `n` coordinates of each `z l` to those
of `z' l`, then `f (F z) = F z'` for every jet polynomial `F`. -/
theorem apply_eval_of_truncate_eq (f : S →ₐ[K] S') {z : ι → WittVector p S}
    {z' : ι → WittVector p S'}
    (h : ∀ l, truncate n (WittVector.map (f : S →+* S') (z l)) = truncate n (z' l))
    (F : JetRing K ι n) : f (eval K n z F) = eval K n z' F :=
  eval_eq_of_truncate_eq (K := K) h ▸ comp_aeval_apply ..

end WittJet
