import Lib.WittJet.Order

/-!
# The level of a jet polynomial

This file gives the filtration along which the count for auxiliary polynomials
(`AuxiliaryPolynomial.SiegelLemma`) compares unknowns and conditions. Let `p` be a prime and `K` a
commutative ring of characteristic `p`. A jet polynomial (`JetRing K ι n`) is a polynomial over `K`
in the first `n` coordinates of Witt vectors `x l`, indexed by the pairs `(l, j)` (`WittIndex`).
Give the coordinate `j` the level `j p ^ j` (`levelWeight`), its weight `p ^ j` times its order `j`
as a derivative. A polynomial has level at most `s` if all its monomials have (`weightLE`, which
takes any grading). Main result: the substitution `F ∘ Ξ` (`pullback`) of a polynomial map `Ξ` over
`W(K)` does not raise the level (`pullback_mem_weightLE_levelWeight`).

The level counts differentials. Under `x = u w` the coordinate `x₁` becomes `u₀ ^ p w₁ + u₁ w₀ ^ p`,
of level `p`. Also `(x + y)₁` is `x₁ + y₁` plus a carry in `x₀, y₀` of level `0`, and `(x y)₂` has
the term `x₁ ^ p y₁ ^ p` of level `p p + p p = 2 p ^ 2`, as `d² (x y)` has `dx dy`. The proof shows
that sums and products keep the property that the coordinate `j` has weight `p ^ j (c + j t)`
(`IsIsobaricWithPole`), where a product adds the two numbers `c`; the level is the case `c = 0`,
`t = 1`, and `Abc.SlopeTwo` uses sizes at a valuation.
For a product (`IsIsobaricWithPole.mul`) write `x = [x₀] + V x'`, so that
`x y = [x₀] y + V (x' * F y)` for Verschiebung `V` and Frobenius `F`, and induct on the depth.
At such vectors a monomial of weight `D` and level `L` has the weight `D c + L t`
(`eval_mem_of_isIsobaricWithPole`).
-/

open MvPolynomial

noncomputable section

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {K S M : Type*} [CommRing K] [CommRing S] [Algebra K S]
  [AddCommMonoid M] {𝒜 : M → Submodule K S} {n : ℕ} {c c' t : M} {x y : WittVector p S}

variable (𝒜 n c t x) in
/-- The Witt vector `x` has the weight `c`, and each order of derivative costs `t`: for `j < n` the
coordinate `j`, which acts as a derivative of order `j`, lies in `𝒜 (p ^ j (c + j t))`. The case
`t = 0` is `IsIsobaricBelow`. For balls and `c = 0` it describes an integer whose derivative has a
pole of logarithmic size at most `t`, as the different allows at a ramified prime. -/
def IsIsobaricWithPole : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • (c + j • t))

omit [Fact p.Prime] in
theorem isIsobaricWithPole_two : x.IsIsobaricWithPole 𝒜 2 c t ↔
    x.coeff 0 ∈ 𝒜 c ∧ x.coeff 1 ∈ 𝒜 (p • (c + t)) := by
  simp [IsIsobaricWithPole, Nat.le_one_iff_eq_zero_or_eq_one, -smul_add]

variable [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜) (ht : 0 ≤ t)
include mono ht

omit [Fact p.Prime] in
theorem IsIsobaricBelow.withPole (hx : x.IsIsobaricBelow 𝒜 n c) : x.IsIsobaricWithPole 𝒜 n c t :=
  fun j hj ↦ hx.mono mono (le_add_of_nonneg_right (nsmul_nonneg ht j)) j hj

/-- For an increasing multiplicative family and `t ≥ 0`, sums keep the weight `c` and the cost `t`:
the coordinate `j` of a sum reads only the coordinates up to `j`, which have weight `c + j t`. -/
theorem IsIsobaricWithPole.add [SetLike.GradedMonoid 𝒜] (hx : x.IsIsobaricWithPole 𝒜 n c t)
    (hy : y.IsIsobaricWithPole 𝒜 n c t) : (x + y).IsIsobaricWithPole 𝒜 n c t := by
  intro j hj
  have isobaric {z : WittVector p S} (hz : z.IsIsobaricWithPole 𝒜 n c t) :
      z.IsIsobaricBelow 𝒜 (j + 1) (c + j • t) :=
    fun a ha ↦ mono (by grw [nsmul_le_nsmul_left ht (Nat.le_of_lt_succ ha)]) (hz a (by omega))
  exact (isobaric hx).add (isobaric hy) j j.lt_succ_self

/-- **A bound of Leibniz type.** Let `S` have characteristic `p`, let `t ≥ 0`, and let the
submodules `𝒜 a` of `S` increase with `a`, with `1 ∈ 𝒜 0` and `𝒜 a * 𝒜 b ⊆ 𝒜 (a + b)`. For `j < n`
let the coordinates `j` of `x` and `y` lie in `𝒜 (p ^ j (c + j t))` and `𝒜 (p ^ j (c' + j t))`. Then
that of `x y` lies in `𝒜 (p ^ j (c + c' + j t))`: the cost `t` of a derivative does not grow. -/
theorem IsIsobaricWithPole.mul [SetLike.GradedMonoid 𝒜] [CharP S p]
    (hx : x.IsIsobaricWithPole 𝒜 n c t) (hy : y.IsIsobaricWithPole 𝒜 n c' t) :
    (x * y).IsIsobaricWithPole 𝒜 n (c + c') t := by
  -- Induct on the depth. With `x = [x₀] + V x'` we have `x y = [x₀] y + V (x' * F y)`.
  induction n generalizing x y c c' t with
  | zero => exact nofun
  | succ n ih =>
  let x' := x.shift 1
  have split : teichmuller p (x.coeff 0) + verschiebung x' = x := by
    ext j
    rw [coeff_add_of_disjoint _ _ _ (by rintro (_ | _) <;> simp [teichmuller_coeff_pos])]
    cases j <;> simp [x', teichmuller_coeff_pos, shift_coeff, add_comm]
  rw [← split, add_mul, ← verschiebung_mul_frobenius]
  refine .add mono ht (fun j hj ↦ ?_) ?_
  · -- The first term has the coordinates `x₀ ^ p ^ j * y_j`.
    simpa [coeff_teichmuller_mul, add_assoc] using
      SetLike.mul_mem_graded (SetLike.pow_mem_graded (p ^ j) (hx 0 n.succ_pos)) (hy j hj)
  -- The factors `x'` and `F y` have the coordinates `x_(j + 1)` and `y_j ^ p`.
  have shifted : x'.IsIsobaricWithPole 𝒜 n (p • (c + t)) (p • t) :=
    fun j hj ↦ mono (le_of_eq (by module)) (hx (1 + j) (by omega))
  have power : (frobenius y).IsIsobaricWithPole 𝒜 n (p • c') (p • t) := fun j hj ↦ by
    rw [coeff_frobenius_charP]
    exact mono (le_of_eq (by module)) (SetLike.pow_mem_graded p (hy j (by omega)))
  rintro (_ | j) hj
  · simp
  · exact mono (le_of_eq (by module)) (ih (nsmul_nonneg ht p) shifted power j (by omega))

end WittVector

namespace WittJet

open WittVector

variable {ι κ : Type*}

/-- The level `j * p ^ j` of the coordinate `j` of the Witt vector `l`; the level of a monomial is
the sum of those of its factors. For example `x₀ ^ a` has level `0`, and `x₀ ^ a * x₁ ^ b` has level
`p * b`, which counts the factors `x₁` as one counts differentials `dx`. -/
def levelWeight (p : ℕ) (n : ℕ) : WittIndex ι n → ℕ := fun v => v.2 * p ^ (v.2 : ℕ)

variable {p : ℕ} {K : Type*} [CommRing K]

/-- Let the vectors `z l` have the weight `c`, with the cost `t` for each order of derivative. At
`z` a monomial of weight `D` and level `L` has its value in `𝒜 (D c + L t)`, for an increasing
multiplicative family `𝒜`. So `F(z) ∈ 𝒜 μ` if `μ` bounds these numbers for the terms of `F`. -/
theorem eval_mem_of_isIsobaricWithPole {S M : Type*} [CommRing S] [Algebra K S] [AddCommMonoid M]
    [PartialOrder M] {𝒜 : M → Submodule K S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {n : ℕ}
    {c t μ : M} {z : ι → WittVector p S} (hz : ∀ l, (z l).IsIsobaricWithPole 𝒜 n c t)
    {F : JetRing K ι n}
    (hF : ∀ α ∈ F.support, monomialWeight p α • c + α.weight (levelWeight p n) • t ≤ μ) :
    eval K n z F ∈ 𝒜 μ := by
  -- Grade by the weights of the coordinates of `z`; that of a monomial is `D c + L t`.
  let w : WittIndex ι n → M := fun ⟨_, j⟩ ↦ p ^ j.val • (c + j.val • t)
  have weight_eq (α : WittIndex ι n →₀ ℕ) :
      α.weight w = monomialWeight p α • c + α.weight (levelWeight p n) • t := by
    simp [w, Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, Finset.sum_add_distrib,
      smul_smul, coordWeight, levelWeight, mul_comm]
  exact aeval_mem_of_mem_weightLE (w := w) 𝒜 mono (fun ⟨l, j⟩ ↦ hz l j j.2)
    (mem_weightLE.2 fun α hα ↦ (weight_eq α).trans_le (hF α hα))

variable [Fact p.Prime] [CharP K p]

/-- **Polynomial substitutions do not raise the level.** If the jet polynomial `F` has level at most
`s` and `Ξ` is a polynomial map over `W(K)`, then `F ∘ Ξ` has level at most `s`. -/
theorem pullback_mem_weightLE_levelWeight {n : ℕ}
    (Ξ : κ → MvPolynomial ι (WittVector p K)) {F : JetRing K κ n} {s : ℕ}
    (hF : F ∈ weightLE K (levelWeight p n) s) :
    pullback n Ξ F ∈ weightLE K (levelWeight p n) s := by
  -- Let `𝒜` be the filtration by the level. The value of a polynomial at the generic vectors has
  -- its coordinate `j` in `𝒜 (p ^ j * j)`, by induction on the polynomial.
  let 𝒜 := weightLE K (levelWeight (ι := ι) p n)
  have mono : Monotone 𝒜 := weightLE_mono
  let x : ι → _ := genericWittPoint p K n
  have generic (l) : (x l).IsIsobaricWithPole 𝒜 n 0 1 := fun j hj ↦ by
    simpa [x, genericWittPoint, hj, levelWeight, mul_comm] using
      X_mem_weightLE (w := levelWeight p n) ⟨l, j, hj⟩
  have value (f) : (eval₂ (WittVector.map C) x f).IsIsobaricWithPole 𝒜 n 0 1 := by
    induction f using MvPolynomial.induction_on with
    | C a => simpa using (IsIsobaricBelow.const a).withPole mono zero_le
    | add f g hf hg => simpa using hf.add mono zero_le hg
    | mul_X f l hf => simpa using hf.mul mono zero_le (generic l)
  exact eval_mem_of_isIsobaricWithPole mono (fun l ↦ value (Ξ l)) fun α hα ↦ by simpa using hF hα

end WittJet
