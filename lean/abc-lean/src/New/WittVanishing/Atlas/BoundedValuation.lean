import Lib.Field.PrimeFieldClosure
import Lib.Polynomial.Multivariate.TotalDegree
import Lib.WittJet.Ball

/-!
# Functions of a Witt vector point: degree, and size at valuations

This is the first file on the notions of the Witt vanishing theorem (step 8; the folder is described
in `Atlas.Basic`). It sets up, for Witt vectors mod `p`, the remark that a polynomial of degree `k`
in functions with poles of order at most `h` has a pole of order at most `k h`. Valuations of the
ring of functions take the part of the places of a function field. `S` is an algebra over
`K = 𝔽̄_p`, `x` a tuple of `p`-typical Witt vectors over `S`, of which the first `n` coordinates
count. Coordinate `j` has *weight* `p ^ j`, which Witt sums and products respect, and *degree*
`p ^ j / p ^ (n - 1)`: for `n = 2` both `x₀ ^ p` and `x₁` have weight `p` and degree one. The
division keeps the degrees that occur bounded as `p` grows. An element `G` of `S` has degree at most
`k` if it is a polynomial of that degree in the Witt coordinates of `x` (`valuesDegreeLE`). Main
results: `log v G ≤ k h p ^ (n - 1)` for every real valuation `v` and every bound
`h ≥ 0` on `x` (`BoundedValuation.mem_ball`), and a common denominator of `x` gives one of `G`
(`pow_mul_mem_of_mem_valuesWeightLE`).

Notation from `Lib.WittJet`: a Witt vector `y` is *bounded by* `c` for a family `𝒜` of submodules if
`y_j ∈ 𝒜 (p ^ j • c)` for `j < n` (`IsIsobaricBelow`). For the balls `v.ball K r` of all `G` with
`v G ≤ exp r` this is *size at most* `c` (`WittSizeLE`). In characteristic `p` the ghost component
`ghostComponent m y` is `y₀ ^ p ^ m`.
-/

open MvPolynomial WittJet Valuation
open scoped NNReal

noncomputable section

namespace WittVanishing

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] [Algebra 𝔽̄_[p] S]
  {η η' : Type} (n k : ℕ)

variable (S) in
/-- The map `σ : A → W(K)` of constants followed by `W(K) → W(S)`. -/
abbrev baseChange {A : Type} [CommRing A] (σ : A →+* WittVector p 𝔽̄_[p]) :
    A →+* WittVector p S :=
  (WittVector.map (algebraMap 𝔽̄_[p] S)).comp σ

/-! ### Functions of bounded degree -/

/-- The values at `x` of the polynomials of weight at most `k` in the first `n` Witt coordinates,
where the coordinate `j` has the weight `p ^ j`. -/
def valuesWeightLE (x : η → WittVector p S) (k : ℕ) : Submodule 𝔽̄_[p] S :=
  (totalWeightLE p 𝔽̄_[p] n k).map (eval 𝔽̄_[p] _ x).toLinearMap

/-- The functions of degree at most `k`: the values at `x` of the polynomials of weight at most
`k p ^ (n - 1)`, so that the last coordinates have degree one. -/
abbrev valuesDegreeLE (x : η → WittVector p S) : Submodule 𝔽̄_[p] S :=
  valuesWeightLE n x (k * p ^ (n - 1))

variable {n k} {k' : ℕ} {x : η → WittVector p S} {G : S}

/-- Weights add in a product, and `1` has weight at most `0`. The class asks no more; the family is
a filtration (`valuesWeightLE_mono`), not a grading. -/
instance : SetLike.GradedMonoid (valuesWeightLE n x) := .map _

/-- A larger weight allows more polynomials. -/
theorem valuesWeightLE_mono : Monotone (valuesWeightLE n x) :=
  fun _ _ le ↦ Submodule.map_mono (weightLE_mono le)

variable (n x) in
/-- The coordinate `j` of `x l` has weight `p ^ j`, so `x l` is bounded by `1` for the filtration by
weight. -/
theorem isIsobaricBelow_valuesWeightLE (l) : (x l).IsIsobaricBelow (valuesWeightLE n x) n 1 :=
  fun j hj ↦ ⟨_, X_mem_weightLE (σ := WittIndex _ n) ⟨l, j, hj⟩, WittJet.eval_X ..⟩

/-- If all `x l` are bounded by `c ≥ 0` (`IsIsobaricBelow`) for an increasing multiplicative family
`𝒜`, the values of the polynomials of weight at most `k` lie in `𝒜 (k • c)`. -/
theorem valuesWeightLE_le {M : Type} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    {𝒜 : M → Submodule 𝔽̄_[p] S} [SetLike.GradedMonoid 𝒜] (mono : Monotone 𝒜) {c : M} (hc : 0 ≤ c)
    (hx : ∀ l, (x l).IsIsobaricBelow 𝒜 n c) : valuesWeightLE n x k ≤ 𝒜 (k • c) :=
  Submodule.map_le_iff_le_comap.2 fun _ ↦ eval_mem_nsmul_of_mem_totalWeightLE mono hc hx

/-- **Clearing a common denominator.** Let `𝒜` be a family of subspaces of `S` with `1 ∈ 𝒜 0` and
`𝒜 c * 𝒜 c' ⊆ 𝒜 (c + c')`, such as the forms of each degree, and let `s ∈ 𝒜 c`. For `j < n` let
`s ^ p ^ j` times the Witt coordinate `j` of each `x l` lie in `𝒜 (p ^ j c)`; these products are the
coordinates of `[s] x l`, for the Teichmüller vector `[s]` (`IsIsobaricBelow`). If `G` is a
polynomial of weight at most `k` in these coordinates of `x`, the coordinate `j` having the weight
`p ^ j`, then `s ^ k G ∈ 𝒜 (k c)`. Used in `OneDenominator.ReductionToForms`. -/
theorem pow_mul_mem_of_mem_valuesWeightLE {𝒜 : ℝ → Submodule 𝔽̄_[p] S} [SetLike.GradedMonoid 𝒜]
    {s : S} {c} (hs : s ∈ 𝒜 c) (hx : ∀ l, (.teichmuller p s * x l).IsIsobaricBelow 𝒜 n c)
    (hG : G ∈ valuesWeightLE n x k) : s ^ k * G ∈ 𝒜 (k * c) := by
  -- The `G` for which this holds form an increasing family `ℬ`, and `x l` is bounded by one for it.
  let ℬ (i : ℕ) := (𝒜 (i * c)).comap (LinearMap.mulLeft 𝔽̄_[p] (s ^ i))
  have : SetLike.GradedMonoid ℬ :=
    { one_mem := by simp [ℬ, SetLike.one_mem_graded]
      mul_mem _ _ _ _ ha hb := by
        simpa [ℬ, pow_add, add_mul, mul_assoc, mul_left_comm] using
          SetLike.mul_mem_graded (A := 𝒜) ha hb }
  have mono : Monotone ℬ := monotone_nat_of_le_succ fun i a ha ↦ by
    simpa [ℬ, pow_succ', add_mul, add_comm, mul_assoc] using SetLike.mul_mem_graded hs ha
  have isobaric (l) : (x l).IsIsobaricBelow ℬ n 1 := fun j hj ↦ by
    simpa [ℬ, WittVector.coeff_teichmuller_mul] using hx l j hj
  simpa [ℬ] using valuesWeightLE_le mono zero_le_one isobaric hG

theorem valuesDegreeLE_mono (hk : k ≤ k') : valuesDegreeLE n k x ≤ valuesDegreeLE n k' x :=
  valuesWeightLE_mono (by gcongr)

/-- A function of weight at most `k` for some coordinates of `x` has weight at most `k` for `x`. -/
theorem valuesWeightLE_comp_le (f : η' → η) :
    valuesWeightLE n (x ∘ f) k ≤ valuesWeightLE n x k := by
  simpa using! valuesWeightLE_le valuesWeightLE_mono zero_le_one
    fun l ↦ isIsobaricBelow_valuesWeightLE n x (f l)

theorem one_mem_valuesDegreeLE : 1 ∈ valuesDegreeLE n k x :=
  valuesWeightLE_mono bot_le (SetLike.one_mem_graded _)

/-- Degrees add in a product. -/
theorem mul_mem_valuesDegreeLE {G' : S} (hG : G ∈ valuesDegreeLE n k x)
    (hG' : G' ∈ valuesDegreeLE n k' x) : G * G' ∈ valuesDegreeLE n (k + k') x := by
  simpa only [← add_mul] using SetLike.mul_mem_graded (A := valuesWeightLE n x) hG hG'

/-- For `n > 0` the ghost component `(x l)₀ ^ p ^ (n - 1)` of an entry has degree at most one. -/
theorem ghostComponent_mem_valuesDegreeLE [CharP S p] (hn : 0 < n) (l) :
    WittVector.ghostComponent (n - 1) (x l) ∈ valuesDegreeLE n 1 x := by
  simpa [valuesDegreeLE] using (isIsobaricBelow_valuesWeightLE n x l).ghostComponent_mem hn (n - 1)

/-! ### Valuations -/

/-- Every real valuation of an `𝔽̄_p`-algebra is trivial on `𝔽̄_p`. It is so on the finite field
`𝔽_p`, and an element of value other than `0, 1` is then transcendental over `𝔽_p`. -/
instance (v : Valuation S ℝ≥0) : v.IsTrivialOn 𝔽̄_[p] where
  eq_one a ha := by_contra fun ne ↦
    (v.comap (algebraMap 𝔽̄_[p] S)).transcendental_of_ne_one (ZMod p) a ha ne
      (Algebra.IsAlgebraic.isAlgebraic a)

variable (n) in
/-- A real valuation `v` of `S` with a number `h ≥ 0` such that the Witt coordinates of the point
`x` satisfy `log v ((x l).coeff j) ≤ h p ^ j` for `j < n`. It plays the role of a place of a
function field, or a point of the Berkovich space of `S`, with a bound for `log⁺ |x|`. Example:
`S = K[t]`, `x` the Teichmüller vector of `t`, `v G = exp (deg G)` and `h = 1`; or
`v G = exp (-ord₀ G)` and any `h ≥ 0`. -/
structure BoundedValuation (x : η → WittVector p S) where
  /-- The valuation. -/
  v : Valuation S ℝ≥0
  /-- A logarithmic bound for the first `n` Witt coordinates of each `x l`; comments call it `h`. -/
  bound : ℝ≥0
  /-- Each `x l` has size at most `bound`. -/
  le : ∀ l, v.WittSizeLE 𝔽̄_[p] n bound (x l)

namespace BoundedValuation

variable (V : BoundedValuation n x)

/-- Decay of order at least `k` at `V = (v, h)`: the `G` with `log v G ≤ -k h p ^ (n - 1)`, the
negative of the bound that every function of degree at most `k` obeys (`mem_ball`). So if `G`
decays to order `k`, then `v (G G') ≤ 1` for every `G'` of degree at most `k`, just as if `v G` were
zero. A larger `h` asks for more, and for `h = 0` decay is only `v G ≤ 1`.
For `v = exp (-ord₀)` on `K[t]`, `h = 1` and `n = 1` this is vanishing to order `k` at `0`. -/
abbrev decayGE (k : ℕ) : Submodule 𝔽̄_[p] S := V.v.ball 𝔽̄_[p] (-(k * V.bound) * p ^ (n - 1))

/-- **The trivial bound.** A function of weight at most `w` has value at most `exp (w h)`. For
degree at most `k`, that is weight `k p ^ (n - 1)`, the bound is `exp (k h p ^ (n - 1))`. -/
theorem mem_ball {w : ℕ} (hG : G ∈ valuesWeightLE n x w) :
    G ∈ V.v.ball 𝔽̄_[p] (w * V.bound) := by
  simpa using valuesWeightLE_le ball_mono V.bound.coe_nonneg V.le hG

end BoundedValuation

end WittVanishing
