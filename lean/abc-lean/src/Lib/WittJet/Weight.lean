import Mathlib

/-!
# Multiplicative families and weight filtrations on polynomial rings

This file is the calculus of weighted degrees and weighted orders of polynomials in several
variables, on which the weights of Witt coordinates rest (see `Lib.WittJet.Basic` for the folder).
Let `R` be a commutative semiring and let `w` give each variable a weight in an ordered monoid `M`;
the weight of a monomial is the sum of the weights of its factors. The polynomials all of whose
monomials have weight at most `c` form `weightLE R w c`, and those with weight at least `c` form
`weightGE R w c`. If `X` and `Y` have the weights `1` and `2`, then `X²Y + Y³` has weighted degree
`6` and weighted order `4`.

A family `𝒜 c` of submodules of an algebra is *multiplicative* if `1 ∈ 𝒜 0` and
`𝒜 c * 𝒜 c' ⊆ 𝒜 (c + c')` (Mathlib's `SetLike.GradedMonoid`), that is, if the sums `∑ 𝒜 c * t ^ c`
form a ring (`SetLike.reesRing`); the polynomials homogeneous of degree `c` and those of degree at
most `c` are examples. The main result is `eval₂_mem_of_mem_weightLE`: if `𝒜` is multiplicative and
increasing, with the coefficients in `𝒜 0`, then substituting elements of `𝒜 (w v)` for the
variables `v` maps `weightLE R w c` into `𝒜 c`. Bounds for different weights are compared by
`weightLE_le_weightLE_nsmul`. The file ends with the dimension count that produces auxiliary
polynomials (`exists_ne_zero_forall_eq_zero_of_card_lt`).
-/

/-! ### Multiplicative families -/

section Family

open SetLike

variable {K A B M : Type*} [CommSemiring K] [CommSemiring A] [Algebra K A] [AddCommMonoid M]
  {𝒜 : M → Submodule K A}

/-- The image of a multiplicative family under a homomorphism is multiplicative. -/
instance SetLike.GradedMonoid.map [CommSemiring B] [Algebra K B] [GradedMonoid 𝒜]
    (f : A →ₐ[K] B) : GradedMonoid fun c ↦ (𝒜 c).map f.toLinearMap where
  one_mem := ⟨1, one_mem_graded 𝒜, map_one f⟩
  mul_mem := by
    rintro _ _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem_graded ha hb, map_mul f a b⟩

variable (𝒜) [GradedMonoid 𝒜]

/-- In a multiplicative family of submodules, the `m`-th power of the piece of weight `c` lies in
the piece of weight `m • c`. -/
theorem Submodule.graded_pow_le (c : M) (m : ℕ) : 𝒜 c ^ m ≤ 𝒜 (m • c) := by
  induction m with
  | zero => simpa using one_mem_graded 𝒜
  | succ m ih =>
    rw [succ_nsmul]
    exact mul_le.mpr fun _ hx _ hy => mul_mem_graded (ih hx) hy

/-- The Rees ring `∑ 𝒜 c * t ^ c` of a multiplicative family `𝒜`, where `t` is a formal variable:
the elements of the monoid algebra whose coefficient of `t ^ c` lies in `𝒜 c` for all `c`. -/
noncomputable def SetLike.reesRing : Subalgebra K (AddMonoidAlgebra A M) where
  carrier := {f | ∀ c, f.coeff c ∈ 𝒜 c}
  add_mem' hf hg c := add_mem (hf c) (hg c)
  mul_mem' hf hg c := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    refine sum_mem fun a _ => sum_mem fun b _ => ite_mem.mpr ⟨?_, fun _ => zero_mem _⟩
    rintro rfl
    exact mul_mem_graded (hf a) (hg b)
  algebraMap_mem' a := (Finsupp.comap_lsingle_submodule 𝒜 0).ge (algebraMap_mem_graded 𝒜 a)

theorem SetLike.single_mem_reesRing {c : M} {a : A} : .single c a ∈ reesRing 𝒜 ↔ a ∈ 𝒜 c :=
  SetLike.ext_iff.1 (Finsupp.comap_lsingle_submodule 𝒜 c) a

end Family

namespace MvPolynomial

variable {σ M R : Type*} [CommSemiring R] [AddCommMonoid M] {w : σ → M} {c c' : M}
  {f g : MvPolynomial σ R}

attribute [instance] WeightedHomogeneousSubmodule.gradedMonoid

/-! ### The filtrations -/

section Filtration

variable (R) [PartialOrder M]

/-- The polynomials of weighted degree at most `c`: all their monomials have weight at most `c`, for
the weights `w` of the variables. -/
noncomputable def weightLE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | Finsupp.weight w a ≤ c}

/-- The polynomials of weighted order at least `c` at the origin: all their monomials have weight at
least `c`, for the weights `w` of the variables. -/
noncomputable def weightGE (w : σ → M) (c : M) : Submodule R (MvPolynomial σ R) :=
  restrictSupport R {a | c ≤ Finsupp.weight w a}

variable {R}

theorem mem_weightLE : f ∈ weightLE R w c ↔ ∀ a ∈ f.support, Finsupp.weight w a ≤ c :=
  mem_restrictSupport_iff R

theorem mem_weightGE : f ∈ weightGE R w c ↔ ∀ a ∈ f.support, c ≤ Finsupp.weight w a :=
  mem_restrictSupport_iff R

/-- When every variable has weight one, the weighted degree is the total degree. -/
theorem mem_weightLE_one_iff_totalDegree_le {d : ℕ} :
    f ∈ weightLE R (1 : σ → ℕ) d ↔ f.totalDegree ≤ d := by
  simp [mem_weightLE, totalDegree, Finsupp.weight_apply]

theorem monomial_mem_weightLE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightLE R w (Finsupp.weight w a) := by
  simp [weightLE]

theorem monomial_mem_weightGE (a : σ →₀ ℕ) (r : R) :
    monomial a r ∈ weightGE R w (Finsupp.weight w a) :=
  monomial_mem_weightLE (M := Mᵒᵈ) a r

theorem X_mem_weightLE (v : σ) : X v ∈ weightLE R w (w v) := by
  simp [X, weightLE, Finsupp.weight_single]

theorem X_mem_weightGE (v : σ) : X v ∈ weightGE R w (w v) :=
  X_mem_weightLE (M := Mᵒᵈ) v

theorem weightLE_mono : Monotone (weightLE R w) :=
  fun _ _ h => restrictSupport_mono R fun _ ha => ha.trans h

/-- If the order on the weights is directed, every polynomial has a bound on its weighted degree. -/
theorem exists_mem_weightLE [IsDirectedOrder M] (w : σ → M) (f : MvPolynomial σ R) :
    ∃ c, f ∈ weightLE R w c :=
  (f.support.finite_toSet.image (Finsupp.weight w)).bddAbove.imp fun _ hc ↦
    mem_weightLE.2 fun a ha ↦ hc ⟨a, ha, rfl⟩

variable [IsOrderedAddMonoid M]

/-- **Change of weights.** Let `w'` be weights in the natural numbers, and let `w v ≤ w' v • c` for
each variable `v`, where `c ≥ 0`. A polynomial of `w'`-weight at most `d` has `w`-weight at most
`d • c`. -/
theorem weightLE_le_weightLE_nsmul {w' : σ → ℕ} {d : ℕ} (hc : 0 ≤ c) (le : ∀ v, w v ≤ w' v • c) :
    weightLE R w' d ≤ weightLE R w (d • c) :=
  restrictSupport_mono R fun a ha ↦ calc
    a.weight w ≤ a.weight w' • c := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
      grw [le]
    _ ≤ d • c := nsmul_le_nsmul_left hc ha

/-- A polynomial of total degree at most `d` has weighted degree at most `d • c` if all variables
have weight at most `c`, where `c ≥ 0`. -/
theorem mem_weightLE_of_totalDegree_le {d : ℕ} (hc : 0 ≤ c) (hf : f.totalDegree ≤ d)
    (hw : ∀ v, w v ≤ c := by simp) : f ∈ weightLE R w (d • c) :=
  weightLE_le_weightLE_nsmul hc (by simpa) (mem_weightLE_one_iff_totalDegree_le.2 hf)

/-! ### Products -/

/-- The weighted degree of a product is at most the sum of the weighted degrees. -/
instance gradedMonoid_weightLE (w : σ → M) : SetLike.GradedMonoid (weightLE R w) where
  one_mem := monomial_mem_weightLE 0 1
  mul_mem _ _ _ _ hf hg := restrictSupport_mono R
    (Set.add_subset_iff.2 fun _ ha _ hb ↦ (map_add ..).trans_le (add_le_add ha hb))
    ((restrictSupport_add ..).ge (Submodule.mul_mem_mul hf hg))

/-- The weighted order of a product is at least the sum of the weighted orders. -/
instance gradedMonoid_weightGE (w : σ → M) : SetLike.GradedMonoid (weightGE R w) :=
  gradedMonoid_weightLE (M := Mᵒᵈ) w

end Filtration

/-! ### Substitutions -/

section Substitution

variable {A τ : Type*} [CommSemiring A] [SetLike τ A] [AddSubmonoidClass τ A] (𝒜 : M → τ)
  [SetLike.GradedMonoid 𝒜] {φ : R →+* A} {x : σ → A}

/-- Let `𝒜` be a multiplicative family and `f` a polynomial that is homogeneous of weight `c`. If
the coefficients are mapped into `𝒜 0` and each variable `v` into `𝒜 (w v)`, then the value of `f`
lies in `𝒜 c`. -/
theorem IsWeightedHomogeneous.eval₂_mem (hf : f.IsWeightedHomogeneous w c) (hφ : ∀ r, φ r ∈ 𝒜 0)
    (hx : ∀ v, x v ∈ 𝒜 (w v)) : eval₂ φ x f ∈ 𝒜 c := by
  rw [eval₂_eq]
  refine sum_mem fun a ha => ?_
  rw [← hf (mem_support_iff.mp ha), ← zero_add (Finsupp.weight w a), Finsupp.weight_apply]
  exact SetLike.mul_mem_graded (hφ _) (SetLike.prod_pow_mem_graded 𝒜 w x a fun v _ => hx v)

/-- **Substitution respects weights.** Let `𝒜` be an increasing multiplicative family and `f` a
polynomial of weighted degree at most `c`. If the coefficients are mapped into `𝒜 0` and each
variable `v` into `𝒜 (w v)`, then the value of `f` lies in `𝒜 c`. For lower bounds on the weight,
apply this to `Mᵒᵈ`. -/
theorem eval₂_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone fun c ↦ (𝒜 c : Set A))
    (hφ : ∀ r, φ r ∈ 𝒜 0) (hx : ∀ v, x v ∈ 𝒜 (w v)) (hf : f ∈ weightLE R w c) :
    eval₂ φ x f ∈ 𝒜 c := by
  rw [f.as_sum, eval₂_sum]
  exact sum_mem fun a ha => mono (mem_weightLE.mp hf a ha)
    ((isWeightedHomogeneous_monomial w a _ rfl).eval₂_mem 𝒜 hφ hx)

variable [Algebra R A] (ℬ : M → Submodule R A) [SetLike.GradedMonoid ℬ]

/-- Let `ℬ` be a multiplicative family of submodules of an algebra. If `f` is homogeneous of weight
`c` and `x v ∈ ℬ (w v)` for each variable `v`, then `f(x) ∈ ℬ c`. -/
theorem IsWeightedHomogeneous.aeval_mem (hf : f.IsWeightedHomogeneous w c)
    (hx : ∀ v, x v ∈ ℬ (w v)) : aeval x f ∈ ℬ c :=
  hf.eval₂_mem ℬ (SetLike.algebraMap_mem_graded ℬ) hx

/-- Let `ℬ` be an increasing multiplicative family of submodules of an algebra. If `f` has weighted
degree at most `c` and `x v ∈ ℬ (w v)` for each variable `v`, then `f(x) ∈ ℬ c`. -/
theorem aeval_mem_of_mem_weightLE [PartialOrder M] (mono : Monotone ℬ) (hx : ∀ v, x v ∈ ℬ (w v))
    (hf : f ∈ weightLE R w c) : aeval x f ∈ ℬ c :=
  eval₂_mem_of_mem_weightLE ℬ mono (SetLike.algebraMap_mem_graded ℬ) hx hf

end Substitution

/-! ### Counting dimensions -/

/-- **More unknowns than conditions.** Over a field, if a set `S` of monomials has more elements
than there are linear conditions `f c P = 0`, then some nonzero polynomial `P` with all its
monomials in `S` satisfies all the conditions. This is Siegel's lemma without heights. -/
theorem exists_ne_zero_forall_eq_zero_of_card_lt {σ K C : Type*} [Field K] {S : Set (σ →₀ ℕ)}
    (f : C → Module.Dual K (MvPolynomial σ K)) (fewer : ENat.card C < S.encard) :
    ∃ P ∈ restrictSupport K S, P ≠ 0 ∧ ∀ c, f c P = 0 := by
  -- Otherwise the monomials have independent images in `C → K`.
  have : Finite C := ENat.card_lt_top.1 fewer.lt_top
  let Φ := LinearMap.pi f ∘ₗ (restrictSupport K S).subtype
  obtain ⟨P, solves, ne_zero⟩ := Φ.ker.ne_bot_iff.1 fun injective ↦ fewer.not_ge <| by
    have independent := (basisRestrictSupport K S).linearIndependent.map' Φ injective
    simpa [rank_pi] using Cardinal.toENat.monotone' independent.cardinal_lift_le_rank
  exact ⟨P, P.2, by simpa, congrFun solves⟩

end MvPolynomial
