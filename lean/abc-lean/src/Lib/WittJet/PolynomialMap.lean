import Lib.WittJet.Order

/-!
# Polynomial maps on Witt vectors with values in a vector space

This file is linear algebra for jet duality, in the proof of the Witt vanishing theorem (step 8): it
follows the coefficients of vector-valued polynomials in Witt coordinates. A point `ξ` is a tuple of
`p`-typical Witt vectors `ξ l` over a field `K`, and `ξ ^ I` is a monomial in the first `n`
coordinates of each `ξ l`. Here a *polynomial map* is a finite sum `ξ ↦ ∑ ξ ^ I • u I` with the
`u I` in a `K`-vector space `V` (`polynomialMap`), such as `ξ ↦ u + ξ₀ ξ₁ • u'` for one Witt vector;
it is not a tuple of polynomials over `W(K)`. Given subspaces `A I`, the maps with all `u I ∈ A I`
form the space `polynomialMaps p A`. In use the map is a translation operator, and `A I` consists of
operators that raise the order of a distribution by at most the weight of `ξ ^ I` plus a
constant, like the terms of Taylor's formula
(`New.WittVanishing.JetDuality.WittAction.Translation`).

Main result (`coeff_mem_of_forall_polynomialMap_mem`): if `K` is infinite, a subspace that contains
the values at all points where a fixed nonzero polynomial does not vanish contains all coefficients.
We also expand products (`mul_mem_polynomialMaps`), translates (`add_mem_polynomialMaps`) and values
of multilinear maps (`map_polynomialMap`).
-/

open MvPolynomial

noncomputable section

/-- The value of a linear map at `P` is the sum, over the monomials of `P`, of the coefficient times
the value at the monomial. -/
theorem MvPolynomial.map_eq_sum {σ S V : Type*} [CommSemiring S] [AddCommMonoid V] [Module S V]
    (f : MvPolynomial σ S →ₗ[S] V) (P : MvPolynomial σ S) :
    f P = ∑ I ∈ P.support, P.coeff I • f (monomial I 1) := by
  simp only [← map_smul, ← map_sum, smul_eq_mul, mul_one, support_sum_monomial_coeff]

namespace WittJet

variable {ι : Type*} {p : ℕ} {K : Type*} [Field K] {n : ℕ} {V V' : Type*}
  [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
  {A : (WittIndex ι n →₀ ℕ) → Submodule K V} {f : (ι → WittVector p K) → V}
  {u : (WittIndex ι n →₀ ℕ) →₀ V} {C : Submodule K V}

variable (p K) in
/-- The polynomial map `ξ ↦ ∑ ξ ^ I • u I` on tuples of Witt vectors, as a linear function of its
finitely many nonzero coefficients `u I ∈ V`. Here `ξ ^ I` is the product, over all `l` and all
`j < n`, of the `j`-th Witt coordinate of `ξ l` to the power `I (l, j)`. -/
def polynomialMap : ((WittIndex ι n →₀ ℕ) →₀ V) →ₗ[K] (ι → WittVector p K) → V :=
  Finsupp.lsum K fun I => .pi fun ξ => eval K n ξ (monomial I 1) • .id

theorem polynomialMap_apply (ξ) :
    polynomialMap p K u ξ = ∑ I ∈ u.support, eval K n ξ (monomial I 1) • u I := by
  simp [polynomialMap, Finsupp.sum]

variable (p A) in
/-- The space of those polynomial maps `polynomialMap p K u` whose coefficient `u I` at each
exponent `I` lies in `A I`. -/
def polynomialMaps : Submodule K ((ι → WittVector p K) → V) :=
  (Finsupp.submodule A).map (polynomialMap p K)

/-- If `a ∈ A I`, the map `ξ ↦ ξ ^ I • a` is a polynomial map with coefficients in `A`. -/
theorem monomial_mem_polynomialMaps {I a} (mem : a ∈ A I) :
    (eval K n · (monomial I 1) • a) ∈ polynomialMaps p A :=
  ⟨.single I a, (Finsupp.comap_lsingle_submodule A I).ge mem, by ext; simp [polynomialMap]⟩

/-- The constant term of a polynomial map with coefficients in `A` is again such a map. -/
theorem const_mem_polynomialMaps [Fact p.Prime] (hf : f ∈ polynomialMaps p A) :
    (fun _ => f 0) ∈ polynomialMaps p A := by
  classical
  obtain ⟨u, hu, rfl⟩ := hf
  have value : polynomialMap p K u 0 = u 0 := by
    -- All monomials but the constant one vanish at zero.
    simp [polynomialMap_apply, eval_zero, constantCoeff_monomial, ite_eq_right_iff.2 Eq.symm]
  simpa [value] using monomial_mem_polynomialMaps (p := p) (hu 0)

/-- Let `f` and `g` be polynomial maps to an algebra, with coefficients in `A` and `A'`. If the
products of `A I` and `A' J` lie in `A'' (I + J)`, then `f g` has its coefficients in `A''`. -/
theorem mul_mem_polynomialMaps {𝒜 : Type*} [Ring 𝒜] [Algebra K 𝒜]
    {A A' A'' : (WittIndex ι n →₀ ℕ) → Submodule K 𝒜} {f g} (hf : f ∈ polynomialMaps p A)
    (hg : g ∈ polynomialMaps p A') (mem : ∀ {a b I J}, a ∈ A I → b ∈ A' J → a * b ∈ A'' (I + J)) :
    f * g ∈ polynomialMaps p A'' := by
  obtain ⟨⟨u, hu, rfl⟩, u', hu', rfl⟩ := And.intro hf hg
  have expand : polynomialMap p K u * polynomialMap p K u' =
      ∑ I ∈ u.support, ∑ J ∈ u'.support, (eval K n · (monomial (I + J) 1) • (u I * u' J)) := by
    ext1
    simp [polynomialMap_apply, Finset.sum_mul_sum, smul_smul, ← map_mul, add_comm]
  rw [expand]
  exact sum_mem fun I _ => sum_mem fun J _ => monomial_mem_polynomialMaps (mem (hu I) (hu' J))

/-- The value of a multilinear map `μ` (the arrow `→ₘₗ`) at polynomial maps, each taken at its own
point `ξ i`, is expanded term by term. For two arguments this reads
`μ (∑ J, ξ ^ J • u J) (∑ L, η ^ L • u' L) = ∑ J, ∑ L, (ξ ^ J * η ^ L) • μ (u J) (u' L)`.
In the statement `I` runs over the tuples of exponents, one for each argument, like `(J, L)`
here. -/
theorem map_polynomialMap {σ : Type*} [Fintype σ] [DecidableEq σ] (μ : (σ → V) →ₘₗ[K] V')
    (u : σ → (WittIndex ι n →₀ ℕ) →₀ V) (ξ : σ → ι → WittVector p K) :
    μ (fun i => polynomialMap p K (u i) (ξ i)) = ∑ I ∈ Fintype.piFinset (u · |>.support),
      (∏ i, eval K n (ξ i) (monomial (I i) 1)) • μ fun i => u i (I i) := by
  simp [polynomialMap_apply, μ.map_sum_finset, μ.map_smul_univ]

/-- Let `f` be a polynomial map with coefficients in `A`, and let `+` be addition of Witt vectors.
If `A I ≤ A' J` whenever the monomial `ξ ^ J` occurs in the expansion of `(w + ξ) ^ I`, then
`ξ ↦ f (w + ξ)` is a polynomial map with coefficients in `A'`. -/
theorem add_mem_polynomialMaps [Fact p.Prime] (hf : f ∈ polynomialMaps p A) (w) {A'}
    (le : ∀ I, ∀ J ∈ (translate n w (monomial I (1 : K))).support, A I ≤ A' J) :
    (f <| w + ·) ∈ polynomialMaps p A' := by
  obtain ⟨u, hu, rfl⟩ := hf
  -- Expand each `(w + ξ) ^ I`, the value at `ξ` of the polynomial `P I`, into monomials in `ξ`.
  let P (I) := translate n w (monomial I (1 : K))
  have expand : (polynomialMap p K u <| w + ·) = ∑ I ∈ u.support, ∑ J ∈ (P I).support,
      (eval K n · (monomial J 1) • (P I).coeff J • u I) := by
    ext ξ
    have value (Q) : eval K n ξ Q = ∑ J ∈ Q.support, Q.coeff J • eval K n ξ (monomial J 1) :=
      map_eq_sum (eval K n ξ).toLinearMap Q
    simp [polynomialMap_apply, ← eval_translate_eq_eval_add, value (P _), P, Finset.sum_smul,
      smul_smul, mul_comm]
  rw [expand]
  exact sum_mem fun I _ => sum_mem fun J hJ =>
    monomial_mem_polynomialMaps ((A' J).smul_mem _ (le I J hJ (hu I)))

/-- **Coefficients from generic values.** Over an infinite field, let `g` be a nonzero polynomial.
If a polynomial map has its values in a subspace at all `ε` with `g(ε) ≠ 0`, then its coefficients
lie in this subspace: these `ε` are Zariski dense. -/
theorem coeff_mem_of_forall_polynomialMap_mem [Infinite K] [Fact p.Prime] {g : JetRing K ι n}
    (hg : g ≠ 0) (mem : ∀ ε, eval K n ε g ≠ 0 → polynomialMap p K u ε ∈ C) (I) : u I ∈ C := by
  -- Otherwise a linear form `φ` vanishes on `C` but not at `u I`. Applying `φ` to the map gives a
  -- nonzero polynomial `F`, and `F g` does not vanish at some point `ε`.
  classical
  by_contra notMem
  obtain ⟨φ, φ_ne, le_ker⟩ := Submodule.exists_le_ker_of_notMem notMem
  let F : JetRing K ι n := ∑ J ∈ u.support, monomial J (φ (u J))
  have F_value (ε) : eval K n ε F = φ (polynomialMap p K u ε) := by
    simp [F, polynomialMap_apply, eval, eval_monomial, mul_comm]
  have F_coeff : F.coeff I = φ (u I) := by simp +contextual [F]
  have F_ne : F ≠ 0 := ne_zero_iff.2 ⟨I, F_coeff ▸ φ_ne⟩
  obtain ⟨ε, value_ne, generic⟩ : ∃ ε, φ (polynomialMap p K u ε) ≠ 0 ∧ eval K n ε g ≠ 0 := by
    simpa only [map_mul, mul_ne_zero_iff, F_value] using
      exists_eval_ne_zero (p := p) (mul_ne_zero F_ne hg)
  exact value_ne (le_ker (mem ε generic))

/-- For a point `w`, the `ε` such that none of the first `n` coordinates of any vector of `w + ε` is
zero are those at which a certain nonzero polynomial does not vanish; so
`coeff_mem_of_forall_polynomialMap_mem` applies to them. -/
theorem exists_ne_zero_forall_eval_ne_zero_iff [Fact p.Prime] [Fintype ι]
    (w : ι → WittVector p K) : ∃ g : JetRing K ι n, g ≠ 0 ∧ ∀ ε : ι → WittVector p K,
      eval K n ε g ≠ 0 ↔ ∀ v : WittIndex ι n, ((w + ε) v.1).coeff v.2 ≠ 0 := by
  -- Translate the product of all coordinates by `w`. Its value is one where `w + ε = (1, 1, …)`.
  let g := translate n w (∏ v, X v : JetRing K ι n)
  have value (ε : ι → WittVector p K) :
      eval K n ε g ≠ 0 ↔ ∀ v : WittIndex ι n, ((w + ε) v.1).coeff v.2 ≠ 0 := by
    simp [g, eval_translate_eq_eval_add, Finset.prod_eq_zero_iff, Sigma.forall]
  have at_ones : eval K n (.mk p 1 - w ·) g ≠ 0 := by simp [value]
  exact ⟨g, ne_zero_of_map at_ones, value⟩

end WittJet
