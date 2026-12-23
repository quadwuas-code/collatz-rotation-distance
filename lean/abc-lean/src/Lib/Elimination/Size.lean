import Lib.Elimination.Polynomial.Ball
import Lib.Field.Adjoin

/-!
# Relations, roots and quotients of bounded size

This file gives the first properties of algebraic relations, algebraic elements and fractions of
bounded degree and height. Let `S` be a subset of a commutative ring. An integer polynomial has size
`g` if its degree is at most `g` and its `ℓ¹`-norm at most `2 ^ g`. Substituting members of `S` for
some or all variables gives the polynomials and the elements (`smallPolyValues g S`) of size `g`
over `S`. From these come the relations of a tuple (`HasSmallRelation`), the roots
(`smallPolyRoots`) and the quotients (`smallFractions`) of size `g`. Sizes are taken from a scale
`σ`, a rapidly increasing sequence of bounds.

A relation between `a` and a tuple `y` makes `a` a root of the same size over `y`, unless `y` has a
relation itself (`hasSmallRelation_optionElim_iff`): collect the powers of `a`.
Quotients are roots, and boundedly many have a common denominator of bounded size
(`exists_common_denom`). In a field of characteristic zero, every element algebraic over `ℚ(S)` is a
root of some size (`eventually_mem_smallPolyRoots`). In a domain, the number of roots of a given
size over boundedly many elements is at most exponential (`ncard_smallPolyRoots_le`). Most of
`Lib.Elimination` rests on these facts.
-/

open MvPolynomial Set

namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}

/-! ### Relations -/

/-- A relation of size `g` over `S` is one of any larger size over any larger set. -/
theorem HasSmallRelation.mono {x : τ → R} (hx : HasSmallRelation g S x) (hg : g ≤ g') (hS : S ⊆ T) :
    HasSmallRelation g' T x := hx.imp fun _ h => ⟨smallPolysOver_mono hg hS h.1, h.2⟩

/-- Suppose that `φ` sends no nonzero element of size `g` over `S` to zero. A tuple has a relation
of size `g` over `φ '' S` if and only if it is a zero of the image under `φ` of a nonzero polynomial
of size `g` over `S`. -/
theorem hasSmallRelation_image_iff {φ : R →+* R'} (hφ : ∀ a ∈ smallPolyValues g S, φ a = 0 → a = 0)
    {x : τ → R'} :
    HasSmallRelation g (φ '' S) x ↔ ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ eval₂ φ x P = 0 := by
  have zero_iff (P) (hP : P ∈ smallPolysOver g S τ) : map φ P = 0 ↔ P = 0 := by
    simp only [MvPolynomial.ext_iff, coeff_map, AddMonoidAlgebra.coeff_zero]
    exact forall_congr' fun m ↦ ⟨hφ _ (coeff_mem_smallPolyValues hP m), by simp +contextual⟩
  rw [HasSmallRelation, ← image_map_smallPolysOver, exists_mem_image]
  exact exists_congr fun P ↦ and_congr_right fun hP ↦ by rw [Ne, zero_iff P hP, eval_map]

/-- In characteristic zero, a tuple has a relation of size `g` over the empty set if and only if it
is a zero of a nonzero integer polynomial of size `g`. -/
theorem hasSmallRelation_empty_iff [CharZero R] {x : τ → R} :
    HasSmallRelation g ∅ x ↔ HasRelationOfSize g x := by
  simpa [HasRelationOfSize, smallPolysOver, mem_smallPolyValues_range_X, and_left_comm] using!
    hasSmallRelation_image_iff (S := ∅) (φ := algebraMap ℤ R) (by simp)

/-- A relation of a subfamily of `x` is a relation of `x`, of the same size. -/
theorem HasSmallRelation.of_comp {x : τ → R} {e : ι → τ} (hx : HasSmallRelation g S (x ∘ e))
    (he : Function.Injective e) : HasSmallRelation g S x := by
  obtain ⟨P, hP, ne, root⟩ := hx
  exact ⟨rename e P, rename_mem_smallPolysOver hP e,
    (map_ne_zero_iff _ (rename_injective e he)).2 ne,
    by rwa [eval_rename]⟩

/-- Repeating coordinates preserves a relation. -/
theorem HasSmallRelation.comp_surjective {x : τ → R} (hx : HasSmallRelation g S x) {e : ι → τ}
    (he : Function.Surjective e) : HasSmallRelation g S (x ∘ e) := by
  refine .of_comp ?_ (Function.injective_surjInv he)
  rwa [Function.comp_assoc, Function.comp_surjInv]

/-- Having a relation of size `g` over `S` is invariant under injective ring homomorphisms. -/
theorem hasSmallRelation_map_iff {φ : R →+* R'} (hφ : Function.Injective φ) {x : τ → R} :
    HasSmallRelation g (φ '' S) (φ ∘ x) ↔ HasSmallRelation g S x := by
  rw [hasSmallRelation_image_iff fun _ _ ↦ (map_eq_zero_iff φ hφ).1]
  simp only [← eval₂_comp, map_eq_zero_iff φ hφ, HasSmallRelation]

/-- The tuple `(c, x)` has a relation of size `g` over `S` if and only if `c` has one over `S`, or
`x` has one over `S` and `c`. -/
theorem hasSmallRelation_sumElim_iff {c : ι → R} {x : τ → R} :
    HasSmallRelation g S (Sum.elim c x) ↔
      HasSmallRelation g S c ∨ HasSmallRelation g (S ∪ range c) x := by
  by_cases hc : HasSmallRelation g S c
  · exact iff_of_true (.of_comp (e := Sum.inl) hc Sum.inl_injective) (.inl hc)
  -- Otherwise no nonzero small polynomial vanishes at `c`. So the relations of `x` over `c` come
  -- from polynomials in `x` with coefficients polynomial in `c`, that is, polynomials in `(c, x)`.
  have free : ∀ Q ∈ smallPolysOver g S ι, eval c Q = 0 → Q = 0 := fun Q hQ zero ↦
    by_contra fun ne ↦ hc ⟨Q, hQ, ne, zero⟩
  have constants : S ∪ range c = eval c '' (C '' S ∪ range X) := by
    simp [image_union, image_image, ← range_comp, Function.comp_def]
  -- The isomorphism `e` collects the powers of the variables of `x`. It keeps sizes and values.
  let e : MvPolynomial (ι ⊕ τ) R →+* MvPolynomial τ (MvPolynomial ι R) :=
    ((renameEquiv R (Equiv.sumComm ι τ)).trans (sumAlgEquiv R τ ι)).toRingEquiv
  have small : smallPolysOver g (C '' S ∪ range X) τ = e '' smallPolysOver g S (ι ⊕ τ) := by
    rw [smallPolysOver, smallPolysOver, image_smallPolyValues]
    simp [e, image_union, image_image, ← range_comp, Function.comp_def, Sum.range_eq, union_assoc]
  have value : (eval₂Hom (eval c) x).comp e = eval (Sum.elim c x) :=
    ringHom_ext (by simp [e]) (by simp [e])
  rw [or_iff_right hc]
  calc HasSmallRelation g S (Sum.elim c x)
      ↔ ∃ Q ∈ smallPolysOver g S (ι ⊕ τ), e Q ≠ 0 ∧ eval₂ (eval c) x (e Q) = 0 := by
        simp [HasSmallRelation, ← value, map_eq_zero_iff e (RingEquiv.injective _)]
    _ ↔ HasSmallRelation g (S ∪ range c) x := by
        rw [constants, hasSmallRelation_image_iff free, small, exists_mem_image]

/-- **Exchange.** If `x` has a relation of size `g` over `S` and `c`, then `x` has one over `S`
alone, or `c` has one over `S` and `x`. -/
theorem HasSmallRelation.exchange {c : ι → R} {x : τ → R}
    (hx : HasSmallRelation g (S ∪ range c) x) :
    HasSmallRelation g S x ∨ HasSmallRelation g (S ∪ range x) c := by
  -- The joint tuple has a relation; read it with `x` first.
  rw [← hasSmallRelation_sumElim_iff, ← Sum.elim_swap]
  exact (hasSmallRelation_sumElim_iff.2 (.inr hx)).comp_surjective Sum.swap_leftInverse.surjective

/-- A tuple with a relation of size `g` over constants from `A` is a zero of a nonzero polynomial
over `A` of total degree at most `g`. -/
theorem HasSmallRelation.exists_totalDegree_le {A : Type*} [CommRing A] [Algebra A R] {x : τ → R}
    {S : Set A} (hx : HasSmallRelation g (algebraMap A R '' S) x) :
    ∃ P : MvPolynomial τ A, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval x P = 0 := by
  obtain ⟨_, small, ne, root⟩ := hx
  obtain ⟨P, hP, rfl⟩ := (image_map_smallPolysOver _).ge small
  exact ⟨P, ne_zero_of_map ne, totalDegree_le_of_mem_smallPolysOver hP, by rwa [eval_map] at root⟩

/-- A tuple with a relation over constants from `A` is algebraically dependent over `A`. -/
theorem HasSmallRelation.not_algebraicIndependent {A : Type*} [CommRing A] [Algebra A R] {x : τ → R}
    (hx : HasSmallRelation g S x) (hS : S ⊆ range (algebraMap A R)) :
    ¬ AlgebraicIndependent A x := by
  obtain ⟨S, rfl⟩ := subset_range_iff_exists_image_eq.1 hS
  obtain ⟨P, ne, -, root⟩ := hx.exists_totalDegree_le
  exact fun independent => ne (independent.eq_zero_of_aeval_eq_zero P root)

/-- For a field `k`, a tuple in a nonzero `k`-algebra has a relation of size `g` over the image of
`S ⊆ k` if and only if it is a zero of a nonzero polynomial over `k` of size `g` over `S`. -/
theorem hasSmallRelation_iff_exists_aeval_eq_zero {k A τ : Type*} [Field k] {S : Set k} [CommRing A]
    [Nontrivial A] [Algebra k A] {t : τ → A} : HasSmallRelation g (algebraMap k A '' S) t ↔
      ∃ P ∈ smallPolysOver g S τ, P ≠ 0 ∧ aeval t P = 0 :=
  hasSmallRelation_image_iff (by simp)

/-- **Dehomogenizing a relation keeps its size.** If a nonzero form of size `g` over `S ⊆ k`
vanishes at `x` and `x none ≠ 0`, then the ratios `x (some i) / x none` have a relation of size `g`
over the image of `S`. -/
theorem hasSmallRelation_div_of_isHomogeneous {k K : Type*} [Field k] [Field K] [Algebra k K]
    {S : Set k} {m : ℕ} {f : MvPolynomial (Option τ) k} (hf : f.IsHomogeneous m) (ne : f ≠ 0)
    (small : f ∈ smallPolysOver g S (Option τ)) {x : Option τ → K} (hx : x none ≠ 0)
    (root : aeval x f = 0) :
    HasSmallRelation g (algebraMap k K '' S) fun i ↦ x (some i) / x none := by
  refine hasSmallRelation_iff_exists_aeval_eq_zero.2 ⟨dehomogenize f,
    small.map_of_degree_one dehomogenize ?_, hf.dehomogenize_eq_zero_iff.ne.2 ne,
    by simpa [root] using hf.aeval_div_dehomogenize hx⟩
  -- It is small: a constant stays a constant, `X none` becomes `1`, and the other variables stay.
  rintro _ (⟨a, ha, rfl⟩ | ⟨_ | i, rfl⟩)
  · exact .of_mem (.inl ⟨a, ha, by simp⟩)
  · simpa [dehomogenize] using .one
  · exact .of_mem (.inr ⟨i, by simp [dehomogenize]⟩)

/-! ### Roots -/

theorem smallPolyRoots_mono (hg : g ≤ g') (hS : S ⊆ T) : smallPolyRoots g S ⊆ smallPolyRoots g' T :=
  fun _ ha => ha.imp fun _ h => ⟨smallPolyValues_mono hg (by gcongr) h.1, h.2⟩

theorem mem_smallPolyRoots_of_le (ha : a ∈ smallPolyRoots (σ s) S) (hst : s ≤ t) :
    a ∈ smallPolyRoots (σ t) S :=
  smallPolyRoots_mono (σ.mono hst) Subset.rfl ha

/-- A root of size `g` over the elements of size `g'` over `S` is a root of size `g * (g' + 2)` over
`S`. -/
theorem smallPolyRoots_smallPolyValues_subset :
    smallPolyRoots g (smallPolyValues g' S) ⊆ smallPolyRoots (g * (g' + 2)) S := by
  rintro a ⟨P, hP, ne, root⟩
  refine ⟨P, smallPolyValues_smallPolyValues_subset
    (smallPolyValues_mono le_rfl (insert_subset ?_ ?_) hP), ne, root⟩
  · exact mem_smallPolyValues_self (by omega) (mem_insert ..)
  · exact (image_smallPolyValues Polynomial.C).le.trans
      (smallPolyValues_mono g'.le_succ (subset_insert ..))

/-- A root of size `σ s` over elements of size `σ s` over `S` is a root of size `σ (s + 2)` over
`S`. -/
theorem mem_smallPolyRoots_of_subset_smallPolyValues (ha : a ∈ smallPolyRoots (σ s) T)
    (hT : T ⊆ smallPolyValues (σ s) S) : a ∈ smallPolyRoots (σ (s + 2)) S :=
  smallPolyRoots_mono
    (GrowthScale.mul_le (σ.mono s.le_succ) (GrowthScale.add_le le_rfl (σ.two_le s)))
    Subset.rfl (smallPolyRoots_smallPolyValues_subset (smallPolyRoots_mono le_rfl hT ha))

/-- An element is a root of size `g` over `S` if and only if, as a tuple of length one, it has a
relation of size `g` over `S`. -/
theorem mem_smallPolyRoots_iff_hasSmallRelation :
    a ∈ smallPolyRoots g S ↔ HasSmallRelation g S fun _ : Unit => a := by
  have root (Q : MvPolynomial Unit R) :
      (uniqueAlgEquiv R Unit Q).IsRoot a ↔ eval (fun _ => a) Q = 0 :=
    Eq.congr_left eval₂_const_uniqueAlgEquiv
  simp only [smallPolyRoots, HasSmallRelation, mem_ofPred, mem_smallPolyValues_iff_uniqueAlgEquiv,
    exists_exists_and_eq_and,
    root, EmbeddingLike.map_ne_zero_iff]

/-- A tuple `z` has a relation of size `g` over `S` if and only if the entries after the first have
one, or the first entry is a root of size `g` over `S` and the others. -/
theorem hasSmallRelation_optionElim_iff {z : Option τ → R} : HasSmallRelation g S z ↔
    HasSmallRelation g S (z ∘ some) ∨ z none ∈ smallPolyRoots g (S ∪ range (z ∘ some)) := by
  let e := Equiv.optionEquivSumPUnit.{0} τ
  have reindex : z = Sum.elim (z ∘ some) (fun _ => z none) ∘ e := by
    ext (_ | _) <;> rfl
  rw [mem_smallPolyRoots_iff_hasSmallRelation, ← hasSmallRelation_sumElim_iff]
  conv_lhs => rw [reindex]
  exact ⟨(·.of_comp e.injective), (·.comp_surjective e.surjective)⟩

/-- A root of size `g` over `S` is a root of a nonzero polynomial of degree at most `g` whose
coefficients have size `g` over `S`. -/
theorem exists_polynomial_of_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g S) :
    ∃ P : Polynomial R, P ≠ 0 ∧
    P.IsRoot a ∧ P.natDegree ≤ g ∧ ∀ i, P.coeff i ∈ smallPolyValues g S :=
  ha.imp fun _ h => ⟨h.2.1, h.2.2, natDegree_le_of_mem_smallPolyValues h.1,
    polynomial_coeff_mem_smallPolyValues h.1⟩

/-- Being a root of size `g` over `S` is invariant under injective ring homomorphisms. -/
theorem map_mem_smallPolyRoots_iff {φ : R →+* R'} (hφ : Function.Injective φ) :
    φ a ∈ smallPolyRoots g (φ '' S) ↔ a ∈ smallPolyRoots g S := by
  simp only [mem_smallPolyRoots_iff_hasSmallRelation]
  exact hasSmallRelation_map_iff hφ (x := fun _ => a)

/-- An injective ring homomorphism that sends `S` into `S'` sends roots of size `g` over `S` to
roots of size `g` over `S'`. -/
theorem map_mem_smallPolyRoots {φ : R →+* R'} (hφ : Function.Injective φ) {S' : Set R'}
    (image : φ '' S ⊆ S') (ha : a ∈ smallPolyRoots g S) : φ a ∈ smallPolyRoots g S' :=
  smallPolyRoots_mono le_rfl image ((map_mem_smallPolyRoots_iff hφ).2 ha)

/-- If `k → R` is injective, a constant that is a root of size `g` over the empty set is one over
any subset of `R`. -/
theorem algebraMap_mem_smallPolyRoots {k : Type*} [CommRing k] [Algebra k R] [FaithfulSMul k R]
    {c : k} (hc : c ∈ smallPolyRoots g ∅) : algebraMap k R c ∈ smallPolyRoots g S :=
  map_mem_smallPolyRoots (FaithfulSMul.algebraMap_injective k R) (by simp) hc

theorem zero_mem_smallPolyRoots [Nontrivial R] : (0 : R) ∈ smallPolyRoots (σ s) S :=
  ⟨Polynomial.X, mem_smallPolyValues_of_mem (mem_insert _ _), Polynomial.X_ne_zero, by simp⟩

/-- Let `n > 0`. If `q ≠ 0` and `p = q * a ^ n` have size `g` over `S`, then `a` is a root of any
size `g' ≥ g + n`: it is a root of `q X ^ n - p`. -/
theorem mem_smallPolyRoots_of_mul_pow_mem {q : R} (n : ℕ) (hq : q ∈ smallPolyValues g S)
    (ne : q ≠ 0)
    (hp : q * a ^ n ∈ smallPolyValues g S) (le : g + n ≤ g') (pos : 0 < n := by omega) :
    a ∈ smallPolyRoots g' S := by
  let f := Polynomial.C q * Polynomial.X ^ n - Polynomial.C (q * a ^ n)
  have small : f ∈ smallUnivariatePolys (g + n) S := by
    have norm_le : 2 ^ g * 1 + 2 ^ g ≤ 2 ^ (g + n) := by
      grind [Nat.pow_le_pow_right two_pos (Nat.add_le_add_left pos g)]
    have leading := (polynomial_C_mem_smallPolyValues hq).mul (.pow_of_mem (mem_insert ..) n)
    have constant := (polynomial_C_mem_smallPolyValues hp).mono le_rfl (g.le_add_right n)
    exact (leading.sub constant).mono norm_le le_rfl
  have coeff : f.coeff n = q := by simp [f, -map_mul, Polynomial.coeff_C, pos.ne']
  have nonzero : f ≠ 0 := fun zero ↦ ne (by rw [← coeff, zero, Polynomial.coeff_zero])
  exact smallPolyRoots_mono le Subset.rfl ⟨f, small, nonzero, by simp [f]⟩

theorem mem_smallFractions_of_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    a ∈ smallFractions g S :=
  ⟨a, ha, 1, one_mem_smallPolyValues, isUnit_one, one_mul a⟩

/-- An element `a` of size `g` is a root of `X - a`, which has size `g + 1`. -/
theorem mem_smallPolyRoots_succ_of_mem_smallPolyValues [Nontrivial R]
    (ha : a ∈ smallPolyValues g S) : a ∈ smallPolyRoots (g + 1) S :=
  mem_smallPolyRoots_of_mul_pow_mem 1 one_mem_smallPolyValues one_ne_zero (by simpa) le_rfl

/-- A member `a` of `S` is a root of `X - a`, which has size `1`. -/
theorem mem_smallPolyRoots_self [Nontrivial R] (pos : 0 < g) (ha : a ∈ S) :
    a ∈ smallPolyRoots g S :=
  smallPolyRoots_mono pos Subset.rfl ⟨_, sub_mem_smallPolyValues_one (.inl rfl) (.inr ⟨a, ha, rfl⟩),
    Polynomial.X_sub_C_ne_zero a, by simp⟩

theorem mem_smallPolyRoots_of_mem [Nontrivial R] (ha : a ∈ S) : a ∈ smallPolyRoots (σ s) S :=
  mem_smallPolyRoots_self (σ.one_le s) ha

/-- An `n`-th root of unity with `0 < n ≤ g` is a root of size `g` over any set. -/
theorem mem_smallPolyRoots_of_pow_eq_one [Nontrivial R] {n : ℕ} (pos : 0 < n) (hn : n ≤ g)
    (ha : a ^ n = 1) : a ∈ smallPolyRoots g S :=
  mem_smallPolyRoots_of_mul_pow_mem (g := 0) n one_mem_smallPolyValues one_ne_zero
    (by simpa [ha] using one_mem_smallPolyValues) (by omega)

theorem one_mem_smallPolyRoots [Nontrivial R] : (1 : R) ∈ smallPolyRoots (σ s) S :=
  mem_smallPolyRoots_of_pow_eq_one one_pos (σ.one_le s) (one_pow 1)

/-! ### Quotients -/

/-- A quotient `p / q` of two elements of size `σ s` over `S` (`smallFractions`) is a root of size
`σ (s + 1)` over `S`, for a growth scale `σ`: it is a root of `q X - p`. -/
theorem mem_smallPolyRoots_of_mem_smallFractions [Nontrivial R]
    (ha : a ∈ smallFractions (σ s) S) : a ∈ smallPolyRoots (σ (s + 1)) S := by
  obtain ⟨_, hp, q, hq, unit, rfl⟩ := ha
  exact mem_smallPolyRoots_of_mul_pow_mem 1 hq unit.ne_zero (by simpa) (σ.strictMono s.lt_succ_self)

theorem smallFractions_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallFractions g S ⊆ smallFractions g' T :=
  fun _ ⟨p, hp, q, hq, h⟩ => ⟨p, smallPolyValues_mono hg hS hp, q,
    smallPolyValues_mono hg hS hq, h⟩

theorem mem_smallFractions_of_le (ha : a ∈ smallFractions (σ s) S) (hst : s ≤ t) :
    a ∈ smallFractions (σ t) S :=
  smallFractions_mono (σ.mono hst) Subset.rfl ha

/-- In a field the quotients of size `g` are all `p / q` with `p` and `q` of size `g`. The
denominator zero may be allowed, as `p / 0 = 0`. -/
theorem smallFractions_eq_div {K : Type*} [Field K] {S : Set K} :
    smallFractions g S = image2 (· / ·) (smallPolyValues g S) (smallPolyValues g S) := by
  refine Subset.antisymm
    (fun a ⟨p, hp, q, hq, unit, eq⟩ ↦ ⟨p, hp, q, hq, by simp [← eq, unit.ne_zero]⟩) ?_
  rintro _ ⟨p, hp, q, hq, rfl⟩
  obtain rfl | ne := eq_or_ne q 0
  · simpa using mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues
  · exact ⟨p, hp, q, hq, ne.isUnit, mul_div_cancel₀ p ne⟩

/-- An element of size `σ s` over `S` is a root of size `σ (s + 1)` over `S`. -/
theorem mem_smallPolyRoots_of_mem_smallPolyValues [Nontrivial R]
    (ha : a ∈ smallPolyValues (σ s) S) :
    a ∈ smallPolyRoots (σ (s + 1)) S :=
  mem_smallPolyRoots_of_mem_smallFractions (mem_smallFractions_of_mem_smallPolyValues ha)

/-- Quotients `z i`, `i ∈ I`, of size `g` have a common denominator `d`: it is a unit, as the
denominators are (`smallFractions`), and `d` and the `d * z i` have size `g'`, for any
`g' ≥ #I * g`. -/
theorem exists_common_denom {I : Finset ι} {z : ι → R} (hz : ∀ i ∈ I, z i ∈ smallFractions g S)
    {g' : ℕ} (le : I.card * g ≤ g') :
    ∃ d ∈ smallPolyValues g' S, IsUnit d ∧ ∀ i ∈ I, d * z i ∈ smallPolyValues g' S := by
  classical
  choose! p hp q hq q_unit q_mul using hz
  have mono := smallPolyValues_mono (S := S) le subset_rfl
  refine ⟨∏ i ∈ I, q i, mono (prod_mem_smallPolyValues_mul hq), IsUnit.prod_iff.2 q_unit,
    fun i hi ↦ mono ?_⟩
  rw [← Finset.prod_erase_mul _ _ hi, mul_assoc, q_mul i hi, ← I.card_erase_add_one hi, add_one_mul]
  exact mul_mem_smallPolyValues_add (prod_mem_smallPolyValues_mul fun j hj ↦
    hq j (I.erase_subset i hj)) (hp i hi)

/-! ### Roots, integer relations and algebraic elements -/

/-- A tuple has a relation of size `g` over `S` if one entry is a root of size `g` over `S` and the
other entries. -/
theorem HasSmallRelation.of_mem_smallPolyRoots {x : τ → R} {i : τ}
    (hi : x i ∈ smallPolyRoots g (S ∪ x '' {i}ᶜ)) :
    HasSmallRelation g S x := by
  -- List the entry `i` first and then the others.
  let e := (Function.Embedding.subtype (· ∈ ({i}ᶜ : Set τ))).optionElim i (by simp)
  rw [image_eq_range] at hi
  exact .of_comp (hasSmallRelation_optionElim_iff.2 (.inr hi)) e.injective

/-- In characteristic zero, let `y` be algebraically independent. Then `(a, y)` is exceptional, that
is, a zero of a nonzero integer polynomial of size `g`, if and only if `a` is a root of a nonzero
polynomial of size `g` over `y`. -/
theorem exceptional_optionElim_iff {A : Type*} [CommRing A] [Algebra A R] [CharZero R] {y : ι → R}
    (hy : AlgebraicIndependent A y) :
    IsAlgebraicOfSize g y a ↔ a ∈ smallPolyRoots g (range y) := by
  have free : ¬ HasSmallRelation g ∅ y := (·.not_algebraicIndependent (empty_subset _) hy)
  rw [IsAlgebraicOfSize, ← hasSmallRelation_empty_iff, hasSmallRelation_optionElim_iff, empty_union]
  exact or_iff_right free

/-- A root of size `g` over `S` is algebraic over every subring, subalgebra or subfield that
contains `S`. -/
theorem isAlgebraic_of_mem_smallPolyRoots {C : Type*} [SetLike C R] [SubringClass C R] {A : C}
    (hS : S ⊆ A) (ha : a ∈ smallPolyRoots g S) : IsAlgebraic A a := by
  have dep := (mem_smallPolyRoots_iff_hasSmallRelation.1 ha).not_algebraicIndependent (A := A)
    fun c hc => ⟨⟨c, hS hc⟩, rfl⟩
  rwa [algebraicIndependent_unique_type_iff, Transcendental, not_not] at dep

/-- An element algebraic over the subring generated by `S` is a root of size `g` over `S` for all
large `g`. -/
theorem eventually_mem_smallPolyRoots_of_isAlgebraic_closure
    (ha : IsAlgebraic (Subring.closure S) a) :
    ∀ᶠ g in Filter.atTop, a ∈ smallPolyRoots g S := by
  -- An equation `Q` of `a` lies in the ring generated by `X` and the constants, so it has all
  -- large sizes.
  obtain ⟨P, ne, root⟩ := ha
  let Q := P.map (Subring.closure S).subtype
  let A := Subring.closure (insert Polynomial.X (Polynomial.C '' S))
  have constants : Subring.closure S ≤ A.comap Polynomial.C :=
    Subring.closure_le.2 fun c hc ↦ Subring.subset_closure (.inr ⟨c, hc, rfl⟩)
  have mem : Q ∈ A := Q.as_sum_support_C_mul_X_pow ▸ sum_mem fun i _ ↦
    mul_mem (constants (by simp [Q])) (pow_mem (Subring.subset_closure (mem_insert ..)) i)
  filter_upwards [eventually_mem_smallPolyValues mem] with g small
  exact ⟨Q, small, (Polynomial.map_ne_zero_iff Subtype.val_injective).2 ne,
    (Polynomial.eval_map _ a).trans root⟩

/-- Finitely many elements algebraic over `k[S]` are roots of one size over `k` and `S`. -/
theorem exists_forall_mem_smallPolyRoots {k : Type*} [CommRing k] [Algebra k R] [Finite ι]
    {y : ι → R} (hy : ∀ i, IsAlgebraic (Algebra.adjoin k S) (y i)) :
    ∃ g, ∀ i, y i ∈ smallPolyRoots g (algebraMap k R '' univ ∪ S) := by
  refine (Filter.eventually_all.2 fun i ↦ ?_ : ∀ᶠ g in Filter.atTop, _).exists
  apply eventually_mem_smallPolyRoots_of_isAlgebraic_closure
  rw [image_univ, ← Algebra.adjoin_eq_ring_closure]
  exact hy i

/-- An element algebraic over `ℚ(S)` is a root of size `g` over `S` for all large `g`. -/
theorem eventually_mem_smallPolyRoots {K : Type*} [Field K] [CharZero K] {S : Set K} {a : K}
    (ha : IsAlgebraic (IntermediateField.adjoin ℚ S) a) :
    ∀ᶠ g in Filter.atTop, a ∈ smallPolyRoots g S := by
  have := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  replace ha := (IntermediateField.isAlgebraic_adjoin_iff.1 ha).adjoin_restrictScalars ℤ
  rw [Algebra.adjoin_int] at ha
  exact eventually_mem_smallPolyRoots_of_isAlgebraic_closure ha

/-! ### The number of small roots -/

/-- The roots of size `g` over the image of `S ⊆ k` in a domain are the roots of the polynomials
over `k` of size `g` over `S` that do not become zero. -/
theorem smallPolyRoots_image_eq_iUnion_rootSet {k : Type*} [CommRing k] [Algebra k R] [IsDomain R]
    {S : Set k} :
    smallPolyRoots g (algebraMap k R '' S) = ⋃ P : smallUnivariatePolys g S, P.1.rootSet R := by
  ext
  simp [smallPolyRoots, ← image_polynomialMap_smallPolyValues,
    Polynomial.mem_rootSet', and_left_comm]

/-- In a domain, the roots of size `g` over a finite set are finite in number: at most `g` for each
polynomial of size `g`. -/
theorem ncard_smallPolyRoots_le_mul [IsDomain R] (hS : S.Finite) : (smallPolyRoots g S).Finite ∧
    (smallPolyRoots g S).ncard ≤ (smallUnivariatePolys g S).ncard * g := by
  have : Fintype (smallUnivariatePolys g S) :=
    (ncard_smallPolyValues_le ((hS.image _).insert _)).1.fintype
  have union : smallPolyRoots g S = ⋃ P : smallUnivariatePolys g S, P.1.rootSet R := by
    simpa using smallPolyRoots_image_eq_iUnion_rootSet (R := R) (S := S)
  have few_roots (P : smallUnivariatePolys g S) : (P.1.rootSet R).ncard ≤ g :=
    (P.1.ncard_rootSet_le R).trans (natDegree_le_of_mem_smallPolyValues P.2)
  rw [union]
  refine ⟨finite_iUnion fun P => P.1.rootSet_finite R, ?_⟩
  grw [ncard_iUnion_le_of_fintype, Finset.sum_le_card_nsmul _ _ _ fun P _ => few_roots P]
  simp [← Nat.card_eq_fintype_card]

/-- Let `S` be a set of at most `σ.dim s` constants in a domain, for a growth scale `σ`. The roots
of the nonzero polynomials of size `σ s` over `S` are finite in number, at most `2 ^ σ (s + 4)`. -/
theorem ncard_smallPolyRoots_le [IsDomain R] (hS : S.Finite) (card : S.ncard ≤ σ.dim s) :
    (smallPolyRoots (σ s) S).Finite ∧ (smallPolyRoots (σ s) S).ncard ≤ 2 ^ σ (s + 4) := by
  have few_generators : (insert Polynomial.X (Polynomial.C '' S)).ncard ≤ σ.dim (s + 1) :=
    (ncard_insert_le _ _).trans <| GrowthScale.add_le_dim ((ncard_image_le hS).trans card)
      (GrowthScale.le_dim_of_le_add_two (by omega))
  obtain ⟨finite, count⟩ := ncard_smallPolyRoots_le_mul (g := σ s) hS
  exact ⟨finite, count.trans <| GrowthScale.mul_le_two_pow
    (ncard_smallPolyValues_le_two_pow ((hS.image _).insert _) few_generators)
    (GrowthScale.le_two_pow_of_le (σ.mono le_self_add))⟩

end Size
