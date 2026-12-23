import Lib.Elimination.Alike

/-!
# Algebraic elements of bounded size

This file is an effective form of the theory of algebraic dependence in a domain. The *roots of
size* `g` over a set `S` of *constants* (`smallPolyRoots g S`) are the roots of the nonzero
one-variable polynomials that arise, by substituting constants, from integer polynomials of degree
at most `g` and `ℓ¹`-norm at most `2 ^ g`. A tuple has a *relation* of size `g` if it is a zero of a
nonzero polynomial of this kind in several variables (`HasSmallRelation`). *Small* means of size `σ
s` and
*few* means at most `σ.dim s`, for two increasing sequences of bounds (`GrowthScale`); each result
below, except the first, raises `s` by an absolute constant.

At some bounded level, all coordinates of a point are roots over a subfamily that has no relation of
a much higher level (`exists_comp_not_hasSmallRelation`): every point is nearly generic on its
locus.

If a point `y` has few coordinates, those that are dependent on the components through `y` of its
small equations have a small relation (`hasSmallRelation_of_forall_specializesOver`). So if `T` has
few elements, any `#T + 1` small roots over `S ∪ T` have a small relation over `S` (a form of
Perron's theorem, `hasSmallRelation_of_card_lt`). And a small root over few small roots is a small
root (`mem_smallPolyRoots_trans`; both are cases of `hasSmallRelation_of_tower`), and so are sums,
products, quotients, determinants and the entries of inverse matrices formed from few small roots.
Many later bounds for algebraic elements in `Lib.Elimination` rest on this.

Reference: D'Andrea, Krick, Sombra, Heights of varieties in multiprojective spaces and arithmetic
Nullstellensätze, 2013, Thm 0.4 in arXiv 1103.4561; Perron, 1927, Satz 57. For generic points: Weil,
Foundations of Algebraic Geometry, 1946; cf. Breuillard, Green, Tao, Approximate subgroups of linear
groups, 2011, Def. 3.6 in arXiv 1005.1881.
-/

open MvPolynomial Set

namespace Size

universe u v

variable {R : Type*} [CommRing R] {κ τ : Type*} [Fintype κ] {σ : GrowthScale} {s g : ℕ}

theorem _root_.GrowthScale.three_mul_le (σ : GrowthScale) (s : ℕ) : 3 * σ s ≤ σ (s + 2) :=
  GrowthScale.mul_le ((σ.two_le s).trans_lt (σ.strictMono s.lt_succ_self)) (σ.mono s.le_succ)

theorem _root_.GrowthScale.ncard_pair_le_dim (σ : GrowthScale) (s : ℕ) (a b : τ) :
    ({a, b} : Set τ).ncard ≤ σ.dim s :=
  (ncard_insert_le ..).trans (by simpa using σ.two_le_dim s)

/-! ### Roots of explicit equations -/

section Ring

variable {S : Set R} {a b : R}

/-- In a domain, roots `x i`, `i ∈ I`, of size `g` over `S` are all roots of one nonzero polynomial
of size `d` over `S`, for any `d ≥ #I * g`. -/
theorem exists_forall_isRoot_of_mem_smallPolyRoots [IsDomain R] {I : Finset τ} {x : τ → R}
    (hx : ∀ i ∈ I, x i ∈ smallPolyRoots g S) {d : ℕ}
    (le : I.card * g ≤ d) : ∃ P ∈ smallUnivariatePolys d S, P ≠ 0 ∧ ∀ i ∈ I, P.IsRoot (x i) := by
  choose! P small ne root using hx
  exact ⟨∏ i ∈ I, P i, smallPolyValues_mono le subset_rfl (prod_mem_smallPolyValues_mul small),
    Finset.prod_ne_zero_iff.2 ne,
    fun i hi ↦ (root i hi).dvd (Finset.dvd_prod_of_mem P hi)⟩

/-- The negative of a root of size `g` over `S` is a root of size `g` over `S`. -/
theorem neg_mem_smallPolyRoots (ha : a ∈ smallPolyRoots g S) : -a ∈ smallPolyRoots g S := by
  obtain ⟨P, hP, ne, root⟩ := ha
  refine ⟨P.comp (-Polynomial.X),
    hP.map_of_degree_one (Polynomial.compRingHom (-Polynomial.X)) ?_, by simpa, ?_⟩
  · rintro _ (rfl | ⟨c, hc, rfl⟩)
    · simpa using (IsSignedMonomialSum.of_mem (mem_insert ..)).neg
    · simpa using IsSignedMonomialSum.of_mem (mem_insert_of_mem _ (mem_image_of_mem _ hc))
  · simpa [Polynomial.eval_comp] using root

end Ring

/-! ### Roots are algebraic -/

/-- A root of any size over constants that are algebraic over `K` is algebraic over `K`. -/
theorem isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic {K Ω : Type*} [CommRing K] [IsDomain K]
    [CommRing Ω] [IsDomain Ω] [Algebra K Ω] {U : Set Ω} {x : Ω} (hU : ∀ u ∈ U, IsAlgebraic K u)
    (hx : x ∈ smallPolyRoots g U) : IsAlgebraic K x :=
  have over_closure : IsAlgebraic (Subalgebra.algebraicClosure K Ω) x :=
    isAlgebraic_of_mem_smallPolyRoots hU hx
  over_closure.restrictScalars K

/-- A complex root of any size over no constants is an algebraic number. -/
theorem smallPolyRoots_subset_algebraicClosure :
    smallPolyRoots g ∅ ⊆ (algebraicClosure ℚ ℂ : Set ℂ) :=
  fun _ ha => mem_algebraicClosure_iff.2
    (isAlgebraic_of_mem_smallPolyRoots_of_isAlgebraic (by simp) ha)

/-- A root of any size over `U` and constants `S` from the ring `k` is algebraic over `k[U]`. -/
theorem isAlgebraic_adjoin_of_mem_smallPolyRoots_union {k : Type*} [CommRing k] [Algebra k R]
    {S : Set k} {U : Set R} {a : R} (ha : a ∈ smallPolyRoots g (algebraMap k R '' S ∪ U)) :
    IsAlgebraic (Algebra.adjoin k U) a :=
  isAlgebraic_of_mem_smallPolyRoots (by simp [Algebra.subset_adjoin, subset_def (s := S)]) ha

/-! ### Subfamilies without small relations -/

section Subfamilies

variable {ι : Type*} {S : Set R} {a : R}

theorem not_hasSmallRelation_of_isEmpty [IsEmpty ι] (y : ι → R) : ¬ HasSmallRelation g S y := by
  rintro ⟨P, -, ne, root⟩
  obtain ⟨c, rfl⟩ := C_surjective _ P
  simp_all

variable [IsDomain R]

/-- **A transcendence basis up to a bounded size.** Let the bound `g t` for sizes, positive at `s`,
and the set `S t` of constants grow with `t`. Let any `N + 1` coordinates of `x` have a relation of
size `g s` over `S s`; by default `N` is the finite number of coordinates. Given a margin `c`, there
are `t` with `s ≤ t ≤ s + c * N` and a subfamily `x ∘ T` of at most `N` members with two properties.
All coordinates are roots of size `g t` over `S t` and `x ∘ T`. And `x ∘ T` has no relation of the
larger size `g (t + c)` over `S (t + c)`. -/
theorem exists_comp_not_hasSmallRelation {g : ℕ → ℕ} (hg : Monotone g) (pos : 0 < g s)
    (S : ℕ → Set R) (x : ι → R) (c : ℕ) (N : ℕ := Nat.card ι)
    (dependent : ∀ p : Option (Fin N) ↪ ι, HasSmallRelation (g s) (S s) (x ∘ p) :=
      by exact fun p ↦ absurd (Nat.card_le_card_of_injective p p.injective) (by simp))
    (mono : Monotone S := by exact monotone_const) :
    ∃ t ∈ Icc s (s + c * N), ∃ (d : ℕ) (T : Fin d ↪ ι), d ≤ N ∧
      (∀ i, x i ∈ smallPolyRoots (g t) (S t ∪ range (x ∘ T))) ∧
        ¬ HasSmallRelation (g (t + c)) (S (t + c)) (x ∘ T) := by
  induction N using Nat.strong_induction_on generalizing s with | ind N ih => ?_
  by_cases! free : ∃ T : Fin N ↪ ι, ¬ HasSmallRelation (g (s + c)) (S (s + c)) (x ∘ T)
  · -- If `N` coordinates are free, each other one has a relation with them, so is a root.
    obtain ⟨T, free⟩ := free
    refine ⟨s, ⟨le_rfl, le_self_add⟩, N, T, le_rfl, fun i ↦ ?_, free⟩
    by_cases mem : i ∈ range T
    · exact mem_smallPolyRoots_self pos (.inr (by grind))
    exact (hasSmallRelation_optionElim_iff.1 (dependent (T.optionElim i mem))).resolve_left
      (mt (·.mono (hg le_self_add) (mono le_self_add)) free)
  -- Otherwise the bound drops, at the cost of `c` levels.
  obtain _ | N := N
  · exact absurd (free .ofIsEmpty) (not_hasSmallRelation_of_isEmpty _)
  let e := (_root_.finSuccEquiv N).toEmbedding
  obtain ⟨t, ⟨lower, upper⟩, d, T, d_le, rest⟩ :=
    ih N N.lt_succ_self (pos.trans_le (hg le_self_add))
      fun p ↦ .of_comp (x := x ∘ p) (free (e.trans p)) e.injective
  exact ⟨t, ⟨by omega, by lia⟩, d, T, by omega, rest⟩

/-- The case without margin: a finite family has a subfamily without relations of size `σ s` over
`S` such that every member is a root of size `σ s` over `S` and this subfamily. -/
theorem exists_not_hasSmallRelation_forall_mem_smallPolyRoots [Finite ι] (σ : GrowthScale) (s : ℕ)
    (S : Set R) (y : ι → R) : ∃ (d : ℕ) (T : Fin d ↪ ι),
      ¬ HasSmallRelation (σ s) S (y ∘ T) ∧ ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range (y ∘ T)) := by
  obtain ⟨t, level, d, T, -, roots, free⟩ :=
    exists_comp_not_hasSmallRelation σ.mono (σ.one_le s) (fun _ ↦ S) y 0
  obtain rfl : t = s := by simpa using level
  exact ⟨d, T, free, roots⟩

/-- **Exchange.** A *small relation* of a tuple is a nonzero polynomial of size (degree and
logarithmic height) `σ s` over `S` that vanishes at it. Let the constants `S` come from a ring `A`.
Let the set `B` contain `n` elements `x` that are algebraically independent over `A`, and let any
`n + 1` members have a small relation. Then any finitely many members that are algebraically
dependent over `A` have a small relation. -/
theorem hasSmallRelation_of_not_algebraicIndependent {A : Type*} [CommRing A] [Algebra A R]
    {S : Set A} {B : Set R} {x : κ → R} (hx : AlgebraicIndependent A x) (mem : ∀ j, x j ∈ B)
    (related : ∀ u : Option κ → R, (∀ o, u o ∈ B) →
      HasSmallRelation (σ s) (algebraMap A R '' S) u)
    [Finite τ] {t : τ → R} (ht : ∀ i, t i ∈ B) (dependent : ¬ AlgebraicIndependent A t) :
    HasSmallRelation (σ s) (algebraMap A R '' S) t := by
  -- Otherwise complete `t` by as many `x j` as possible to a family `u` without small relations. It
  -- is no longer than `x`, which is algebraic over it.
  by_contra free
  obtain ⟨d, J, free_J, roots_x⟩ :=
    exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s (algebraMap A R '' S ∪ range t) x
  let u := Sum.elim t (x ∘ J)
  have members : ∀ i, u i ∈ B := Sum.rec ht fun j ↦ mem (J j)
  have := Fintype.ofFinite τ
  have short : Nat.card (τ ⊕ Fin d) ≤ Nat.card κ := not_lt.1 fun lt => by
    obtain ⟨e⟩ : Nonempty (Option κ ↪ τ ⊕ Fin d) :=
      Function.Embedding.nonempty_of_card_le (by simpa using lt)
    have relation : HasSmallRelation (σ s) (algebraMap A R '' S) u :=
      (related _ (members <| e ·)).of_comp e.injective
    exact (hasSmallRelation_sumElim_iff.1 relation).elim free free_J
  have algebraic (j : κ) : IsAlgebraic (Algebra.adjoin A (range u)) (x j) :=
    isAlgebraic_adjoin_of_mem_smallPolyRoots_union (by simpa [u, union_assoc] using roots_x j)
  exact dependent ((hx.of_isAlgebraic_of_card_le algebraic short).comp Sum.inl Sum.inl_injective)

end Subfamilies

/-! ### Components and rigidity -/

/-- **Dependent coordinates on a component have a small relation.** Let the polynomials `F` in at
most `σ.dim s` variables have size (degree and logarithmic height) `σ s` over `S`, and let `w` be
the generic point of a component of their zero set. If the coordinates `e` of `w` are algebraically
dependent, a nonzero polynomial of size `σ (s + 8)` over `S` vanishes at them. -/
theorem hasSmallRelation_of_mem_minimalPrimes {k L : Type*} [Field k] [Field L] [Algebra k L]
    {S : Set k} (card : Fintype.card κ ≤ σ.dim s) {F : Set (MvPolynomial κ k)}
    (small : F ⊆ smallPolysOver (σ s) S κ) {w : κ → L}
    (minimal : RingHom.ker (aeval w) ∈ (Ideal.span F).minimalPrimes) [Finite τ] {e : τ → κ}
    (dependent : ¬ AlgebraicIndependent k (w ∘ e)) :
    HasSmallRelation (σ (s + 8)) (algebraMap k L '' S) (w ∘ e) := by
  -- The point lies on an iterated section, with one equation for each coordinate outside a
  -- transcendence basis `T`. So any `#T + 1` coordinates have a small relation.
  obtain ⟨T, dim, free, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := k) w
  obtain ⟨c, codim⟩ := exists_add_of_le (pointDim_le_fintypeCard (K := k) w)
  obtain ⟨l, rfl, cut⟩ := exists_mem_zeroLocus_iteratedSection minimal codim.ge
  have related (u : Option T → L) (hu : ∀ o, u o ∈ range w) :
      HasSmallRelation (σ (s + 8)) (algebraMap k L '' S) u := by
    obtain ⟨j, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 hu)
    obtain ⟨Δ, Δ_small, ne, mem⟩ := exists_rename_mem_iteratedSection card
      (List.forall_mem_map.2 fun (f : F) (_ : f ∈ l) ↦ small f.2)
      (by simp [codim, dim, add_right_comm]) j
    exact hasSmallRelation_iff_exists_aeval_eq_zero.2
      ⟨Δ, Δ_small, ne, by rw [← aeval_rename, cut _ mem]⟩
  -- Then so has every dependent family of coordinates.
  exact hasSmallRelation_of_not_algebraicIndependent free (by simp) related (by simp) dependent

section Field

variable {K : Type u} [Field K] {S : Set K} {a b : K}

variable {κ : Type v} [Fintype κ] {y : κ → K} {i : κ} (card : Fintype.card κ ≤ σ.dim s)
include card

/-- **Coordinates that are dependent on the components through a point have a small relation.** Let
`y` have at most `σ.dim s` coordinates, and consider its equations of size (degree and logarithmic
height) `σ s` over `S`. Let the coordinates `e` be algebraically dependent over `K` at every
solution `z` in an extension field that specializes to `y`. Then a nonzero polynomial of size
`σ (s + 8)` over `S` vanishes at these coordinates of `y`. -/
theorem hasSmallRelation_of_forall_specializesOver [Finite τ] {e : τ → κ}
    (dependent : ∀ (Ω : Type (max u v)) [Field Ω] [Algebra K Ω] (z : κ → Ω),
      (∀ f ∈ smallPolysOver (σ s) S κ, eval y f = 0 → aeval z f = 0) → SpecializesOver K z y →
        ¬ AlgebraicIndependent K (z ∘ e)) : HasSmallRelation (σ (s + 8)) S (y ∘ e) := by
  -- They have one at the generic point `z` of a component through `y`.
  let F := {f ∈ smallPolysOver (σ s) S κ | eval y f = 0}
  obtain ⟨z, minimal, below⟩ :=
    exists_ker_mem_minimalPrimes (y := y) (Ideal.span_le.2 fun f (hf : f ∈ F) ↦ hf.2)
  have solves (f small zero) : aeval z f = 0 := minimal.le (Ideal.subset_span ⟨small, zero⟩)
  obtain ⟨P, P_small, ne, root⟩ := hasSmallRelation_iff_exists_aeval_eq_zero.1 <|
    hasSmallRelation_of_mem_minimalPrimes card (sep_subset ..) minimal (dependent _ z solves below)
  exact ⟨P, P_small, ne, below.comp e P root⟩

/-- **Rigidity.** Let `y` have at most `σ.dim s` coordinates. If the coordinate `i` is algebraic
over `K` at every solution `z` of the equations of `y` of size `σ s` over `S` that specializes to
`y`, then `y i` is a root of a nonzero polynomial of size `σ (s + 8)` over `S`. -/
theorem mem_smallPolyRoots_of_forall_isAlgebraic
    (rigid : ∀ (Ω : Type (max u v)) [Field Ω] [Algebra K Ω] (z : κ → Ω),
      (∀ f ∈ smallPolysOver (σ s) S κ, eval y f = 0 → aeval z f = 0) → SpecializesOver K z y →
        IsAlgebraic K (z i)) : y i ∈ smallPolyRoots (σ (s + 8)) S :=
  mem_smallPolyRoots_iff_hasSmallRelation.2 <| hasSmallRelation_of_forall_specializesOver card
    (e := fun _ ↦ i) fun Ω _ _ z zero below ↦ (·.transcendental () (rigid Ω z zero below))

end Field

/-! ### Perron's theorem and transitivity -/

section Field

open IntermediateField

variable {K : Type u} [Field K] {S : Set K}

/-- **Perron's theorem in a tower.** Let the families `x`, `y`, `t` in a field have at most
`σ.dim s` members in all. Let the `y i` be roots of nonzero polynomials of size (degree and
logarithmic height) `σ s` over `S` and `x`, and the `t j` such roots over `S` and `y`. If `t` has
more members than `x`, it is a zero of a nonzero polynomial of size `σ (s + 8)` over `S`. -/
theorem hasSmallRelation_of_tower {κ ι : Type v} [Fintype κ] [Fintype ι] [Fintype τ] {x : κ → K}
    {y : ι → K} {t : τ → K} (few : Fintype.card (κ ⊕ ι ⊕ τ) ≤ σ.dim s)
    (lt : Fintype.card κ < Fintype.card τ) (hy : ∀ i, y i ∈ smallPolyRoots (σ s) (S ∪ range x))
    (ht : ∀ j, t j ∈ smallPolyRoots (σ s) (S ∪ range y)) : HasSmallRelation (σ (s + 8)) S t := by
  -- Let `z` solve the small equations of the point `w = (x, y, t)` (`zero`) and specialize to it
  -- (`below`). Then `w` and `z` are alike over the pairs `G` of constants.
  let w := Sum.elim x (Sum.elim y t)
  refine hasSmallRelation_of_forall_specializesOver few (y := w) (e := .inr ∘ .inr)
    fun Ω _ _ z zero below free ↦ lt.not_ge ?_
  let G := graphOn (algebraMap K Ω) S
  have alike : SameSmallRelations (σ s) (G ∪ pairs w z) :=
    (sameSmallRelations_image_union_pairs_iff (.id _) _).2 fun Q hQ ↦ ⟨zero Q hQ, below Q⟩
  -- An equation of `w i` over the coordinates `e` gives one for `z i`.
  have algebraic {α : Type v} (e : α → κ ⊕ ι ⊕ τ) (i)
      (root : w i ∈ smallPolyRoots (σ s) (S ∪ range (w ∘ e))) :
      IsAlgebraic (adjoin K (range (z ∘ e))) (z i) := by
    have moved : z i ∈ smallPolyRoots (σ s) (algebraMap K Ω '' S ∪ range (z ∘ e)) := by
      refine alike.mem_smallPolyRoots (.inr ⟨i, rfl⟩) ?_ root
      rintro _ (constant | ⟨a, rfl⟩)
      · exact ⟨_, .inl ⟨_, constant, rfl⟩, .inl ⟨_, constant, rfl⟩⟩
      · exact ⟨_, .inr ⟨a, rfl⟩, .inr ⟨e a, rfl⟩⟩
    exact isAlgebraic_adjoin_iff.2 (isAlgebraic_adjoin_of_mem_smallPolyRoots_union moved)
  -- So each part of `z` is algebraic over the one before, and the first has dimension at most `#x`.
  calc Fintype.card τ
    _ = pointDim K (z ∘ .inr ∘ .inr) := free.pointDim_eq_card.symm
    _ ≤ pointDim K (z ∘ .inr ∘ .inl) := pointDim_le_of_isAlgebraic fun j ↦ algebraic _ _ (ht j)
    _ ≤ pointDim K (z ∘ .inl) := pointDim_le_of_isAlgebraic fun i ↦ algebraic _ _ (hy i)
    _ ≤ Fintype.card κ := pointDim_le_fintypeCard _

/-- **Perron's theorem** for algebraic elements, the tower with `y = x`. Let `x` have `n ≤ σ.dim s`
members. More than `n` roots of size `σ s` over `S` and `x` are a zero of a nonzero polynomial of
size `σ (s + 10)` over `S`. -/
theorem hasSmallRelation_of_card_lt [Fintype τ] {x : κ → K} {t : τ → K}
    (card : Fintype.card κ ≤ σ.dim s) (lt : Fintype.card κ < Fintype.card τ)
    (ht : ∀ j, t j ∈ smallPolyRoots (σ s) (S ∪ range x)) : HasSmallRelation (σ (s + 10)) S t := by
  -- Keep `n + 1` of the roots, listed by `e`.
  obtain ⟨e⟩ : Nonempty (Option κ ↪ τ) := Function.Embedding.nonempty_of_card_le (by simpa using lt)
  have few : Fintype.card (κ ⊕ κ ⊕ Option κ) ≤ σ.dim (s + 2) := by
    -- The count is `3 n + 1 ≤ 4 * σ.dim s`.
    have grows : 2 ^ 2 * σ.dim s ≤ σ.dim (s + 2) := σ.two_pow_mul_le_dim le_rfl 2
    simpa using by linarith [σ.two_le_dim s]
  -- The tower `x`, `x`, `t ∘ e` at level `s + 2` gives a relation of `t ∘ e`, so of `t`.
  have relation : HasSmallRelation (σ (s + 10)) S (t ∘ e) :=
    hasSmallRelation_of_tower (x := x) (y := x) few (by simp)
      (fun i ↦ mem_smallPolyRoots_of_mem (.inr ⟨i, rfl⟩))
      fun j ↦ mem_smallPolyRoots_of_le (ht (e j)) le_self_add
  exact relation.of_comp e.injective

end Field

section Domain

variable [IsDomain R] {S T V : Set R} {a b : R}

/-- **Transitivity**, the tower without parameters. Let `T` consist of at most `σ.dim s` roots of
nonzero polynomials of size (degree and logarithmic height) `σ s` over `S`. A root of size `σ t`
over a part `V` of `S ∪ T`, where `t ≤ s + 2`, is a root of size `σ (s + 10)` over `S`. -/
theorem mem_smallPolyRoots_trans {t : ℕ} (hT : T.Finite) (card : T.ncard ≤ σ.dim s)
    (ha : a ∈ smallPolyRoots (σ t) V) (roots_T : T ⊆ smallPolyRoots (σ s) S)
    (le : t ≤ s + 2 := by omega)
    (subset : V ⊆ S ∪ T := by grind) : a ∈ smallPolyRoots (σ (s + 10)) S := by
  -- In the field of fractions `K`, the members of `T` are roots over `S` and no parameters, and one
  -- root `a` outnumbers these.
  lift T to Finset R using hT
  let K := FractionRing R
  let φ := algebraMap R K
  have injective : Function.Injective φ := IsFractionRing.injective ..
  let x : PEmpty → K := PEmpty.elim
  let y : T → K := φ ∘ (↑)
  have few : Fintype.card (PEmpty ⊕ T ⊕ Unit) ≤ σ.dim (s + 2) := by
    simpa using σ.add_le_dim (s := s + 1) (σ.le_dim_of_level_le card s.le_succ)
      (one_le_two.trans (σ.two_le_dim _))
  have lower (b : T) : y b ∈ smallPolyRoots (σ (s + 2)) (φ '' S ∪ range x) :=
    mem_smallPolyRoots_of_le
      (map_mem_smallPolyRoots injective subset_union_left (roots_T b.2)) le_self_add
  have upper : φ a ∈ smallPolyRoots (σ (s + 2)) (φ '' S ∪ range y) := by
    simpa [y, range_comp, image_union] using
      (map_mem_smallPolyRoots_iff injective).2 (smallPolyRoots_mono (σ.mono le) subset ha)
  exact (map_mem_smallPolyRoots_iff injective).1 <| mem_smallPolyRoots_iff_hasSmallRelation.2 <|
    hasSmallRelation_of_tower few (by simp) lower fun _ ↦ upper

/-- A root of size `σ s` over `S` and a family of at most `σ.dim s` roots of size `σ s` over `S` is
a root of size `σ (s + 10)` over `S`. -/
theorem mem_smallPolyRoots_trans_range {y : κ → R} (card : Fintype.card κ ≤ σ.dim s)
    (ha : a ∈ smallPolyRoots (σ s) (S ∪ range y)) (hy : ∀ i, y i ∈ smallPolyRoots (σ s) S) :
    a ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_trans (finite_range y) ((ncard_range_le_card y).trans card) ha
    (range_subset_iff.2 hy)

/-- A root of size `σ s` over `S` and one root of size `σ s` over `S` is a root of size `σ (s + 10)`
over `S`. -/
theorem mem_smallPolyRoots_insert_trans (ha : a ∈ smallPolyRoots (σ s) (insert b S))
    (hb : b ∈ smallPolyRoots (σ s) S) :
    a ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_trans (finite_singleton b) (by simpa using one_le_two.trans (σ.two_le_dim s))
    ha (by simpa using hb)

/-- Let all coordinates of `x` be roots of size `σ s` over `S` together with the `d + 1` coordinates
listed by `T`. If the latter have a relation of size `σ s` over `S`, then a shorter list suffices:
all coordinates are roots of size `σ (s + 10)` over `S` together with a list `T'` of `d`
coordinates of `x`. -/
theorem HasSmallRelation.exists_forall_mem_smallPolyRoots_pred {x : τ → R} {d : ℕ}
    {T : Fin (d + 1) → τ} (dep : HasSmallRelation (σ s) S (x ∘ T))
    (roots : ∀ i, x i ∈ smallPolyRoots (σ s) (S ∪ range (x ∘ T))) :
    ∃ T' : Fin d → τ, ∀ i, x i ∈ smallPolyRoots (σ (s + 10)) (S ∪ range (x ∘ T')) := by
  -- Drop any `j` outside a transcendence basis `J` of these coordinates up to size `σ s`.
  obtain ⟨_, J, free, over_J⟩ := exists_not_hasSmallRelation_forall_mem_smallPolyRoots σ s S (x ∘ T)
  obtain ⟨j, notMem : j ∉ range J⟩ := not_forall.1 (mt dep.comp_surjective free)
  have others : range (x ∘ T ∘ j.succAbove) = x ∘ T '' {j}ᶜ := by
    rw [← Fin.range_succAbove, ← range_comp, Function.comp_assoc]
  have root : x (T j) ∈ smallPolyRoots (σ s) (S ∪ x ∘ T '' {j}ᶜ) :=
    smallPolyRoots_mono le_rfl (by grind) (over_J j)
  refine ⟨T ∘ j.succAbove, fun i ↦ ?_⟩
  rw [others]
  exact mem_smallPolyRoots_insert_trans (smallPolyRoots_mono le_rfl (by grind) (roots i)) root

/-! ### Small algebraic numbers -/

/-- If `σ` grows fast (`σ.Absorbs id`), a set of roots of size `σ s` over at most `σ.dim s`
constants is finite, with at most `σ (s + 6)` elements. -/
theorem ncard_le_of_subset_smallPolyRoots (hσ : σ.Absorbs id) (finite : T.Finite)
    (few : T.ncard ≤ σ.dim s) (small : S ⊆ smallPolyRoots (σ s) T) :
    S.Finite ∧ S.ncard ≤ σ (s + 6) := by
  obtain ⟨finite_roots, count⟩ := ncard_smallPolyRoots_le finite few
  exact ⟨finite_roots.subset small,
    hσ.le_of_le_two_pow ((ncard_le_ncard small finite_roots).trans count)⟩

/-- The polynomials in the variables `τ` that arise from integer polynomials of size `g` by
substituting variables and algebraic constants of size `g` (roots of size `g` over no constants).
Their degrees, and the degrees and heights of their coefficients, are bounded in terms of `g`. -/
noncomputable abbrev smallPolys (g : ℕ) (τ : Type) : Set (MvPolynomial τ R) :=
  smallPolysOver g (smallPolyRoots g ∅) τ

/-! ### Field operations -/

section Pair

variable (ha : a ∈ smallPolyRoots (σ s) S) (hb : b ∈ smallPolyRoots (σ s) S)
include ha hb

/-- A quotient of size `σ (s + 1)` over two roots of size `σ s` is a root of size `σ (s + 10)`. -/
theorem mem_smallPolyRoots_of_mem_smallFractions_pair {c : R}
    (hc : c ∈ smallFractions (σ (s + 1)) {a, b}) : c ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_trans (toFinite _) (σ.ncard_pair_le_dim s a b)
    (mem_smallPolyRoots_of_mem_smallFractions hc) (pair_subset ha hb)

/-- The difference of two roots of size `σ s` is a root of size `σ (s + 10)`. -/
theorem sub_mem_smallPolyRoots : a - b ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha hb <|
    mem_smallFractions_of_mem_smallPolyValues <|
    sub_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp))
      (mem_smallPolyValues_of_mem (by simp))

/-- The sum of two roots of size `σ s` is a root of size `σ (s + 10)`. -/
theorem add_mem_smallPolyRoots : a + b ∈ smallPolyRoots (σ (s + 10)) S := by
  simpa using sub_mem_smallPolyRoots ha (neg_mem_smallPolyRoots hb)

/-- The product of two roots of size `σ s` is a root of size `σ (s + 10)`. -/
theorem mul_mem_smallPolyRoots : a * b ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha hb <|
    mem_smallFractions_of_mem_smallPolyValues <|
    mul_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp))
      (mem_smallPolyValues_of_mem (by simp))

end Pair

/-- A power of a root of size `σ s`, with exponent at most `σ s`, is a root of size `σ (s + 10)`. -/
theorem pow_mem_smallPolyRoots {n : ℕ} (ha : a ∈ smallPolyRoots (σ s) S) (hn : n ≤ σ s) :
    a ^ n ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha ha <|
    mem_smallFractions_of_mem_smallPolyValues <|
    pow_mem_smallPolyValues (mem_smallPolyValues_of_mem (by simp)) hn

/-- If `a ^ n` is a root of size `σ s` and `0 < n ≤ σ s`, then `a` is a root of size
`σ (s + 12)`. -/
theorem mem_smallPolyRoots_of_pow_mem_smallPolyRoots {n : ℕ} (ha : a ^ n ∈ smallPolyRoots (σ s) S)
    (pos : 0 < n) (hn : n ≤ σ s) : a ∈ smallPolyRoots (σ (s + 12)) S := by
  have power : 1 * a ^ n ∈ smallPolyValues (σ s) (insert (a ^ n) S) :=
    mem_smallPolyValues_of_mem (by simp)
  have size_le : σ s + n ≤ σ (s + 2) := (GrowthScale.add_le le_rfl hn).trans (σ.mono (by omega))
  exact mem_smallPolyRoots_insert_trans
    (mem_smallPolyRoots_of_mul_pow_mem n one_mem_smallPolyValues one_ne_zero power size_le)
    (mem_smallPolyRoots_of_le ha (by omega))

section Family

variable {ι : Type*} {I : Finset ι} {u : ι → R} (hI : I.card ≤ σ.dim s)
  (hu : ∀ i ∈ I, u i ∈ smallPolyRoots (σ s) S)
include hI hu

/-- An element of size `σ (s + 1)` over at most `σ.dim s` roots of size `σ s` is a root of size
`σ (s + 11)`. -/
theorem mem_smallRoots_of_mem_smallPolyValues_image
    (ha : a ∈ smallPolyValues (σ (s + 1)) (u '' I)) : a ∈ smallPolyRoots (σ (s + 11)) S :=
  have root : a ∈ smallPolyRoots (σ (s + 10)) S :=
    mem_smallPolyRoots_trans (I.finite_toSet.image u) ((ncard_image_le).trans (by simpa))
      (mem_smallPolyRoots_of_mem_smallPolyValues ha) (image_subset_iff.2 hu)
  mem_smallPolyRoots_of_le root (by omega)

/-- A sum of at most `σ.dim s` roots of size `σ s` is a root of size `σ (s + 11)`. -/
theorem sum_mem_smallPolyRoots : ∑ i ∈ I, u i ∈ smallPolyRoots (σ (s + 11)) S :=
  mem_smallRoots_of_mem_smallPolyValues_image hI hu <|
    sum_mem_smallPolyValues (σ.le_two_pow_of_le (σ.le_size_of_le_dim hI le_rfl))
      fun _ hi ↦ mem_smallPolyValues_of_mem (mem_image_of_mem u hi)

/-- A product of at most `σ.dim s` roots of size `σ s` is a root of size `σ (s + 11)`. -/
theorem prod_mem_smallPolyRoots : ∏ i ∈ I, u i ∈ smallPolyRoots (σ (s + 11)) S :=
  mem_smallRoots_of_mem_smallPolyValues_image hI hu <|
    prod_mem_smallPolyValues (σ.le_size_of_le_dim hI le_rfl)
      fun _ hi ↦ mem_smallPolyValues_of_mem (mem_image_of_mem u hi)

end Family

/-- The determinant of a matrix with at most `σ.dim s` entries, all roots of size `σ s`, is a root
of size `σ (s + 13)`. -/
theorem det_mem_smallPolyRoots [DecidableEq κ] {M : Matrix κ κ R}
    (card : Fintype.card κ ^ 2 ≤ σ.dim s)
    (hM : ∀ i j, M i j ∈ smallPolyRoots (σ s) S) : M.det ∈ smallPolyRoots (σ (s + 13)) S := by
  have over_entries :
      M.det ∈ smallPolyValues (σ (s + 2)) (S ∪ range fun p : κ × κ => M p.1 p.2) :=
    det_mem_smallPolyValues
      (GrowthScale.le_size_of_le_dim ((Nat.le_self_pow two_ne_zero _).trans card) le_rfl)
      fun i j => mem_smallPolyValues_of_mem (.inr ⟨(i, j), rfl⟩)
  exact mem_smallPolyRoots_trans_range (σ.le_dim_of_level_le (by simpa [sq] using card) le_self_add)
    (mem_smallPolyRoots_of_mem_smallPolyValues over_entries)
    fun _ ↦ mem_smallPolyRoots_of_le (hM ..) le_self_add

end Domain

/-! ### Inverses and quotients -/

section Field

variable {K : Type u} [Field K] {S : Set K} {a b : K}

/-- The inverse of a root of size `σ s` is a root of size `σ (s + 2)`: reverse the polynomial. -/
theorem inv_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) S) :
    a⁻¹ ∈ smallPolyRoots (σ (s + 2)) S := by
  rcases eq_or_ne a 0 with rfl | ne
  · simpa using mem_smallPolyRoots_of_le ha le_self_add
  obtain ⟨P, small, hP, root⟩ := ha
  have := invertibleOfNonzero ne
  refine smallPolyRoots_mono (σ.three_mul_le s) Subset.rfl
    ⟨P.reverse, reverse_mem_smallPolyValues small, by simpa, ?_⟩
  simpa using (Polynomial.eval₂_reverse_eq_zero_iff (RingHom.id K) a P).2 root

/-- The quotient of two roots of size `σ s` is a root of size `σ (s + 10)`. -/
theorem div_mem_smallPolyRoots (ha : a ∈ smallPolyRoots (σ s) S) (hb : b ∈ smallPolyRoots (σ s) S) :
    a / b ∈ smallPolyRoots (σ (s + 10)) S :=
  mem_smallPolyRoots_of_mem_smallFractions_pair ha hb <| smallFractions_eq_div.ge
    ⟨a, mem_smallPolyValues_of_mem (by simp), b, mem_smallPolyValues_of_mem (by simp), rfl⟩

/-- If `b * c = a` for roots `a` and `b ≠ 0` of size `σ s`, then `c` is a root of size
`σ (s + 10)`. -/
theorem mem_smallPolyRoots_of_mul_eq {c : K} (ha : a ∈ smallPolyRoots (σ s) S)
    (hb : b ∈ smallPolyRoots (σ s) S)
    (ne : b ≠ 0) (eq : b * c = a) : c ∈ smallPolyRoots (σ (s + 10)) S := by
  simpa [← eq, ne] using div_mem_smallPolyRoots ha hb

/-- A power of a root of size `σ s`, with integer exponent of absolute value at most `σ s`, is a
root of size `σ (s + 12)`. -/
theorem zpow_mem_smallPolyRoots {n : ℤ} (ha : a ∈ smallPolyRoots (σ s) S) (hn : n.natAbs ≤ σ s) :
    a ^ n ∈ smallPolyRoots (σ (s + 12)) S := by
  -- It is `a ^ |n|` or its inverse.
  have power : a ^ n.natAbs ∈ smallPolyRoots (σ (s + 10)) S := pow_mem_smallPolyRoots ha hn
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using mem_smallPolyRoots_of_le power (by omega)
  · simpa using inv_mem_smallPolyRoots power

open Matrix in
/-- If a square matrix over a field has at most `σ.dim s` entries, all roots of size `σ s`, the
entries of its inverse are roots of size `σ (s + 25)`. The inverse of a singular matrix is zero. -/
theorem inv_apply_mem_smallPolyRoots [DecidableEq κ] {A : Matrix κ κ K}
    (card : Fintype.card κ ^ 2 ≤ σ.dim s) (hA : ∀ i j, A i j ∈ smallPolyRoots (σ s) S) (i j : κ) :
    A⁻¹ i j ∈ smallPolyRoots (σ (s + 25)) S := by
  have cramer : A⁻¹ i j = (A.updateRow j (Pi.single i 1)).det / A.det := by
    simp [inv_def, adjugate_apply, div_eq_inv_mul]
  have entries (k l) : A.updateRow j (Pi.single i 1) k l ∈ smallPolyRoots (σ s) S := by
    rw [updateRow_apply, Pi.single_apply]
    split_ifs <;> simp [one_mem_smallPolyRoots, zero_mem_smallPolyRoots, hA]
  rw [cramer]
  exact mem_smallPolyRoots_of_le
    (div_mem_smallPolyRoots (det_mem_smallPolyRoots card entries) (det_mem_smallPolyRoots card hA))
      (by omega)

end Field

end Size
