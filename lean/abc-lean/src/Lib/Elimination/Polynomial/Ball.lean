import Lib.Elimination.Ball
import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Polynomials of bounded size

This file follows the degree and height of polynomials through the usual operations. An integer
polynomial has *size* `g` (`PolySizeLE`) if it has degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.
Its values at elements of a subset `S` of a commutative ring have size `g` over `S`
(`smallPolyValues g S`). Its values at variables and elements of `S` are the polynomials of size
`g` over `S` (`smallPolysOver`, and `smallUnivariatePolys` in one variable).

A polynomial of size `g` has degree at most `g` and coefficients of size `g`
(`totalDegree_le_of_mem_smallPolysOver`, `coeff_mem_smallPolyValues`). Conversely, bounds for the
degree, the coefficients and the number of variables bound the size (`mem_smallPolysOver_of_coeff`).
Values, substitutions, derivatives and homogenisations have bounded size. All effective
elimination rests on these rules. Over a finite subset of a domain and in finitely many variables
there are finitely many nonzero polynomials of size `g`, and a common multiple is one equation for
all their zeros (`exists_common_equation_of_hasSmallRelation`).

Some bounds are terms `σ s` of a *scale* `σ` (`GrowthScale`), a fast increasing sequence:
`σ (s + 1)` is at least `σ s` to the power `σ.dim s ≥ 2`, where `σ.dim s` bounds numbers of
variables.

Reference: Krick, Pardo, Sombra, *Sharp estimates for the arithmetic Nullstellensatz*, 2001, Lemma
1.2.
-/

open MvPolynomial Set

namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {σ : GrowthScale} {s t g g' : ℕ}
    {S T : Set R}
  {a b : R} {P : MvPolynomial τ R}

/-! ### Polynomials in several variables -/

/-- A polynomial of size `g` over `S` has total degree at most `g`. -/
theorem totalDegree_le_of_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) :
    P.totalDegree ≤ g :=
  hP.totalDegree_le

/-- There are finitely many polynomials of size `g` in finitely many variables over a finite set. -/
theorem finite_smallPolysOver [Finite τ] (hS : S.Finite) : (smallPolysOver g S τ).Finite :=
  (ncard_smallPolyValues_le ((hS.image C).union (finite_range X))).1

theorem _root_.Set.ncard_range_le_card {α κ : Type*} [Fintype κ] (y : κ → α) :
    (range y).ncard ≤ Fintype.card κ :=
  (Finite.card_range_le y).trans_eq Nat.card_eq_fintype_card

/-- If there are at most `n` constants and variables together, there are at most
`2 ^ ((g + 2) (g + 1) ^ n)` polynomials of size `g`. -/
theorem ncard_smallPolysOver_le [Fintype τ] (hS : S.Finite) {n : ℕ}
    (card : S.ncard + Fintype.card τ ≤ n) :
    (smallPolysOver g S τ).ncard ≤ 2 ^ ((g + 2) * (g + 1) ^ n) := by
  grw [smallPolysOver, (ncard_smallPolyValues_le ((hS.image C).union (finite_range X))).2,
    ncard_union_le, ncard_image_le hS, ncard_range_le_card, card]

/-- The coefficients of a polynomial of size `g` over `S` have size `g` over `S`. -/
theorem coeff_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (m : τ →₀ ℕ) :
    P.coeff m ∈ smallPolyValues g S :=
  -- A coefficient of a monomial is its constant or zero.
  hP.map_of_monomial (coeffAddMonoidHom m) fun n c N k hc le ↦ by
    classical
    rw [coeffAddMonoidHom_apply, coeff_monomial]
    split_ifs
    · exact hc.mono le_rfl (by omega)
    · exact .zero

theorem smallPolysOver_mono (hg : g ≤ g') (hS : S ⊆ T) :
    smallPolysOver g S τ ⊆ smallPolysOver g' T τ :=
  smallPolyValues_mono hg (by gcongr)

theorem X_mem_smallPolysOver (i : τ) : X i ∈ smallPolysOver 1 S τ :=
  mem_smallPolyValues_self le_rfl (.inr (mem_range_self i))

theorem X_pow_mem_smallPolysOver (i : τ) (m : ℕ) : X i ^ m ∈ smallPolysOver m S τ := by
  simpa using! pow_mem_smallPolyValues_mul (X_mem_smallPolysOver i) m

/-- A constant polynomial has size `g` over `S` if the constant has. The set `smallPolysOver g S τ`
is written out, as the tactic `small` needs it. -/
theorem C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    (C a : MvPolynomial τ R) ∈ smallPolyValues g (C '' S ∪ range X) :=
  map_mem_smallPolyValues C (fun _ hx => Or.inl (mem_image_of_mem _ hx)) ha

/-- A monomial of degree at most `g'` with a coefficient of size `g` has size `g + g'`. -/
theorem monomial_mem_smallPolysOver_add (ha : a ∈ smallPolyValues g S) {m : τ →₀ ℕ}
    (hm : m.degree ≤ g') : monomial m a ∈ smallPolysOver (g + g') S τ :=
  (ha.monomial m).mono (Nat.pow_le_pow_right two_pos le_self_add)
    (by gcongr)

/-- The homogeneous components of a polynomial of size `g` over `S`, for any weights `w` of the
variables, have size `g` over `S`. -/
theorem weightedHomogeneousComponent_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (w : τ → ℕ)
    (e : ℕ) : weightedHomogeneousComponent w e P ∈ smallPolysOver g S τ :=
  -- A component of a monomial is the monomial itself or zero.
  hP.map_of_monomial (weightedHomogeneousComponent w e).toAddMonoidHom fun m c N k hc le ↦ by
    rw [LinearMap.toAddMonoidHom_coe,
      weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w m c rfl)]
    split_ifs
    · exact (hc.monomial m).mono le_rfl le
    · exact .zero

/-- A polynomial of total degree at most `d` in `n` variables whose nonzero coefficients have size
`g` over `S` has size `d n + g + d` over `S`, as it has at most `2 ^ (d n)` terms. -/
theorem mem_smallPolysOver_of_totalDegree_le [Fintype τ] {d : ℕ} (deg : P.totalDegree ≤ d)
    (hP : ∀ m ∈ P.support, P.coeff m ∈ smallPolyValues g S)
    (le : d * Fintype.card τ + (g + d) ≤ g') : P ∈ smallPolysOver g' S τ := by
  have few : P.support.card ≤ 2 ^ (d * Fintype.card τ) := by
    grw [card_support_le_pow_of_totalDegree_le deg, pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self _
  rw [P.as_sum]
  exact smallPolysOver_mono le subset_rfl <| sum_mem_smallPolyValues_add few fun m hm ↦
    monomial_mem_smallPolysOver_add (hP m hm) ((le_totalDegree hm).trans deg)

/-- A polynomial of total degree at most `d` in `n` variables has size `d n + 1 + d` over its own
coefficients. -/
theorem mem_smallPolysOver_coeffs [Fintype τ] {d : ℕ} (deg : P.totalDegree ≤ d)
    (le : d * Fintype.card τ + (1 + d) ≤ g) : P ∈ smallPolysOver g P.coeffs τ :=
  mem_smallPolysOver_of_totalDegree_le deg
    (fun m hm ↦ mem_smallPolyValues_self le_rfl (coeff_mem_coeffs m (mem_support_iff.1 hm))) le

/-- A polynomial in at most `σ s` variables, of degree at most `σ s` and with coefficients of size
`σ s` over `S`, is a polynomial of size `σ (s + 2)` over `S`. The two steps in the scale `σ` account
for the number of terms. -/
theorem mem_smallPolysOver_of_coeff [Fintype τ] (hτ : Fintype.card τ ≤ σ s)
    (deg : P.totalDegree ≤ σ s)
    (hP : ∀ m, P.coeff m ∈ smallPolyValues (σ s) S) : P ∈ smallPolysOver (σ (s + 2)) S τ :=
  mem_smallPolysOver_of_totalDegree_le deg (fun m _ ↦ hP m)
    (σ.add_le (σ.mul_le le_rfl hτ) (σ.add_le le_rfl le_rfl))

/-- Over all constants, size bounds only the degree: a polynomial in at most `σ s` variables and of
degree at most `σ s` has size `σ (s + 2)` over the whole ring. -/
theorem mem_smallPolysOver_univ [Fintype τ] (hτ : Fintype.card τ ≤ σ s)
    (deg : P.totalDegree ≤ σ s) : P ∈ smallPolysOver (σ (s + 2)) univ τ :=
  mem_smallPolysOver_of_coeff hτ deg fun _ ↦ mem_smallPolyValues_of_mem trivial

/-- The polynomials of size `g` over one constant `a` are exactly those obtained from an integer
polynomial of size `g` with one more variable by substituting `a` for that variable. -/
theorem mem_smallPolysOver_singleton {F : MvPolynomial τ R} : F ∈ smallPolysOver g {a} τ ↔
    ∃ P : MvPolynomial (Option τ) ℤ, PolySizeLE g P ∧ aeval (fun o => o.elim (C a) X) P = F := by
  simpa [Option.range_eq, Function.comp_def, smallPolysOver] using!
    mem_smallPolyValues_range (x := fun o : Option τ => o.elim (C a) X)

/-- Substituting `a` for one variable of an integer polynomial and then `x` for the others gives its
value at `(a, x)`. -/
theorem _root_.MvPolynomial.eval_aeval_optionElim (P : MvPolynomial (Option τ) ℤ) (a : R)
    (x : τ → R) :
    eval x (aeval (fun o => o.elim (C a) X) P) = aeval (fun o => o.elim a x) P := by
  rw [RingHom.map_aeval]
  congr 2 with (_ | i) <;> simp

/-- The value at `x` of a polynomial of size `g` over `S` has size `g` over `S` and `x`. -/
theorem eval_mem_smallPolyValues (hP : P ∈ smallPolysOver g S τ) (x : τ → R) :
    eval x P ∈ smallPolyValues g (S ∪ range x) := by
  simpa using (mem_smallPolyValues_iff_exists_aeval (t := x)).2 ⟨P, hP, rfl⟩

/-- Substituting polynomials of size `g' > 0` in a polynomial of size `g` gives size
`g (g' + 1)`. -/
theorem bind₁_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (hg' : 0 < g')
    {u : τ → MvPolynomial ι R}
    (hu : ∀ l, u l ∈ smallPolysOver g' S ι) : bind₁ u P ∈ smallPolysOver (g * (g' + 1)) S ι :=
  have generators : C '' S ∪ range u ⊆ smallPolysOver g' S ι :=
    union_subset (fun _ hc ↦ mem_smallPolyValues_self hg' (.inl hc)) (range_subset_iff.2 hu)
  smallPolyValues_smallPolyValues_subset <| smallPolyValues_mono le_rfl generators <|
    mem_smallPolyValues_iff_exists_aeval.2 ⟨P, hP, rfl⟩

/-- A partial derivative of a polynomial of size `g` has size `2 g`. -/
theorem pderiv_mem_smallPolysOver_add (hP : P ∈ smallPolysOver g S τ) (i : τ) :
    pderiv i P ∈ smallPolysOver (g + g) S τ := by
  classical
  refine derivation_mem_smallPolyValues_add (g' := 0) (pderiv i) hP .rfl ?_
  rintro _ (⟨c, -, rfl⟩ | ⟨j, rfl⟩) <;>
    simp [Pi.single_apply, apply_ite, one_mem_smallPolyValues, zero_mem_smallPolyValues]

/-- A partial derivative of a polynomial of size `σ s` has size `σ (s + 1)`. -/
theorem pderiv_mem_smallPolysOver (hP : P ∈ smallPolysOver (σ s) S τ) (i : τ) :
    pderiv i P ∈ smallPolysOver (σ (s + 1)) S τ :=
  smallPolysOver_mono (GrowthScale.add_le le_rfl le_rfl) Subset.rfl
    (pderiv_mem_smallPolysOver_add hP i)

/-- Renaming or identifying variables does not increase the size over `S`. -/
theorem rename_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (f : τ → ι) :
    rename f P ∈ smallPolysOver g S ι :=
  map_mem_smallPolyValues (rename f) (by rintro _ (⟨a, ha, rfl⟩ | ⟨i, rfl⟩) <;> simp [*]) hP

/-- If `P` is a polynomial of size `g` over `S`, then its homogenisation `T ^ g P(X / T)` is a
polynomial of size `2 g` over `S`. Here `T` is the variable `b`, and `ν` places the variables of
`P`. -/
theorem homogenize_mem_smallPolysOver (hP : P ∈ smallPolysOver g S τ) (b : ι) (ν : τ → ι) :
    homogenize b ν g P ∈ smallPolysOver (2 * g) S ι := by
  -- It is a sum of `g + 1 ≤ 2 ^ g` components, each times a power of `T` of degree at most `g`.
  have component (i) : homogeneousComponent i P ∈ smallPolysOver g S τ :=
    weightedHomogeneousComponent_mem_smallPolysOver hP 1 i
  have term (i) (_ : i ∈ Finset.range (g + 1)) : IsSignedMonomialSum (C '' S ∪ range X)
      (1 * 2 ^ g) (2 * g) (X b ^ (g - i) * rename ν (homogeneousComponent i P)) :=
    ((IsSignedMonomialSum.pow_of_mem (mem_union_right _ (mem_range_self b)) _).mul
      (rename_mem_smallPolysOver (component i) ν)).mono le_rfl (by omega)
  exact (IsSignedMonomialSum.sum term).mono
    (by simpa [two_mul, pow_add] using Nat.lt_two_pow_self) le_rfl

/-- A ring homomorphism maps the polynomials of size `g` over `S` onto those over the image of
`S`. -/
theorem image_map_smallPolysOver (φ : R →+* R') :
    map φ '' smallPolysOver g S τ = smallPolysOver g (φ '' S) τ := by
  simp [smallPolysOver, image_smallPolyValues, image_union, image_image, ← range_comp,
    Function.comp_def]

/-! ### Polynomials in one variable -/

/-- The polynomials in one variable of size `g` over `S` correspond to those in the variables `Unit`
under the isomorphism of `MvPolynomial Unit R` with `R[X]`. -/
theorem mem_smallPolyValues_iff_uniqueAlgEquiv {P : Polynomial R} :
    P ∈ smallUnivariatePolys g S ↔ ∃ Q ∈ smallPolysOver g S Unit, uniqueAlgEquiv R Unit Q = P := by
  -- The isomorphism is evaluation at `X`.
  simpa using! mem_smallPolyValues_iff_exists_aeval (t := fun _ : Unit ↦ Polynomial.X)

/-- A polynomial in one variable of size `g` over `S` has degree at most `g`. -/
theorem natDegree_le_of_mem_smallPolyValues {P : Polynomial R} (hP : P ∈ smallUnivariatePolys g S) :
    P.natDegree ≤ g := by
  obtain ⟨Q, hQ, rfl⟩ := mem_smallPolyValues_iff_uniqueAlgEquiv.1 hP
  exact (aeval_natDegree_le Q (totalDegree_le_of_mem_smallPolysOver hQ) _
    fun _ => Polynomial.natDegree_X_le).trans_eq (mul_one g)

/-- The coefficients of a polynomial in one variable of size `g` over `S` have size `g` over `S`. -/
theorem polynomial_coeff_mem_smallPolyValues {P : Polynomial R}
    (hP : P ∈ smallUnivariatePolys g S) (i : ℕ) : P.coeff i ∈ smallPolyValues g S := by
  obtain ⟨Q, hQ, rfl⟩ := mem_smallPolyValues_iff_uniqueAlgEquiv.1 hP
  rw [coeff_uniqueAlgEquiv]
  exact coeff_mem_smallPolyValues hQ _

theorem polynomial_C_mem_smallPolyValues (ha : a ∈ smallPolyValues g S) :
    Polynomial.C a ∈ smallUnivariatePolys g S :=
  map_mem_smallPolyValues Polynomial.C (fun _ hx => Or.inr (mem_image_of_mem _ hx)) ha

/-- A polynomial in one variable of degree at most `n`, with coefficients of size `g` over `S`, has
size `g + 2 n` over `S`. -/
theorem polynomial_mem_smallPolyValues_of_coeff {P : Polynomial R} {n : ℕ} (deg : P.natDegree ≤ n)
    (hP : ∀ i, P.coeff i ∈ smallPolyValues g S) : P ∈ smallUnivariatePolys (g + 2 * n) S := by
  -- It is the sum of `n + 1 ≤ 2 ^ n` terms of size `g + n`.
  rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg), show g + 2 * n = n + (g + n) by ring]
  refine sum_mem_smallPolyValues_add (by simpa using n.lt_two_pow_self) fun i hi ↦
    mul_mem_smallPolyValues_add (polynomial_C_mem_smallPolyValues (hP i)) ?_
  exact (IsSignedMonomialSum.pow_of_mem (mem_insert ..) i).mono Nat.one_le_two_pow
    (Finset.mem_range_succ_iff.1 hi)

/-- Reversing the coefficients of a polynomial of size `g` gives a polynomial of size `3 g`. -/
theorem reverse_mem_smallPolyValues {P : Polynomial R} (hP : P ∈ smallUnivariatePolys g S) :
    P.reverse ∈ smallUnivariatePolys (3 * g) S :=
  smallPolyValues_mono (by omega) subset_rfl <| polynomial_mem_smallPolyValues_of_coeff
    (P.reverse_natDegree_le.trans (natDegree_le_of_mem_smallPolyValues hP))
    fun i => P.coeff_reverse i ▸ polynomial_coeff_mem_smallPolyValues hP _

/-- A ring homomorphism maps the polynomials in one variable of size `g` over `S` onto those over
the image of `S`. -/
theorem image_polynomialMap_smallPolyValues (φ : R →+* R') :
    Polynomial.map φ '' smallUnivariatePolys g S = smallUnivariatePolys g (φ '' S) := by
  simpa [smallUnivariatePolys, image_insert_eq, image_image] using
    image_smallPolyValues (Polynomial.mapRingHom φ) (S := insert .X (.C '' S))

/-! ### Integer polynomials -/

theorem PolySizeLE.mono {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (hg : g ≤ g') :
    PolySizeLE g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

/-- An integer polynomial has size `g` over no constants if and only if it has size `g`. -/
theorem mem_smallPolysOver_empty {P : MvPolynomial ι ℤ} :
    P ∈ smallPolysOver g ∅ ι ↔ PolySizeLE g P := by
  simp [smallPolysOver, mem_smallPolyValues_range_X]

/-- An integer polynomial of size `g`, regarded over a ring, has size `g` over any set of
constants. -/
theorem map_mem_smallPolysOver (φ : ℤ →+* R) {P : MvPolynomial τ ℤ} (hP : PolySizeLE g P) :
    map φ P ∈ smallPolysOver g S τ :=
  map_mem_smallPolyValues (map φ) (by simp [MapsTo]) (mem_smallPolyValues_range_X.2 hP)

/-- A partial derivative of an integer polynomial of size `σ s` has size `σ (s + 1)`. -/
theorem PolySizeLE.pderiv {P : MvPolynomial ι ℤ} (hP : PolySizeLE (σ s) P) (j : ι) :
    PolySizeLE (σ (s + 1)) (pderiv j P) :=
  mem_smallPolysOver_empty.1 (pderiv_mem_smallPolysOver (mem_smallPolysOver_empty.2 hP) j)

/-- Renaming or identifying variables does not increase the size. -/
theorem polySizeLE_rename {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P) (f : ι → τ) :
    PolySizeLE g (rename f P) :=
  mem_smallPolysOver_empty.1 (rename_mem_smallPolysOver (mem_smallPolysOver_empty.2 hP) f)

/-- A weighted homogeneous component of an integer polynomial of size `g` has size `g`. -/
theorem PolySizeLE.weightedHomogeneousComponent {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P)
    {w : ι → ℕ} (e : ℕ) : PolySizeLE g (weightedHomogeneousComponent w e P) :=
  mem_smallPolysOver_empty.1
    (weightedHomogeneousComponent_mem_smallPolysOver (mem_smallPolysOver_empty.2 hP) w e)

/-! ### One equation for all relations of bounded size -/

/-- In a domain, the nonzero members of a set of at most `2 ^ n` elements of size `g` have a nonzero
common multiple of size `2 ^ (n + g)`, namely their product. -/
theorem exists_common_multiple_mem_smallPolyValues [IsDomain R] {n : ℕ} (finite : T.Finite)
    (few : T.ncard ≤ 2 ^ n) (small : T ⊆ smallPolyValues g S) :
    ∃ b ≠ 0, b ∈ smallPolyValues (2 ^ (n + g)) S ∧ ∀ a ∈ T, a ≠ 0 → a ∣ b := by
  classical
  lift T to Finset R using finite
  have product : ∏ a ∈ T.erase 0, a ∈ smallPolyValues ((T.erase 0).card * g) S :=
    prod_mem_smallPolyValues_mul fun _ ha ↦ small (Finset.mem_of_mem_erase ha)
  have size_le : (T.erase 0).card * g ≤ 2 ^ (n + g) := by
    grw [Finset.card_erase_le, ← ncard_coe_finset, few, pow_add, ← g.lt_two_pow_self]
  exact ⟨_, Finset.prod_ne_zero_iff.2 fun _ ↦ Finset.ne_of_mem_erase,
    smallPolyValues_mono size_le subset_rfl product,
    fun a ha ne ↦ Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨ne, ha⟩)⟩

/-- **One hypersurface contains all hypersurfaces of bounded size.** Let `S` be a finite set of
constants in a domain `k`, and let there be at most `n` constants and variables together. Then one
nonzero polynomial of size `2 ^ ((g + 2) (g + 1) ^ n + g)` over `S` vanishes at every point, in any
`k`-algebra, that has a relation of size `g` over `S`. -/
theorem exists_common_equation_of_hasSmallRelation {k : Type*} [CommRing k] [IsDomain k]
    [Fintype τ] {S : Set k} (finite : S.Finite) {n : ℕ} (card : S.ncard + Fintype.card τ ≤ n)
    (g : ℕ) :
    ∃ Q ≠ 0, Q ∈ smallPolysOver (2 ^ ((g + 2) * (g + 1) ^ n + g)) S τ ∧
      ∀ (F : Type) [CommRing F] [Algebra k F] (y : τ → F),
        HasSmallRelation g (algebraMap k F '' S) y → aeval y Q = 0 := by
  -- There are few polynomials of size `g` over `S`. Take a common multiple `Q` of the nonzero ones.
  obtain ⟨Q, Q_ne, small, dvd⟩ := exists_common_multiple_mem_smallPolyValues
    (finite_smallPolysOver finite) (ncard_smallPolysOver_le finite card) subset_rfl
  refine ⟨Q, Q_ne, small, ?_⟩
  -- A relation of `y` is the image of such a polynomial `P`, which divides `Q`.
  rintro F _ _ y ⟨_, relation, ne, root⟩
  obtain ⟨P, P_small, rfl⟩ := (image_map_smallPolysOver (algebraMap k F)).ge relation
  obtain ⟨P', rfl⟩ := dvd P P_small (ne_zero_of_map ne)
  rw [map_mul, aeval_def, ← eval_map, root, zero_mul]

end Size
