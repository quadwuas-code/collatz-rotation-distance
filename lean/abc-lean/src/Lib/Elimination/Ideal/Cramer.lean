import Lib.Elimination.Size
import Lib.LinearAlgebra.Determinant.Cramer
import Lib.LinearAlgebra.Small.Relations
import Lib.Polynomial.Homogeneous.Direction

/-!
# Linear relations and equations of bounded size, by Cramer's rule

This file shows that homogeneous linear systems in boundedly many unknowns, with coefficients of
bounded size, have solution spaces spanned by vectors of bounded size.
An element has *size* `g` over a set `S` if it is the value at elements of `S` of an integer
polynomial of degree at most `g` and `ℓ¹`-norm at most `2 ^ g` (`smallPolyValues g S`). *Small*
means of size `σ s`, a term of a fast growing sequence. A set of vectors *has small linear
relations* if the relations among boundedly many of them are spanned by those with small
coefficients (`HasSmallLinearRelations`).

Vectors with small entries have small linear relations, since minors serve as coefficients
(`hasSmallLinearRelations_pi`). So a relation that involves a given vector can be replaced by a
small one that involves it (`HasSmallLinearRelations.exists_apply_ne_zero`, in
`Lib.LinearAlgebra.Small.Relations`). If a linear map sends the monomials of a polynomial in its
kernel into such a set, and the degree and the number of variables are bounded, the polynomial is a
combination of small ones in the kernel (`HasSmallLinearRelations.mem_span_smallPolysOver`). So an
equation of bounded degree of a set of points with coordinates in `S` is a linear combination of
small equations (`mem_span_of_mem_vanishingIdeal`). These bounds are used for Perron's theorem, in
`Lib.Elimination.Variety.Perron`, and for equations of loci, in `Lib.Elimination.Ideal.Relation`.
-/

namespace Size

open MvPolynomial Set

variable {k : Type*} [Field k] {σ : GrowthScale} {s g g' n : ℕ}

/-- A polynomial of degree at most `σ s` in at most `σ.dim s` variables has at most `σ (s + 2)`
monomials. -/
theorem card_support_le_of_totalDegree_le {R τ : Type*} [CommSemiring R] [Fintype τ]
    {P : MvPolynomial τ R}
    (card : Fintype.card τ ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) : P.support.card ≤ σ (s + 2) :=
  (card_support_le_pow_of_totalDegree_le deg).trans <|
    GrowthScale.pow_le_size_succ_of_le_dim (GrowthScale.add_le le_rfl (σ.one_le s))
      (σ.le_dim_of_level_le card s.le_succ)

/-! ### Small linear systems -/

section Cramer

variable {K ι : Type*} [Field K] {S : Set K}

/-- **Cramer's rule.** Consider the functions on any set whose values have size `g` over `S`. The
linear relations among `g` or fewer of them are spanned by those with coefficients of any size
`g' ≥ 2 g ^ 2` over `S`. -/
theorem hasSmallLinearRelations_pi (ρ : Type*) (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S)
      {f : ρ → K | ∀ r, f r ∈ smallPolyValues g S} := by
  -- The relations are the kernel of the matrix `A` with the functions as columns. It is spanned by
  -- columns of adjugates of square matrices `G` with small entries.
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv ↦ ?_⟩
  let A : Matrix ρ (Fin m) K := (Matrix.of v).transpose
  have combination : Fintype.linearCombination K v = A.mulVecLin := by
    ext
    simp [A]
  let T := {r : Fin m → K | ∀ j, r j ∈ smallPolyValues g S}
  have units (i) : Pi.single i 1 ∈ T := by
    simp [T, Pi.single_apply, ite_mem, one_mem_smallPolyValues, zero_mem_smallPolyValues]
  refine combination ▸ (A.isSpannedBy_adjugate_col (T := T) (fun r i ↦ hv i r) units).mono ?_
  rintro _ ⟨G, entries, j, rfl⟩ i
  -- An entry of the adjugate is the determinant of `G` with one row replaced by a unit vector.
  have size_le : m * (g + m) ≤ g' := by nlinarith
  rw [Matrix.col_apply, Matrix.adjugate_apply]
  refine det_mem_smallPolyValues_of_le (fun k l ↦ ?_) (by simpa using size_le)
  simp [Matrix.updateRow_apply, ite_mem, entries k l, units i l]

/-- The size `2 g ^ 2` that comes from Cramer's rule is at most `σ (s + 2)` for `g = σ s`. -/
theorem _root_.GrowthScale.two_mul_sq_le (σ : GrowthScale) (s : ℕ) : 2 * σ s ^ 2 ≤ σ (s + 2) :=
  GrowthScale.mul_le (σ.two_le _) (GrowthScale.pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s))

/-- **Cramer's rule in a basis.** Consider the vectors whose coordinates in a basis `b` have size
`g` over `S`, for instance polynomials with coefficients of size `g`. The linear relations among
`n ≤ g` or fewer of them are spanned by those with coefficients of any size `g' ≥ 2 g ^ 2` over
`S`. -/
theorem hasSmallLinearRelations_repr {M : Type*} [AddCommGroup M] [Module K M]
    (b : Module.Basis ι K M) (few : n ≤ g) (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations n (smallPolyValues g' S) {v | ∀ i, b.repr v i ∈ smallPolyValues g S} :=
  have cramer := (hasSmallLinearRelations_pi ι le).of_mapsTo (.pi b.coord)
    (fun _ _ ↦ b.ext_elem ∘ congrFun) fun _ ↦ id
  ⟨cramer.zero_mem, fun m hm ↦ cramer.spans m (hm.trans few)⟩

/-- The linear relations among `g` or fewer polynomials of size `g` over `S` are spanned by those
with coefficients of any size `g' ≥ 2 g ^ 2` over `S`. -/
theorem hasSmallLinearRelations_smallPolysOver (le : 2 * g ^ 2 ≤ g') :
    HasSmallLinearRelations g (smallPolyValues g' S) (smallPolysOver g S ι) :=
  (hasSmallLinearRelations_repr (basisMonomials ι K) le_rfl le).mono le_rfl
    fun _ ↦ coeff_mem_smallPolyValues

/-- **Linear relations are defined over the constants of definition.** *Size* `g` over `S` means an
integer polynomial in `S` of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`, and `σ` is a fast
growing sequence. Let `n ≤ σ s`. Whenever a member of `V` is a combination of `n` or fewer
independent members, let the coefficients be quotients of elements of size `σ s` over `S`. Then the
relations among `n` or fewer members are spanned by those with coefficients of size `σ (s + 3)`. -/
theorem _root_.HasSmallLinearRelations.of_definingConstants_subset {A : Type*} [AddCommGroup A]
    [Module K A] {V : Set A} (le : n ≤ σ s)
    (subset : definingConstants K n V ⊆ smallFractions (σ s) S) :
    HasSmallLinearRelations n (smallPolyValues (σ (s + 3)) S) V := by
  -- Some of the `v i`, the `v (j a)`, form a basis of their span. The coordinates `c i` of the
  -- `v i` are constants of definition, so small fractions.
  refine ⟨zero_mem_smallPolyValues, fun m hm v hv ↦ ?_⟩
  obtain ⟨κ, j, injective, spans, basis⟩ := exists_linearIndependent' K v
  have := Fintype.ofInjective j injective
  have few : Fintype.card κ ≤ n := (Fintype.card_le_of_injective j injective).trans (by simpa)
  choose c fractions (eq : ∀ i, ∑ a, c i a • v (j a) = v i) using fun i ↦
    exists_sum_smul_eq_of_definingConstants_subset subset
      (mem_smallFractions_of_mem_smallPolyValues zero_mem_smallPolyValues) few
      (hv <| j ·) (hv i) (spans.ge (Submodule.subset_span ⟨i, rfl⟩))
  -- Clear the denominators of each coordinate `a` by a unit `q a`.
  have bound : m * σ s ≤ σ (s + 1) := σ.mul_le (hm.trans le) le_rfl
  choose q _ unit small using fun a ↦
    exists_common_denom (I := .univ) (fun i _ ↦ fractions i a) (by simpa using bound)
  lift q to κ → Kˣ using unit
  -- In the basis `v (j a) / q a` the `v i` have the small coordinates `q a * c i a`.
  have coordinates (i) : Fintype.linearCombination K (q⁻¹ • v ∘ j) (fun a ↦ q a * c i a) = v i := by
    simp [Fintype.linearCombination_apply, Units.smul_def, smul_smul, mul_comm (q _ : K), eq]
  -- Apply Cramer's rule to these coordinate vectors.
  have cramer := (hasSmallLinearRelations_pi (S := S) κ (σ.two_mul_sq_le (s + 1))).image
    (basis.units_smul q⁻¹).fintypeLinearCombination_injective
  exact cramer.spans m (σ.le_size_of_level_le (hm.trans le) le_self_add) v
    fun i ↦ ⟨_, (small · i (by simp)), coordinates i⟩

end Cramer

/-! ### Small polynomial equations -/

section Equations

variable {A ι : Type*} [CommRing A] [Algebra k A] {S : Set k} {w : ι → A}
    {P : MvPolynomial ι k}

/-- A polynomial in functions is evaluated pointwise. -/
theorem _root_.MvPolynomial.aeval_pi_apply {ρ : Type*} (w : ι → ρ → k) (P : MvPolynomial ι k)
    (r : ρ) : aeval w P r = eval (w · r) P :=
  comp_aeval_apply w (Pi.evalAlgHom k _ r) P

section Monomials

variable {R : Type*} [CommRing R] [Algebra R A] {P : MvPolynomial ι R}

/-- The monomials of a polynomial of degree at most `g`, evaluated at `w`, have size `g` over the
entries of `w`. -/
theorem aeval_monomial_mem_smallPolyValues (deg : P.totalDegree ≤ g) {m : ι →₀ ℕ}
    (hm : m ∈ P.support) : aeval w (monomial m (1 : R)) ∈ smallPolyValues g (range w) :=
  map_mem_smallPolyValues (aeval w) (by simp [MapsTo]) <| zero_add g ▸
    monomial_mem_smallPolysOver_add (S := ∅) one_mem_smallPolyValues
      ((le_totalDegree hm).trans deg)

open Submodule in
/-- A polynomial is a combination of monomials. -/
theorem aeval_mem_span_smallPolyValues (degree : P.totalDegree ≤ g) :
    aeval w P ∈ span R (smallPolyValues g (range w)) :=
  mapsTo_span (f := (aeval w).toLinearMap)
    (forall_mem_image.2 fun _ ↦ aeval_monomial_mem_smallPolyValues degree)
    ((basisMonomials ι R).mem_span_repr_support P)

end Monomials

/-- **A minimal equation has a small multiple.** Let the kernel of the linear map `L` consist of the
multiples of `P ≠ 0`. Let `P` have at most `n` monomials, and let `L` map them into a set `V` in
which the relations among that many members are spanned by those over `S`. Then a nonzero constant
multiple of `P` has its coefficients in `S`. -/
theorem _root_.HasSmallLinearRelations.exists_coeff_C_mul_mem {V : Set A}
    (rel : HasSmallLinearRelations n S V) (L : MvPolynomial ι k →ₗ[k] A) (ne : P ≠ 0)
    (card : P.support.card ≤ n) (monomials : ∀ m ∈ P.support, L (monomial m 1) ∈ V)
    (minimal : ∀ Q, L Q = 0 ↔ P ∣ Q) : ∃ c ≠ 0, ∀ m, (C c * P).coeff m ∈ S := by
  -- As `P` is a linear relation among its monomials, these have a small relation `Q`.
  have spanned := rel.mem_span_small_ker_of_map_eq_zero (basisMonomials ι k) L card monomials
    ((minimal P).2 dvd_rfl)
  obtain ⟨Q, ⟨coeff_mem, among, zero⟩, Q_ne⟩ :=
    Submodule.exists_apply_ne_zero_of_mem_span spanned .id ne
  -- It is a multiple of `P` of no larger degree, so a constant multiple.
  obtain ⟨R, constant : R.totalDegree ≤ 0, rfl⟩ := exists_totalDegree_le_and_eq_mul_of_dvd
    ((minimal Q).1 zero) ((totalDegree_le_of_support_subset among).trans le_add_self)
  rw [totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 constant), mul_comm] at coeff_mem Q_ne
  exact ⟨_, C_ne_zero.1 (left_ne_zero_of_mul Q_ne), coeff_mem⟩

variable [Fintype ι]

/-- **A kernel element of bounded degree is a combination of ones of bounded height**, if the linear
map `L` sends its monomials into a set with small linear relations. *Size* `g` over `S` means an
integer polynomial in `S` (and the variables) of degree at most `g` and `ℓ¹`-norm at most `2 ^ g`.
Let `P` have degree at most `σ s` and at most `σ.dim s` variables, hence at most `σ (s + 2)`
monomials. Let `L` map these into a set `V` in which the relations among that many members are
spanned by those of size `σ t` over `S` (`rel`), with `s ≤ t`. If `L P = 0`, then `P` is a linear
combination of polynomials in the kernel that have size `σ (t + 2)` over `S` and involve only
monomials of `P`. -/
theorem _root_.HasSmallLinearRelations.mem_span_smallPolysOver {M : Type*} [AddCommGroup M]
    [Module k M] {V : Set M} {t : ℕ} {L : MvPolynomial ι k →ₗ[k] M}
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S) V) (le : s ≤ t)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s)
    (monomials : ∀ m ∈ P.support, L (monomial m 1) ∈ V) (zero : L P = 0) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (t + 2)) S ι | Q.support ⊆ P.support ∧ L Q = 0} := by
  refine Submodule.span_mono ?_ <| rel.mem_span_small_ker_of_map_eq_zero (basisMonomials ι k) L
    (card_support_le_of_totalDegree_le card deg) monomials zero
  rintro Q ⟨coeff_mem : ∀ m, Q.coeff m ∈ smallPolyValues (σ t) S, support, Q_zero⟩
  have degree : Q.totalDegree ≤ σ t :=
    σ.le_size_of_level_le ((totalDegree_le_of_support_subset support).trans deg) le
  exact ⟨mem_smallPolysOver_of_coeff (σ.le_size_of_le_dim card le) degree coeff_mem,
    support, Q_zero⟩

/-- **A relation of bounded degree gives one of bounded height.** Let `P` be an equation of `w` of
degree at most `σ s` in at most `σ.dim s` variables. Let the linear relations among integer
polynomials of size `σ s` in `w` be spanned by those of size `σ t` over `S` (`rel`), where `s ≤ t`.
If a linear map `f` does not kill `P`, it does not kill some equation of size `σ (t + 2)` over
`S`. -/
theorem _root_.HasSmallLinearRelations.exists_aeval_eq_zero {V : Set A} {t : ℕ}
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S) V)
    (values : smallPolyValues (σ s) (range w) ⊆ V) (card : Fintype.card ι ≤ σ.dim s)
    (deg : P.totalDegree ≤ σ s) (root : aeval w P = 0) {N : Type*} [AddCommMonoid N] [Module k N]
    (f : MvPolynomial ι k →ₗ[k] N) (ne : f P ≠ 0) (le : s ≤ t := by omega) :
    ∃ Q ∈ smallPolysOver (σ (t + 2)) S ι, f Q ≠ 0 ∧ aeval w Q = 0 := by
  have spanned := rel.mem_span_smallPolysOver (L := (aeval w).toLinearMap) le card deg
    (fun _ hm ↦ values (aeval_monomial_mem_smallPolyValues deg hm)) root
  obtain ⟨Q, ⟨small, -, zero⟩, Q_ne⟩ := Submodule.exists_apply_ne_zero_of_mem_span spanned f ne
  exact ⟨Q, small, Q_ne, zero⟩

/-- **The equations of a set of points follow from small ones.** Let `D` be a set of points with at
most `σ.dim s` coordinates, viewed as functions on `D`. Let the linear relations among integer
polynomials of size `σ s` in these functions be spanned by those of size `σ t` over `S` (`rel`),
where `s ≤ t`. A polynomial `P` of degree at most `σ s` that vanishes on `D` is a linear combination
of polynomials of size `σ (t + 2)` over `S` that vanish on `D` and involve only monomials of `P`. -/
theorem _root_.HasSmallLinearRelations.mem_span_vanishingIdeal {D : Set (ι → k)} {t : ℕ}
    (rel : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ t) S)
      (smallPolyValues (σ s) (range fun i (y : D) ↦ y.1 i))) (le : s ≤ t)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) (hP : P ∈ vanishingIdeal k D) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (t + 2)) S ι | Q.support ⊆ P.support ∧ Q ∈ vanishingIdeal k D} := by
  -- The vanishing ideal is the kernel of evaluation at the coordinate functions.
  let L := (aeval (R := k) fun i (y : D) ↦ y.1 i).toLinearMap
  have kernel (Q) : Q ∈ vanishingIdeal k D ↔ L Q = 0 := by
    simp [L, _root_.funext_iff, aeval_pi_apply, mem_vanishingIdeal_iff]
  simp only [kernel] at hP ⊢
  exact rel.mem_span_smallPolysOver le card deg
    (fun _ ↦ aeval_monomial_mem_smallPolyValues deg) hP

/-- **Small equations of a set of points.** Let `D` be a set of points with at most `σ.dim s`
coordinates, all in `S`. A polynomial `P` of degree at most `σ s` that vanishes on `D` is a linear
combination of polynomials of size `σ (s + 8)` over `S` that vanish on `D` and involve only
monomials of `P`. -/
theorem mem_span_of_mem_vanishingIdeal {D : Set (ι → k)} (hD : ∀ y ∈ D, ∀ i, y i ∈ S)
    (card : Fintype.card ι ≤ σ.dim s) (deg : P.totalDegree ≤ σ s) (hP : P ∈ vanishingIdeal k D) :
    P ∈ Submodule.span k
      {Q ∈ smallPolysOver (σ (s + 8)) S ι | Q.support ⊆ P.support ∧ Q ∈ vanishingIdeal k D} := by
  -- Small polynomials in the coordinates have small values, so Cramer's rule applies.
  have cramer : HasSmallLinearRelations (σ (s + 2)) (smallPolyValues (σ (s + 6)) S)
      {f : D → k | ∀ y, f y ∈ smallPolyValues (σ (s + 2)) S} :=
    hasSmallLinearRelations_pi D ((σ.two_mul_sq_le _).trans (σ.mono (by omega)))
  refine (cramer.mono le_rfl fun f hf y ↦ ?_).mem_span_vanishingIdeal le_self_add card deg hP
  exact mem_smallPolyValues_of_le
    (map_mem_smallPolyValues (Pi.evalRingHom _ y) (forall_mem_range.2 (hD y y.2)) hf) le_self_add

end Equations

end Size
