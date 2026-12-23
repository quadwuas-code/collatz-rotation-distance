import Lib.CommAlg.Generators
import Lib.CommAlg.Submodule.Pow
import Lib.Elimination.Variety.Noether
import Lib.WittJet.Weight
import Lib.Elimination.Variety.Perron
import Lib.Field.Ultraproduct
import Lib.LinearAlgebra.BaseChange.Basic

/-!
# Families with the same small relations

This file defines the relation on which quantifier elimination with bounds rests
(`Lib.Elimination.Specialization.Partner`); it is used to transfer algebraic properties from one
point to another. An integer polynomial has *size `g`* if its degree is at most `g` and the absolute
values of its coefficients sum to at most `2 ^ g`. Two families `x`, `x'` in commutative rings *have
the same small relations*, or are *alike*, at size `g` if the same polynomials of size `g` vanish at
both (`SameSmallRelations`). This is the bounded form of generating isomorphic rings, with
`x i ↦ x' i`. For example, `π` and an integer `n > 2 ^ g` are alike at size `g`, but not at the size
of `X - n`.

A polynomial *of size `g` over `x`* (`smallPolysOver`) is `P(x, Y)` for an integer polynomial `P` of
size `g`; its coefficients in `Y` have size `g` over `x`. So if `(x, a)` and `(x', a')` are alike
and `a` is a zero of a nonzero polynomial of size `g` over `x`, the same holds for `a'` over `x'`
(`SameSmallRelations.hasSmallRelation`). Some lemmas take for `g` a size `σ s` of a growth scale
`σ` (`GrowthScale`), a rapidly increasing sequence.
-/

open MvPolynomial Set

open scoped Polynomial in
/-- A polynomial over a product ring is evaluated at a pair in each factor separately. -/
theorem Polynomial.eval_prodMk {R R' : Type*} [Semiring R] [Semiring R'] (P : (R × R')[X]) (x y) :
    P.eval (x, y) = (P.eval₂ (.fst R R') x, P.eval₂ (.snd R R') y) :=
  Prod.ext (eval₂_at_apply (.fst R R') (x, y)).symm (eval₂_at_apply (.snd R R') (x, y)).symm

namespace Size

variable {R R' ι κ : Type*} [CommRing R] [CommRing R']

/-- Two families, given as the set `S` of pairs of corresponding members, *have the same small
relations* (are *alike*) at size `g`: an integer polynomial of size `g` vanishes at the first family
if and only if it vanishes at the second (`sameSmallRelations_pairs_iff_aeval_eq_zero`). Here
`smallPolyValues g S` is taken in the product ring, so its members `a` are the pairs `(P(x), P(x'))`
with `P` of size `g`. If the families are alike at every size, then matching the members defines an
isomorphism of the subrings that they generate. -/
def SameSmallRelations (g : ℕ) (S : Set (R × R')) : Prop :=
  ∀ a ∈ smallPolyValues g S, a.1 = 0 ↔ a.2 = 0

/-- The set of pairs `(x i, x' i)` of two families with a common index set. Each member of a pair is
called the partner of the other. A set `U` and its image under a map `φ` are given in the same way
by Mathlib's `Set.graphOn φ U`, the set of the pairs `(a, φ a)` with `a ∈ U`. -/
def pairs (x : ι → R) (x' : ι → R') : Set (R × R') := range fun i => (x i, x' i)

variable {σ : GrowthScale} {s g g' : ℕ} {S T : Set (R × R')}

section

omit [CommRing R] [CommRing R']

@[simp] theorem fst_image_pairs (x : ι → R) (x' : ι → R') : Prod.fst '' pairs x x' = range x := by
  simp [pairs, ← range_comp, Function.comp_def]

@[simp] theorem snd_image_pairs (x : ι → R) (x' : ι → R') : Prod.snd '' pairs x x' = range x' := by
  simp [pairs, ← range_comp, Function.comp_def]

theorem swap_image_pairs (x : ι → R) (x' : ι → R') : Prod.swap '' pairs x x' = pairs x' x :=
  (range_comp _ _).symm

end

/-! ### Criteria and first consequences -/

/-- Alike families remain alike at a smaller size and on a subset of the pairs. -/
theorem SameSmallRelations.mono (h : SameSmallRelations g' T) (hg : g ≤ g') (hS : S ⊆ T) :
    SameSmallRelations g S :=
  fun a ha => h a (smallPolyValues_mono hg hS ha)

/-- Subfamilies, with the same indices, of alike families are alike. -/
theorem SameSmallRelations.comp {x : ι → R} {x' : ι → R'} (h : SameSmallRelations g (pairs x x'))
    (m : κ → ι) : SameSmallRelations g (pairs (x ∘ m) (x' ∘ m)) :=
  h.mono le_rfl (range_comp_subset_range m fun i => (x i, x' i))

/-- The images of `U` under two homomorphisms are alike at size `g` if and only if the two kernels
contain the same values at `U` of integer polynomials of size `g`. -/
theorem sameSmallRelations_image_iff_map_eq_zero {A : Type*} [CommRing A] (φ : A →+* R)
    (ψ : A →+* R') {U : Set A} :
    SameSmallRelations g (φ.prod ψ '' U) ↔ ∀ a ∈ smallPolyValues g U, φ a = 0 ↔ ψ a = 0 := by
  simp [SameSmallRelations, ← image_smallPolyValues]

/-- Having the same small relations is symmetric in the two families. -/
theorem SameSmallRelations.swap (h : SameSmallRelations g S) :
    SameSmallRelations g (Prod.swap '' S) :=
  (sameSmallRelations_image_iff_map_eq_zero (.snd R R') (.fst R R')).2 fun a ha ↦ (h a ha).symm

/-- If the nonzero values at `U` of integer polynomials of size `g` are units, the images of `U`
under any two homomorphisms to nonzero rings are alike at size `g`. -/
theorem sameSmallRelations_image_of_isUnit {A : Type*} [CommRing A] [Nontrivial R] [Nontrivial R']
    (φ : A →+* R) (ψ : A →+* R') {U : Set A}
    (unit : ∀ a ∈ smallPolyValues g U, a ≠ 0 → IsUnit a) :
    SameSmallRelations g (φ.prod ψ '' U) := by
  refine (sameSmallRelations_image_iff_map_eq_zero φ ψ).2 fun a ha ↦ ?_
  obtain rfl | ne := eq_or_ne a 0
  · simp
  · exact iff_of_false ((unit a ha ne).map φ).ne_zero ((unit a ha ne).map ψ).ne_zero

/-- A set and its image under an injective homomorphism are alike at every size. -/
theorem sameSmallRelations_graph_of_injective {φ : R →+* R'} (hφ : Function.Injective φ)
    (U : Set R) :
    SameSmallRelations g (graphOn φ U) :=
  (sameSmallRelations_image_iff_map_eq_zero (RingHom.id R) φ).2 fun _ _ =>
    (map_eq_zero_iff φ hφ).symm

/-- The values of the integer polynomials of size `g` at the families `(φ U, y)` and `(ψ U, y')`
come from the polynomials of size `g` over `U`: evaluate the image under `φ` at `y` and the image
under `ψ` at `y'`. -/
theorem smallPolyValues_image_union_pairs {A : Type*} [CommRing A] (φ : A →+* R) (ψ : A →+* R')
    {U : Set A} {y : κ → R} {y' : κ → R'} :
    smallPolyValues g (φ.prod ψ '' U ∪ pairs y y') =
      (eval₂Hom φ y).prod (eval₂Hom ψ y') '' smallPolysOver g U κ := by
  rw [smallPolysOver, image_smallPolyValues]
  simp [pairs, image_union, image_image, ← range_comp, Function.comp_def, funext (φ.prod_apply ψ)]

/-- The families `(φ U, y)` and `(ψ U, y')` are alike at size `g` if and only if, for each
polynomial of size `g` over `U`, its image under `φ` vanishes at `y` exactly when its image under
`ψ` vanishes at `y'`. -/
theorem sameSmallRelations_image_union_pairs_iff {A : Type*} [CommRing A] (φ : A →+* R)
    (ψ : A →+* R') {U : Set A} {y : κ → R} {y' : κ → R'} :
    SameSmallRelations g (φ.prod ψ '' U ∪ pairs y y') ↔
      ∀ P ∈ smallPolysOver g U κ, eval₂Hom φ y P = 0 ↔ eval₂Hom ψ y' P = 0 := by
  simp [SameSmallRelations, smallPolyValues_image_union_pairs]

/-- The members of `smallPolyValues g (pairs x x')` are the pairs `(P(x), P(x'))` for the integer
polynomials `P` of size `g`: the case of no constants. -/
theorem smallPolyValues_pairs {x : ι → R} {x' : ι → R'} : smallPolyValues g (pairs x x') =
    (fun P : MvPolynomial ι ℤ ↦ (aeval x P, aeval x' P)) '' {P | PolySizeLE g P} := by
  simpa only [image_empty, empty_union, Set.ext_iff, mem_image, mem_smallPolysOver_empty] using!
    smallPolyValues_image_union_pairs (algebraMap ℤ R) (algebraMap ℤ R') (U := ∅)

/-- The pair of values at `x` and `x'` of an integer polynomial of size `g` has size `g` over any
set that contains the pairs `(x i, x' i)`. -/
theorem PolySizeLE.aeval_mem_smallPolyValues_pairs {P : MvPolynomial ι ℤ} (hP : PolySizeLE g P)
    {x : ι → R} {x' : ι → R'} (mem : ∀ i, (x i, x' i) ∈ S) :
    (aeval x P, aeval x' P) ∈ smallPolyValues g S :=
  smallPolyValues_mono le_rfl (range_subset_iff.2 mem) (smallPolyValues_pairs.ge ⟨P, hP, rfl⟩)

/-- The tuples `x` and `x'` are alike at size `g` if and only if the same integer polynomials of
size `g` vanish at both. -/
theorem sameSmallRelations_pairs_iff_aeval_eq_zero {x : ι → R} {x' : ι → R'} :
    SameSmallRelations g (pairs x x') ↔
    ∀ P : MvPolynomial ι ℤ, PolySizeLE g P → (aeval x P = 0 ↔ aeval x' P = 0) := by
  simp [SameSmallRelations, smallPolyValues_pairs]

open Ultrafilter.Ultraproduct in
/-- **Łoś's theorem for small equations.** A point with finitely many coordinates in an ultraproduct
of rings has the integer equations of size `g` of a point `a` if and only if almost all its terms
have. -/
theorem sameSmallRelations_classOf_iff [Finite ι] {𝒰 : Ultrafilter κ} {E : κ → Type*}
    [∀ p, CommRing (E p)] {y : ι → ∀ p, E p} {a : ι → R} :
    SameSmallRelations g (pairs (𝒰.classOf ∘ y) a) ↔
      ∀ᶠ p in 𝒰, SameSmallRelations g (pairs (y · p) a) := by
  -- The polynomials of size `g` are finite in number, and they commute with classes and terms.
  simp only [sameSmallRelations_pairs_iff_aeval_eq_zero, ← RingHom.map_aeval, classOf_eq_zero_iff]
  refine .trans (forall₂_congr fun P _ ↦ ?_) finite_setOf_polySizeLE.eventually_all.symm
  have term (p) : aeval y P p = aeval (y · p) P := (Pi.evalRingHom _ p).map_aeval y P
  by_cases zero : aeval a P = 0 <;> simp [zero, term]

/-- The families `(U, y)` and `(U, y')` in one ring are alike at size `g` if and only if the same
polynomials of size `g` over `U` vanish at `y` and at `y'`. -/
theorem sameSmallRelations_graph_id_union_pairs_iff {U : Set R} {y y' : κ → R} :
    SameSmallRelations g
    (graphOn id U ∪ pairs y y') ↔ ∀ P ∈ smallPolysOver g U κ, eval y P = 0 ↔ eval y' P = 0 :=
  sameSmallRelations_image_union_pairs_iff (.id R) (.id R)

/-- Let `S` be a set of pairs of constants, and `z`, `z'` tuples in algebras over the two rings. The
two families formed by the constants and these tuples have the same relations of size `g` if and
only if, for every polynomial of size `g` over `S`, its first component vanishes at `z` exactly when
its second component vanishes at `z'`. -/
theorem sameSmallRelations_image_algebraMap_union_pairs {L L' : Type*} [CommRing L] [CommRing L']
    [Algebra R L] [Algebra R' L'] {z : κ → L} {z' : κ → L'} :
    SameSmallRelations g (Prod.map (algebraMap R L) (algebraMap R' L') '' S ∪ pairs z z') ↔
      ∀ P ∈ smallPolysOver g S κ,
        aeval z (map (RingHom.fst R R') P) = 0 ↔ aeval z' (map (RingHom.snd R R') P) = 0 := by
  simpa only [aeval_def, eval₂_map] using! sameSmallRelations_image_union_pairs_iff
    ((algebraMap R L).comp (.fst R R')) ((algebraMap R' L').comp (.snd R R'))

/-- In families that are alike at size `σ s`, a member is `0` if and only if its partner is. -/
theorem SameSmallRelations.eq_zero_iff (h : SameSmallRelations (σ s) S) {a : R} {a' : R'}
    (ha : (a, a') ∈ S) :
    a = 0 ↔ a' = 0 :=
  h _ (mem_smallPolyValues_of_mem ha)

/-- In families that are alike at size `σ s`, a member is `1` if and only if its partner is. -/
theorem SameSmallRelations.eq_one_iff (h : SameSmallRelations (σ s) S) {a : R} {a' : R'}
    (ha : (a, a') ∈ S) :
    a = 1 ↔ a' = 1 := by
  simpa [sub_eq_zero] using h _ (smallPolyValues_mono (σ.one_le s) subset_rfl
    (IsSignedMonomialSum.sub (.of_mem ha) .one))

/-- In families that are alike at a positive size, two members are equal if and only if their
partners are, as `X - Y` has size `1`. -/
theorem SameSmallRelations.eq_iff_eq (h : SameSmallRelations g S) {a b : R} {a' b' : R'}
    (ha : (a, a') ∈ S)
    (hb : (b, b') ∈ S) (pos : 1 ≤ g := by apply GrowthScale.one_le) : a = b ↔ a' = b' := by
  simpa [sub_eq_zero] using h _
    (smallPolyValues_mono pos subset_rfl (sub_mem_smallPolyValues_one ha hb))

/-- If two families are alike at size `σ (s + 2)`, then the values at them of the integer
polynomials of size `σ s` are alike at size `σ s`. -/
theorem SameSmallRelations.smallPolyValues (h : SameSmallRelations (σ (s + 2)) S) :
    SameSmallRelations (σ s) (smallPolyValues (σ s) S) :=
  fun a ha => h a (mem_smallPolyValues_trans ha Subset.rfl)

/-- Two families are alike if and only if their images under injective homomorphisms of the two
rings are. -/
theorem sameSmallRelations_image_prodMap_iff {A A' : Type*} [CommRing A] [CommRing A'] {φ : R →+* A}
    {ψ : R' →+* A'} (hφ : Function.Injective φ) (hψ : Function.Injective ψ) :
    SameSmallRelations g (Prod.map φ ψ '' S) ↔ SameSmallRelations g S := by
  refine (sameSmallRelations_image_iff_map_eq_zero (φ.comp (.fst R R'))
    (ψ.comp (.snd R R'))).trans ?_
  simp [SameSmallRelations, map_eq_zero_iff φ hφ, map_eq_zero_iff ψ hψ]

/-! ### Relations and roots -/

/-- Let the families in `S` be alike at size `g`, and let `P` be a polynomial of size `g` over `S`.
Its coefficients lie in the product ring, so `P` is a pair of polynomials, one over each family.
The two have the same monomials. -/
theorem SameSmallRelations.support_map_eq (h : SameSmallRelations g S) {P : MvPolynomial κ (R × R')}
    (hP : P ∈ smallPolysOver g S κ) :
    (map (RingHom.fst R R') P).support = (map (RingHom.snd R R') P).support := by
  ext m
  simpa [coeff_map] using (h _ (coeff_mem_smallPolyValues hP m)).not

/-- If the families in `S` are alike at size `g`, one of the two projections of a polynomial of size
`g` over `S` is the zero polynomial if and only if the other is. -/
theorem SameSmallRelations.map_eq_zero_iff (h : SameSmallRelations g S)
    {P : MvPolynomial κ (R × R')} (hP : P ∈ smallPolysOver g S κ) :
    map (RingHom.fst R R') P = 0 ↔ map (RingHom.snd R R') P = 0 := by
  rw [← support_eq_empty, h.support_map_eq hP, support_eq_empty]

/-- The values at `x` of the polynomials in one variable of size `g` over `U` are the elements of
size `g` over `U ∪ {x}`. -/
theorem image_eval_smallUnivariatePolys {U : Set R} (x : R) :
    Polynomial.eval x '' smallUnivariatePolys g U = smallPolyValues g (insert x U) := by
  simpa [image_insert_eq, image_image] using
    image_smallPolyValues (S := insert .X (.C '' U)) (Polynomial.evalRingHom x)

/-- Let the families in `S` be alike at size `g`. A polynomial in one variable of size `g` over `S`
is zero if its second projection is zero. -/
theorem SameSmallRelations.eq_zero_of_map_snd (h : SameSmallRelations g S) {P : Polynomial (R × R')}
    (small : P ∈ smallUnivariatePolys g S) (zero : P.map (.snd R R') = 0) : P = 0 := by
  ext j : 2
  have second : (P.coeff j).2 = 0 := by simpa using congr(($zero).coeff j)
  exact Prod.ext ((h _ (polynomial_coeff_mem_smallPolyValues small j)).2 second) second

/-- A root of size `g` over `φ '' U` is a root, along `φ`, of a nonzero polynomial of size `g` over
`U`. -/
theorem exists_eval₂_eq_zero_of_mem_smallPolyRoots (φ : R →+* R') {U : Set R} {a : R'}
    (ha : a ∈ smallPolyRoots g (φ '' U)) :
    ∃ P ∈ smallUnivariatePolys g U, P ≠ 0 ∧ P.eval₂ φ a = 0 := by
  obtain ⟨Q, hQ, ne, root⟩ := ha
  obtain ⟨P, hP, rfl⟩ := (image_polynomialMap_smallPolyValues φ).ge hQ
  exact ⟨P, hP, fun zero => ne (by simp [zero]), (P.eval_map ..).symm.trans root⟩

/-- Let the families in `S` be alike at size `g`. The equation of a root `a` of size `g` over the
first family is the first projection of a polynomial over `S` whose second projection is not
zero. -/
theorem SameSmallRelations.exists_lift_root {a : R} (h : SameSmallRelations g S)
    (ha : a ∈ smallPolyRoots g (Prod.fst '' S)) :
    ∃ f ∈ smallUnivariatePolys g S, f.map (.snd R R') ≠ 0 ∧ f.eval₂ (.fst R R') a = 0 :=
  have ⟨f, hf, ne, root⟩ := exists_eval₂_eq_zero_of_mem_smallPolyRoots (.fst R R') ha
  ⟨f, hf, mt (h.eq_zero_of_map_snd hf) ne, root⟩

/-- **Transfer of algebraic dependence.** Let the families in `S` be alike at size `g`. Let `S` pair
each `x i` with `x' i`, and each member of `U` with a member of `U'`. If `x` is a zero of a nonzero
polynomial of size `g` over `U`, then `x'` is a zero of one over `U'`. -/
theorem SameSmallRelations.hasSmallRelation {x : κ → R} {x' : κ → R'} {U : Set R} {U' : Set R'}
    (h : SameSmallRelations g S) (pair : pairs x x' ⊆ S)
    (partners : ∀ u ∈ U, ∃ u' ∈ U', (u, u') ∈ S) (hx : HasSmallRelation g U x) :
    HasSmallRelation g U' x' := by
  -- Lift the relation to a polynomial `P` over the pairs `T` that end in `U'`.
  let T := {q ∈ S | q.2 ∈ U'}
  obtain ⟨_, small, ne, root⟩ : HasSmallRelation g (RingHom.fst R R' '' T) x :=
    hx.mono le_rfl fun u hu ↦ by simpa [T, and_comm] using partners u hu
  obtain ⟨P, hP, rfl⟩ := (image_map_smallPolysOver _).ge small
  -- Its second projection is small over `U'`, is not zero and vanishes at `x'`.
  have small' : map (.snd R R') P ∈ smallPolysOver g U' κ :=
    smallPolysOver_mono le_rfl (image_subset_iff.2 fun _ ↦ And.right)
      ((image_map_smallPolysOver _).le ⟨P, hP, rfl⟩)
  have alike : SameSmallRelations g (T ∪ pairs x x') :=
    h.mono le_rfl (union_subset (sep_subset ..) pair)
  have ne' : map (.snd R R') P ≠ 0 :=
    ((alike.mono le_rfl subset_union_left).map_eq_zero_iff hP).not.1 ne
  have root' : eval x' (map (.snd R R') P) = 0 :=
    (sameSmallRelations_image_algebraMap_union_pairs.1 (by simpa) P hP).1 root
  exact ⟨_, small', ne', root'⟩

/-- Let the families in `S` be alike at size `g`. Let `S` pair `a` with `a'`, and each member of `U`
with a member of `U'`. If `a` is a root of size `g` over `U`, then `a'` is one over `U'`. -/
theorem SameSmallRelations.mem_smallPolyRoots {a : R} {a' : R'} {U : Set R} {U' : Set R'}
    (h : SameSmallRelations g S) (pair : (a, a') ∈ S) (partners : ∀ u ∈ U, ∃ u' ∈ U', (u, u') ∈ S)
    (ha : a ∈ smallPolyRoots g U) : a' ∈ smallPolyRoots g U' :=
  mem_smallPolyRoots_iff_hasSmallRelation.2 <| h.hasSmallRelation (by simpa [pairs]) partners
    (mem_smallPolyRoots_iff_hasSmallRelation.1 ha)

end Size
