import Lib.Derivation.Unramified
import Lib.Field.PointSpecialization

/-!
# Derivations of fields

This file constructs derivations of a field extension `L / K` and uses them to test algebraic
dependence. Derivations take arbitrary values on a separating transcendence basis, as a separable
algebraic extension is formally étale. So in characteristic zero a derivation of a subfield extends
with prescribed values on algebraically independent elements (`Derivation.exists_extends`). The
values of a derivation on a set `s` determine those on the elements separable over `K(s)`:
differentiate the minimal polynomial. So in characteristic zero an element is algebraic over `K(s)`
if and only if every `K`-derivation that vanishes on `s` vanishes on it
(`Derivation.isAlgebraic_adjoin_iff`). If moreover `K` is algebraically closed in a field `A`, and
the `K`-derivations of `A` extend to an overfield so as to vanish on a subfield `W ⊇ K`, then `W`
and `A` are linearly disjoint over `K`
(`IntermediateField.linearDisjoint_of_forall_derivation_extends`). These facts are used for vector
fields on curves, logarithmic vector fields at valuations and the Ax–Schanuel theorem.

Reference: Lang, Algebra, 3rd ed., ch. VIII, §5; Kolchin, Differential Algebra and Algebraic Groups,
1973, ch. II, Cor. 1.
-/

open Module IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

namespace Derivation

/-! ### Existence -/

/-- A field is formally smooth over any subring of characteristic zero. -/
theorem _root_.Algebra.FormallySmooth.of_charZero (A L : Type*) [CommRing A] [IsDomain A]
    [CharZero A] [Field L] [Algebra A L] [FaithfulSMul A L] : Algebra.FormallySmooth A L := by
  let := FractionRing.liftAlgebra A L
  -- `L` is separable over a purely transcendental extension of the fraction field of `A`.
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (FractionRing A) L
  have algebraic := hs.isAlgebraic_field
  have smooth : Algebra.FormallySmooth (FractionRing A) L :=
    .of_algebraicIndependent_of_isSeparable hs.1
  exact .comp A (FractionRing A) L

open MvPolynomial in
/-- In any characteristic, there is a `K`-derivation of `L` with any prescribed values on a
separating transcendence basis `z` of `L / K`. -/
theorem _root_.AlgebraicIndependent.exists_derivation_apply_eq_of_isSeparable {ι : Type*}
    {z : ι → L} (hz : AlgebraicIndependent K z) [Algebra.IsSeparable (adjoin K (Set.range z)) L]
    (v : ι → L) : ∃ D : Derivation K L L, ∀ i, D (z i) = v i := by
  -- Prescribe the values on the polynomial ring `A`. Its extension to `L` is a localisation
  -- followed by a separable extension.
  let A := MvPolynomial ι K
  let E := FractionRing A
  algebraize [(aeval (R := K) z).toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective A L).2 hz
  let := FractionRing.liftAlgebra A L
  have : Algebra.IsSeparable E L :=
    .of_equiv_equiv hz.aevalEquivField.symm.toRingEquiv (.refl L) (RingHom.ext hz.lift_reprField)
  have separable : Algebra.FormallyEtale E L := .of_isSeparable E L
  obtain ⟨D, hD : ∀ p, D (aeval z p) = mkDerivation K v p⟩ :=
    (Algebra.FormallySmooth.comp A E L).exists_derivation_extension L (mkDerivation K v)
  exact ⟨D, fun i ↦ by simpa using hD (X i)⟩

open MvPolynomial in
/-- Over a domain `A` of characteristic zero there is an `A`-derivation of `L` with any prescribed
values on an algebraically independent family. -/
theorem exists_apply_eq_of_algebraicIndependent {A ι : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra A L] {t : ι → L} (ht : AlgebraicIndependent A t) (v : ι → L) :
    ∃ D : Derivation A L L, ∀ i, D (t i) = v i := by
  -- Prescribe the values on the polynomial ring, which is a subring of `L`, and extend.
  algebraize [(aeval (R := A) t).toRingHom]
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial ι A) L).2 ht
  obtain ⟨D, hD : ∀ p, D (aeval t p) = mkDerivation A v p⟩ :=
    (Algebra.FormallySmooth.of_charZero _ L).exists_derivation_extension L (mkDerivation A v)
  exact ⟨D, fun i ↦ by simpa using hD (X i)⟩

section CharZero

variable [CharZero K]

/-- In characteristic zero, let a field `L` be an algebra over a `K`-algebra `A`. A `K`-derivation
from `A` to `L` that vanishes on the kernel of `A → L` is induced by a derivation of `L`. -/
theorem exists_extension_of_ker {A : Type*} [CommRing A] [Algebra K A] [Algebra A L]
    [IsScalarTower K A L] (D : Derivation K A L) (kills : ∀ a, algebraMap A L a = 0 → D a = 0) :
    ∃ D' : Derivation K L L, ∀ a, D' (algebraMap A L a) = D a := by
  -- It induces a derivation `δ` on the image `B` of `A`, over which `L` is formally smooth.
  let B : Subalgebra A L := ⊥
  obtain ⟨δ, descends⟩ : ∃ δ : Derivation K B L, ∀ a, δ (algebraMap A B a) = D a :=
    D.exists_descend (Algebra.ofId A L).rangeRestrict_surjective (Ideal.span_eq _).symm
      fun a zero ↦ kills a (congrArg B.val zero)
  have := charZero_of_injective_algebraMap (algebraMap K B).injective
  obtain ⟨D', extension⟩ := (Algebra.FormallySmooth.of_charZero B L).exists_derivation_extension L δ
  exact ⟨D', fun a ↦ (extension _).trans (descends a)⟩

/-- In characteristic zero a `K`-derivation of a ring `A` extends to `L` along any embedding `f` of
`A` in `L`. If `A` is a field, every `f` is an embedding. -/
theorem exists_extension_algHom {A : Type*} [CommRing A] [Algebra K A] (f : A →ₐ[K] L)
    (D : Derivation K A A)
    (injective : Function.Injective f := by simp [injective_iff_map_eq_zero]) :
    ∃ D' : Derivation K L L, ∀ a, D' (f a) = f (D a) := by
  algebraize [f.toRingHom]
  exact ((Algebra.linearMap A L).compDer D).exists_extension_of_ker fun a zero ↦ by
    simp [(map_eq_zero_iff f injective).1 zero]

end CharZero

section Extends

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] [Algebra R L] [Algebra F L]

/-- The derivation `D'` of `L` extends the derivation `D` of the subfield `F`: they agree on `F`.
For `L = F(x)` an example is the derivation that applies `D` to the coefficients of a polynomial.
The two derivations may be linear over different rings. -/
def Extends {S : Type*} [CommRing S] [Algebra S L] (D' : Derivation S L L) (D : Derivation R F F) :
    Prop :=
  ∀ a, D' (algebraMap F L a) = algebraMap F L (D a)

variable [CharZero F] [IsScalarTower R F L] (D : Derivation R F F)

/-- In characteristic zero a derivation of `F` extends to `L` with any prescribed values on a family
that is algebraically independent over `F`. -/
theorem exists_extends {ι : Type*} {t : ι → L} (ht : AlgebraicIndependent F t) (v : ι → L) :
    ∃ D' : Derivation R L L, D'.Extends D ∧ ∀ i, D' (t i) = v i := by
  -- Correct any extension by a derivation over `F`.
  obtain ⟨D₀, extension⟩ := (Algebra.FormallySmooth.of_charZero F L).exists_derivation_extension L
    ((Algebra.linearMap F L).compDer D)
  obtain ⟨ε, value⟩ := exists_apply_eq_of_algebraicIndependent ht fun i ↦ v i - D₀ (t i)
  exact ⟨D₀ + ε.restrictScalars R, fun a ↦ by simpa using extension a, by simp [value]⟩

/-- In characteristic zero a derivation of `F` extends to `L` with any prescribed value `b` at a
transcendental element `s`. -/
theorem exists_extends_apply_eq {s : L} (hs : Transcendental F s) (b : L) :
    ∃ D' : Derivation R L L, D'.Extends D ∧ D' s = b := by
  simpa using D.exists_extends (t := fun _ : Unit ↦ s) (algebraicIndependent_unique_type_iff.2 hs)
    fun _ ↦ b

end Extends

/-! ### Uniqueness -/

section Uniqueness

variable {V : Type*} [AddCommGroup V] [Module L V] [Module K V] {s : Set L} {a : L}

/-- A derivation that maps the generators of a field into the field preserves it. -/
theorem apply_mem_intermediateField_adjoin (D : Derivation K L L)
    (hs : ∀ a ∈ s, D a ∈ adjoin K s) (ha : a ∈ adjoin K s) : D a ∈ adjoin K s := by
  induction ha using adjoin_induction <;> simp_all [D.leibniz_inv, add_mem, mul_mem, pow_mem]

/-- A `K`-derivation that vanishes on `s` vanishes on `K(s)`. -/
theorem apply_eq_zero_of_mem_adjoin (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : a ∈ adjoin K s) : D a = 0 := by
  induction ha using adjoin_induction <;> simp_all [D.leibniz_inv]

/-- In any characteristic, a `K`-derivation that vanishes on `s` vanishes on the elements that are
separable over `K(s)`. -/
theorem apply_eq_zero_of_isSeparable (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : IsSeparable (adjoin K s) a) : D a = 0 := by
  -- It is a derivation over `K(s)`. Differentiate the minimal polynomial `p` of `a`.
  have kills (c : adjoin K s) : D c = 0 := D.apply_eq_zero_of_mem_adjoin hs c.2
  let p := minpoly (adjoin K s) a
  have chain : D (p.aeval a) = p.derivative.aeval a • D a :=
    (D.extendScalars (adjoin K s) kills).map_aeval p a
  simpa [p, ha.aeval_derivative_ne_zero (minpoly.aeval _ a)] using chain.symm

variable [CharZero K]

/-- In characteristic zero, a `K`-derivation that vanishes on `s` vanishes on the elements that are
algebraic over `K(s)`. -/
theorem apply_eq_zero_of_isAlgebraic (D : Derivation K L V) (hs : ∀ a ∈ s, D a = 0)
    (ha : IsAlgebraic (adjoin K s) a) : D a = 0 :=
  D.apply_eq_zero_of_isSeparable hs (minpoly.irreducible ha.isIntegral).separable

/-- In characteristic zero, a `K`-derivation vanishes on the elements that are algebraic over
`K`. -/
theorem apply_eq_zero_of_mem_algebraicClosure (D : Derivation K L V)
    (ha : a ∈ algebraicClosure K L) : D a = 0 :=
  D.apply_eq_zero_of_isAlgebraic (s := ∅) nofun ((mem_algebraicClosure_iff.1 ha).tower_top _)

/-- In characteristic zero a derivation is determined by its values on a transcendence basis. -/
theorem _root_.FunctionField.derivation_ext {σ : Type*} {z : σ → L} (hz : IsTranscendenceBasis K z)
    {δ δ' : Derivation K L V} (h : ∀ i, δ (z i) = δ' (z i)) : δ = δ' :=
  ext fun a ↦ sub_eq_zero.1 <| (δ - δ').apply_eq_zero_of_isAlgebraic (by simp [h])
    (hz.isAlgebraic_field.isAlgebraic a)

/-- In characteristic zero a derivation of `L` extends a derivation of a subfield `F` if the two
agree on a transcendence basis of `F`. -/
theorem extends_of_apply_eq {F σ : Type*} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] {z : σ → F} (hz : IsTranscendenceBasis K z) {D' : Derivation K L L}
    {D : Derivation K F F} (h : ∀ i, D' (algebraMap F L (z i)) = algebraMap F L (D (z i))) :
    D'.Extends D :=
  fun a ↦ congr($(FunctionField.derivation_ext hz (δ := D'.compAlgebraMap F)
    (δ' := (Algebra.linearMap F L).compDer D) h) a)

end Uniqueness

/-! ### Algebraic elements, in characteristic zero -/

section CharZero

variable [CharZero K] {s : Set L} {a : L}

/-- Over a domain `A` of characteristic zero, an element on which all `A`-derivations of `L` vanish
is algebraic. -/
theorem isAlgebraic_of_forall_apply_eq_zero {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    [Algebra A L] (ha : ∀ D : Derivation A L L, D a = 0) : IsAlgebraic A a := by
  by_contra transcendental
  obtain ⟨D, hD⟩ := exists_apply_eq_of_algebraicIndependent (t := fun _ : Unit ↦ a)
    (algebraicIndependent_unique_type_iff.2 transcendental) 1
  simpa [ha D] using hD ()

/-- In characteristic zero, if `K` is algebraically closed in `L`, an element on which all
`K`-derivations of `L` vanish lies in `K`. -/
theorem mem_range_of_forall_apply_eq_zero [IsIntegrallyClosedIn K L]
    (ha : ∀ D : Derivation K L L, D a = 0) : a ∈ Set.range (algebraMap K L) :=
  IsIntegrallyClosedIn.isIntegral_iff.1 (isAlgebraic_of_forall_apply_eq_zero ha).isIntegral

/-- **Derivations detect algebraic elements.** In characteristic zero, an element of `L` is
algebraic over `K(s)` if and only if every `K`-derivation of `L` that vanishes on `s` vanishes on
it. -/
theorem isAlgebraic_adjoin_iff :
    IsAlgebraic (adjoin K s) a ↔ ∀ D : Derivation K L L, (∀ x ∈ s, D x = 0) → D a = 0 := by
  refine ⟨fun ha D hs ↦ D.apply_eq_zero_of_isAlgebraic hs ha, fun detect ↦ ?_⟩
  refine isAlgebraic_of_forall_apply_eq_zero fun D ↦ detect (D.restrictScalars K) fun x hx ↦ ?_
  exact D.map_algebraMap ⟨x, subset_adjoin K s hx⟩

end CharZero

/-! ### Limits of derivations -/

open Filter in
/-- Let `d i` be `K`-derivations of `L`, and `𝓕` a proper filter on the indices. There is a
derivation `D` such that `D a = c` whenever `d i a = c` eventually along `𝓕`. -/
theorem exists_apply_eq_eventual_value {α : Type*} (𝓕 : Filter α) [𝓕.NeBot]
    (d : α → Derivation K L L) :
    ∃ D : Derivation K L L, ∀ a c, (∀ᶠ i in 𝓕, d i a = c) → D a = c := by
  -- Apply to the germ of `d i a` a linear form that fixes the constants.
  obtain ⟨φ, one⟩ : ∃ φ : Module.Dual L (𝓕.Germ L), φ 1 = 1 :=
    Module.Projective.exists_dual_eq_one L one_ne_zero
  let germ : (α → L) →ₗ[L] 𝓕.Germ L := ⟨⟨(↑), fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  let D : Derivation K L (α → L) :=
    .mk' (.pi fun i ↦ d i) fun a b ↦ funext fun i ↦ (d i).leibniz a b
  refine ⟨(φ ∘ₗ germ).compDer D, fun a c eq ↦ ?_⟩
  calc φ (d · a :) = φ (c • 1) := congrArg φ (Germ.coe_eq.2 (eq.mono (by simp)))
    _ = c := by simp [one]

end Derivation

/-! ### Stable subspaces -/

/-- Let `K` have characteristic zero and be algebraically closed in `L`. For finite `ι`, a subspace
`V` of `L ^ ι` that is stable under all `K`-derivations is spanned by its vectors with entries in
`K`: it lies in every subspace `W` that contains these. -/
theorem Submodule.le_of_forall_derivation {ι : Type*} [CharZero K] [IsIntegrallyClosedIn K L]
    [Finite ι] {V W : Submodule L (ι → L)} (stable : ∀ D : Derivation K L L, ∀ v ∈ V, D ∘ v ∈ V)
    (hW : ∀ c, algebraMap K L ∘ c ∈ V → algebraMap K L ∘ c ∈ W) : V ≤ W :=
  le_of_stable_of_forall_algebraMap_comp_mem (fun D : Derivation K L L ↦ (D : L →+ L))
    (fun _ hc ↦ Derivation.mem_range_of_forall_apply_eq_zero (by simpa using hc)) stable hW

section Constants

variable {R A Ω : Type*} [CommRing R] [Field A] [Field Ω] [Algebra R Ω] [Algebra K A]
  [Algebra K Ω] [Algebra A Ω] [IsScalarTower K A Ω]

/-- **Constants are linearly disjoint.** Let `K` have characteristic zero and be algebraically
closed in `A`. If every `K`-derivation of `A` extends to a derivation of `Ω ⊇ A` that vanishes on
the intermediate field `W`, then `W` and `A` are linearly disjoint over `K`. -/
theorem IntermediateField.linearDisjoint_of_forall_derivation_extends [CharZero K]
    [IsIntegrallyClosedIn K A] {W : IntermediateField K Ω}
    (extend : ∀ δ : Derivation K A A, ∃ Δ : Derivation R Ω Ω, Δ.Extends δ ∧ ∀ w ∈ W, Δ w = 0) :
    W.LinearDisjoint A := by
  -- A basis `e` of `W` stays independent over `A`, since the common constants of the derivations
  -- lie in `K` and the relations between the `e i` over `A` are stable under each derivation `δ`.
  let e := Module.Basis.ofVectorSpace K W
  have independent : LinearIndependent K (W.val ∘ e) :=
    LinearIndependent.algebraMap_comp_iff.2 e.linearIndependent
  have constants (c) (hc : ∀ δ : Derivation K A A, δ c = 0) : c ∈ Set.range (algebraMap K A) :=
    Derivation.mem_range_of_forall_apply_eq_zero hc
  refine .of_basis_left e <| independent.of_forall_relation_stable
    (fun δ : Derivation K A A ↦ (δ : A →+ A)) (by simpa using constants) fun δ s v relation ↦ ?_
  -- Apply the extension of `δ` to the relation.
  obtain ⟨Δ, extension, kills⟩ := extend δ
  simpa [Algebra.smul_def, extension _, kills _ (e _).2, mul_comm] using congr(Δ $relation)

end Constants

/-! ### Derivations transversal to a maximal ideal -/

section Transversal

open Algebra KaehlerDifferential TensorProduct

variable (R : Type*) {A Ω : Type*} [CommRing R] [IsDomain R] [CharZero R] [CommRing A] [Field Ω]
  [Algebra R A] [Algebra R Ω] [FaithfulSMul R Ω] [Algebra A Ω] [IsScalarTower R A Ω]

/-- Let `R` be a subring of characteristic zero of a field `Ω`, and `A → Ω` a surjection of
`R`-algebras with kernel `I`. If `ξ` lies in `I` but not in `I²`, some `R`-derivation `A → Ω` takes
the value `1` at `ξ`. -/
theorem Derivation.exists_apply_eq_one_of_notMem_ker_sq
    (surjective : Function.Surjective (algebraMap A Ω)) {ξ : A}
    (mem : ξ ∈ RingHom.ker (algebraMap A Ω))
    (notMem : ξ ∉ RingHom.ker (algebraMap A Ω) ^ 2) : ∃ D : Derivation R A Ω, D ξ = 1 := by
  -- As `Ω` is formally smooth, the map `I / I² → Ω ⊗ Ω[A⁄R]` is injective. So `1 ⊗ dξ` is not zero,
  -- and some linear form takes the value `1` on it.
  have smooth := FormallySmooth.of_charZero R Ω
  let P : Extension R Ω := ⟨A, _, Function.surjInv_eq surjective⟩
  have injective : Function.Injective P.cotangentComplex :=
    P.subsingleton_h1Cotangent.1 (Extension.H1Cotangent.map_defaultHom_surjective P).subsingleton
  have class_ne : Extension.Cotangent.mk (P := P) ⟨ξ, mem⟩ ≠ 0 :=
    mt (Extension.Cotangent.mk_eq_zero_iff _).1 notMem
  have differential_ne : (1 : Ω) ⊗ₜ[A] D R A ξ ≠ 0 := (map_ne_zero_iff _ injective).2 class_ne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one Ω differential_ne
  exact ⟨(φ.restrictScalars A ∘ₗ TensorProduct.mk A Ω _ 1).compDer (D R A), hφ⟩

end Transversal
