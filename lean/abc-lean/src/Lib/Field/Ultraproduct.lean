import Lib.Field.Transcendence.Basis

/-!
# Ultraproducts of fields

This file constructs the ultraproduct of a family of fields and proves some cases of Łoś's theorem,
without formal logic. Let `U` be an ultrafilter on the indices of fields `R i`; "almost all `i`"
means all `i` in some member of `U`. The ultraproduct is the product of the `R i`, in which families
that agree at almost all `i` are identified. It is a field, algebraically closed or of
characteristic zero if all the `R i` are. Algebraic independence passes to the classes
(`algebraicIndependent_classOf`). A homomorphism to an ultrapower from an algebra of finite type
over `ℚ` comes from homomorphisms to the factors, as there are finitely many relations
(`exists_classOf_comp_eq`). The file is used to pass from large characteristic to characteristic
zero (`Lib.Cartier.Ultraproduct`) and to make bounds uniform.

Reference: Łoś, Quelques remarques, théorèmes et problèmes sur les classes définissables d'algèbres,
1955; Schoutens, The Use of Ultraproducts in Commutative Algebra, 2010.
-/

open Filter

noncomputable section

namespace Ultrafilter

/-- For nonempty types `α i`, a property is true of all members of `α i` for almost all `i` if and
only if, for every choice of members `x i`, it is true of `x i` for almost all `i`. -/
theorem eventually_forall_iff_forall_pi_eventually {ι : Type*} {α : ι → Type*} [∀ i, Nonempty (α i)]
    {U : Ultrafilter ι}
    {P : ∀ i, α i → Prop} : (∀ᶠ i in U, ∀ x, P i x) ↔ ∀ x : ∀ i, α i, ∀ᶠ i in U, P i (x i) := by
  simpa [← eventually_not] using (skolem (F := U) (P := fun i x ↦ ¬P i x)).not

/-! ### The ultraproduct -/

variable {ι : Type*} (U : Ultrafilter ι) (R : ι → Type*)

/-- Agreement at almost all indices, as a congruence on the product of the rings `R i`. -/
def eventuallyEqCon [∀ i, CommRing (R i)] : RingCon (∀ i, R i) where
  __ := productSetoid U R
  add' h h' := (h.and h').mono fun _ h ↦ congrArg₂ (· + ·) h.1 h.2
  mul' h h' := (h.and h').mono fun _ h ↦ congrArg₂ (· * ·) h.1 h.2

namespace Ultraproduct

section Ring

variable [∀ i, CommRing (R i)]

/-- The ultraproduct of the commutative rings `R i` along `U` is Mathlib's filter product: their
product, in which two families are identified if they agree at almost all indices. Mathlib has no
ring structure on it. -/
instance : CommRing (U.Product R) :=
  fast_instance% (inferInstance : CommRing (U.eventuallyEqCon R).Quotient)

variable {R}

/-- The quotient map from the product to the ultraproduct, which sends a family to its class. -/
def _root_.Ultrafilter.classOf : (∀ i, R i) →+* U.Product R :=
  (U.eventuallyEqCon R).mk'

theorem classOf_surjective : Function.Surjective (U.classOf (R := R)) :=
  RingCon.mk'_surjective _

variable {U} in
/-- Two families have the same class if and only if they agree at almost all indices. -/
theorem classOf_eq_iff {a b : ∀ i, R i} :
    U.classOf a = U.classOf b ↔ ∀ᶠ i in U, a i = b i :=
  RingCon.eq _

variable {U}

/-- Two families of points with finitely many coordinates have the same class if and only if they
agree at almost all indices. -/
theorem classOf_comp_eq_iff {μ : Type*} [Finite μ] {y y' : μ → ∀ i, R i} :
    U.classOf ∘ y = U.classOf ∘ y' ↔ ∀ᶠ i in U, (y · i) = (y' · i) := by
  simp [funext_iff, classOf_eq_iff]

theorem classOf_eq_zero_iff {a : ∀ i, R i} : U.classOf a = 0 ↔ ∀ᶠ i in U, a i = 0 :=
  classOf_eq_iff (b := 0)

theorem classOf_ne_zero_iff {a : ∀ i, R i} : U.classOf a ≠ 0 ↔ ∀ᶠ i in U, a i ≠ 0 :=
  classOf_eq_zero_iff.not.trans eventually_not.symm

/-- A family whose terms are almost all units has a unit as its class. -/
theorem isUnit_classOf {a : ∀ i, R i} (unit : ∀ᶠ i in U, IsUnit (a i)) : IsUnit (U.classOf a) :=
  have ⟨b, inverse⟩ := skolem.1 (unit.mono fun _ ↦ IsUnit.exists_right_inv)
  .of_mul_eq_one (U.classOf b) (classOf_eq_iff.2 inverse)

variable (U) {S : ι → Type*} [∀ i, CommRing (S i)]

/-- The homomorphism of ultraproducts induced by ring homomorphisms `φ i`: it sends the class of
`(a i)` to the class of `(φ i (a i))`. -/
def map (φ : ∀ i, R i →+* S i) : U.Product R →+* U.Product S :=
  (U.eventuallyEqCon R).lift (U.classOf.comp (RingHom.pi fun i ↦ (φ i).comp (Pi.evalRingHom R i)))
    fun _ _ h ↦ classOf_eq_iff.2 (h.mono fun i ↦ congrArg (φ i))

/-- The additive map of ultraproducts induced by additive maps `φ i`. -/
def mapAddHom (φ : ∀ i, R i →+ S i) : U.Product R →+ U.Product S :=
  (U.eventuallyEqCon R).toAddCon.lift (U.classOf.toAddMonoidHom.comp (.piMap φ))
    fun _ _ h ↦ classOf_eq_iff.2 (h.mono fun i ↦ congrArg (φ i))

variable [∀ i, Algebra (R i) (S i)]

instance : Algebra (U.Product R) (U.Product S) :=
  (map U fun i ↦ algebraMap (R i) (S i)).toAlgebra

variable {U}

@[simp]
theorem algebraMap_classOf (a : ∀ i, R i) : algebraMap (U.Product R) (U.Product S)
    (U.classOf a) = U.classOf fun i ↦ algebraMap (R i) (S i) (a i) := rfl

@[simp]
theorem classOf_smul (a : ∀ i, R i) (b : ∀ i, S i) :
    U.classOf a • U.classOf b = U.classOf fun i ↦ a i • b i := by
  simp only [Algebra.smul_def, algebraMap_classOf, ← map_mul, Pi.mul_def]

/-- A family `P` of polynomials of bounded degree is evaluated term by term. -/
theorem aeval_map_classOf {σ : Type*} (P : MvPolynomial σ (∀ i, R i)) (x : σ → ∀ i, S i) :
    (P.map U.classOf).aeval (U.classOf <| x ·) =
      U.classOf fun i ↦ (P.map (Pi.evalRingHom R i)).aeval (x · i) := by
  induction P using MvPolynomial.induction_on <;> simp [← Pi.add_def, ← Pi.mul_def, *]

variable (U) in
/-- The derivation of the ultraproduct induced by derivations `D i`: it sends the class of `(a i)`
to the class of `(D i (a i))`. -/
def mapDerivation (D : ∀ i, Derivation (R i) (S i) (S i)) :
    Derivation (U.Product R) (U.Product S) (U.Product S) :=
  .mk' { mapAddHom U fun i ↦ (D i).toLinearMap.toAddMonoidHom with
      map_smul' := by
        rintro ⟨a⟩ ⟨b⟩
        exact congrArg U.classOf (funext fun i ↦ by simp) } <| by
    rintro ⟨a⟩ ⟨b⟩
    exact congrArg U.classOf (funext fun i ↦ (D i).leibniz ..)

end Ring

variable [∀ i, Field (R i)]

/-- An ultraproduct of fields is a field, with inverses taken term by term. -/
instance : Field (U.Product R) where
  inv := Quotient.map' (·⁻¹) fun _ _ h ↦ h.mono fun _ ↦ congrArg Inv.inv
  exists_pair_ne := ⟨U.classOf 1, 0, classOf_ne_zero_iff.2 (.of_forall fun _ ↦ one_ne_zero)⟩
  mul_inv_cancel x ne := by
    -- As `U` is an ultrafilter, almost all terms of a nonzero class are nonzero.
    obtain ⟨a, rfl⟩ := classOf_surjective U x
    exact classOf_eq_iff.2 ((classOf_ne_zero_iff.1 ne).mono fun _ ↦ mul_inv_cancel₀)
  inv_zero := classOf_eq_iff.2 (.of_forall fun _ ↦ inv_zero)
  qsmul := _
  nnqsmul := _

variable {R} {S : ι → Type*} [∀ i, Field (S i)]

instance [∀ i, CharZero (R i)] : CharZero (U.Product R) :=
  charZero_of_injective_ringHom (U.classOf.comp (algebraMap ℚ (∀ i, R i))).injective

/-- Suppose that for each `d > 0`, for almost all `i`, every polynomial of degree `d` over `R i` has
a root in `R i`. Then the ultraproduct is algebraically closed. -/
theorem isAlgClosed_of_eventually_exists_isRoot
    (h : ∀ d ≠ 0, ∀ᶠ i in U, ∀ q : Polynomial (R i), q.natDegree = d → ∃ x, q.IsRoot x) :
    IsAlgClosed (U.Product R) := by
  -- Lift a monic polynomial to a family of monic polynomials; the class of their roots is a root.
  refine IsAlgClosed.of_exists_root _ fun p monic irreducible ↦ ?_
  obtain ⟨q, rfl, degree_eq, q_monic⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    (Polynomial.map_surjective U.classOf (classOf_surjective U) p) monic
  obtain ⟨a, ha⟩ := skolem.1 <| (h _ irreducible.natDegree_pos.ne').mono fun i root ↦
    root (q.map (Pi.evalRingHom R i)) ((q_monic.natDegree_map _).trans degree_eq)
  refine ⟨U.classOf a, ?_⟩
  rw [Polynomial.eval_map_apply, classOf_eq_zero_iff]
  exact ha.mono fun i ↦ (Polynomial.eval_map_apply (Pi.evalRingHom R i) a).symm.trans

instance [∀ i, IsAlgClosed (R i)] : IsAlgClosed (U.Product R) :=
  isAlgClosed_of_eventually_exists_isRoot U fun _ ne ↦ .of_forall fun _ q eq ↦
    IsAlgClosed.exists_root q (Polynomial.degree_ne_of_natDegree_ne (eq.trans_ne ne))

variable {U}

/-- Let `k` be a field of characteristic zero. A ring homomorphism from a `ℚ`-algebra of finite type
to an ultrapower of `k` is the class of a family of ring homomorphisms to `k`. -/
theorem exists_classOf_comp_eq {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra ℚ A]
    [Algebra.FiniteType ℚ A] (Ψ : A →+* U.Product fun _ ↦ k) :
    ∃ ρ : ι → A →+* k, U.classOf.comp (.pi ρ) = Ψ := by
  -- Choose terms `x` of the generators; almost all of them satisfy the finitely many relations.
  obtain ⟨n, π, onto, S, hS⟩ := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  choose x hx using fun s ↦ classOf_surjective U (Ψ (π (.X s)))
  have value (p : MvPolynomial (Fin n) ℚ) : U.classOf (p.aeval x) = Ψ (π p) := by
    induction p using MvPolynomial.induction_on <;> simp [*, RingHom.map_rat_algebraMap]
  have relations : ∀ᶠ i in U, ∀ p ∈ S, p.aeval x i = 0 := S.eventually_all.2 fun p hp ↦
    have zero : π p = 0 := hS.le (Ideal.subset_span hp)
    classOf_eq_zero_iff.1 (by simp [value, zero])
  -- There they define homomorphisms `ρ i` on `A`.
  let φ (i) := (Pi.evalRingHom _ i).comp (MvPolynomial.aeval (R := ℚ) x).toRingHom
  have terms : ∀ᶠ i in U, ∃ ρ : A →+* k, ∀ p, ρ (π p) = φ i p := relations.mono fun i zero ↦
    ⟨_, π.toRingHom.liftOfSurjective_comp_apply onto ⟨φ i, hS ▸ Ideal.span_le.2 zero⟩⟩
  obtain ⟨ρ, hρ⟩ := terms.choice
  exact ⟨ρ, RingHom.ext <| onto.forall.2 fun p ↦
    (classOf_eq_iff.2 (hρ.mono fun i eq ↦ eq p)).trans (value p)⟩

/-! ### Inverses and independence -/

variable [∀ i, Algebra (R i) (S i)]

theorem classOf_inv (a : ∀ i, R i) : U.classOf a⁻¹ = (U.classOf a)⁻¹ := rfl

/-- Let `S i / R i` be field extensions. If the components of a family are algebraically independent
over `R i` for almost all `i`, then its classes are algebraically independent over the ultraproduct
of the `R i`. -/
theorem algebraicIndependent_classOf {σ : Type*} {x : σ → ∀ i, S i}
    (hx : ∀ᶠ i in U, AlgebraicIndependent (R i) (x · i)) :
    AlgebraicIndependent (U.Product R) fun s ↦ U.classOf (x s) := by
  -- A relation lifts to a family of polynomials. At almost all indices it is a relation, so it is
  -- zero.
  refine algebraicIndependent_iff.2 fun P relation ↦ ?_
  obtain ⟨P, rfl⟩ := P.map_surjective _ (classOf_surjective U)
  rw [aeval_map_classOf, classOf_eq_zero_iff] at relation
  refine MvPolynomial.ext _ _ fun m ↦ classOf_eq_zero_iff.2 ?_
  filter_upwards [hx, relation] with i independent zero
  exact congr($(independent.eq_zero_of_aeval_eq_zero _ zero).coeff m)

end Ultraproduct

end Ultrafilter
