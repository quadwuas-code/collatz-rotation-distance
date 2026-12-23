import Lib.CommAlg.Localization.Specialization
import Lib.Field.Transcendence.Dimension
import Lib.Field.Embedding

/-!
# Specialization of points with coordinates in a field

This file proves the basic facts on specializations in the language of Weil. A point is a tuple `x`
in an extension of a field `K`; its *dimension* (`pointDim`) is the transcendence degree of
`K(x) / K`. It *specializes* to `y` over `K` (`SpecializesOver`) if every polynomial over `K` that
vanishes at `x` vanishes at `y`, so that `x ↦ y` defines a homomorphism on `K[x]`; the proofs use
this homomorphism.

If a finite tuple `x` specializes to `y` and the dimension does not drop, then `y` also specializes
to `x` (`SpecializesOver.symm_of_pointDim_le`). Two such points of an algebraically closed field are
conjugate over `K` (`SpecializesOver.exists_algEquiv_comp_eq`). Points in linearly disjoint rings
specialize independently (`SpecializesOver.sumElim_of_linearDisjoint`). The file has a
criterion in characteristic zero, by specialization to conjugates, for `K` to be algebraically
closed in `K(x)`. It is used wherever a variety is described by a generic point, for instance in
elimination theory and for fibre powers.

Reference: Weil, Foundations of Algebraic Geometry, 1946.
-/

open Cardinal IntermediateField MvPolynomial Set

/-! ### Rational functions of the coordinates -/

/-- An algebraically independent tuple specializes to every tuple. -/
theorem AlgebraicIndependent.specializesOver {R A B σ : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] {x : σ → A} (hx : AlgebraicIndependent R x)
    (y : σ → B) : SpecializesOver R x y := fun q hq => by
  rw [hx.eq_zero_of_aeval_eq_zero q hq, map_zero]

variable {K L M σ : Type*} [Field K] [Field L] [Field M] [Algebra K L] [Algebra K M] {x : σ → L}
  {y : σ → M}

/-- If `x` generates `L / K`, and `x` and `y` specialize to each other over `K`, then an embedding
of `L` over `K` takes `x` to `y`. -/
theorem SpecializesOver.exists_algHom_comp_eq (hxy : SpecializesOver K x y)
    (hyx : SpecializesOver K y x) (top : adjoin K (range x) = ⊤) : ∃ f : L →ₐ[K] M, f ∘ x = y := by
  -- The rings `K[x]` and `K[y]` are isomorphic, and `L` is the field of fractions of the first.
  obtain ⟨e, he⟩ := AlgHom.exists_algEquiv_range_of_ker_eq (le_antisymm hxy hyx)
  have : IsFractionRing (MvPolynomial.aeval (R := K) x).range L :=
    Subalgebra.isFractionRing_of_adjoin_eq_top top (range_subset_iff.2 fun i ↦ ⟨X i, aeval_X x i⟩)
  have injective : Function.Injective ((Subalgebra.val _).comp e.toAlgHom) :=
    Subtype.val_injective.comp e.injective
  refine ⟨IsFractionRing.liftAlgHom injective, funext fun i ↦ ?_⟩
  simpa [he] using IsFractionRing.lift_algebraMap (K := L) injective (AlgHom.rangeRestrict _ (X i))

/-- If `x` specializes to `y` and no denominator `b t` vanishes at `y`, then the tuple of the
quotients `a t / b t` evaluated at `x` specializes to the tuple of their values at `y`. -/
theorem SpecializesOver.aeval_div {R τ : Type*} [CommRing R] [Algebra R L] [Algebra R M]
    (hxy : SpecializesOver R x y) (a b : τ → MvPolynomial σ R) (hb : ∀ t, (b t).aeval y ≠ 0) :
    SpecializesOver R (fun t ↦ (a t).aeval x / (b t).aeval x)
      fun t ↦ (a t).aeval y / (b t).aeval y := by
  -- Both evaluations extend to the ring of the quotients `A / B` with `B(y) ≠ 0`.
  let N : Submonoid (MvPolynomial σ R) := (IsUnit.submonoid M).comap (MvPolynomial.aeval y)
  have unit_y (B : N) : IsUnit (B.1.aeval y) := B.2
  have unit_x (B : N) : IsUnit (B.1.aeval x) := .mk0 _ (mt (hxy B) (unit_y B).ne_zero)
  let f : Localization N →ₐ[R] L := IsLocalization.liftAlgHom unit_x
  let g : Localization N →ₐ[R] M := IsLocalization.liftAlgHom unit_y
  -- If a quotient vanishes at `x`, so does its numerator. So both vanish at `y`.
  have ker_le (w) : f w = 0 → g w = 0 := by
    obtain ⟨⟨A, B⟩, rfl⟩ := IsLocalization.mk'_surjective N w
    simpa [f, g, IsLocalization.lift_mk'] using hxy A
  let z (t) := IsLocalization.mk' (M := N) (Localization N) (a t) ⟨b t, (hb t).isUnit⟩
  intro q
  simpa [comp_aeval_apply, f, g, z, IsLocalization.lift_mk', div_eq_mul_inv] using!
    ker_le (q.aeval z)

/-- Let `K` have characteristic zero, let `L = K(x)` be embedded in `M`, and let `C` be a field
between `K` and `M` that is algebraically closed in `M`. If `x` specializes over `C` to its image
under every `K`-embedding of `M` in the algebraic closure of `M`, then `K` is algebraically closed
in `L`. -/
theorem IsIntegrallyClosedIn.of_forall_specializesOver_conjugate (C : Type*) [CharZero K] [Field C]
    [Algebra K C] [Algebra C M] [IsScalarTower K C M] [IsIntegrallyClosedIn C M] (i : L →ₐ[K] M)
    (top : adjoin K (range x) = ⊤)
    (h : ∀ g : M →ₐ[K] AlgebraicClosure M, SpecializesOver C (i ∘ x) (g ∘ i ∘ x)) :
    IsIntegrallyClosedIn K L := by
  -- An element `a = p(x) / q(x)` specializes over `C` to its conjugates. If it is algebraic, it
  -- equals some `c ∈ C`, and so do the conjugates.
  refine isIntegrallyClosedIn_iff.2 ⟨(algebraMap K L).injective, fun {a} ha ↦ ?_⟩
  obtain ⟨c, hc⟩ := algebraMap_eq_of_integral (R := C) (ha.map i).tower_top
  obtain ⟨p, q, ne, eq⟩ := exists_aeval_ne_zero_eq_div (top.ge (mem_top (x := a)))
  let j := IsScalarTower.toAlgHom K M (AlgebraicClosure M)
  have fixed (g : M →ₐ[K] AlgebraicClosure M) : g (i a) = j (algebraMap C M c) := by
    have conjugate : SpecializesOver C (fun _ : Unit ↦ i a) fun _ ↦ g (i a) := by
      simpa [eq, ne, aeval_map_algebraMap, Function.comp_def, ← comp_aeval_apply] using
        (h g).aeval_div (fun _ ↦ p.map (algebraMap K C)) fun _ : Unit ↦ q.map (algebraMap K C)
    exact conjugate.apply_eq_algebraMap (i := ()) hc.symm
  rw [hc] at fixed
  -- So all automorphisms fix it.
  have := Algebra.charZero_of_charZero K M
  obtain ⟨b, eq : j (algebraMap K M b) = j (i a)⟩ :=
    IsAlgClosed.mem_range_algebraMap_of_forall_algEquiv fun g ↦ fixed (g.toAlgHom.comp j)
  exact ⟨b, i.injective ((i.commutes b).trans (j.injective eq))⟩

section LinearDisjoint

variable {F τ : Type*} [Field F] [Algebra K F] [Algebra F L] [Algebra F M] [IsScalarTower K F L]
  [IsScalarTower K F M]

open Algebra TensorProduct in
/-- **Joint specialization.** Let `K ⊆ F ⊆ L`, and let an `F`-subalgebra `A` and a `K`-subalgebra
`B` of `L` be linearly disjoint over `K`. If a tuple `u` in `A` specializes over `F` to `v`, and a
tuple `x` in `B` specializes over `K` to `y`, then `(u, x)` specializes over `F` to `(v, y)`. -/
theorem SpecializesOver.sumElim_of_linearDisjoint {u : τ → L} {v : τ → M}
    (huv : SpecializesOver F u v) (hxy : SpecializesOver K x y) (A : Subalgebra F L)
    {B : Subalgebra K L} (disjoint : B.LinearDisjoint (A.restrictScalars K)) (hu : range u ⊆ A)
    (hx : range x ⊆ B) : SpecializesOver F (Sum.elim u x) (Sum.elim v y) := by
  -- The ring `F[u] ⊗ K[x]` embeds in `L`, and the product of the two specializations maps it to
  -- `M`.
  let U := Algebra.adjoin F (range u)
  let X := Algebra.adjoin K (range x)
  have rings : (U.restrictScalars K).LinearDisjoint X :=
    disjoint.symm.of_le_of_flat_left (adjoin_le hu :) (adjoin_le hx)
  obtain ⟨φ : U →ₐ[F] M, hφ⟩ := huv.exists_algHom
  obtain ⟨ψ : X →ₐ[K] M, hψ⟩ := hxy.exists_algHom
  let f := productLeftAlgHom U.val X.val
  let g := productLeftAlgHom φ ψ
  -- These maps take `z = (u ⊗ 1, 1 ⊗ x)` to `(u, x)` and to `(v, y)`.
  let z : τ ⊕ σ → U ⊗[K] X :=
    Sum.elim (⟨u ·, subset_adjoin ⟨_, rfl⟩⟩ ⊗ₜ 1) (1 ⊗ₜ ⟨x ·, subset_adjoin ⟨_, rfl⟩⟩)
  have images : SpecializesOver F (f ∘ z) (g ∘ z) := comp_of_injective z f rings.injective g
  convert images <;> ext (_ | _) <;> simp [f, g, z, hφ, hψ]

/-- **Base change of a specialization.** If `K(x)` and `F` are linearly disjoint over `K`, then a
specialization of `x` over `K` is one over `F`. -/
theorem SpecializesOver.extendScalars_of_linearDisjoint (hxy : SpecializesOver K x y)
    (disjoint : (adjoin K (range x)).LinearDisjoint F) : SpecializesOver F x y :=
  -- This is the case of an empty tuple `u`, which lies in `A = F`.
  have empty : SpecializesOver F ![] ![] := algebraicIndependent_empty_type.specializesOver _
  (empty.sumElim_of_linearDisjoint hxy ⊥ disjoint (by simp) (subset_adjoin ..)).comp .inr

end LinearDisjoint

/-! ### Specialization and dimension -/

/-- The dimension of a finite tuple does not grow under specialization, since coordinates that are
algebraically independent at `y` are independent at `x`. -/
theorem SpecializesOver.pointDim_le [Finite σ] (hxy : SpecializesOver K x y) :
    pointDim K y ≤ pointDim K x := by
  obtain ⟨T, card_eq, free, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) y
  simpa [card_eq] using ((hxy.comp _).algebraicIndependent free).card_le_pointDim

/-- If two tuples `x` and `y` satisfy the same polynomial equations over `K`, then the field `K(x)`
embeds in the field of `y` by a map that takes `x` to `y`. -/
theorem SpecializesOver.exists_algHom_adjoin (hxy : SpecializesOver K x y)
    (hyx : SpecializesOver K y x) :
    ∃ φ : adjoin K (range x) →ₐ[K] M, ∀ i, φ ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩ = y i := by
  -- Read in `K(x)`, the tuple `x` satisfies the same equations and generates the field.
  let x' (i) : adjoin K (range x) := ⟨x i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have forth : SpecializesOver K x' x := algHom_comp x' (val _)
  have back : SpecializesOver K x x' := of_injective x' (val _) Subtype.val_injective
  obtain ⟨φ, hφ⟩ := (forth.trans hxy).exists_algHom_comp_eq (hyx.trans back)
    (adjoin_range_coord_eq_top K x)
  exact ⟨φ, congrFun hφ⟩

/-- If two finite tuples in an algebraically closed field `L` specialize to each other over `K`,
that is, satisfy the same polynomial equations over `K`, then an automorphism of `L` over `K` takes
the first to the second. -/
theorem SpecializesOver.exists_algEquiv_comp_eq [Finite σ] [IsAlgClosed L] {x y : σ → L}
    (hxy : SpecializesOver K x y) (hyx : SpecializesOver K y x) : ∃ τ : Gal(L/K), τ ∘ x = y := by
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_algEquiv_apply_eq_of_ker_eq trdeg_lt_aleph0_of_finiteType
    (le_antisymm hxy hyx)
  exact ⟨τ, funext fun i ↦ by simpa using hτ (X i)⟩

/-- An automorphism of an algebraically closed field `L` over `K` carries one finite algebraically
independent tuple to any other of the same length. -/
theorem AlgebraicIndependent.exists_algEquiv_comp_eq [Finite σ] [IsAlgClosed L] {x y : σ → L}
    (hx : AlgebraicIndependent K x) (hy : AlgebraicIndependent K y) : ∃ τ : Gal(L/K), τ ∘ x = y :=
  (hx.specializesOver y).exists_algEquiv_comp_eq (hy.specializesOver x)

/-- If a finite tuple `x` specializes to `y` over `K` and the transcendence degree of `K(x)` is at
most that of `K(y)`, then `y` specializes to `x`. In Weil's terms, the specialization is generic. -/
theorem SpecializesOver.symm_of_pointDim_le [Finite σ] (hxy : SpecializesOver K x y)
    (hdim : pointDim K x ≤ pointDim K y) : SpecializesOver K y x := by
  -- The image of the specialization `φ : K[x] → M` contains enough independent coordinates of `y`,
  -- so `φ` is injective.
  obtain ⟨φ, hφ⟩ := hxy.exists_algHom
  obtain ⟨T, card_eq, independent, -⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := K) y
  have injective : Function.Injective φ := φ.injective_of_algebraicIndependent independent
    (fun i ↦ ⟨_, hφ i⟩) (by simpa [trdeg_algebraAdjoin_eq_pointDim, card_eq])
  let x' (i : σ) : Algebra.adjoin K (range x) := ⟨x i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  obtain rfl : φ ∘ x' = y := funext hφ
  exact comp_of_injective x' φ injective (Subalgebra.val _)

variable (L) in
/-- **Nullstellensatz.** Let `x` be a finite tuple in a domain over `K`, and let `L / K` be
algebraically closed. The polynomials over `K` that vanish at every specialization of `x` with
coordinates in `L` are those that vanish at `x`. -/
theorem vanishingIdeal_setOf_specializesOver {R : Type*} [IsAlgClosed L] [CommRing R] [IsDomain R]
    [Algebra K R] [Finite σ] (x : σ → R) :
    vanishingIdeal K {a : σ → L | SpecializesOver K x a} = RingHom.ker (aeval x) :=
  have := RingHom.ker_isPrime (aeval (R := K) x)
  IsPrime.vanishingIdeal_zeroLocus (RingHom.ker (aeval x))
