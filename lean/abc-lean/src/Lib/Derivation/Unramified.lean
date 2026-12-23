import Lib.Derivation.Basic

/-!
# Derivations and unramified or smooth maps

This file describes how derivations behave along maps of commutative rings `R → S → T`. An
`R`-derivation of `S`, even modulo a subgroup stable under multiplication by `S`, is determined by
its values on elements whose differentials generate `Ω[S⁄R]`
(`KaehlerDifferential.apply_mem_of_leibniz`). If `T` is formally unramified over `S`, then
`Ω[T⁄S] = 0`, so a derivation that maps `S` into a subgroup stable under `T` does the same with `T`
(`Derivation.map_mem_of_formallyUnramified`); and derivations kill the rings that are unramified
over `ℤ`, such as the fields algebraic over `ℚ`. If `T` is formally smooth over `S`, every
`R`-derivation from `S` to a `T`-module `M` extends to `T`
(`FormallySmooth.exists_derivation_extension`), as the Jacobi–Zariski sequence
`0 → T ⊗ Ω[S⁄R] → Ω[T⁄R] → Ω[T⁄S] → 0` is exact and splits.

The file also descends derivations to quotient rings (`Derivation.exists_descend`), and proves a
criterion for étale maps and the finiteness of the points of an unramified algebra. It is used for
étale coordinates (`Lib.CommAlg.Etale.Coordinates`) and for derivations of fields
(`Lib.Field.Transcendence.Derivation`).

Reference: Grothendieck, EGA IV, 1967, §17.1; The Stacks project (Jacobi–Zariski sequence).
-/

noncomputable section

namespace KaehlerDifferential

open Set

/-! ### Derivations are determined on generators of the differentials -/

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S] {u : ι → S}

/-- A submodule of `Ω[S⁄R]` that contains every exact differential `d a` is the whole module. -/
theorem eq_top_of_forall_D_mem {N : Submodule S Ω[S⁄R]} (mem : ∀ a, D R S a ∈ N) :
    N = ⊤ :=
  eq_top_mono (Submodule.span_le.2 (range_subset_iff.2 mem)) (span_range_derivation R S)

/-- A submodule of `Ω[B⁄R]` that contains the differentials of generators of `B` is the whole
module. -/
theorem eq_top_of_eq_adjoin {B : Subalgebra R S} {s : Set S} (hB : B = Algebra.adjoin R s)
    {N : Submodule B Ω[B⁄R]} (mem : ∀ b : B, ↑b ∈ s → D R B b ∈ N) : N = ⊤ := by
  subst hB
  exact eq_top_of_forall_D_mem fun b ↦ Derivation.apply_mem_of_smul_mem _
    (Algebra.adjoin_adjoin_coe_preimage.ge trivial) (fun b _ _ ↦ N.smul_mem b) mem

/-- If `S` is formally unramified over `R`, the empty family generates its differentials. -/
theorem span_empty_eq_top [Algebra.FormallyUnramified R S] :
    Submodule.span S (range fun i : Empty ↦ D R S i.elim) = ⊤ := Subsingleton.elim ..

/-- If the `d uᵢ` generate `Ω[S⁄R]`, a derivation that vanishes on the `uᵢ` is zero. -/
theorem _root_.Derivation.eq_zero_of_span_eq_top
    (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤) {M : Type*} [AddCommGroup M]
    [Module R M] [Module S M] [IsScalarTower R S M] {δ : Derivation R S M}
    (kills : ∀ i, δ (u i) = 0) : δ = 0 :=
  have zero : δ.liftKaehlerDifferential = 0 := LinearMap.ext_on_range span (by simpa)
  Derivation.ext fun a ↦ by simpa using congr($zero (D R S a))

variable {L M σ : Type*} [CommRing L] [AddCommGroup M] [Module L M] [SetLike σ M]
  [AddSubgroupClass σ M]

/-- **Derivations modulo a subgroup.** Let the `d uᵢ` generate `Ω[S⁄R]`. Let `φ : S → L` be a ring
homomorphism and `N` a subgroup of the `L`-module `M` that is stable under multiplication by `φ S`.
Let `δ : S → M` be additive and satisfy the Leibniz rule along `φ`, both modulo `N`. If it maps the
image of `R` and the `uᵢ` into `N`, then all of `S`. -/
theorem apply_mem_of_leibniz (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤)
    (φ : S →+* L) {N : σ} (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) {δ : S → M}
    (add : ∀ a b, δ (a + b) - (δ a + δ b) ∈ N)
    (leibniz : ∀ a b, δ (a * b) - (φ a • δ b + φ b • δ a) ∈ N)
    (const_mem : ∀ a, δ (algebraMap R S a) ∈ N) (coord_mem : ∀ i, δ (u i) ∈ N) (b : S) :
    δ b ∈ N := by
  -- Modulo `N` the map is a derivation over `R` that vanishes on the `uᵢ`, so it is zero.
  let : Module S M := .compHom M φ
  let : Module R M := .compHom M (algebraMap R S)
  have : IsScalarTower R S M := .of_compHom ..
  let N' : Submodule S M := { AddSubmonoid.ofClass N with smul_mem' := stable }
  let d₀ : S →+ M ⧸ N' := .mk' (N'.mkQ ∘ δ) fun a b ↦ (Submodule.Quotient.eq N').2 (add a b)
  let d : Derivation ℤ S (M ⧸ N') :=
    .mk' d₀.toIntLinearMap fun a b ↦ (Submodule.Quotient.eq N').2 (leibniz a b)
  have zero : d.extendScalars R (fun c ↦ (Submodule.Quotient.mk_eq_zero N').2 (const_mem c)) = 0 :=
    Derivation.eq_zero_of_span_eq_top span fun i ↦
      (Submodule.Quotient.mk_eq_zero N').2 (coord_mem i)
  exact (Submodule.Quotient.mk_eq_zero N').1 congr($zero b)

/-- Let the `d uᵢ` generate `Ω[S⁄R]`. Let `φ : S → L` be a ring homomorphism, `δ : L → M` a
derivation, and `N` an additive subgroup of `M` that is stable under multiplication by `φ S`. If
`δ ∘ φ` maps the image of `R` and the `uᵢ` into `N`, then it maps all of `S` into `N`. -/
theorem _root_.Derivation.map_mem_of_span_eq_top {k : Type*} [CommRing k] [Algebra k L] [Module k M]
    (δ : Derivation k L M) (span : Submodule.span S (range fun i ↦ D R S (u i)) = ⊤) (φ : S →+* L)
    {N : σ} (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) (const_mem : ∀ a, δ (φ (algebraMap R S a)) ∈ N)
    (coord_mem : ∀ i, δ (φ (u i)) ∈ N) (b : S) : δ (φ b) ∈ N :=
  apply_mem_of_leibniz (δ := δ ∘ φ) span φ stable (add := by simp) (leibniz := by simp) const_mem
    coord_mem b

variable (R) in
/-- Let `S` be formally unramified over `R`. Let `φ : S → L` be a ring homomorphism, `δ : L → M` a
derivation, and `N` an additive subgroup of `M` that is stable under multiplication by `φ S`. If
`δ ∘ φ` maps the image of `R` into `N`, then it maps all of `S` into `N`. -/
theorem _root_.Derivation.map_mem_of_formallyUnramified [Algebra.FormallyUnramified R S]
    {k : Type*} [CommRing k] [Algebra k L] [Module k M] (δ : Derivation k L M) (φ : S →+* L) {N : σ}
    (stable : ∀ b, ∀ m ∈ N, φ b • m ∈ N) (const_mem : ∀ a, δ (φ (algebraMap R S a)) ∈ N) (b : S) :
    δ (φ b) ∈ N :=
  δ.map_mem_of_span_eq_top span_empty_eq_top φ stable const_mem nofun b

end KaehlerDifferential

open KaehlerDifferential hiding D

namespace Algebra

/-! ### Vanishing and extension of derivations -/

section Lift

variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra S T] [Algebra R T]
  [AddCommGroup M] [Module R M] [Module T M]

variable (S) in
/-- If `T` is formally unramified over `S`, a derivation of `T` that vanishes on the image of `S` is
zero. -/
theorem FormallyUnramified.derivation_eq_zero [FormallyUnramified S T] {D : Derivation R T M}
    (hD : ∀ s, D (algebraMap S T s) = 0) : D = 0 :=
  Derivation.ext <|
    D.map_mem_of_formallyUnramified S (.id T) (N := (⊥ : Submodule T M)) (by simp) hD

/-- A derivation of `T` vanishes on the image of every ring `K` that is formally unramified over
`ℤ`. -/
theorem _root_.Derivation.apply_ringHom_eq_zero {K : Type*} [CommRing K] [FormallyUnramified ℤ K]
    (δ : Derivation R T M) (f : K →+* T) (a : K) : δ (f a) = 0 :=
  δ.map_mem_of_formallyUnramified ℤ f (N := (⊥ : Submodule T M)) (by simp) (by simp) a

/-- A field that is algebraic over `ℚ` is formally unramified over `ℤ`: it is separable over `ℚ`,
which is a localisation of `ℤ`. -/
instance {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] : FormallyUnramified ℤ K :=
  have : FormallyUnramified ℤ ℚ := .of_isLocalization (nonZeroDivisors ℤ)
  have : FormallyUnramified ℚ K := .of_isSeparable ℚ K
  .comp ℤ ℚ K

/-- An algebra whose universal derivation vanishes is formally unramified. -/
theorem FormallyUnramified.of_derivation_eq_zero (zero : ∀ a, KaehlerDifferential.D R T a = 0) :
    FormallyUnramified R T :=
  ⟨(Submodule.subsingleton_iff T).1 (subsingleton_of_bot_eq_top (eq_top_of_forall_D_mem zero))⟩

variable [Algebra R S] [IsScalarTower R S T] [IsScalarTower R T M]

variable (T) in
/-- If `T` is formally smooth over `S`, every derivation from `S` to a `T`-module extends to `T`. -/
theorem FormallySmooth.exists_derivation_extension [FormallySmooth S T] [Module S M]
    [IsScalarTower S T M] [IsScalarTower R S M] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, ∀ s, D' (algebraMap S T s) = D s := by
  -- By smoothness `H₁(L_{T/S}) = 0` and `Ω[T⁄S]` is projective. So the Jacobi–Zariski sequence
  -- `0 → T ⊗ Ω[S⁄R] → Ω[T⁄R] → Ω[T⁄S] → 0` is exact and splits.
  have injective : Function.Injective (mapBaseChange R S T) :=
    (LinearMap.injective_iff_eq_zero_of_exact (H1Cotangent.exact_δ_mapBaseChange R S T)).2
      (Subsingleton.elim ..)
  obtain ⟨ρ, retraction⟩ : ∃ ρ, ρ ∘ₗ mapBaseChange R S T = .id :=
    (((exact_mapBaseChange_map R S T).split_tfae injective (map_surjective R S T)).out 1 2).1
      (Module.projective_lifting_property _ _ (map_surjective R S T))
  -- So the linear map on `T ⊗ Ω[S⁄R]` that is given by `D` extends to `Ω[T⁄R]`.
  let ℓ := D.liftKaehlerDifferential.liftBaseChange T
  exact ⟨(ℓ ∘ₗ ρ).compDer (KaehlerDifferential.D R T), fun s ↦ by
    simpa [ℓ] using congr(ℓ ($retraction (1 ⊗ₜ KaehlerDifferential.D R S s)))⟩

/-- If `T` is formally smooth over `R` and the map `T ⊗ Ω[S⁄R] → Ω[T⁄R]` is bijective, then `T` is
formally étale over `S`. -/
theorem FormallyEtale.of_bijective_mapBaseChange [FormallySmooth R T]
    (h : Function.Bijective (mapBaseChange R S T)) : FormallyEtale S T := by
  -- The Jacobi–Zariski sequence `0 → H₁(L_{T/S}) → T ⊗ Ω[S⁄R] → Ω[T⁄R] → Ω[T⁄S] → 0` is exact.
  -- So the middle bijection makes the maps next to it zero.
  have map_eq_zero : map R S T T = 0 :=
    (LinearMap.surjective_iff_eq_zero_of_exact (exact_mapBaseChange_map R S T)).1 h.2
  have δ_eq_zero : H1Cotangent.δ R S T = 0 :=
    (LinearMap.injective_iff_eq_zero_of_exact (H1Cotangent.exact_δ_mapBaseChange R S T)).1 h.1
  constructor
  · exact subsingleton_of_forall_eq 0 <| (map_surjective R S T).forall.2 (by simp [map_eq_zero])
  · exact ((LinearMap.surjective_iff_eq_zero_of_exact (H1Cotangent.exact_map_δ R S T)).2
      δ_eq_zero).subsingleton

end Lift

/-! ### Descent to a quotient -/

section Quotient

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]
  [Module S M]

/-- Let `S → T` be surjective, with kernel generated by the set `s`. A derivation from `S` to a
`T`-module that vanishes on `s` factors through a derivation of `T`. -/
theorem _root_.Derivation.exists_descend {T : Type*} [CommRing T] [Algebra S T] [Algebra R T]
    [IsScalarTower R S T] [Module T M] [IsScalarTower S T M] (D : Derivation R S M)
    (surjective : Function.Surjective (algebraMap S T)) {s : Set S}
    (ker_eq : RingHom.ker (algebraMap S T) = Ideal.span s) (kills : ∀ f ∈ s, D f = 0) :
    ∃ D' : Derivation R T M, ∀ f, D' (algebraMap S T f) = D f := by
  -- By the Leibniz rule `D` kills the whole kernel, so it induces a linear map `ℓ` on `T`.
  have zero (f) (hf : f ∈ Ideal.span s) : D f = 0 := by
    induction hf using Submodule.span_induction with
    | smul a f hf => simp [*, ← algebraMap_smul T f, RingHom.mem_ker.1 (ker_eq.ge hf)]
    | _ => simp [*]
  let ℓ := LinearMap.liftOfSurjective (f := (IsScalarTower.toAlgHom R S T).toLinearMap) surjective
    ⟨D.toLinearMap, fun f hf ↦ zero f (ker_eq.le hf)⟩
  have value (f : S) : ℓ (algebraMap S T f) = D f := LinearMap.equivOfSurjective_apply ..
  have leibniz : ∀ a b, ℓ (a * b) = a • ℓ b + b • ℓ a :=
    surjective.forall₂.2 (by simp [← map_mul, value])
  exact ⟨.mk' ℓ leibniz, value⟩

/-- If `S ⧸ I` is formally unramified over `R`, an `R`-derivation of `S` that vanishes on the ideal
`I` is zero. -/
theorem _root_.Derivation.eq_zero_of_formallyUnramified_quotient [IsScalarTower R S M]
    (D : Derivation R S M) (I : Ideal S) [FormallyUnramified R (S ⧸ I)] (hD : ∀ f ∈ I, D f = 0) :
    D = 0 := by
  -- By the Leibniz rule `I` annihilates the values of `D`, so `D` descends to `S ⧸ I`.
  let N := Submodule.torsionBySet S M I
  have mem (a : S) : D a ∈ N := (Submodule.mem_torsionBySet_iff _ _).2 fun ⟨f, hf⟩ ↦ by
    simpa [hD f hf] using hD _ (I.mul_mem_right a hf)
  let D₀ : Derivation R S N := .mk' (D.toLinearMap.codRestrict (N.restrictScalars R) mem)
    fun a b ↦ Subtype.ext (D.leibniz a b)
  obtain ⟨D', descends⟩ := D₀.exists_descend (T := S ⧸ I) Ideal.Quotient.mk_surjective (s := I)
    (by simp) fun f hf ↦ Subtype.ext (hD f hf)
  obtain rfl : D' = 0 := FormallyUnramified.derivation_eq_zero R D'.map_algebraMap
  exact Derivation.ext fun a ↦ congrArg Subtype.val (descends a).symm

/-- **An unramified locus has no tangent vector.** Let the zero set of the functions `s` be formally
unramified over `R`. If the point `S → Z` lies in it and the derivation `D` at this point vanishes
on `s`, then `D` is zero. -/
theorem _root_.Derivation.eq_zero_of_formallyUnramified_span {Z : Type*} [CommRing Z] [Algebra R Z]
    [Algebra S Z] [IsScalarTower R S Z] (D : Derivation R S Z) {s : Set S}
    [FormallyUnramified R (S ⧸ Ideal.span s)] (point : ∀ f ∈ s, algebraMap S Z f = 0)
    (tangent : ∀ f ∈ s, D f = 0) : D = 0 :=
  D.eq_zero_of_formallyUnramified_quotient (Ideal.span s) fun _ ↦
    D.apply_mem_of_mem_span (J := ⊥) point tangent

end Quotient

/-! ### Points -/

/-- An unramified algebra, essentially of finite type, has finitely many points with values in a
given field. -/
theorem FormallyUnramified.finite_algHom (R S K : Type*) [CommRing R] [CommRing S] [Field K]
    [Algebra R S] [Algebra R K] [FormallyUnramified R S] [EssFiniteType R S] :
    Finite (S →ₐ[R] K) := by
  have : Module.Finite K (TensorProduct R K S) :=
    FormallyUnramified.finite_of_free K (TensorProduct R K S)
  exact .of_equiv _ (AlgHom.liftEquiv R K S K).symm

end Algebra
