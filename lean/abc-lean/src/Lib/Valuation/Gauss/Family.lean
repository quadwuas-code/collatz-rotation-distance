import Lib.Derivation.Basic
import Lib.Field.Transcendence.AlgebraicIndependent
import Lib.Valuation.Gauss.Norm

/-!
# Gauss families

This file treats Gauss valuations in several variables. Let `v` be a valuation of a field `L`,
written multiplicatively, and `K` a subfield, whose elements are called constants. Integral means of
value at most one. A family `T` is a Gauss family over `K` (`IsGaussFamily`) if it is integral and
every polynomial in `T` over `K` is at least as large as its coefficients; equivalently, its value
is the largest value of a coefficient.

This is so if and only if `T` is integral and its residues are algebraically independent over the
residue field of `K` (`isGaussFamily_iff_algIndependent_residue`). If `T` is algebraically
independent over `K`, every valuation of `K` has an extension for which `T` is a Gauss family, by
Chevalley's theorem (`ValuationSubring.exists_isGaussFamily`); on `K(T)` it is unique and has the
same values as on `K`. All of this rests on one test: `T` is a Gauss family if and only if the
integral polynomials with nonzero reduction have value one at `T` (`isGaussFamily_iff_primitive`).
The residue criterion gives the residue part of Abhyankar's inequality (`trdeg_residueField_le`).
Gauss families are used for divisorial valuations and for the reduction of curves
(`Lib.StableReduction.Gauss`).

Reference: Bourbaki, Commutative Algebra, 1972, VI §10; Gabber, Ramero, Almost Ring Theory, 2003,
Example 6.1.4(iii), (iv); Kuhlmann, Elimination of ramification I, 2010, (1.2) and Lemma 2.5.
-/

open MvPolynomial IsLocalRing IntermediateField

namespace Valuation

variable {K E L Γ ι τ : Type*} [Field K] [Field E] [Field L] [Algebra K L]
  [LinearOrderedCommGroupWithZero Γ] {v : Valuation L Γ} {T : ι → L}

variable (K) in
/-- `T` is a Gauss family over `K`: its members are integral, and the value of a polynomial in `T`
is at least that of each coefficient. By the ultrametric inequality it is then the largest value of
a coefficient, the Gauss norm. The model is the family of variables in a field of rational functions
with its Gauss valuation. -/
@[mk_iff]
structure IsGaussFamily (v : Valuation L Γ) (T : ι → L) : Prop where
  le_one (i : ι) : v (T i) ≤ 1
  coeff_le (P : MvPolynomial ι K) (d : ι →₀ ℕ) : v (algebraMap K L (P.coeff d)) ≤ v (aeval T P)

namespace IsGaussFamily

variable (h : v.IsGaussFamily K T)
include h

/-- The members of a Gauss family have value one. -/
theorem valuation_eq_one (i : ι) : v (T i) = 1 :=
  (h.le_one i).antisymm (by simpa using h.coeff_le (X i) (.single i 1))

/-! ### Change of valuation, field and family -/

/-- A Gauss family for `v` is a Gauss family for every equivalent valuation. -/
theorem of_isEquiv {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ'] {v' : Valuation L Γ'}
    (equiv : v.IsEquiv v') : v'.IsGaussFamily K T where
  le_one i := equiv.le_one_iff_le_one.1 (h.le_one i)
  coeff_le P d := (equiv _ _).1 (h.coeff_le P d)

/-- A subfamily of a Gauss family is a Gauss family. -/
theorem comp {f : τ → ι} (hf : f.Injective) : v.IsGaussFamily K (T ∘ f) where
  le_one _ := h.le_one _
  coeff_le P d := by
    simpa [aeval_rename, coeff_rename_mapDomain f hf] using h.coeff_le (rename f P) (d.mapDomain f)

end IsGaussFamily

/-- Let `j` embed `E` in `L` over `K`. A family in `E` is a Gauss family for the restriction of `v`
along `j` if and only if its image is one for `v`. -/
theorem isGaussFamily_comap_algHom_iff [Algebra K E] (j : E →ₐ[K] L) {S : τ → E} :
    (v.comap j.toRingHom).IsGaussFamily K S ↔ v.IsGaussFamily K (j ∘ S) := by
  simp [isGaussFamily_iff, ← aeval_def, Function.comp_def]

/-- A family in an intermediate field `E` is a Gauss family for the restriction of `v` to `E` if and
only if it is one for `v`. -/
theorem isGaussFamily_comap_algebraMap_iff [Algebra K E] [Algebra E L] [IsScalarTower K E L]
    {S : τ → E} :
    (v.comap (algebraMap E L)).IsGaussFamily K S ↔ v.IsGaussFamily K (algebraMap E L ∘ S) :=
  isGaussFamily_comap_algHom_iff (IsScalarTower.toAlgHom K E L)

/-- A family in an intermediate field `E` is a Gauss family at `U ∩ E` if and only if it is one at
the valuation ring `U`. -/
theorem _root_.ValuationSubring.isGaussFamily_comap_iff [Algebra K E] [Algebra E L]
    [IsScalarTower K E L] (U : ValuationSubring L) {S : τ → E} :
    (U.comap (algebraMap E L)).valuation.IsGaussFamily K S ↔
      U.valuation.IsGaussFamily K (algebraMap E L ∘ S) :=
  have equiv := U.isEquiv_valuation_comap (algebraMap E L)
  .trans ⟨(·.of_isEquiv equiv), (·.of_isEquiv equiv.symm)⟩ isGaussFamily_comap_algebraMap_iff

/-- Let `O` be the valuation ring of `v` in `K`. A family is a Gauss family if and only if every
polynomial over `O` with nonzero reduction has value one at it. -/
theorem isGaussFamily_iff_primitive {O : ValuationSubring K}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) :
    v.IsGaussFamily K T ↔ ∀ Q : MvPolynomial ι O, Q.map (residue O) ≠ 0 → v (aeval T Q) = 1 := by
  refine ⟨fun h Q primitive ↦ ?_, fun unit ↦ ⟨fun i ↦ ?_, fun P d ↦ ?_⟩⟩
  · -- The coefficients of `Q` are integral, and one of them has value one.
    subst hO
    obtain ⟨d, unit⟩ := MvPolynomial.ne_zero_iff.1 primitive
    rw [coeff_map, Ne, residue_eq_zero_iff_lt_one, not_lt] at unit
    refine le_antisymm (v.map_aeval_le (Q.coeff · |>.2) h.le_one) (unit.trans ?_)
    simpa [coeff_map, aeval_map_algebraMap] using h.coeff_le (Q.map (algebraMap _ K)) d
  · simpa using (unit (X i) (by simp)).le
  · -- Write `P = c Q` with `Q` primitive. A coefficient of `Q` is at most one, the value of `Q(T)`.
    obtain ⟨c, Q, primitive, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
    have integral : v (algebraMap K L (Q.coeff d)) ≤ 1 := hO.ge (Q.coeff d).2
    simpa [coeff_map, aeval_map_algebraMap, unit Q primitive] using
      mul_le_mul_right integral (v (algebraMap K L c))

namespace IsGaussFamily

variable (h : v.IsGaussFamily K T)
include h

/-! ### The values on `K(T)` -/

/-- The value of a polynomial at a Gauss family is the value of one of its coefficients. -/
theorem exists_valuation_aeval_eq_valuation_coeff (P : MvPolynomial ι K) :
    ∃ d, v (aeval T P) = v (algebraMap K L (P.coeff d)) := by
  -- Take the largest coefficient. It bounds the value of `P` by the ultrametric inequality.
  obtain ⟨_, ⟨d, rfl⟩, largest⟩ :=
    Set.exists_max_image (.range P.coeff) (v <| algebraMap K L ·) P.coeff.finite_range ⟨_, 0, rfl⟩
  exact ⟨d, le_antisymm (v.map_aeval_le (largest _ ⟨·, rfl⟩) h.le_one) (h.coeff_le P d)⟩

/-- A Gauss family over `K` is algebraically independent over `K`. -/
theorem algebraicIndependent : AlgebraicIndependent K T :=
  algebraicIndependent_iff.2 fun P root ↦ MvPolynomial.ext _ _ fun d ↦ by
    simpa [root] using h.coeff_le P d

omit h in
/-- Every element of `K(T)` is a constant times a quotient of two polynomials in `T` that have
coefficients in the valuation ring `O` of `K` and nonzero reductions. -/
theorem _root_.ValuationSubring.exists_eq_mul_aeval_div_aeval (O : ValuationSubring K) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : ∃ (c : K) (P Q : MvPolynomial ι O), P.map (residue O) ≠ 0 ∧
      Q.map (residue O) ≠ 0 ∧ x = algebraMap K L c * (aeval T P / aeval T Q) := by
  obtain ⟨P, Q, rfl⟩ := (mem_adjoin_range_iff K T x).1 hx
  obtain ⟨a, P, hP, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero P
  obtain ⟨b, Q, hQ, rfl⟩ := O.exists_mvPolynomial_eq_C_mul_residue_ne_zero Q
  exact ⟨a / b, P, Q, hP, hQ, by simp [aeval_map_algebraMap, mul_div_mul_comm]⟩

/-- **Uniqueness of the Gauss valuation.** Two valuations with the same valuation ring in `K`, for
both of which `T` is a Gauss family, have the same valuation ring in `K(T)`. -/
theorem le_one_iff_of_mem_adjoin {Γ' : Type*} [LinearOrderedCommGroupWithZero Γ']
    {v' : Valuation L Γ'} (h' : v'.IsGaussFamily K T)
    (same : ∀ c, v (algebraMap K L c) ≤ 1 ↔ v' (algebraMap K L c) ≤ 1) {x : L}
    (hx : x ∈ adjoin K (Set.range T)) : v x ≤ 1 ↔ v' x ≤ 1 := by
  -- Write `x = c P / Q`. The primitive polynomials `P` and `Q` have value one for both valuations.
  let O := (v.comap (algebraMap K L)).valuationSubring
  have eq : (v'.comap (algebraMap K L)).valuationSubring = O := SetLike.ext (same · |>.symm)
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive (O := O) rfl).1 h
  have unit' := (isGaussFamily_iff_primitive eq).1 h'
  simpa [unit, unit', hP, hQ] using same c

section LocalRing

variable {B : Subring L} (mem : ∀ i, T i ∈ B)
  (constants : ∀ c, v (algebraMap K L c) ≤ 1 → algebraMap K L c ∈ B)
  (inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B) {x : L} (hx : x ∈ adjoin K (Set.range T))
include mem constants inverses hx

/-- Let `T` be a Gauss family, so that a polynomial in `T` has the value of its largest coefficient.
Let a subring `B` contain `T` and the elements of `K` of value at most one, and let each element of
`B` of value one be a unit of `B`. Then every element of `K(T)` is an element of `K` times an
element of `B` of value one. -/
theorem exists_eq_mul_unit : ∃ c, ∃ u ∈ B, v u = 1 ∧ x = algebraMap K L c * u := by
  -- Write `x = c P / Q`, where `P` and `Q` have integral coefficients and value one.
  let O := (v.comap (algebraMap K L)).valuationSubring
  have polynomial (P : MvPolynomial ι O) : aeval T P ∈ B :=
    P.eval₂_mem (fun d _ ↦ constants _ (P.coeff d).2) mem
  obtain ⟨c, P, Q, hP, hQ, rfl⟩ := O.exists_eq_mul_aeval_div_aeval hx
  have unit := (isGaussFamily_iff_primitive rfl).1 h
  exact ⟨c, _, mul_mem (polynomial P) (inverses _ (polynomial Q) (unit Q hQ)),
    by simp [unit P hP, unit Q hQ], by rw [div_eq_mul_inv]⟩

/-- **The Gauss valuation ring is the local ring of the polynomial ring.** Let `T` be a Gauss
family, so that a polynomial in `T` has the value of its largest coefficient. Let a subring `B`
contain `T`, the elements of `K` of value at most one, and the inverses of its own elements of value
one. Then `B` contains all elements of `K(T)` of value at most one. -/
theorem mem_of_mem_adjoin (le_one : v x ≤ 1) : x ∈ B := by
  obtain ⟨c, u, hu, unit, rfl⟩ := h.exists_eq_mul_unit mem constants inverses hx
  exact mul_mem (constants c (by simpa [unit] using le_one)) hu

end LocalRing

variable {x : L}

/-- If `T` is a Gauss family, every element of `K(T)` has the value of an element of `K`. -/
theorem exists_valuation_eq_valuation_algebraMap (hx : x ∈ adjoin K (Set.range T)) :
    ∃ c : K, v x = v (algebraMap K L c) := by
  obtain ⟨c, u, -, unit, rfl⟩ := h.exists_eq_mul_unit (B := ⊤) (by simp) (by simp) (by simp) hx
  exact ⟨c, by simp [unit]⟩

/-! ### Derivations -/

/-- **Derivations do not increase values on `K(T)`.** Let `T` be a Gauss family over `K`, so that a
polynomial in `T` has the value of its largest coefficient, and let `x ∈ K(T)`. If a derivation `δ`
does not increase the values of the `T i`, nor those of the constants that have the value one or the
value of `x`, then `v (δ x) ≤ v x`. A derivation over `K` meets the condition on the constants. -/
theorem derivation_le {R : Type*} [CommRing R] [Algebra R L] {δ : Derivation R L L}
    (hT : ∀ i, v (δ (T i)) ≤ 1) (hx : x ∈ adjoin K (Set.range T))
    (constants : ∀ c, v (algebraMap K L c) = 1 ∨ v (algebraMap K L c) = v x →
      v (δ (algebraMap K L c)) ≤ v (algebraMap K L c) := by simp) : v (δ x) ≤ v x := by
  -- By the Leibniz rule the integral elements with integral derivative form a ring `B`. By the
  -- quotient rule it contains the inverses of its elements of value one.
  let B : Subring L :=
    { v.integer.toAddSubgroup ⊓ v.integer.toAddSubgroup.comap (δ : L →+ L) with
      one_mem' := by simp
      mul_mem' := by simp +contextual [mul_mem, add_mem] }
  have inverses : ∀ b ∈ B, v b = 1 → b⁻¹ ∈ B := by
    simp +contextual [B, mem_integer_iff, δ.leibniz_inv]
  -- It contains each integral constant `c`, since `c` or `1 + c` has value one.
  have integers (c) (le : v (algebraMap K L c) ≤ 1) : v (δ (algebraMap K L c)) ≤ 1 := by
    obtain unit | small := le.eq_or_lt
    · simpa [unit] using constants c
    · simpa [v.map_one_add_of_lt small] using constants (1 + c)
  -- So `x = c u` with a constant `c` and a unit `u` of `B`. Both terms of `δ x = c δ u + u δ c` are
  -- at most `v c = v x`.
  obtain ⟨c, u, ⟨-, on_u : v (δ u) ≤ 1⟩, unit, rfl⟩ := h.exists_eq_mul_unit (B := B)
    (fun i ↦ ⟨h.le_one i, hT i⟩) (fun c le ↦ ⟨le, integers c le⟩) inverses hx
  have on_c : v (δ (algebraMap K L c)) ≤ v (algebraMap K L c) := constants c (by simp [unit])
  simp [v.map_add_le, mul_le_of_le_one_right', on_u, on_c, unit]

end IsGaussFamily

/-! ### Existence -/

/-- **Existence of Gauss extensions.** If `T` is algebraically independent over `K`, every valuation
ring of `K` has an extension to `L` for which `T` is a Gauss family. -/
theorem _root_.ValuationSubring.exists_isGaussFamily (O : ValuationSubring K)
    (hT : AlgebraicIndependent K T) :
    ∃ U : ValuationSubring L, U.LiesOver O ∧ U.valuation.IsGaussFamily K T := by
  -- The polynomials over `O` with reduction zero form a prime ideal of `O[T]`. Take a valuation
  -- ring with this centre.
  have independent : AlgebraicIndependent O T := hT.restrictScalars O.subtype_injective
  obtain ⟨U, centre⟩ : ∃ U : ValuationSubring L, ∀ Q : MvPolynomial ι O,
      aeval T Q ∈ U ∧ (U.valuation (aeval T Q) < 1 ↔ Q.map (residue O) = 0) :=
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := ι) (residue O))
    (RingHom.ker (MvPolynomial.map (residue O))).exists_valuationSubring_lt_one_iff
      (aeval T).toRingHom fun Q root ↦ by simp [independent.eq_zero_of_aeval_eq_zero Q root]
  have constants : U.IsOver O := fun c ↦ by simpa using (centre (C c)).1
  have above : U.LiesOver O := ValuationSubring.liesOver_of_valuation_lt_one constants fun c hc ↦ by
    simpa using (centre (C c)).2.mpr (by simpa)
  have ring : (U.valuation.comap (algebraMap K L)).valuationSubring = O :=
    SetLike.ext (by simp [← above])
  refine ⟨U, above, (isGaussFamily_iff_primitive ring).2 fun Q primitive ↦ ?_⟩
  exact (U.valuation_le_one ⟨_, (centre Q).1⟩).eq_of_not_lt (mt (centre Q).2.mp primitive)

/-! ### Residues -/

/-- A valuation extends its restriction to a subfield. -/
instance hasExtension_comap (v : Valuation L Γ) : (v.comap (algebraMap K L)).HasExtension v :=
  ⟨.refl⟩

variable (K v) in
/-- The residue field of the restriction of `v` to the subfield `K`. -/
abbrev constantResidueField := ResidueField (v.comap (algebraMap K L)).valuationSubring

/-- **The residue criterion.** Let `O` and `U` be the valuation rings of `v` in `K` and in `L`. A
family in `U` is a Gauss family over `K` if and only if its residues are algebraically independent
over the residue field of `O`. -/
theorem isGaussFamily_iff_algIndependent_residue {O : ValuationSubring K} {U : ValuationSubring L}
    (hO : (v.comap (algebraMap K L)).valuationSubring = O) (hU : v.valuationSubring = U)
    [Algebra O U] [IsLocalHom (algebraMap O U)] [IsScalarTower O U L] (T : ι → U) :
    v.IsGaussFamily K (fun i ↦ (T i : L)) ↔
      AlgebraicIndependent (ResidueField O) fun i ↦ residue U (T i) := by
  -- The relations between the residues are the reductions of the polynomials over `O` that have
  -- value less than one at `T`, that is, value other than one.
  subst hU
  have relation (Q : MvPolynomial ι O) : aeval (fun i ↦ residue _ (T i)) (Q.map (residue O)) = 0 ↔
      v (aeval (fun i ↦ (T i : L)) Q) ≠ 1 := by
    have reduction : aeval (fun i ↦ residue _ (T i)) (Q.map (residue O)) = residue _ (aeval T Q) :=
      (aeval_map_algebraMap _ _ Q).trans (aeval_algebraMap_apply _ T Q)
    have value : aeval (fun i ↦ (T i : L)) Q = ↑(aeval T Q) := aeval_algebraMap_apply L T Q
    rw [reduction, value, residue_eq_zero_iff_lt_one]
    exact LE.le.lt_iff_ne (aeval T Q).2
  simp only [algebraicIndependent_iff, (map_surjective _ residue_surjective).forall, relation]
  -- So the residues are independent if and only if every primitive `Q` has value one.
  exact (isGaussFamily_iff_primitive hO).trans (forall_congr' fun Q ↦ not_imp_comm)

variable (K v) in
/-- **Abhyankar's inequality, residue part.** The transcendence degree of the extension of residue
fields is at most that of `L / K`. The full inequality, not proved here, adds the rational rank of
the quotient of the value groups on the left. -/
theorem trdeg_residueField_le :
    Algebra.trdeg (v.constantResidueField K) (ResidueField v.valuationSubring) ≤
      Algebra.trdeg K L := by
  -- Lift a transcendence basis of the residue field to a Gauss family.
  obtain ⟨_, y, basis⟩ :=
    exists_isTranscendenceBasis' (v.constantResidueField K) (ResidueField v.valuationSubring)
  obtain ⟨U, rfl⟩ := residue_surjective.comp_left y
  have gauss : v.IsGaussFamily K (U ·) :=
    (isGaussFamily_iff_algIndependent_residue rfl rfl U).2 basis.1
  exact basis.cardinalMk_eq_trdeg ▸ gauss.algebraicIndependent.cardinalMk_le_trdeg

/-! ### Towers -/

variable [Algebra K E] [Algebra E L] [IsScalarTower K E L] {S : τ → E}

variable (K) in
/-- A Gauss family over `E` is a Gauss family over every subfield `K` of `E`. -/
theorem IsGaussFamily.restrictScalars (h : v.IsGaussFamily E T) : v.IsGaussFamily K T where
  le_one := h.le_one
  coeff_le P d := by
    simpa [coeff_map, aeval_map_algebraMap, ← IsScalarTower.algebraMap_apply] using
      h.coeff_le (P.map (algebraMap K E)) d

open Algebra in
/-- Let `j` embed `E` in `L` over `K`. Let `E` have transcendence degree at least `p`, and `L` at
most `n`. If the valuation `v` of `L` has a Gauss family over `K` with `N` members, that is, `N`
independent residues, then the restriction of `v` to `E` has one with `r` members for every
`r ≤ N + p - n`. So restriction to `E` loses at most `n - p` independent residues. -/
theorem IsGaussFamily.exists_comap.{u} {E L : Type u} [Field E] [Field L] [Algebra K E]
    [Algebra K L] {v : Valuation L Γ} {T : ι → L} [Fintype ι] (h : v.IsGaussFamily K T)
    (j : E →ₐ[K] L) {p n r : ℕ}
    (hE : p ≤ Algebra.trdeg K E) (hL : Algebra.trdeg K L ≤ n) (hr : r ≤ Fintype.card ι + p - n) :
    ∃ S : Fin r → E, (v.comap j.toRingHom).IsGaussFamily K S := by
  -- Degrees add in the towers `K ⊆ E ⊆ L` and `k ⊆ e ⊆ l` of fields and residue fields, and the
  -- degree of `l / e` is at most that of `L / E`.
  algebraize [j.toRingHom]
  let w := v.comap (algebraMap E L)
  have restricts : w.comap (algebraMap K E) = v.comap (algebraMap K L) :=
    congrArg v.comap (IsScalarTower.algebraMap_eq K E L).symm
  have : (v.comap (algebraMap K L)).HasExtension w := ⟨.of_eq restricts.symm⟩
  have : IsScalarTower (v.comap (algebraMap K L)).valuationSubring w.valuationSubring
      v.valuationSubring :=
    .of_algebraMap_eq fun c ↦ Subtype.ext (IsScalarTower.algebraMap_apply K E L c)
  lift T to ι → v.valuationSubring using h.le_one
  let k := v.constantResidueField K
  let e := v.constantResidueField E
  let l := ResidueField v.valuationSubring
  have residues : Fintype.card ι ≤ trdeg k l := by
    simpa using
      ((isGaussFamily_iff_algIndependent_residue rfl rfl T).1 h).lift_cardinalMk_le_trdeg
  have count := calc (Fintype.card ι + p : Cardinal)
    _ ≤ trdeg k e + trdeg e l + trdeg K E := by grw [trdeg_add_eq, residues, hE]
    _ ≤ trdeg k e + trdeg E L + trdeg K E := by grw [v.trdeg_residueField_le E]
    _ ≤ trdeg k e + n := by grw [add_right_comm, add_assoc, trdeg_add_eq, hL]
  have r_le : r ≤ trdeg k e := by
    obtain rfl | le : r = 0 ∨ r + n ≤ Fintype.card ι + p := by omega
    · simp
    · exact (Cardinal.add_nat_le_add_nat_iff n).1 (count.trans' (mod_cast le))
  -- Lift `r` independent elements of `e`.
  obtain ⟨y, independent⟩ := exists_algebraicIndependent_of_le_trdeg r_le
  obtain ⟨S, rfl⟩ := residue_surjective.comp_left y
  exact ⟨(S ·), (w.isGaussFamily_iff_algIndependent_residue (congrArg _ restricts) rfl S).2
    independent⟩

end Valuation
