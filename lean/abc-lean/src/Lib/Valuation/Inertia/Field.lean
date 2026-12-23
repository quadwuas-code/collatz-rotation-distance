import Lib.CommAlg.IntegralExtension.DualBases
import Lib.Derivation.Generators
import Lib.CommAlg.Etale.UnramifiedNormal
import Lib.CommAlg.Smooth.Local
import Lib.Field.Automorphism.Steinitz
import Lib.Field.FiniteExtension.TraceDual
import Lib.Valuation.Inertia.Lift
import Lib.Valuation.Discrete.Order
import Lib.Valuation.AbsoluteValue.Real
import Lib.Valuation.AbsoluteValue.Basic
import Lib.Valuation.IntegralClosure.HeightOne

/-!
# The fixed field of inertia

This file shows that the elements fixed by inertia generate unramified extensions. Here a compact
group `G` acts on a field `Ω` with locally constant orbit maps and the field of invariants `E`; the
model is a Galois extension. Further `O` is a valuation ring of `Ω`, and `y` lies in the
inertia field of `O`, that is, the inertia group of `O` in `G` fixes it.

The integral closure of `O ∩ E` in the fixed field of the stabiliser of `y` (`fixedIntegralClosure`)
has dual bases up to a unit for some linear form, in the proof the trace (`exists_hasDualBases`). So
`y` has the valuation of an element of `E` (`exists_valuation_eq_of_mem_inertiaField`), and the
members of `O` that inertia fixes have no differentials over `O ∩ E`
(`formallyUnramified_inertiaIntegers`). Hence a derivation that raises no value on `E` raises none
on the inertia field (`derivation_le_of_mem_inertiaField`). This is used at `p`-adic places, at
Gauss points and for the different (`Lib.Ramification.Log`).

Reference: Gabber, Ramero, Almost Ring Theory, 2003, 6.2.3 and Lemma 6.2.5; Zariski, Samuel,
Commutative Algebra II, 1960, ch. VI.
-/

open FunctionField MulAction MulSemiringAction

universe u

variable {E : Type*} {Ω G : Type u} [Field E] [Field Ω] [Algebra E Ω] [Algebra.IsAlgebraic E Ω]
  [Group G] [MulSemiringAction G Ω]

namespace ValuationSubring

variable (O : ValuationSubring Ω) {y : Ω}

section

variable [SMulCommClass G E Ω] {H : Subgroup G}
omit [Algebra.IsAlgebraic E Ω]

variable (E) in
/-- The integers of the inertia field: its members that lie in `O`, as an algebra over `O ∩ E`. -/
def inertiaIntegers (G : Type _ := Gal(Ω/E)) [Group G] [MulSemiringAction G Ω]
    [SMulCommClass G E Ω] : Subalgebra (O.comap (algebraMap E Ω)) Ω :=
  IsOver.toSubalgebra (O := O) (·.2) ⊓ (O.inertiaField E G).toSubalgebra.restrictScalars _

variable (E H) in
/-- The integral closure of `O ∩ E` in the fixed field of `H`. -/
def fixedIntegralClosure : Subalgebra (O.comap (algebraMap E Ω)) Ω :=
  integralClosure _ Ω ⊓ FixedPoints.subalgebra _ Ω H

/-- The conjugates of a member of `fixedIntegralClosure` have value at most one. -/
theorem valuation_smul_le_one (mem : y ∈ O.fixedIntegralClosure E H) (g : G) :
    O.valuation (g • y) ≤ 1 :=
  O.valuation_le_one ⟨_, mem_of_isIntegral_comap (g • (⟨y, mem.1⟩ : integralClosure _ Ω)).2⟩

variable (E) [Algebra.IsAlgebraic E Ω]

/-- **Prüfer's theorem in a fixed field.** Let `Ω / E` be algebraic. A member of `O` that `H` fixes
is a quotient of integral elements that `H` fixes, whose denominator is a unit of `O`. -/
theorem mem_localAt_fixedIntegralClosure (mem : y ∈ O) (fixed : ∀ g : H, g • y = y) :
    y ∈ localAt (O.fixedIntegralClosure E H) O := by
  let K : IntermediateField E Ω := FixedPoints.intermediateField H
  obtain ⟨b, hb, unit, hby⟩ := (coe_localAt_integralClosure (F := E) rfl).ge
    (show ⟨y, fixed⟩ ∈ O.comap (algebraMap K Ω) from mem)
  have integers {z : K} (hz : IsIntegral (O.comap (algebraMap E Ω)) z) :
      z.1 ∈ O.fixedIntegralClosure E H := ⟨hz.algebraMap, z.2⟩
  exact ⟨b, integers hb, (O.valuation_comap_eq_one_iff _).1 unit, integers hby⟩

/-- Let `Ω / E` be algebraic, and let `y ≠ 0` lie in `O` and be fixed by `H`. Some `z` that is
integral over `O ∩ E` and fixed by `H` has the valuation of `y`, and no conjugate `g • z` with
`g ∈ G` has a larger valuation. -/
theorem exists_mem_fixedIntegralClosure_valuation_smul_le (mem : y ∈ O) (fixed : ∀ g : H, g • y = y)
    (ne : O.valuation y ≠ 0) : ∃ z : O.fixedIntegralClosure E H, O.valuation z = O.valuation y ∧
      ∀ g : G, O.valuation (g • z.1) ≤ O.valuation y := by
  -- Let `yⁿ` have the value of `c ∈ E`. An integral unit `b` makes `y b` and `yⁿ b / c` integral.
  -- Take `z = y b`.
  obtain ⟨n, pos, c, hc⟩ := O.exists_valuation_pow_eq (Algebra.IsAlgebraic.isAlgebraic (R := E) y)
  have c_pos : 0 < O.valuation (algebraMap E Ω c) := hc ▸ pow_pos (zero_lt_iff.2 ne) n
  have quotient := O.mem_localAt_fixedIntegralClosure E (H := H)
    (y := y ^ n / algebraMap E Ω c) (O.mem_of_valuation_le_one _ (by simp [hc, div_self_le_one]))
    fun g ↦ by simp [smul_div₀', fixed g]
  obtain ⟨b, hb, unit, clears⟩ := exists_forall_mul_mem (Set.toFinite _)
    (Set.pair_subset (O.mem_localAt_fixedIntegralClosure E mem fixed) quotient)
  refine ⟨⟨b * y, clears y (by simp)⟩, by simp [unit], fun g ↦
    le_of_pow_le_pow_left₀ pos.ne' zero_le ?_⟩
  -- Also `zⁿ / c` is integral, so its conjugates have value at most one.
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero pos.ne'
  have integral : (b * y) ^ (m + 1) / algebraMap E Ω c ∈ O.fixedIntegralClosure E H := by
    convert Subalgebra.mul_mem _ (pow_mem hb m) (clears _ (.inr rfl)) using 1
    ring
  simpa [smul_div₀', hc, div_le_one₀ c_pos] using O.valuation_smul_le_one integral g

end

variable [TopologicalSpace G] [CompactSpace G]
  (locallyConstant : ∀ b : Ω, IsLocallyConstant fun g : G ↦ g • b)
include locallyConstant

variable [SMulCommClass G E Ω]

/-- Let the compact group `G` act on the algebraic extension `Ω / E` with locally constant orbit
maps, and let the closed subgroup `N` contain the inertia group of `O`. It contains `g` if `g c ≡ c`
for all invariants `c` of `N` that are integral over `O ∩ E`. -/
theorem mem_of_inertia_le {N : Subgroup G} (closed : IsClosed (N : Set G)) (le : O.inertia G ≤ N)
    {g : G} (close : ∀ c ∈ O.fixedIntegralClosure E N, O.valuation (g • c - c) < 1) : g ∈ N := by
  -- Apply Galois theory to the centre `𝔪` of `O` on the integral closure of `O ∩ E`. Its inertia
  -- group lies in that of `O`, and `g` fixes the invariants of `N` modulo `𝔪`.
  have subset := integralClosure_subset (O := O.comap (algebraMap E Ω)) rfl
  let 𝔪 := centre _ O subset
  have inertia : 𝔪.inertia G ≤ O.inertia G := fun τ keeps x hx ↦ by
    -- A congruence `τ c ≡ c ^ q` extends from the integral elements to all of `O`. Take `q = 1`.
    simpa using O.valuation_sub_pow_lt_one_of_isIntegral E (q := 1) (toRingHom G Ω τ) (.id Ω)
      (fun c hc ↦ by simpa using (mem_centre subset).1 (keeps ⟨c, hc⟩)) x hx
  have agree (c) (fixed : ∀ h : N, h • c = c) : g • c - c ∈ 𝔪 :=
    (mem_centre subset).2 (close c ⟨c.2, fun h ↦ congrArg Subtype.val (fixed h)⟩)
  exact 𝔪.mem_of_inertia_le (integralClosure.isLocallyConstant_smul locallyConstant) closed
    (inertia.trans le) agree

variable [Algebra.IsInvariant E Ω G] (fixed : y ∈ O.inertiaField E G)
include fixed

/-- **Dual bases at an unramified element.** Let `G` be compact, with locally constant orbit maps
and the field of invariants `E`. Let inertia fix `y`, and let `B` be the integral
closure of `A = O ∩ E` in the fixed field of the stabiliser of `y`. Then `B` is étale over `A` at
the centre of `O`, in this sense: some `A`-linear form `τ` (in the proof, the sum of the conjugates)
has dual bases up to a unit `u` of `O` (`HasDualBases`), and `τ b` is at most as large as the
largest conjugate of `b`. -/
theorem exists_hasDualBases : let A := O.comap (algebraMap E Ω)
    let B := O.fixedIntegralClosure E (stabilizer G y)
    ∃ (τ : B →ₗ[A] A) (u : B), τ.HasDualBases u ∧ O.valuation u = 1 ∧
      ∀ b γ, (∀ g : G, O.valuation (g • b.1) ≤ γ) → O.valuation (algebraMap A Ω (τ b)) ≤ γ := by
  -- The stabiliser `H` is compact. It acts on the integral closure `C` with the invariants `B`.
  intro A B
  let C := integralClosure A Ω
  let H := stabilizer G y
  have closed : IsClosed (H : Set G) := (locallyConstant y).isClosed_fiber y
  have : CompactSpace H := isCompact_iff_compactSpace.1 closed.isCompact
  have restricted (c : C) : IsLocallyConstant fun g : H ↦ g • c :=
    (integralClosure.isLocallyConstant_smul locallyConstant c).comp_continuous
      continuous_subtype_val
  let j : B →ₐ[A] C := Subalgebra.inclusion inf_le_left
  have le : H ≤ stabilizer G ⇑j := fun g hg ↦
    funext fun ⟨_, _, invariant⟩ ↦ Subtype.ext (invariant ⟨g, hg⟩)
  -- Let `𝔪` be the centre of `O` on `C`, and `S` its complement in `B`.
  have subset : (C : Set Ω) ⊆ O := integralClosure_subset rfl
  let 𝔪 := centre C O subset
  let S := (𝔪.comap j).primeCompl
  -- Let `g` fix `B` modulo a prime `𝔮` that misses `S`. We show `g ∈ H`, so that `g` fixes `B`.
  have free (𝔮 : Ideal C) (_ : 𝔮.IsPrime) (off : ∀ u ∈ S, j u ∉ 𝔮) (g : G)
      (congruent : ∀ b, g • j b - j b ∈ 𝔮) : g • ⇑j = j := by
    -- The invariants in `𝔮` lie in `𝔪`, so some `k ∈ H` moves `𝔮` into `𝔪`.
    have invariants (c : C) (mem : c ∈ 𝔮) (invariant : ∀ h : H, h • c = c) : c ∈ 𝔪 :=
      by_contra fun notMem ↦ off ⟨c, c.2, fun h ↦ congr($(invariant h).1)⟩ notMem mem
    obtain ⟨k, moves⟩ : ∃ k : H, ∀ c ∈ 𝔮, k • c ∈ 𝔪 :=
      Ideal.exists_forall_smul_mem restricted invariants
    -- Then `k g` fixes `B` modulo `𝔪`, so it lies in `H`.
    have close (b) (hb : b ∈ B) : O.valuation ((k * g) • b - b) < 1 := by
      have small : O.valuation (k • (g • b - b)) < 1 :=
        (mem_centre subset).1 (moves _ (congruent ⟨b, hb⟩))
      rwa [smul_sub, hb.2, Subgroup.smul_def, ← mul_smul] at small
    exact le ((mul_mem_cancel_left k.2).1
      (O.mem_of_inertia_le locallyConstant closed (Subtype.forall.1 fixed) close))
  -- So the sum `τ` of the conjugates has dual bases up to a member `u` of `S`.
  obtain ⟨τ, ⟨u, hu : j u ∉ 𝔪, dual⟩, trace⟩ :=
    MulSemiringAction.exists_hasDualBases (Subalgebra.inclusion_injective _)
      (finite_orbit_of_stabilizer_le le (locallyConstant y).range_finite) free
  refine ⟨τ, u, dual, (notMem_centre subset).1 hu, fun b γ bound ↦ ?_⟩
  -- The bound holds for `τ b`, a sum of conjugates of `b`, by the ultrametric inequality.
  change O.valuation (algebraMap A C (τ b) : C) ≤ γ
  exact trace b ▸ finsum_induction (fun c : C ↦ O.valuation c ≤ γ) (by simp)
    (fun _ _ ↦ O.valuation.map_add_le) fun ⟨_, g, rfl⟩ ↦ bound g

/-- Let `G` be compact, with locally constant orbit maps and the field of invariants `E`. Each
member of the inertia field has the same valuation as some element of the base field `E`. -/
theorem exists_valuation_eq_of_mem_inertiaField :
    ∃ a : E, O.valuation (algebraMap E Ω a) = O.valuation y := by
  -- Invert `y` if it does not lie in `O`.
  wlog mem : y ∈ O generalizing y
  · obtain ⟨a, same⟩ := this (inv_mem fixed) ((O.mem_or_inv_mem y).resolve_left mem)
    exact ⟨a⁻¹, by simp [same]⟩
  -- Suppose the value is new. Let `z` have the same value and be largest among its conjugates.
  by_contra! new
  have ne : O.valuation y ≠ 0 := by simpa using (new 0).symm
  obtain ⟨z, same, largest⟩ :=
    O.exists_mem_fixedIntegralClosure_valuation_smul_le E (H := stabilizer G y) mem (·.2) ne
  -- So no trace of a multiple of `z` is larger than `y`.
  obtain ⟨τ, u, ⟨n, a, a', -, dual⟩, unit, bound⟩ := O.exists_hasDualBases locallyConstant fixed
  have traces (e) : O.valuation (algebraMap _ Ω (τ (e * z))) ≤ O.valuation y :=
    bound _ _ fun g ↦ by simpa using mul_le_mul' (O.valuation_smul_le_one e.2 g) (largest g)
  -- None has the value of `y`, so `u z = ∑ τ (a'ᵢ z) aᵢ` is smaller than `y`, which is absurd.
  have term (i) : O.valuation (algebraMap _ Ω (τ (a' i * z)) * a i) < O.valuation y := by
    grw [map_mul, ← one_smul G (a i).1, O.valuation_smul_le_one (a i).2, mul_one]
    exact (traces _).lt_of_ne (new _)
  have expansion : ∑ i, algebraMap _ Ω (τ (a' i * z)) * a i = u * z := by
    simpa [Algebra.smul_def] using! congr(($(dual z)).1)
  have small : O.valuation (u * z) < O.valuation y :=
    expansion ▸ O.valuation.map_sum_lt ne fun i _ ↦ term i
  simp [unit, same] at small

omit fixed in
variable (E) in
/-- **The inertia field is formally unramified**: its integers have no differentials over `O ∩ E`.
Here `G` is compact, with locally constant orbit maps and the field of invariants `E`. -/
theorem formallyUnramified_inertiaIntegers :
    Algebra.FormallyUnramified (O.comap (algebraMap E Ω)) (O.inertiaIntegers E G) := by
  -- Let `d` be the universal derivation of these integers `R` over `A`. What has value one is a
  -- unit.
  let A := O.comap (algebraMap E Ω)
  let R := O.inertiaIntegers E G
  let d := KaehlerDifferential.D A R
  have dominates : Dominates O R := ⟨fun _ ↦ And.left, fun _ ha unit ↦
    ⟨O.mem_of_valuation_le_one _ (by simp [unit]), (O.inertiaField E G).inv_mem ha.2⟩⟩
  have isUnit {a : R} : O.valuation a = 1 → IsUnit a := dominates.isUnit_of_valuation_eq_one
  refine .of_derivation_eq_zero fun y ↦ show d y = 0 from ?_
  -- The integral closure `B` in the fixed field of the stabiliser `H` of `y` lies in `R`. It has
  -- dual bases up to a unit `u`, so `d` vanishes on it.
  let H := stabilizer G y.1
  obtain ⟨mem : y.1 ∈ O, fixed : y.1 ∈ O.inertiaField E G⟩ := y.2
  obtain ⟨τ, u, dual : τ.HasDualBases u, u_unit : O.valuation u = 1, -⟩ :=
    O.exists_hasDualBases locallyConstant fixed
  have le : O.fixedIntegralClosure E H ≤ R := fun z ⟨integral, invariant⟩ ↦
    ⟨mem_of_isIntegral_comap integral, fun g ↦ invariant ⟨g, fixed g⟩⟩
  let j := Subalgebra.inclusion le
  have kills : ∀ z, d (j z) = 0 := dual.D_apply_eq_zero j (isUnit u_unit)
  -- For some unit `b`, both `b` and `b y` lie in `B`. Differentiate `b y`.
  obtain ⟨b, hb, unit, hby⟩ := O.mem_localAt_fixedIntegralClosure E (H := H) mem Subtype.prop
  have product : d (j ⟨b, hb⟩ * y) = 0 := kills ⟨_, hby⟩
  rwa [d.leibniz, kills, smul_zero, add_zero, (isUnit (a := j ⟨b, hb⟩) unit).smul_eq_zero]
    at product

end ValuationSubring

omit [Algebra.IsAlgebraic E Ω] in
/-- **Derivations in unramified extensions.** Let `Ω / E` be Galois. A derivation of `Ω` that raises
no value on `E` raises no value on the inertia field over `E`. -/
theorem Valuation.derivation_le_of_mem_inertiaField {k Γ : Type*} [CommRing k] [Algebra k Ω]
    [LinearOrderedCommGroupWithZero Γ] [IsGalois E Ω] (v : Valuation Ω Γ) (D : Derivation k Ω Ω)
    (base : ∀ a : E, v (D (algebraMap E Ω a)) ≤ v (algebraMap E Ω a)) {y : Ω}
    (mem : y ∈ v.valuationSubring.inertiaField E) : v (D y) ≤ v y := by
  -- Write `y = c w`, where `c ∈ E` has the value of `y`.
  let O := v.valuationSubring
  have locallyConstant := AlgEquiv.isLocallyConstant_smul (Ω := Ω) E
  obtain ⟨a, same⟩ := O.exists_valuation_eq_of_mem_inertiaField locallyConstant mem
  set c := algebraMap E Ω a
  replace same : v c = v y := v.isEquiv_valuation_valuationSubring.eq_iff.2 same
  let w := y / c
  have eq : c * w = y := mul_div_cancel_of_imp' fun zero ↦ by simpa [zero] using same.symm
  have le : v w ≤ 1 := by simp [w, same, div_self_le_one]
  have fixed : w ∈ O.inertiaField E := div_mem mem (IntermediateField.algebraMap_mem _ a)
  -- The integers of the inertia field, among them `w`, are unramified over `O ∩ E`. So `D` maps
  -- them into `O`.
  have := O.formallyUnramified_inertiaIntegers E locallyConstant
  have integral : v (D w) ≤ 1 :=
    D.map_mem_of_formallyUnramified (O.comap (algebraMap E Ω)) (N := O)
      (O.inertiaIntegers E).val.toRingHom (stable := fun b _ ↦ O.mul_mem _ _ b.2.left)
      (const_mem := fun a ↦ (base a).trans a.2) ⟨w, le, fixed⟩
  calc v (D y) = v (c * D w + w * D c) := by simp [← eq]
    _ ≤ v c := v.map_add_le (by grw [map_mul, integral, mul_one])
        (by grw [map_mul, le, one_mul, base])
    _ = v y := same
