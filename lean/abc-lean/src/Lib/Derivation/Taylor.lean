import Lib.Derivation.Basic

/-!
# Taylor series along commuting derivations

This file constructs the Taylor expansion in a commutative `K`-algebra `R` along finitely many
commuting derivations `D j`. A point is a `K`-algebra homomorphism `ev : R → E` to a `ℚ`-algebra,
and `D^α` is the operator that applies each `D j` exactly `α j` times (`multiIterate`). The Taylor
series of `r` at `ev` is `∑ ev (D^α r) X^α / α!` (`taylor`).

The main result is that this is a homomorphism from `R` to power series over `E`
(`IsCommuting.taylorHom`). It turns `D j` into `∂/∂X_j`, and multiplicativity follows from
this and Leibniz's rule by induction on the exponent. A single derivation gives a series in one
variable (`taylorSeries`). Taylor series measure orders of vanishing in
`Lib.Automorphic.Holomorphic.VanishingIdeal`, and give the flows of vector fields in
`Lib.Derivation.ComplexFlow`. The first section defines the lifts of vector fields
`∑ c j • D j` (`lifts`), and iterated derivatives along derivations that need not commute (`jets`).
-/

open scoped Nat

namespace Derivation

/-! ### Iterated derivatives -/

section Jets

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- The derivations of the family `δ` commute with each other. -/
def IsCommuting (δ : ι → Derivation R A A) : Prop := ∀ i j a, δ i (δ j a) = δ j (δ i a)

section Lifts

variable {L : Type*} [CommRing L] [Algebra R L] [Fintype ι]

/-- The derivations `D` of `L` that lift a vector field `∑ c i • δ i` along `π : A → L`: they obey
the chain rule `D (π a) = ∑ c i * π (δ i a)`. For example, let `π` restrict functions on `ℂ^ι` to a
curve, and let the `δ i` be the partial derivatives. Then the derivative along the curve lifts its
velocity `c`. -/
def lifts (δ : ι → Derivation R A A) (π : A →ₐ[R] L) : Submodule L (Derivation R L L) where
  carrier := {D | ∃ c : ι → L, ∀ a, D (π a) = ∑ i, c i * π (δ i a)}
  add_mem' := fun ⟨c, hc⟩ ⟨c', hc'⟩ ↦ ⟨c + c', by simp [hc, hc', add_mul, Finset.sum_add_distrib]⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' f D := fun ⟨c, hc⟩ ↦ ⟨f • c, by simp [hc, Finset.mul_sum, mul_assoc]⟩

/-- If the derivations `δ i` commute, then the bracket of two lifts of vector fields `∑ c i • δ i`
is such a lift. -/
theorem lie_mem_lifts {δ : ι → Derivation R A A} (comm : IsCommuting δ) {π : A →ₐ[R] L}
    {D D'} (hD : D ∈ lifts δ π) (hD' : D' ∈ lifts δ π) : ⁅D, D'⁆ ∈ lifts δ π := by
  -- The bracket has the coefficients `D c' - D' c`, as the second derivatives cancel.
  obtain ⟨c, hc⟩ := hD
  obtain ⟨c', hc'⟩ := hD'
  refine ⟨D ∘ c' - D' ∘ c, fun a => ?_⟩
  have symmetric : ∑ i, c' i * D (π (δ i a)) = ∑ i, c i * D' (π (δ i a)) := by
    simp only [hc, hc', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [comm _ _ a, mul_left_comm]
  simp [commutator_apply, hc a, hc' a, Finset.sum_add_distrib, symmetric, mul_sub, mul_comm]

end Lifts

/-- `IsJet δ S m a` says that `a` is obtained from a member of `S` by applying at most `m` of the
derivations `δ j`, repetitions allowed. -/
inductive IsJet (δ : ι → Derivation R A A) (S : Set A) : ℕ → A → Prop
  /-- A member of `S` is a jet of every order. -/
  | base {a} (m) : a ∈ S → IsJet δ S m a
  /-- A derivative of a jet of order `m` is a jet of order `m + 1`. -/
  | deriv {m a} (j) : IsJet δ S m a → IsJet δ S (m + 1) (δ j a)

/-- The jets of order `m` of `S`: the iterated derivatives of order at most `m` of its members under
the derivations `δ j`. For one derivation and `S = {a}` these are `a, δ a, …, δᵐ a`. -/
abbrev jets (δ : ι → Derivation R A A) (S : Set A) (m : ℕ) : Set A := {a | IsJet δ S m a}

variable {δ : ι → Derivation R A A} {S : Set A}

@[simp] theorem jets_zero : jets δ S 0 = S := Set.ext fun _ ↦ ⟨fun (.base _ ha) ↦ ha, .base 0⟩

/-- A jet of order `m + 1` is a member of `S` or a derivative of a jet of order `m`. -/
theorem jets_succ (m : ℕ) : jets δ S (m + 1) = S ∪ ⋃ j, δ j '' jets δ S m := by
  refine subset_antisymm ?_ (Set.union_subset (fun _ ↦ .base _) (by simpa using fun j _ ↦ .deriv j))
  rintro _ (⟨-, ha⟩ | ⟨j, ha⟩)
  · exact .inl ha
  · exact .inr (Set.mem_iUnion.2 ⟨j, _, ha, rfl⟩)

theorem monotone_jets : Monotone (jets δ S) := monotone_nat_of_le_succ fun m a ha ↦ by
  induction ha with
  | base m ha => exact .base _ ha
  | deriv j _ ih => exact ih.deriv j

/-- For `n` derivations an element has at most `(n + 1) ^ m` jets of order `m`. -/
theorem encard_jets_le [Fintype ι] (a : A) (m : ℕ) :
    (jets δ {a} m).encard ≤ ↑((Fintype.card ι + 1) ^ m : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    grw [jets_succ, Set.encard_union_le, Set.encard_iUnion_le_of_fintype, Set.encard_image_le, ih]
    simp [pow_succ', add_mul, add_comm, add_le_add_left, one_le_pow₀]

/-- A map that commutes with the derivations carries the jets of `a` onto the jets of its image. -/
theorem jets_singleton_map {R' B : Type*} [CommRing R'] [CommRing B] [Algebra R' B]
    {δ' : ι → Derivation R' B B} (f : A → B) (commutes : ∀ j a, δ' j (f a) = f (δ j a)) (a : A)
    (m : ℕ) : jets δ' {f a} m = f '' jets δ {a} m := by
  induction m <;> simp [jets_succ, Set.image_insert_eq, Set.image_iUnion, Set.image_image, *]

end Jets

variable {K R ι : Type*} [CommRing K] [CommRing R] [Algebra K R]
  (D : ι → Derivation K R R)

/-- The differential operator `D^α` of the multi-index `α`, which applies each `D j` exactly `α j`
times. The factors are composed in an arbitrarily chosen order, which does not matter if the `D j`
commute. -/
noncomputable def multiIterate (α : ι →₀ ℕ) : Module.End K R :=
  (α.toMultiset.toList.map fun j ↦ (D j : Module.End K R)).prod

@[simp]
theorem multiIterate_zero : multiIterate D 0 = 1 := by
  simp [multiIterate]

variable {D} in
/-- For commuting derivations, raising the entry `α j` by one composes `D^α` with `D j`. -/
theorem IsCommuting.multiIterate_add_single (hD : IsCommuting D) (α : ι →₀ ℕ) (j : ι) (r : R) :
    multiIterate D (α + Finsupp.single j 1) r = multiIterate D α (D j r) := by
  -- Commuting factors may be reordered so that the new one acts first.
  have perm : (α + Finsupp.single j 1).toMultiset.toList.Perm (α.toMultiset.toList ++ [j]) := by
    simp [← Multiset.coe_eq_coe, ← Multiset.coe_add]
  rw [multiIterate, (perm.map _).prod_eq' <|
    List.pairwise_map.2 (List.pairwise_of_forall fun i l ↦ LinearMap.ext (hD i l))]
  simp [multiIterate]

/-! ### The Taylor series -/

variable [Fintype ι] {E : Type*} [CommRing E] [Algebra K E] [Algebra ℚ E] (ev : R →ₐ[K] E)

/-- The Taylor series `∑ ev (D^α r) X^α / α!` of `r` at the point `ev`, as a linear map in `r`. If
the `D j` do not commute, it depends on the order chosen in `multiIterate`. -/
noncomputable def taylor : R →ₗ[K] MvPowerSeries ι E :=
  .pi fun α ↦ (∏ j, ((α j)! : ℚ))⁻¹ • ev.toLinearMap ∘ₗ multiIterate D α

theorem coeff_taylor (r : R) (α : ι →₀ ℕ) :
    (taylor D ev r).coeff α = (∏ j, ((α j)! : ℚ))⁻¹ • ev (multiIterate D α r) := rfl

/-- The Taylor coefficients times `α!` are the values of the derivatives. -/
theorem factorial_smul_coeff_taylor (r : R) (α : ι →₀ ℕ) :
    (∏ j, (α j)!) • (taylor D ev r).coeff α = ev (multiIterate D α r) := by
  rw [coeff_taylor, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_prod, smul_inv_smul₀ (by positivity)]

variable {D} in
/-- An additive map that commutes with the derivations commutes with taking Taylor coefficients. -/
theorem map_coeff_taylor {K' R' F : Type*} [CommRing K'] [CommRing R'] [Algebra K' R'] [Algebra ℚ R]
    [Algebra ℚ R'] [FunLike F R R'] [AddMonoidHomClass F R R'] {D' : ι → Derivation K' R' R'}
    (f : F) (comm : ∀ j a, f (D j a) = D' j (f a)) (r : R) (α : ι →₀ ℕ) :
    f ((taylor D (.id K R) r).coeff α) = (taylor D' (.id K' R') (f r)).coeff α := by
  have iterate : f (multiIterate D α r) = multiIterate D' α (f r) := by
    unfold multiIterate
    induction α.toMultiset.toList <;> simp [*]
  simp [coeff_taylor, map_rat_smul, iterate]

theorem constantCoeff_taylor (r : R) : MvPowerSeries.constantCoeff (taylor D ev r) = ev r := by
  simp [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_taylor]

/-! ### Raising a multi-index by one -/

variable {D}

/-- On the numbers `α! * coeff α G` the derivative `∂/∂X_j` acts as the shift of `α j` by one. -/
theorem _root_.MvPowerSeries.factorial_smul_coeff_pderiv (G : MvPowerSeries ι R) (α : ι →₀ ℕ)
    (j : ι) : (∏ i, (α i)!) • (G.pderiv j).coeff α =
      (∏ i, ((α + .single j 1 : ι →₀ ℕ) i)!) • G.coeff (α + .single j 1) := by
  classical
  have factorial (i) :
      ((α + .single j 1 : ι →₀ ℕ) i)! = (α i)! * if i = j then α i + 1 else 1 := by
    by_cases hij : i = j <;> simp [hij, Nat.factorial_succ, mul_comm]
  simp only [factorial, Finset.prod_mul_distrib, Fintype.prod_ite_eq', mul_smul]
  simp [G.coeff_pderiv, mul_comm]

/-- Every multi-index is reached from `0` by raising one entry at a time. -/
theorem _root_.Finsupp.induction_add_single_one {σ : Type*} {motive : (σ →₀ ℕ) → Prop}
    (zero : motive 0) (add_single : ∀ α j, motive α → motive (α + Finsupp.single j 1))
    (α : σ →₀ ℕ) : motive α := by
  classical
  obtain ⟨s, rfl⟩ := Multiset.toFinsupp.surjective α
  induction s using Multiset.induction_on with
  | empty => simpa
  | cons j s ih => simpa [← Multiset.singleton_add, add_comm] using add_single _ j ih

/-! ### The Taylor homomorphism -/

/-- For commuting derivations, the derivative `∂/∂X_j` of the Taylor series of `r` is the Taylor
series of `D j r`. -/
theorem IsCommuting.pderiv_taylor (hD : IsCommuting D) (j : ι) (r : R) :
    MvPowerSeries.pderiv j (taylor D ev r) = taylor D ev (D j r) := by
  -- Compare the coefficients times `α!`.
  have := HasUniqueDiv.of_module_rat E
  ext α
  apply nsmul_right_injective (show ∏ i, (α i)! ≠ 0 by positivity)
  simp only [MvPowerSeries.factorial_smul_coeff_pderiv, factorial_smul_coeff_taylor,
    hD.multiIterate_add_single]

/-- For commuting derivations, the Taylor series of a product is the product of the Taylor
series. -/
theorem IsCommuting.taylor_mul (hD : IsCommuting D) (r s : R) :
    taylor D ev (r * s) = taylor D ev r * taylor D ev s := by
  -- Induct on the exponent, for all `r` and `s` at once: both sides obey the Leibniz rule.
  have := HasUniqueDiv.of_module_rat E
  ext α
  induction α using Finsupp.induction_add_single_one generalizing r s with
  | zero => simp [constantCoeff_taylor]
  | add_single α j ih =>
    -- Up to a factorial these are the coefficients at `α` of the derivatives.
    apply nsmul_right_injective (show ∏ i, ((α + .single j 1 : ι →₀ ℕ) i)! ≠ 0 by positivity)
    simp only [← MvPowerSeries.factorial_smul_coeff_pderiv, hD.pderiv_taylor, leibniz, smul_eq_mul,
      map_add, ih]

/-- An element killed by all `D j` has a constant Taylor series. -/
theorem IsCommuting.taylor_eq_C (hD : IsCommuting D) {r : R} (constant : ∀ j, D j r = 0) :
    taylor D ev r = .C (ev r) := by
  have := HasUniqueDiv.of_module_rat E
  refine MvPowerSeries.pderiv.ext (fun j => ?_) ?_
  · simp [hD.pderiv_taylor, constant]
  · simp [constantCoeff_taylor]

/-- A coordinate `t` dual to `D j` has the Taylor series `ev t + X j`. -/
theorem IsCommuting.taylor_eq_C_add_X [DecidableEq ι] (hD : IsCommuting D) {t : R} {j : ι}
    (dual : ∀ k, D k t = if k = j then 1 else 0) : taylor D ev t = .C (ev t) + .X j := by
  -- The two series have the same partial derivatives and the same constant term.
  have := HasUniqueDiv.of_module_rat E
  refine MvPowerSeries.pderiv.ext (fun k ↦ ?_) (by simp [constantCoeff_taylor])
  by_cases eq : k = j <;>
    simp [hD.pderiv_taylor, dual, eq, hD.taylor_eq_C ev (r := 1) (by simp), MvPowerSeries.pderiv_X]

/-- **The Taylor homomorphism** `r ↦ ∑ ev (D^α r) X^α / α!` at the point `ev`, for commuting
derivations. -/
noncomputable def IsCommuting.taylorHom (hD : IsCommuting D) : R →ₐ[K] MvPowerSeries ι E :=
  .ofLinearMap (taylor D ev) (by simp [hD.taylor_eq_C ev (r := 1) (by simp)]) (hD.taylor_mul ev)

@[simp]
theorem IsCommuting.taylorHom_apply (hD : IsCommuting D) (r : R) :
    hD.taylorHom ev r = taylor D ev r := rfl

/-! ### One derivation -/

section One

variable {E : Type*} [Field E] [CharZero E] [Algebra K E] (δ : Derivation K R R) (ψ : R →ₐ[K] E)

/-- A single derivation commutes with itself. -/
theorem isCommuting_const : IsCommuting fun _ : Unit ↦ δ := fun _ _ _ ↦ rfl

/-- The Taylor series `∑ ψ (δⁿ r) Xⁿ / n!` of `r` along a single derivation `δ`, at a point `ψ` with
values in a field of characteristic zero. It is a homomorphism of algebras in `r`. -/
noncomputable def taylorSeries : R →ₐ[K] PowerSeries E := δ.isCommuting_const.taylorHom ψ

theorem coeff_taylorSeries (n : ℕ) (r : R) : (δ.taylorSeries ψ r).coeff n = ψ (δ^[n] r) / n ! := by
  refine (coeff_taylor (fun _ : Unit ↦ δ) ψ r (.single () n)).trans ?_
  simp [multiIterate, pow_apply_eq_iterate, Rat.smul_def, inv_mul_eq_div]

@[simp]
theorem constantCoeff_taylorSeries (r : R) : (δ.taylorSeries ψ r).constantCoeff = ψ r := by
  simpa using δ.coeff_taylorSeries ψ 0 r

/-- The derivative of the Taylor series of `r` is the Taylor series of `δ r`. -/
theorem derivative_taylorSeries (r : R) :
    (δ.taylorSeries ψ r).derivative = δ.taylorSeries ψ (δ r) :=
  -- The derivative is the partial derivative in the only variable.
  δ.isCommuting_const.pderiv_taylor ψ () r

end One

end Derivation
