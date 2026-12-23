import Lib.CommAlg.Localization.HomOn
import Lib.Curve.FunctionField
import Lib.Valuation.Congruence

/-!
# Places of a function field

This file gives the rules for computing with orders, residues and values of functions at a place.
Let `K/k` be a field extension and `P` a place of it, that is, a normalised discrete valuation `P.1`
of `K` that is trivial on `k`. The valuation is written multiplicatively: `P.1 f = exp (-P.ord f)`
for `f ≠ 0`, where `P.ord f` is the order of vanishing. So `f` is regular at `P` if `P.1 f ≤ 1`, and
vanishes there if `P.1 f < 1`.

The regular functions form a discrete valuation ring `P.ring`, which determines the place
(`Place.eq_of_ring_le`). A function `f` has the value `a ∈ k` at `P` if `f - a` vanishes there
(`P ∈ fibre k f a`); the value of a polynomial in such functions is that polynomial in the values
(`Place.aeval_mem_fibre`). If `P` has degree one, that is, its residue field is `k`, every regular
function `f` has a value `P.value f`, and evaluation is a `k`-algebra homomorphism on `P.ring`
(`Place.isAlgHomOn_value`). These rules are used in most later files on function fields.
-/

open IntermediateField Module Polynomial WithZero

noncomputable section

/-- The values are discrete: below `exp n` means at most `exp (n - 1)`. -/
theorem WithZero.lt_exp_iff_le_exp_sub_one {a : ℤᵐ⁰} {n : ℤ} : a < exp n ↔ a ≤ exp (n - 1) := by
  rw [← lt_mul_exp_iff_le exp_ne_zero, ← exp_add, sub_add_cancel]

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

variable (k) in
/-- The fibre of `f` above `a`: the places at which `f` has the value `a`, that is, the zeros of
`f - a`. -/
def fibre (f : K) (a : k) : Set (Place k K) := {P | P.1 (f - algebraMap k K a) < 1}

section Fibre

variable {P : Place k K} {f g : K} {a b : k}

theorem mem_fibre : P ∈ fibre k f a ↔ P.1 (f - algebraMap k K a) < 1 := .rfl

/-- If the `z i` have the values `p i` at `P`, then `H(z)` has the value `H(p)`. -/
theorem Place.aeval_mem_fibre {σ : Type*} {z : σ → K} {p : σ → k}
    (hP : ∀ i, P ∈ fibre k (z i) (p i)) (H : MvPolynomial σ k) :
    P ∈ fibre k (MvPolynomial.aeval z H) (MvPolynomial.eval p H) :=
  P.1.map_aeval_sub_eval_lt_one P.algebraMap_mem_ring hP H

variable (hf : P ∈ fibre k f a)
include hf

/-- A function that has a value at `P` is regular at `P`. -/
theorem fibre.valuation_le_one : P.1 f ≤ 1 := by
  simpa using P.1.map_add_le hf.le (P.algebraMap_mem_ring a)

/-- A function that has a nonzero value at `P` is a unit at `P`. -/
theorem fibre.valuation_eq_one (ne : a ≠ 0) : P.1 f = 1 := by
  have unit : P.1 (algebraMap k K a) = 1 := P.2.2 a ne
  simpa using (P.1.map_add_eq_of_lt_right (hf.trans_eq unit.symm)).trans unit

/-- A function that has the value `a` at `P`, other than the constant `a`, is transcendental. -/
theorem fibre.transcendental (ne : f ≠ algebraMap k K a) : Transcendental k f := fun algebraic ↦
  P.1.transcendental_of_ne_one k _ (sub_ne_zero.2 ne) hf.ne
    (algebraic.sub (isAlgebraic_algebraMap a))

/-- The value of a product at a place is the product of the values. -/
theorem mul_mem_fibre (hg : P ∈ fibre k g b) : P ∈ fibre k (f * g) (a * b) := by
  simpa [mem_fibre] using
    P.1.map_mul_sub_mul_lt hf hg (P.algebraMap_mem_ring a) (P.algebraMap_mem_ring b)

/-- If `f` has the value `a` at `P`, then `c f` has the value `c a` there. -/
theorem smul_mem_fibre (c : k) : P ∈ fibre k (c • f) (c * a) := by
  rw [Algebra.smul_def]
  exact mul_mem_fibre (by simp [mem_fibre]) hf

/-- The value of a power at a place is the power of the value. -/
theorem pow_mem_fibre (n : ℕ) : P ∈ fibre k (f ^ n) (a ^ n) := by
  simpa [mem_fibre] using P.1.map_pow_sub_pow_lt hf (P.algebraMap_mem_ring a) n

/-- If `f` has the value `a ≠ 0` at `P`, then `f⁻¹` has the value `a⁻¹` there. -/
theorem inv_mem_fibre (ne : a ≠ 0) : P ∈ fibre k f⁻¹ a⁻¹ := by
  simpa [mem_fibre] using P.1.inversion_estimate (γ := 1) (by simpa)
    (by simpa [P.2.2 a ne] using mem_fibre.1 hf)

end Fibre

namespace Place

variable (P : Place k K)

/-! ### Orders -/

variable {f g : K}

/-- The valuation ring of `P` consists of the functions of valuation at most one. -/
theorem mem_ring_iff : f ∈ P.ring ↔ P.1 f ≤ 1 := Iff.rfl

/-- The maximal ideal of the ring of `P` consists of the functions that vanish at `P`. -/
theorem valuation_ring_lt_one_iff : P.ring.valuation f < 1 ↔ P.1 f < 1 :=
  P.1.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm

/-- The valuation of a nonzero function is the exponential of minus its order. -/
theorem valuation_eq_exp_neg_ord (hf : f ≠ 0) : P.1 f = exp (-P.ord f) :=
  P.1.apply_eq_exp_neg_ord hf

/-- A function of valuation `exp n` has order `-n`. -/
theorem ord_eq_neg_of_valuation_eq_exp {n : ℤ} (hf : P.1 f = exp n) : P.ord f = -n := by
  rw [ord, Valuation.ord, hf, log_exp]

/-- A function of valuation `exp n` is not zero. -/
theorem ne_zero_of_valuation_eq {n : ℤ} (hf : P.1 f = exp n) : f ≠ 0 :=
  P.1.ne_zero_iff.1 (hf.trans_ne exp_ne_zero)

/-- A nonzero function has valuation at most `exp n` if and only if its order is at least `-n`. -/
theorem valuation_le_exp_iff (hf : f ≠ 0) {n : ℤ} : P.1 f ≤ exp n ↔ -n ≤ P.ord f := by
  rw [P.valuation_eq_exp_neg_ord hf, exp_le_exp, neg_le]

/-- A function is regular at `P` if and only if its order is nonnegative. This includes the zero
function, whose order is `0` by convention. -/
theorem valuation_le_one_iff : P.1 f ≤ 1 ↔ 0 ≤ P.ord f := P.1.ord_nonneg_iff.symm

/-- A nonzero function vanishes at `P` if and only if its order is positive. -/
theorem valuation_lt_one_iff (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.ord f := (P.1.ord_pos_iff hf).symm

/-- A function has a pole at `P` if and only if its order is negative. -/
theorem one_lt_valuation_iff : 1 < P.1 f ↔ P.ord f < 0 := by
  simpa only [not_le] using P.valuation_le_one_iff.not

/-- A function of positive order vanishes at `P`. It is not zero, since zero has order `0`. -/
theorem valuation_lt_one_of_ord_pos (pos : 0 < P.ord f) : P.1 f < 1 :=
  (P.valuation_lt_one_iff fun zero ↦ by simp [zero] at pos).2 pos

/-- Multiplication by a nonzero constant does not change the valuation. -/
theorem valuation_smul {a : k} (ha : a ≠ 0) (f : K) : P.1 (a • f) = P.1 f := by
  rw [Algebra.smul_def, map_mul, Valuation.IsTrivialOn.eq_one a ha, one_mul]

/-- Multiplication by a nonzero constant does not change the order. -/
theorem ord_smul {a : k} (ha : a ≠ 0) (f : K) : P.ord (a • f) = P.ord f :=
  P.1.ord_congr (P.valuation_smul ha f)

@[simp] theorem valuation_uniformizer : P.1 P.uniformizer = exp (-1) :=
  (P.2.1 (exp (-1))).choose_spec

@[simp] theorem ord_uniformizer : P.ord P.uniformizer = 1 :=
  P.ord_eq_neg_of_valuation_eq_exp P.valuation_uniformizer

theorem uniformizer_ne_zero : P.uniformizer ≠ 0 := P.ne_zero_of_valuation_eq P.valuation_uniformizer

/-- A uniformiser at `P` is regular at `P`. -/
theorem mem_ring_of_ord_eq_one (hf : P.ord f = 1) : f ∈ P.ring :=
  P.valuation_le_one_iff.2 (by omega)

/-- The chosen uniformiser at `P` is regular at `P`. -/
theorem uniformizer_mem_ring : P.uniformizer ∈ P.ring := P.mem_ring_of_ord_eq_one P.ord_uniformizer

/-- A bound for the valuation of `f * g`, with `g ≠ 0`, is equivalent to the bound for `f` shifted
by the order of `g`. -/
theorem valuation_mul_le_exp_iff (hg : g ≠ 0) {n : ℤ} :
    P.1 (f * g) ≤ exp n ↔ P.1 f ≤ exp (P.ord g + n) := by
  rw [map_mul, P.valuation_eq_exp_neg_ord hg, exp_neg, mul_inv_le_iff₀' exp_pos, exp_add]

/-- An element that is algebraic over `k` has order zero at every place. -/
theorem ord_eq_zero_of_isAlgebraic (hf : IsAlgebraic k f) : P.ord f = 0 := by
  obtain rfl | hf₀ := eq_or_ne f 0
  · simp
  exact (P.1.ord_eq_zero_iff hf₀).2 (by_contra (P.1.transcendental_of_ne_one k f hf₀ · hf))

@[simp] theorem ord_algebraMap (a : k) : P.ord (algebraMap k K a) = 0 :=
  P.ord_eq_zero_of_isAlgebraic (isAlgebraic_algebraMap a)

/-- A function with a zero or a pole is transcendental. -/
theorem transcendental_of_ord_ne_zero (hf : P.ord f ≠ 0) : Transcendental k f :=
  mt P.ord_eq_zero_of_isAlgebraic hf

/-- The chosen uniformiser at a place is nonconstant. -/
theorem transcendental_uniformizer : Transcendental k P.uniformizer :=
  P.transcendental_of_ord_ne_zero (by simp)

/-- A polynomial over `k` in a function that is regular at `P` is regular at `P`. -/
theorem valuation_aeval_le_one (hf : P.1 f ≤ 1) (p : k[X]) : P.1 (aeval f p) ≤ 1 :=
  aeval_algebraMap_apply K (⟨f, hf⟩ : P.ring) p ▸ (aeval (⟨f, hf⟩ : P.ring) p).2

/-- A function of order one has valuation `exp (-1)`. -/
theorem valuation_eq_exp_neg_one_of_ord_eq_one {u : K} (hu : P.ord u = 1) : P.1 u = exp (-1) := by
  rw [P.valuation_eq_exp_neg_ord (Valuation.ne_zero_of_ord_eq_one hu), hu]

/-- A function that vanishes at `P` is zero or has order at least one. -/
theorem valuation_le_exp_neg_one (hf : P.1 f < 1) : P.1 f ≤ exp (-1) :=
  (lt_exp_iff_le_exp_sub_one (n := 0)).1 hf

/-- At a pole of `f`, the valuation of `p(f)` for a nonzero polynomial `p` over `k` is that of
`f ^ deg p`. -/
theorem valuation_aeval_of_one_lt (hf : 1 < P.1 f) {p : k[X]} (hp : p ≠ 0) :
    P.1 (aeval f p) = P.1 f ^ p.natDegree :=
  valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X f hf hp

/-! ### Valuation rings and residue fields -/

instance : P.1.IsNontrivial := ⟨P.uniformizer, by simp, by simp⟩

/-- Some function has a pole at `P`. -/
theorem ring_ne_top : P.ring ≠ ⊤ := P.1.valuationSubring_eq_top_iff.not_left.2 inferInstance

instance : IsDiscreteValuationRing P.ring := P.1.valuationSubring_isDiscreteValuationRing

/-- If the valuation ring of `P` is contained in that of `Q`, then `P = Q`. -/
theorem eq_of_ring_le {P Q : Place k K} (hPQ : P.ring ≤ Q.ring) : P = Q := by
  -- A discrete valuation ring is a maximal proper subring.
  have equiv : P.1.IsEquiv Q.1 := (Valuation.isEquiv_iff_valuationSubring _ _).mpr
    (ValuationSubring.eq_of_le_of_ne_top P.ring hPQ Q.ring_ne_top)
  exact Subtype.ext (equiv.eq_of_ord_eq_one P.ord_uniformizer Q.ord_uniformizer)

/-- A function of order one generates the maximal ideal of the ring of the place. -/
theorem maximalIdeal_eq_span {u : P.ring} (hu : P.ord u = 1) :
    IsLocalRing.maximalIdeal P.ring = Ideal.span {u} :=
  Valuation.IsUniformizer.is_generator (v := P.1) <| by
    simp [Valuation.IsUniformizer.iff, P.valuation_eq_exp_neg_one_of_ord_eq_one hu,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective P.2.1]

/-- A regular function has residue class zero if and only if it vanishes at `P`. -/
theorem residue_eq_zero_iff (f : P.ring) : IsLocalRing.residue P.ring f = 0 ↔ P.1 f < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff]
  exact P.1.mem_maximalIdeal_iff

/-- The residue class of a regular function `f` is the constant `a` if and only if `f` has the value
`a` at `P`. -/
theorem algebraMap_eq_residue_iff (a : k) (f : P.ring) :
    algebraMap k P.ResidueField a = IsLocalRing.residue P.ring f ↔ P ∈ fibre k f.1 a := by
  rw [eq_comm, ← sub_eq_zero]
  exact P.residue_eq_zero_iff (f - algebraMap k P.ring a)

/-- A place has degree one if and only if every function that is regular there has a value. -/
theorem deg_eq_one_iff : P.deg = 1 ↔ ∀ f, P.1 f ≤ 1 → ∃ a, P ∈ fibre k f a := by
  rw [deg, Algebra.finrank_eq_one_iff_bijective_algebraMap, Function.Bijective,
    and_iff_right (algebraMap k P.ResidueField).injective, Function.Surjective,
    IsLocalRing.residue_surjective.forall]
  simp only [algebraMap_eq_residue_iff, Subtype.forall, mem_ring_iff]

/-! ### Values at a place of degree one -/

variable {P} in
/-- If `f` has the value `a` at `P`, then `P.value f = a`. The place may have any degree. -/
theorem _root_.Curve.fibre.value_eq {a : k} (ha : P ∈ fibre k f a) : P.value f = a := by
  -- The function is regular, so the first left inverse reads it in the valuation ring.
  lift f to P.ring using fibre.valuation_le_one ha
  have regular : (IsScalarTower.toAlgHom k P.ring K).toLinearMap.leftInverse f = f :=
    LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 Subtype.val_injective) f
  -- Its residue class is the constant `a`, which the second left inverse reads in `k`.
  have constant : IsScalarTower.toAlgHom k P.ring P.ResidueField f = algebraMap k _ a :=
    ((P.algebraMap_eq_residue_iff a f).2 ha).symm
  simp only [value, LinearMap.comp_apply, regular, AlgHom.toLinearMap_apply, constant]
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.2 (algebraMap k _).injective) a

variable {P} in
/-- A function has at most one value at a place. -/
theorem _root_.Curve.fibre.unique {a b : k} (ha : P ∈ fibre k f a) (hb : P ∈ fibre k f b) : a = b :=
  (fibre.value_eq ha).symm.trans (fibre.value_eq hb)

/-- A function with value `a` at `P` vanishes there exactly when `a = 0`. -/
theorem valuation_lt_one_iff_of_mem_fibre {a : k} (ha : P ∈ fibre k f a) : P.1 f < 1 ↔ a = 0 :=
  ⟨fun hf ↦ by_contra fun ne ↦ hf.ne (fibre.valuation_eq_one ha ne),
    fun zero ↦ by simpa [mem_fibre, zero] using ha⟩

/-- A function that vanishes at `P` has the value zero there. -/
theorem value_eq_zero (hf : P.1 f < 1) : P.value f = 0 :=
  fibre.value_eq (by simpa [mem_fibre])

@[simp] theorem value_algebraMap (a : k) : P.value (algebraMap k K a) = a :=
  fibre.value_eq (by simp [mem_fibre])

@[simp] theorem value_one : P.value 1 = 1 := by simpa using P.value_algebraMap 1

variable (hP : P.deg = 1)
include hP

/-- If `K/k` has a place of degree one, then `k` is algebraically closed in `K`. -/
theorem isIntegrallyClosedIn_of_deg_eq_one : IsIntegrallyClosedIn k K := by
  refine isIntegrallyClosedIn_iff.mpr ⟨(algebraMap k K).injective, fun {f} hf ↦ ?_⟩
  have regular : P.1 f ≤ 1 :=
    P.valuation_le_one_iff.mpr (P.ord_eq_zero_of_isAlgebraic hf.isAlgebraic).ge
  -- So `f` has a value `a`. It is the constant `a`, as it would otherwise be transcendental.
  obtain ⟨a, value⟩ := P.deg_eq_one_iff.mp hP f regular
  exact ⟨a, by_contra fun ne ↦ fibre.transcendental value (Ne.symm ne) hf.isAlgebraic⟩

/-- If `f` is regular at a place `P` of degree one, then it has the value `P.value f` there. -/
theorem mem_fibre_value (hf : P.1 f ≤ 1) : P ∈ fibre k f (P.value f) := by
  obtain ⟨a, ha⟩ := P.deg_eq_one_iff.mp hP f hf
  rwa [fibre.value_eq ha]

/-- At a place of degree one, a regular function has value zero if and only if it vanishes. -/
theorem value_eq_zero_iff (hf : P.1 f ≤ 1) : P.value f = 0 ↔ P.1 f < 1 :=
  (P.valuation_lt_one_iff_of_mem_fibre (P.mem_fibre_value hP hf)).symm

/-- Evaluation at a place of degree one is multiplicative on regular functions. -/
theorem value_mul (hf : P.1 f ≤ 1) (hg : P.1 g ≤ 1) : P.value (f * g) = P.value f * P.value g :=
  fibre.value_eq (mul_mem_fibre (P.mem_fibre_value hP hf) (P.mem_fibre_value hP hg))

/-- Evaluation at a place of degree one, as a function on all of `K`, restricts to a `k`-algebra
homomorphism on the valuation ring. -/
theorem isAlgHomOn_value : IsAlgHomOn k P.value P.ring where
  map_one := P.value_one
  map_add _ _ := map_add ..
  map_mul := P.value_mul hP
  algebraMap_mem := P.algebraMap_mem_ring
  map_algebraMap := P.value_algebraMap

/-- At a place of degree one, the value of a power of a regular function is that power of its
value. -/
theorem value_pow (hf : P.1 f ≤ 1) (n : ℕ) : P.value (f ^ n) = P.value f ^ n :=
  (P.isAlgHomOn_value hP).map_pow hf n

/-- A unit at a place of degree one has a nonzero value there. -/
theorem value_ne_zero (hf : P.1 f = 1) : P.value f ≠ 0 :=
  (P.value_eq_zero_iff hP hf.le).not.2 hf.not_lt

end Place

end Curve
