import Definitions.Variety.GeneralType
import Lib.Derivation.Basic
import Lib.Valuation.Polynomial.Basic

/-!
# Function fields through their valuation rings

This file sets up the language in which birational geometry is done inside a field `K`, without
schemes; `K` is usually a finitely generated extension of a field `k` of constants. A point of a
model of `K` is described by a valuation ring `O` *over* `k`, one that contains the constants
(`ValuationSubring.IsOver`), and a prime divisor by a *divisorial* valuation ring: one other than
`K` that contains a field `F` between `k` and `K` over which `K` has transcendence degree at most
one (`FunctionField.IsDivisorial`).

An affine model is a subalgebra of `K`, such as a standard chart of a projective variety (`chart`);
its local ring at the centre of `O` is `localAt`. Top differential forms are described by their
coefficients (`jacobian`, `logJacobian`) against a family of derivations, such as the partial
derivatives for given coordinates (`partials`). The files on valuations, curves and elimination use
these definitions.
-/

/-! ### Valuation rings over a base -/

namespace ValuationSubring

variable {k K : Type*} [CommSemiring k] [Field K] [Algebra k K] {O : ValuationSubring K}

theorem isOver_top : (⊤ : ValuationSubring K).IsOver k := fun _ => mem_top _

theorem IsOver.of_subalgebra_subset {A : Subalgebra k K} (hA : (A : Set K) ⊆ O) : O.IsOver k :=
  fun a => hA (A.algebraMap_mem a)

/-- A valuation ring over `k` as a subalgebra. -/
def IsOver.toSubalgebra (hO : O.IsOver k) : Subalgebra k K := { O with algebraMap_mem' := hO }

/-- The pull-back of `O` along an embedding over `k` contains `k` if and only if `O` does. -/
theorem isOver_comap_iff {F : Type*} [Field F] [Algebra k F] (j : F →ₐ[k] K) :
    (O.comap j.toRingHom).IsOver k ↔ O.IsOver k := by
  simp [IsOver]

/-- A valuation ring over a `k₀`-algebra `k` is a valuation ring over `k₀`. -/
theorem IsOver.of_tower (hO : O.IsOver k) (k₀ : Type*) [CommSemiring k₀] [Algebra k₀ k]
    [Algebra k₀ K] [IsScalarTower k₀ k K] : O.IsOver k₀ := fun a =>
  IsScalarTower.algebraMap_apply k₀ k K a ▸ hO _

/-- A valuation ring over `R` contains the elements that are integral over `R`. -/
theorem IsOver.mem_of_isIntegral {R : Type*} [CommRing R] [Algebra R K] (hO : O.IsOver R) {x : K}
    (hx : IsIntegral R x) : x ∈ O :=
  O.map_mem_of_isIntegral (.id K) hO hx

/-- A valuation ring over `k₀` is a valuation ring over each `k₀`-algebra `k` that is integral over
`k₀`. -/
theorem IsOver.of_isIntegral {k₀ : Type*} [CommRing k₀] [Algebra k₀ K] (hO : O.IsOver k₀)
    (k : Type*) [CommRing k] [Algebra k₀ k] [Algebra k K] [IsScalarTower k₀ k K]
    [Algebra.IsIntegral k₀ k] : O.IsOver k :=
  fun c ↦ hO.mem_of_isIntegral (Algebra.IsIntegral.isIntegral c).algebraMap

/-- A valuation ring over `k` restricts to a valuation ring over `k` of each intermediate field. -/
theorem IsOver.comap (hO : O.IsOver k) (F : Type*) [Field F] [Algebra k F] [Algebra F K]
    [IsScalarTower k F K] : (O.comap (algebraMap F K)).IsOver k :=
  (isOver_comap_iff (IsScalarTower.toAlgHom k F K)).2 hO

/-- A valuation ring is over `k` if its restriction to an intermediate field is. -/
theorem IsOver.of_comap {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    (hO : (O.comap (algebraMap F K)).IsOver k) : O.IsOver k :=
  (isOver_comap_iff (IsScalarTower.toAlgHom k F K)).1 hO

theorem IsOver.valuation_le_one (hO : O.IsOver k) (c : k) : O.valuation (algebraMap k K c) ≤ 1 :=
  O.valuation_le_one ⟨_, hO c⟩

/-- At a valuation ring over a field `k`, the nonzero constants have value one. -/
theorem IsOver.valuation_algebraMap {k : Type*} [Field k] [Algebra k K] (hO : O.IsOver k) {c : k}
    (hc : c ≠ 0) : O.valuation (algebraMap k K c) = 1 :=
  (O.valuation_eq_one_iff _).1 (hc.isUnit.map ((algebraMap k K).codRestrict O hO))

/-- A valuation ring that contains a valuation ring over `k` of a subfield is itself over `k`. -/
theorem IsOver.trans {F : Type*} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K]
    {V : ValuationSubring F} (hV : V.IsOver k) (hO : O.IsOver V) : O.IsOver k :=
  .of_comap (F := F) fun a ↦ hO ⟨_, hV a⟩

/-- An element whose value is at most that of a member of `O` is a member of `O`. -/
theorem mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) (mem : b ∈ O) : a ∈ O :=
  O.mem_of_valuation_le_one a (le.trans (O.valuation_le_one ⟨b, mem⟩))

theorem div_mem_of_valuation_le (O : ValuationSubring K) {a b : K}
    (le : O.valuation a ≤ O.valuation b) : a / b ∈ O := by
  rw [← O.valuation_le_one_iff, map_div₀]
  exact div_le_one_of_le₀ le zero_le

end ValuationSubring

namespace FunctionField

open MvPolynomial

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Divisorial valuation rings and Jacobians -/

/-- A divisorial valuation ring of `K / k` contains `k`. -/
theorem IsDivisorial.isOver {O : ValuationSubring K} (hO : IsDivisorial k O) : O.IsOver k :=
  have ⟨_, constants, _⟩ := hO.exists_curve
  constants.of_tower k

open Classical in
/-- The partial derivative `∂/∂zᵢ` for coordinates `z` on an `R`-algebra, such as a separating
transcendence basis of a field or étale coordinates on a smooth algebra: the derivation that takes
the value `1` on `z i` and vanishes on the other coordinates. These fields are the basis of the
derivations dual to the `dzᵢ`. The value is arbitrary if there is no such derivation, and one of
them if there are several. -/
noncomputable def partials (R : Type*) {A σ : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (z : σ → A) (i : σ) : Derivation R A A :=
  Classical.epsilon fun δ ↦ ∀ j, δ (z j) = if i = j then 1 else 0

/-- The Jacobian determinant `det (D_j u_i)`, of the matrix `Derivation.jacobian`: the coefficient
of `du₁ ∧ ⋯ ∧ duₙ` against the top form dual to `D`. For polynomials and `D = pderiv` it is the
usual Jacobian. -/
noncomputable def jacobian {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {σ : Type*}
    [Fintype σ] [DecidableEq σ] (D : σ → Derivation R A A) (u : σ → A) : A :=
  (Derivation.jacobian D u).det

theorem jacobian_fin_two {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (D : Fin 2 → Derivation R A A) (u : Fin 2 → A) :
    jacobian D u = D 0 (u 0) * D 1 (u 1) - D 1 (u 0) * D 0 (u 1) :=
  Matrix.det_fin_two _

/-- A homomorphism that carries the derivations `D` to the derivations `E` preserves Jacobians. -/
theorem jacobian_hom_comp {R S A B F σ : Type*} [CommRing R] [CommRing S] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra S B] [FunLike F A B] [RingHomClass F A B] [Fintype σ] [DecidableEq σ]
    {φ : F} {D : σ → Derivation R A A} {E : σ → Derivation S B B}
    (map : ∀ i a, E i (φ a) = φ (D i a)) (u : σ → A) : jacobian E (φ ∘ u) = φ (jacobian D u) :=
  (congrArg _ (Matrix.ext fun i j ↦ map j (u i))).trans ((φ : A →+* B).map_det _).symm

section Dual

variable {R A σ : Type*} [CommRing R] [CommRing A] [Algebra R A] [Fintype σ] [DecidableEq σ]
  {D : σ → Derivation R A A} {u : σ → A} (dual : ∀ i j, D i (u j) = if i = j then 1 else 0)
include dual

/-- The Jacobian of a family for derivations that are dual to it is `1`. -/
theorem jacobian_eq_one : jacobian D u = 1 :=
  (congrArg _ (Matrix.ext (by simp [dual, Matrix.one_apply, eq_comm]))).trans Matrix.det_one

/-- If the derivations are dual to `u`, replacing `u i` by `f` gives the Jacobian `D i f`. -/
theorem jacobian_update (i : σ) (f : A) : jacobian D (Function.update u i f) = D i f := by
  have rows : Derivation.jacobian D (Function.update u i f) = .updateRow 1 i (D · f) := by
    ext l j
    by_cases hl : l = i <;> simp [hl, dual, Matrix.one_apply, eq_comm]
  rw [jacobian, rows, ← Matrix.cramer_transpose_apply, Matrix.transpose_one, Matrix.cramer_one]
  rfl

end Dual

/-- The logarithmic Jacobian `det (D_j u_i / u_i)`: the coefficient of `dlog u₁ ∧ ⋯ ∧ dlog uₙ`
against the top form dual to the derivations `D`. It is zero if some `u i` is zero. -/
noncomputable def logJacobian {σ : Type*} [Fintype σ] [DecidableEq σ] (D : σ → Derivation k K K)
    (u : σ → K) : K :=
  (Matrix.of fun i j => D j (u i) / u i).det

theorem logJacobian_eq_jacobian_div_prod {σ : Type*} [Fintype σ] [DecidableEq σ]
    (D : σ → Derivation k K K) (u : σ → K) : logJacobian D u = jacobian D u / ∏ i, u i := by
  simpa [logJacobian, jacobian, div_eq_inv_mul] using
    Matrix.det_mul_column (fun i => (u i)⁻¹) (Derivation.jacobian D u)

/-! ### Local rings and projective models -/

/-- The localisation of a subalgebra `A ⊆ O` at the centre of the valuation ring `O` (the prime of
elements of `A` in the maximal ideal of `O`), as a subalgebra of `K`: the fractions of elements of
`A` whose denominator is a unit of `O`. It is the `Subalgebra.saturation` of `A` by these units. The
definition does not ask that `A ⊆ O`. -/
noncomputable def localAt {R : Type*} [CommRing R] [Algebra R K] (A : Subalgebra R K)
    (O : ValuationSubring K) : Subalgebra R K :=
  (A.saturation (A.toSubmonoid ⊓ MonoidHom.mker O.valuation) inf_le_left).copy
    {x | ∃ s ∈ A, O.valuation s = 1 ∧ s * x ∈ A}
    (Set.ext (by simp [Subalgebra.mem_saturation_iff, and_assoc]))

/-- The coordinate ring `k[x / x_b]` of the standard affine open set `x_b ≠ 0` of the projective
variety with homogeneous coordinates `x`. If `x b = 0`, it is the image of `k`. -/
def chart (k : Type*) [CommRing k] [Algebra k K] {ι : Type*} (x : ι → K) (b : ι) :
    Subalgebra k K :=
  Algebra.adjoin k (Set.range fun i => x i / x b)

/-! ### Domination -/

/-- The valuation ring `O` dominates the subalgebra `R`: `R` is a local subring of `O` whose maximal
ideal lies in that of `O`. -/
structure Dominates {k : Type*} [CommRing k] [Algebra k K] (O : ValuationSubring K)
    (R : Subalgebra k K) : Prop where
  /-- `O` contains `R`. -/
  subset : (R : Set K) ⊆ O
  /-- An element of `R` that is a unit of `O` is a unit of `R`. -/
  inv_mem : ∀ a ∈ R, O.valuation a = 1 → a⁻¹ ∈ R

end FunctionField
