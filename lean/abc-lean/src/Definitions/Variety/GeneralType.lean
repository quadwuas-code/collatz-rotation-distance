import Mathlib

/-!
# Pluricanonical forms and general type

General type is a birational notion, so it is defined here for a function field `K / k`, without
choosing a model. If `K` has transcendence degree `n`, a rational `m`-canonical form is an element
of `(⋀ⁿ Ω[K⁄k])^⊗m`. On a smooth projective model `X` in characteristic zero, the forms that are
regular at every prime divisor on every model are the sections of `m K_X`. The variety is of general
type if for some `m` the ratios of these sections have transcendence degree `n`, that is, if its
Kodaira dimension equals its dimension. The notions are meant for characteristic zero.

Reference: Iitaka, Algebraic Geometry, 1982, ch. 10; Zariski, Samuel, Commutative Algebra II,
VI §14.
-/

/-- `O` is a valuation ring over `k`: it contains the image of the ring of constants `k`. -/
abbrev ValuationSubring.IsOver {K : Type*} [Field K] (O : ValuationSubring K) (k : Type*)
    [CommSemiring k] [Algebra k K] : Prop :=
  ∀ a : k, algebraMap k K a ∈ O

namespace FunctionField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n m : ℕ}

variable (k) in
/-- `O` is a divisorial valuation ring of `K / k`: a place of a curve `K / F`, for some field `F`
between `k` and `K`. For `K` finitely generated these are the prime divisors of `K / k`, the local
rings of the prime divisors on the normal models of `K`; they contain `k` and are discrete. An
algebraic extension has none. If `K` is not finitely generated, `O` need not be discrete. -/
structure IsDivisorial (O : ValuationSubring K) : Prop where
  /-- The valuation is not trivial. -/
  ne_top : O ≠ ⊤
  /-- The ring contains a field `F` over which `K` has transcendence degree at most one. -/
  exists_curve : ∃ F : IntermediateField k K, O.IsOver F ∧ Algebra.trdeg F K ≤ 1

variable (k) in
/-- The differential form `dz₁ ∧ ⋯ ∧ dzₙ` of `K` over `k`. It has top degree if `n` is the
transcendence degree. In characteristic zero it is zero if and only if the `zᵢ` are algebraically
dependent. -/
noncomputable def topWedge (z : Fin n → K) : ⋀[K]^n Ω[K⁄k] :=
  exteriorPower.ιMulti K n fun i ↦ KaehlerDifferential.D k K (z i)

variable (k) in
/-- The `n`-form `ω` is regular on `R`, meant to be a subring of `K` such as a local ring of a
smooth model: it is a finite sum of forms `a df₁ ∧ ⋯ ∧ dfₙ` with `a` and the `fᵢ` in `R`. For tensor
powers of forms see `IsRegularOn`. -/
def RegularOn (R : Set K) (ω : ⋀[K]^n Ω[K⁄k]) : Prop :=
  ∃ (t : ℕ) (a : Fin t → K) (f : Fin t → Fin n → K), (∀ j, a j ∈ R ∧ ∀ i, f j i ∈ R) ∧
    ω = ∑ j, a j • topWedge k (f j)

variable (k K n m) in
/-- The `m`-th tensor power of the `n`-forms of `K` over `k`. If `n` is the transcendence degree,
these are the rational `m`-canonical forms, a line over `K` in characteristic zero. -/
abbrev PluriForm : Type _ := TensorPower K m (⋀[K]^n Ω[K⁄k])

/-- The form `ω` is regular on `S`, meant to be a divisorial valuation ring: it is a finite sum of
terms `c · η₁ ⊗ ⋯ ⊗ ηₘ`, where `c ∈ S` and each `ηₑ` is the wedge of the differentials of `n`
elements of `S`. At a prime divisor in characteristic zero this says that `ω` has no pole. -/
def IsRegularOn (S : Set K) (ω : PluriForm k K n m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin n → K), (∀ a, c a ∈ S) ∧
    (∀ a e i, z a e i ∈ S) ∧
      ω = ∑ a, c a • (PiTensorProduct.tprod K fun e ↦ topWedge k (z a e) : PluriForm k K n m)

variable (k K) in
/-- `K` is the function field of a variety **of general type** over `k`: it is finitely generated,
and there are a transcendence basis `z₁, …, zₙ` and a nonzero `m`-canonical form `ω` such that
`ω, z₁ ω, …, zₙ ω` are regular at every prime divisor. So the `m`-canonical map of a smooth
projective model is generically finite onto its image. A curve is of general type if and only if
its genus is at least two, and a finite extension of `k`, a point, is of general type. The value
`m = 0` occurs only for a point, since a function without poles is constant. The field `k` need
not be algebraically closed in `K`. -/
def IsGeneralType : Prop :=
  Algebra.EssFiniteType k K ∧ ∃ (n m : ℕ) (z : Fin n → K) (ω : PluriForm k K n m),
    IsTranscendenceBasis k z ∧ ω ≠ 0 ∧ ∀ O : ValuationSubring K, IsDivisorial k O →
      IsRegularOn O ω ∧ ∀ i, IsRegularOn O (z i • ω)

/-- Regularity of a pluricanonical form, read on its coefficient. When `D` are the derivations
`∂/∂zᵢ` for a transcendence basis `z` (the users require `Dᵢ zⱼ = δᵢⱼ`; for other `D` the
definition still makes sense but means something else), the form `g (dz₁ ∧ ⋯ ∧ dzₙ)^m` is regular
at each discrete valuation ring `O` over `k`: it equals `a (du₁ ∧ ⋯ ∧ duₙ)^m` with `a` and the `uⱼ`
in `O`. For `K` finitely generated of characteristic zero this is the same as `IsRegularOn` at
every prime divisor, since every such ring has a centre on a smooth projective model. -/
def IsRegularCoefficient (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → O.IsOver k →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j ↦ D i (u j)).det ^ m

end FunctionField
