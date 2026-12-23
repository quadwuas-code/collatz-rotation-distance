import Mathlib

/-!
# Lie algebras with an integral basis

A *Lie lattice* is a Lie algebra structure on `ℤⁿ`, given by its structure constants; `𝔤_R = Rⁿ` is
its extension to a ring `R`. This file has its adjoint representation, Killing form, automorphisms
and rational subalgebras, and its *period points*, whose connected components are hermitian
symmetric domains. Shimura varieties are built on it in `Definitions.Shimura.Pure` and
`Definitions.Shimura.Mixed`; the matrix form gives their data a size.

Reference: Milne, Introduction to Shimura varieties, 2017, Thm 1.21.
-/

open Matrix

/-- Invertible integer matrices act on vectors over a field: cast the entries, and multiply. -/
instance Matrix.intAction {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] :
    DistribMulAction (GL ι ℤ) (ι → K) :=
  .compHom _ (GeneralLinearGroup.map (Int.castRingHom K))

/-- The union of the translates `γ W` of a set `W` of vectors by the elements of a group `Γ` of
integer matrices. -/
def Subgroup.translates {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K] (Γ : Subgroup (GL ι ℤ))
    (W : Set (ι → K)) : Set (ι → K) :=
  {y | ∃ γ ∈ Γ, ∃ x ∈ W, y = γ • x}

namespace Submodule

variable {K ι : Type*} [Field K]

/-- The base change of a subspace `V` of `K ^ ι` to a `K`-algebra `L`: the `L`-span of `V` in
`L ^ ι`. This is `L ⊗[K] V` written in coordinates. -/
def piBaseChange (L : Type*) [CommRing L] [Algebra K L] (V : Submodule K (ι → K)) :
    Submodule L (ι → L) :=
  span L ((algebraMap K L ∘ ·) '' V)

/-- The real span of a rational subspace. -/
noncomputable abbrev realSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℝ (ι → ℝ) :=
  U.piBaseChange ℝ

/-- The complex span of a rational subspace. -/
noncomputable abbrev complexSpan (U : Submodule ℚ (ι → ℚ)) : Submodule ℂ (ι → ℂ) :=
  U.piBaseChange ℂ

end Submodule

noncomputable section

/-- A Lie algebra structure on `ℤⁿ`, given by its structure constants in the standard basis `eᵢ`. It
makes `Rⁿ` a Lie algebra `𝔤_R` for every commutative ring `R`. -/
structure LieLattice (n : ℕ) where
  /-- The matrix of `ad eᵢ`: the entry `c i k j` is the coefficient of `e_k` in `⁅eᵢ, eⱼ⁆`. -/
  c : Fin n → Matrix (Fin n) (Fin n) ℤ
  /-- The bracket is antisymmetric; over `ℤ` this gives `⁅eᵢ, eᵢ⁆ = 0`. -/
  alt : ∀ i j k, c i k j = - c j k i
  /-- The Jacobi identity `[ad eᵢ, ad eⱼ] = ad [eᵢ, eⱼ]`. -/
  jac : ∀ i j, c i * c j - c j * c i = ∑ k, c i k j • c k

namespace LieLattice

variable {n : ℕ} (L : LieLattice n)

/-- The adjoint representation of `𝔤_R`, for any commutative ring `R`: the linear map that sends
`x = ∑ xᵢ eᵢ` to the matrix `∑ xᵢ ad eᵢ` of `ad x`. So `L.ad R x *ᵥ y` is the bracket `⁅x, y⁆`. -/
def ad (R : Type) [CommRing R] : (Fin n → R) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  Fintype.linearCombination R fun i ↦ (L.c i).map (↑)

/-- The Gram matrix of the Killing form `B(x, x') = tr (ad x ad x')`, with entries in `R`. -/
def killing (R : Type) [CommRing R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => (((L.c i * L.c j).trace : ℤ) : R)

/-- The matrix `θ_y = 1 + 2 (ad y)²`. For a period point `y` it is the Cartan involution of `𝔤_ℝ` at
`y`, namely `exp (π ad y)`: it is `1` on `𝔨_y = ker (ad y)` and `-1` on `𝔭_y = [y, 𝔤_ℝ]`. For other
`y` it need not be an involution. -/
def cartanInvolution (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (2 : ℝ) • L.ad ℝ y ^ 2

/-- The Gram matrix of the Hodge form `-B(x, θ_y x')` at `y`, where `B` is the Killing form. At a
period point it is positive definite and defines the Hodge norm on `𝔤_ℝ`. -/
def hodgeForm (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  -(L.killing ℝ * L.cartanInvolution y)

/-- The period points: the `y ∈ 𝔤_ℝ` such that `(ad y)³ = - ad y` (that is, `ad y` is
diagonalisable over `ℂ` with eigenvalues among `0, ± i`) and the Hodge form of `y` is positive
definite. The eigenspaces form a Hodge structure of weight zero on `𝔤_ℚ`, of type
`(-1, 1), (0, 0), (1, -1)`, polarised by `-B`. If there is a period point, `𝔤_ℚ` is semisimple.
Compact factors of `𝔤_ℝ` are allowed, and `y` is zero in them; if `𝔤_ℝ` is compact semisimple or
zero, the only period point is `0`. -/
def periodPoints : Set (Fin n → ℝ) :=
  {y | L.ad ℝ y ^ 3 = - L.ad ℝ y ∧ (L.hodgeForm y).PosDef}

/-- The matrix `α` is a homomorphism of Lie algebras from `L` to `L'`, both extended to the ring
`R`. -/
def IsHom {n n' : ℕ} (L : LieLattice n) (L' : LieLattice n') {R : Type} [CommRing R]
    (α : Matrix (Fin n') (Fin n) R) : Prop :=
  ∀ x, α * L.ad R x = L'.ad R (α *ᵥ x) * α

/-- The matrix `g` is an endomorphism of the Lie algebra `𝔤_R`. -/
abbrev IsEndomorphism {R : Type} [CommRing R] (g : Matrix (Fin n) (Fin n) R) : Prop := L.IsHom L g

/-- A composite of homomorphisms of Lie algebras is a homomorphism. -/
theorem IsHom.mul {L : LieLattice n} {m k : ℕ} {L' : LieLattice m} {L'' : LieLattice k}
    {R : Type} [CommRing R] {ρ : Matrix (Fin k) (Fin m) R} {φ : Matrix (Fin m) (Fin n) R}
    (hρ : L'.IsHom L'' ρ) (hφ : L.IsHom L' φ) : L.IsHom L'' (ρ * φ) := fun x => by
  rw [Matrix.mul_assoc, hφ, ← Matrix.mul_assoc, hρ, Matrix.mul_assoc, mulVec_mulVec]

/-- The inverse of an invertible homomorphism of Lie algebras is a homomorphism. -/
theorem IsHom.of_mul_eq_one {L : LieLattice n} {R : Type} [CommRing R] {L' : LieLattice n}
    {g g' : Matrix (Fin n) (Fin n) R} (hg : L.IsHom L' g) (inv : g * g' = 1) : L'.IsHom L g' :=
  fun x => by
    -- Multiply the equation for `g' x` by `g'` on both sides.
    simpa [inv, mul_assoc, ← mul_assoc g' g, mul_eq_one_comm.1 inv] using
      congr(g' * $(hg (g' *ᵥ x)) * g').symm

/-- The group of automorphisms of the Lie algebra `𝔤_R`, as a subgroup of `GL n R`. -/
def autGroup (R : Type) [CommRing R] : Subgroup (GL (Fin n) R) where
  carrier := {g | L.IsEndomorphism g.1}
  mul_mem' hg hh := IsHom.mul hg hh
  one_mem' x := by simp
  inv_mem' {g} hg := IsHom.of_mul_eq_one hg g.mul_inv

/-- The rational subspace `U` is a Lie subalgebra of `𝔤_ℚ`: it is closed under the bracket. -/
def IsRationalSubalgebra (U : Submodule ℚ (Fin n → ℚ)) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, L.ad ℚ x *ᵥ y ∈ U

/-- The Lie lattice has size at most `g`: its rank and the absolute values of its structure
constants are at most `g`. -/
structure SizeLE (g : ℕ) : Prop where
  /-- The rank is at most `g`. -/
  dim_le : n ≤ g
  /-- The structure constants are at most `g` in absolute value. -/
  natAbs_le : ∀ i j k, (L.c i j k).natAbs ≤ g

end LieLattice
