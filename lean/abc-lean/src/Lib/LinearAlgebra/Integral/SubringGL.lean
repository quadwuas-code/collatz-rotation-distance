import Lib.LinearAlgebra.Determinant.Bounds

/-!
# Invertible matrices over a subring

This file shows when the inverse of a matrix has its entries in a given subring, and defines `GL(R)`
as a subgroup of `GL(A)` for a subring `R` of a commutative ring `A`. By the Cayley–Hamilton
theorem, the inverse of a matrix is a polynomial in the matrix
(`Matrix.GeneralLinearGroup.inv_mem_adjoin`), so block triangular matrices form groups
(`Matrix.GeneralLinearGroup.netSubgroup`). The matrices `g` such that `g` and `g⁻¹` have entries
in `R` form the subgroup `Subring.generalLinear`, which is the image of `GL(R)`
(`Subring.mem_generalLinear_iff_exists_map`). More generally, `g` is *integral up to* `p ^ N` if
`p ^ N g` and `p ^ N g⁻¹` have entries in the given ring
(`Matrix.GeneralLinearGroup.IsIntegralUpToPow`).

These notions describe the integral points of `p`-adic matrix groups in `Lib.Chevalley.Building`
and `Lib.Chevalley.Torus`, and their bounded subsets in `Lib.Padic.Display`.
-/

open Matrix

section

variable {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι] {R : Subring A}
  {g : GL ι A}

namespace Matrix

/-! ### Inverses of matrices -/

/-- A matrix is invertible if its image under a local ring homomorphism is. -/
theorem isUnit_of_map (f : B →+* A) [IsLocalHom f] {M : Matrix ι ι B}
    (unit : IsUnit (M.map f)) : IsUnit M := by
  rwa [isUnit_iff_isUnit_det, ← isUnit_map_iff f, f.map_det, ← isUnit_iff_isUnit_det]

/-- Let the invertible matrix `g` have entries in the image of `f : B → A`. If every preimage of its
determinant is a unit, then `g` is the image of an invertible matrix over `B`. -/
theorem GeneralLinearGroup.exists_map_eq_of_isUnit_det {f : B →+* A}
    (mem : ∀ i j, g i j ∈ Set.range f) (unit : ∀ d, f d = g.1.det → IsUnit d) :
    ∃ g₀ : GL ι B, g₀.map f = g := by
  choose M eq using mem
  have image : f.mapMatrix (of M) = g.1 := Matrix.ext eq
  exact ⟨.mk'' (of M) (unit _ (by rw [f.map_det, image])), Units.ext image⟩

/-- An invertible matrix with entries in the image of a local ring homomorphism `f : B → A`, such as
the inclusion of a subfield, is the image of an invertible matrix over `B`. -/
theorem GeneralLinearGroup.exists_map_eq_of_forall_mem_range (f : B →+* A)
    [IsLocalHom f] (hg : ∀ i j, g i j ∈ Set.range f) : ∃ g₀ : GL ι B, g₀.map f = g :=
  g.exists_map_eq_of_isUnit_det hg fun d eq ↦ .of_map f d (eq.symm.subst (isUnits_det_units g))

/-- A homomorphism of fields commutes with the inversion of matrices. -/
theorem map_nonsing_inv {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (M : Matrix ι ι K) : M⁻¹.map f = (M.map f)⁻¹ := by
  rw [inv_def, inv_def, ← f.mapMatrix_apply M, ← f.map_det, ← f.map_adjugate]
  ext i j
  simp

/-- A matrix `M` over a domain with `Mᵀ E M = E`, where `det E ≠ 0`, is invertible over that
domain. -/
theorem isUnit_of_transpose_mul_mul_eq [IsDomain A] {E M : Matrix ι ι A}
    (det_ne : E.det ≠ 0) (invariant : Mᵀ * E * M = E) : IsUnit M := by
  have det_eq : M.det * E.det * M.det = E.det := by simpa using congrArg det invariant
  have det_mul_self : M.det * M.det = 1 := mul_right_cancel₀ det_ne (by linear_combination det_eq)
  exact (isUnit_iff_isUnit_det M).2 (.of_mul_eq_one _ det_mul_self)

/-- Let a space `W` of matrices be stable under left multiplication by `X`. If it contains `X z`, it
contains `det X • z`. -/
theorem det_smul_mem {W : Submodule A (Matrix ι ι A)} {X z : Matrix ι ι A}
    (keeps : ∀ w ∈ W, X * w ∈ W) (mem : X * z ∈ W) : X.det • z ∈ W := by
  -- By Cayley–Hamilton the adjugate of `X` is a polynomial in `X`.
  have cayleyHamilton : X.charpoly.divX.aeval X * X = -X.charpoly.coeff 0 • 1 := by
    simpa [Algebra.algebraMap_eq_smul_one, Matrix.aeval_self_charpoly, add_eq_zero_iff_eq_neg] using
      congr(Polynomial.aeval X $(X.charpoly.divX_mul_X_add))
  have multiple := Polynomial.aeval_apply_smul_mem_of_le_comap' mem X.charpoly.divX X keeps
  rw [smul_eq_mul, ← mul_assoc, cayleyHamilton, smul_one_mul, neg_smul, neg_mem_iff] at multiple
  rw [X.det_eq_sign_charpoly_coeff, mul_smul]
  exact W.smul_mem _ multiple

/-- The inverse of an invertible matrix over a commutative ring is a polynomial in the matrix. -/
theorem GeneralLinearGroup.inv_mem_adjoin (g : GL ι A) :
    g⁻¹.1 ∈ Algebra.adjoin A {g.1} :=
  ((Algebra.adjoin A {g.1}).toSubmodule.smul_mem_iff_of_isUnit (Matrix.isUnits_det_units g)).1 <|
    Matrix.det_smul_mem (fun _ ↦ Subalgebra.mul_mem _ (Algebra.self_mem_adjoin_singleton A _))
      (by simp)

/-- The entry `(i, j)` of `M * N` is zero if for every `k` one of `M i k` and `N k j` is zero. -/
theorem mul_apply_eq_zero {κ μ ν : Type*} [Fintype μ] {M : Matrix κ μ A}
    {N : Matrix μ ν A} {i : κ} {j : ν} (h : ∀ k, M i k = 0 ∨ N k j = 0) : (M * N) i j = 0 :=
  Finset.sum_eq_zero fun k _ ↦ by rcases h k with h | h <;> simp [h]

/-- A product of matrices with entries in a subring `T` has its entries in `T`. -/
theorem mul_apply_mem {σ κ μ ν : Type*} [SetLike σ A] [SubsemiringClass σ A] {T : σ}
    [Fintype μ] {M : Matrix κ μ A} {N : Matrix μ ν A} (hM : ∀ i k, M i k ∈ T)
    (hN : ∀ k j, N k j ∈ T) (i : κ) (j : ν) : (M * N) i j ∈ T :=
  sum_mem (t := Finset.univ) fun k _ ↦ mul_mem (hM i k) (hN k j)

/-- Let `Z` be a set of positions whose complement is a preorder, for example the positions below
the diagonal. The invertible matrices whose entries at `Z` lie in the ideal `J` form a group, a
*net subgroup*: all such matrices form an algebra, and the inverse of a matrix is a polynomial in
it. Levi, parabolic and parahoric subgroups are cut out by such conditions. (A general net has
one ideal for each position; here only `J` and the whole ring occur.) -/
def GeneralLinearGroup.netSubgroup (J : Ideal A) (Z : ι → ι → Prop)
    (irrefl : ∀ i, ¬Z i i) (cotrans : ∀ i j k, Z i j → Z i k ∨ Z k j) : Subgroup (GL ι A) :=
  let S : Subalgebra A (Matrix ι ι A) :=
    { carrier := {M | ∀ i j, Z i j → M i j ∈ J}
      mul_mem' hM hN i j hij := J.sum_mem (t := .univ) fun k _ ↦ (cotrans i j k hij).elim
        (J.mul_mem_right _ <| hM i k ·) (J.mul_mem_left _ <| hN k j ·)
      add_mem' hM hN i j hij := J.add_mem (hM i j hij) (hN i j hij)
      algebraMap_mem' a i j hij := by simp [algebraMap_matrix_apply, show i ≠ j by grind] }
  { S.toSubmonoid.comap (Units.coeHom _) with
    inv_mem' {g} hg := Algebra.adjoin_singleton_le (S := S) hg g.inv_mem_adjoin }

end Matrix

/-! ### The general linear group of a subring -/

namespace Subring

variable (ι) in
/-- The group `GL_ι(R)` as a subgroup of `GL_ι(A)`: the matrices `g` such that both `g` and `g⁻¹`
have entries in the subring `R`. -/
def generalLinear (R : Subring A) : Subgroup (GL ι A) where
  carrier := {g | (∀ i j, g i j ∈ R) ∧ ∀ i j, g⁻¹ i j ∈ R}
  __ := (R.matrix (n := ι)).toSubmonoid.units

/-- If `f : B → A` is an injective ring homomorphism, then `GL_ι` of its image is the image of
`GL_ι(B)`. -/
theorem mem_generalLinear_range_iff {f : B →+* A} (injective : Function.Injective f) :
    g ∈ f.range.generalLinear ι ↔ ∃ g₀ : GL ι B, g₀.map f = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨g₀, eq⟩ ↦ eq ▸ ⟨fun i j ↦ ⟨_, rfl⟩, fun i j ↦ ⟨_, rfl⟩⟩⟩
  -- Preimages `d`, `d'` of the determinants of `g` and `g⁻¹` have product `1`.
  obtain ⟨d', eq' : f d' = g⁻¹.1.det⟩ := det_mem_of_forall_mem hg.2
  refine g.exists_map_eq_of_isUnit_det hg.1 fun d eq ↦ .of_mul_eq_one d' (injective ?_)
  simp [eq, eq', ← det_mul, -coe_units_inv]

theorem map_subtype_mem_generalLinear (g₀ : GL ι R) :
    GeneralLinearGroup.map R.subtype g₀ ∈ R.generalLinear ι :=
  ⟨fun i j ↦ (g₀ i j).2, fun i j ↦ (g₀⁻¹ i j).2⟩

/-- The subgroup `R.generalLinear ι` is the image of `GL ι R` in `GL ι A`. -/
theorem mem_generalLinear_iff_exists_map :
    g ∈ R.generalLinear ι ↔ ∃ g₀ : GL ι R, GeneralLinearGroup.map R.subtype g₀ = g := by
  rw [← mem_generalLinear_range_iff R.subtype_injective, range_subtype]

/-- A ring homomorphism that maps `R` into `R'` maps `GL_ι(R)` into `GL_ι(R')`. -/
theorem map_mem_generalLinear (hg : g ∈ R.generalLinear ι) (φ : A →+* B) {R' : Subring B}
    (hφ : ∀ a ∈ R, φ a ∈ R') : GeneralLinearGroup.map φ g ∈ R'.generalLinear ι :=
  ⟨fun i j => hφ _ (hg.1 i j), fun i j => hφ _ (hg.2 i j)⟩

end Subring

end

/-! ### Bounded denominators -/

namespace Matrix.GeneralLinearGroup

variable {n p N N' : ℕ} {A F : Type} [CommRing A] [CommRing F] [Algebra A F] {g g' : GL (Fin n) F}

variable (p A N g) in
/-- The invertible matrix `g` over the `A`-algebra `F` is integral up to `p ^ N`: the entries of
`p ^ N g` and `p ^ N g⁻¹` lie in the image of `A`. For `A = ℤ_p` and `F = ℚ_p` this says that `g`
maps the standard lattice `L` to a lattice between `p ^ N L` and `p ^ (-N) L`. For `p = 0` and
`N > 0` it holds for every `g`. -/
def IsIntegralUpToPow : Prop :=
  p ^ N • g.1 ∈ (algebraMap A F).range.matrix ∧ p ^ N • g⁻¹.1 ∈ (algebraMap A F).range.matrix

theorem IsIntegralUpToPow.inv (hg : g.IsIntegralUpToPow p N A) :
    g⁻¹.IsIntegralUpToPow p N A := hg.symm

/-- If `g` is integral up to `p ^ N` and `g'` up to `p ^ N'`, then `g g'` is integral up to
`p ^ (N + N')`. -/
theorem IsIntegralUpToPow.mul (hg : g.IsIntegralUpToPow p N A) (hg' : g'.IsIntegralUpToPow p N' A) :
    (g * g').IsIntegralUpToPow p (N + N') A :=
  ⟨by simpa [pow_add, mul_smul, -nsmul_eq_mul, smul_comm (p ^ N')] using mul_mem hg.1 hg'.1,
    by simpa [pow_add, mul_smul, -nsmul_eq_mul, -coe_units_inv] using mul_mem hg'.2 hg.2⟩

/-- Let the ring map `f : F → E` send the image of `A` into the image of `R`. If `g` is integral up
to `p ^ N` over `A`, its image under `f` is so over `R`. -/
theorem IsIntegralUpToPow.map {R E : Type} [CommRing R] [CommRing E] [Algebra R E]
    (hg : g.IsIntegralUpToPow p N A) (f : F →+* E)
    (mem : ∀ a, f (algebraMap A F a) ∈ (algebraMap R E).range := by simp) :
    (g.map f).IsIntegralUpToPow p N R := by
  refine hg.imp ?_ ?_ <;>
    exact fun integral i j ↦ (integral i j).elim fun a eq ↦ by
      simpa [eq, -coe_units_inv] using! mem a

end Matrix.GeneralLinearGroup

/-! ### Ring homomorphisms on vectors -/

/-- The product of a matrix and a vector commutes with ring homomorphisms. -/
theorem RingHom.comp_mulVec {R K ι κ : Type*} [CommRing R] [CommRing K] [Fintype ι] (f : R →+* K)
    (M : Matrix κ ι R) (v : ι → R) : f ∘ (M *ᵥ v) = M.map f *ᵥ (f ∘ v) :=
  funext (f.map_mulVec M v)
