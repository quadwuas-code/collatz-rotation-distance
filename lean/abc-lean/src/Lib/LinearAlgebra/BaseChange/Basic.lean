import Definitions.Shimura.LieLattice
import Lib.LinearAlgebra.Subspace.EchelonBasis

/-!
# Extension of scalars for subspaces of `K ^ ι`

This file treats extension of scalars in coordinates, without tensor products. For a commutative
algebra `L` over a field `K` and a subspace `V` of `K ^ ι`, the base change `V.piBaseChange L` is
the `L`-span of `V` in `L ^ ι`. The *components* of a vector `w ∈ L ^ ι` are the vectors
`φ ∘ w ∈ K ^ ι` for the `K`-linear forms `φ` on `L`; for `ℂ` over `ℝ`, the real and imaginary parts
are examples.

For finite `ι`, a vector lies in the base change of `V` if and only if all its components lie in `V`
(`mem_piBaseChange_iff_forall_comp_mem`), as one sees in a reduced echelon basis. Hence base change
commutes with intersections, preimages and kernels. Conversely, a subspace over a field `L` is
spanned by its points over `K` if it is stable under a family of automorphisms with fixed field `K`,
or of derivations with field of constants `K` (`le_of_stable_of_forall_algebraMap_comp_mem`). The
real and complex spans of rational subspaces (`realSpan`, `complexSpan`) are used throughout the Lie
theory.
-/

open Matrix Module

variable {K L ι κ : Type*} [Field K]

/-! ### Components -/

section Components

variable [CommRing L] [Algebra K L] [Fintype ι]

/-- For a matrix `A` over `K` and a `K`-linear form `φ` on `L`, the component `φ ∘ (A w)` is
`A (φ ∘ w)`. -/
theorem Matrix.comp_map_mulVec (A : Matrix κ ι K) (φ : L →ₗ[K] K) (w : ι → L) :
    φ ∘ (A.map (algebraMap K L) *ᵥ w) = A *ᵥ φ ∘ w := by
  simp [funext_iff, mulVec, dotProduct, ← Algebra.smul_def]

/-- Let `f : R → S` be a ring homomorphism. A matrix over `S` that takes vectors with entries in the
image of `f` to such vectors has its entries there: its columns are the images of the unit
vectors. -/
theorem Matrix.exists_map_eq_of_mulVec_comp {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {A : Matrix κ ι S} (maps : ∀ a, ∃ c, f ∘ c = A *ᵥ f ∘ a) :
    ∃ B : Matrix κ ι R, B.map f = A := by
  classical
  choose column eq using fun j ↦ maps (Pi.single j 1)
  exact ⟨(of column)ᵀ, ext fun i j ↦ by
    simpa [mulVec, dotProduct, Pi.single_apply, apply_ite f] using congrFun (eq j) i⟩

end Components

/-- A ring homomorphism `f`, applied to the coordinates of vectors, as a semilinear map. -/
def RingHom.compLeftₛₗ {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) (κ : Type*) :
    (κ → R) →ₛₗ[f] κ → S :=
  { f.toAddMonoidHom.compLeft κ with map_smul' c x := funext fun i ↦ map_mul f c (x i) }

namespace Submodule

/-- If `x` lies in the span of `s`, then its image under a ring homomorphism, applied to the
coordinates, lies in the span of the image of `s`. -/
theorem comp_mem_span_image {R S κ : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    {s : Set (κ → R)} {x : κ → R} (hx : x ∈ span R s) : f ∘ x ∈ span S ((f ∘ ·) '' s) :=
  image_span_subset_span (f.compLeftₛₗ κ) s ⟨x, hx, rfl⟩

/-! ### The span over a commutative algebra -/

section CommRing

variable [CommRing L] [Algebra K L] {V W : Submodule K (ι → K)} {w : ι → L} {A B : Matrix κ ι K}

/-- A submodule over `L` contains the base change of `V` if and only if it contains the image of
`V`. -/
theorem piBaseChange_le {W : Submodule L (ι → L)} :
    V.piBaseChange L ≤ W ↔ ∀ v ∈ V, algebraMap K L ∘ v ∈ W :=
  span_le.trans Set.image_subset_iff

/-- Base change is left adjoint to taking the points over `K`. So it is monotone and commutes with
sums. -/
theorem gc_piBaseChange : GaloisConnection (piBaseChange L : Submodule K (ι → K) → _)
    fun W ↦ (W.restrictScalars K).comap ((Algebra.linearMap K L).compLeft ι) :=
  fun _ _ ↦ piBaseChange_le

theorem piBaseChange_mono (le : V ≤ W) : V.piBaseChange L ≤ W.piBaseChange L :=
  gc_piBaseChange.monotone_l le

@[simp] theorem piBaseChange_bot : (⊥ : Submodule K (ι → K)).piBaseChange L = ⊥ :=
  gc_piBaseChange.l_bot

theorem piBaseChange_sup : (V ⊔ W).piBaseChange L = V.piBaseChange L ⊔ W.piBaseChange L :=
  gc_piBaseChange.l_sup

/-- Base change commutes with spans. -/
theorem piBaseChange_span (S : Set (ι → K)) :
    (span K S).piBaseChange L = span L ((algebraMap K L ∘ ·) '' S) :=
  le_antisymm (piBaseChange_le.2 fun _ ↦ comp_mem_span_image _)
    (span_mono (Set.image_mono subset_span))

/-- Base change is transitive. -/
theorem piBaseChange_piBaseChange {F : Type*} [Field F] [Algebra K F] [Algebra F L]
    [IsScalarTower K F L] (V : Submodule K (ι → K)) :
    (V.piBaseChange F).piBaseChange L = V.piBaseChange L := by
  rw [piBaseChange.eq_1 F, piBaseChange_span, Set.image_image]
  simp [piBaseChange, Function.comp_def, ← IsScalarTower.algebraMap_apply]

variable (L V A) in
/-- Base change commutes with taking the image under a matrix over `K`. -/
theorem piBaseChange_map [Fintype ι] :
    (V.map A.mulVecLin).piBaseChange L =
      (V.piBaseChange L).map (A.map (algebraMap K L)).mulVecLin := by
  simp only [piBaseChange, map_span, map_coe, Set.image_image, mulVecLin_apply]
  congr 2 with v i
  exact (algebraMap K L).map_mulVec A v i

/-- A matrix that maps `V` into `W` still does so after base change. -/
theorem map_mulVec_mem_piBaseChange [Fintype ι] {W : Submodule K (κ → K)}
    (mapsTo : ∀ v ∈ V, A *ᵥ v ∈ W) (hw : w ∈ V.piBaseChange L) :
    A.map (algebraMap K L) *ᵥ w ∈ W.piBaseChange L :=
  piBaseChange_mono (map_le_iff_le_comap.2 mapsTo)
    ((V.piBaseChange_map L A).ge (mem_map_of_mem hw))

/-- Matrices that agree on a subspace agree on its base change. -/
theorem map_mulVec_eq_of_mem_piBaseChange [Fintype ι] (eq : ∀ v ∈ V, A *ᵥ v = B *ᵥ v)
    (hw : w ∈ V.piBaseChange L) : A.map (algebraMap K L) *ᵥ w = B.map (algebraMap K L) *ᵥ w := by
  simpa [Matrix.map_sub, sub_mulVec, sub_eq_zero] using
    map_mulVec_mem_piBaseChange (A := A - B) (W := ⊥) (by simpa [sub_mulVec, sub_eq_zero]) hw

/-- The components of a vector in the base change of `V` lie in `V`. -/
theorem comp_mem_of_mem_piBaseChange (hw : w ∈ V.piBaseChange L) (φ : L →ₗ[K] K) : φ ∘ w ∈ V := by
  obtain ⟨s, hs, c, rfl⟩ := (mem_span_image_iff_exists_fun L).1 hw
  convert V.sum_mem (t := .univ) fun (v : s) _ ↦ V.smul_mem (φ (c v)) (hs v.2)
  ext i
  simp [mul_comm (c _), mul_comm (φ _), ← Algebra.smul_def]

/-- A vector over `K` lies in the base change of `V` to a nonzero algebra if and only if it lies in
`V`. -/
theorem algebraMap_comp_mem_piBaseChange_iff [Nontrivial L] {v : ι → K} :
    algebraMap K L ∘ v ∈ V.piBaseChange L ↔ v ∈ V := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ subset_span ⟨v, hv, rfl⟩⟩
  obtain ⟨φ, one⟩ := Projective.exists_dual_eq_one K (one_ne_zero' L)
  simpa [Function.comp_def, Algebra.algebraMap_eq_smul_one, one] using
    comp_mem_of_mem_piBaseChange hv φ

/-- An inclusion of subspaces holds if and only if it holds after base change to a nonzero
algebra. -/
theorem piBaseChange_le_piBaseChange_iff [Nontrivial L] :
    V.piBaseChange L ≤ W.piBaseChange L ↔ V ≤ W := by
  simp only [piBaseChange_le, algebraMap_comp_mem_piBaseChange_iff]
  rfl

section Finite

variable [Finite ι]

/-- A vector lies in the base change of `V` if and only if all its components lie in `V`. -/
theorem mem_piBaseChange_iff_forall_comp_mem :
    w ∈ V.piBaseChange L ↔ ∀ φ : L →ₗ[K] K, φ ∘ w ∈ V := by
  refine ⟨comp_mem_of_mem_piBaseChange, fun components ↦ ?_⟩
  -- Expand the components in a reduced echelon basis. The coefficients are their pivot entries.
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  have expansion : w = ∑ s, w (E.pivot s) • algebraMap K L ∘ E.row s :=
    funext fun i ↦ by simpa [Algebra.smul_def, mul_comm] using E.eq_sum_smul components i
  rw [expansion]
  exact sum_smul_mem _ _ fun s _ ↦ subset_span ⟨_, E.mem s, rfl⟩

@[simp] theorem piBaseChange_top : (⊤ : Submodule K (ι → K)).piBaseChange L = ⊤ := by
  ext w
  simp [mem_piBaseChange_iff_forall_comp_mem]

/-- Base change commutes with the intersection of two subspaces. -/
theorem piBaseChange_inf :
    (V ⊓ W).piBaseChange L = V.piBaseChange L ⊓ W.piBaseChange L := by
  ext w
  simp only [mem_inf, mem_piBaseChange_iff_forall_comp_mem, forall_and]

/-- If `V` and `W` meet in zero and `w` lies in the base change of `V + W`, then the coset of the
base change of `V` through `w` meets the base change of `W` in exactly one point. -/
theorem existsUnique_sub_mem_piBaseChange (disjoint : Disjoint V W)
    (hw : w ∈ (V ⊔ W).piBaseChange L) : ∃! z, z - w ∈ V.piBaseChange L ∧ z ∈ W.piBaseChange L := by
  obtain ⟨v, hv, z, hz, rfl⟩ := mem_sup.1 (piBaseChange_sup.le hw)
  refine ⟨z, ⟨by simpa using hv, hz⟩, fun z' ⟨in_V, in_W⟩ ↦ ?_⟩
  have mem : z' - z ∈ (V ⊓ W).piBaseChange L := piBaseChange_inf.ge
    ⟨by simpa [sub_add_eq_sub_sub_swap] using add_mem in_V hv, sub_mem in_W hz⟩
  simpa [disjoint.eq_bot, sub_eq_zero] using mem

/-- Base change commutes with arbitrary intersections. -/
theorem piBaseChange_iInf {α : Sort*} (V : α → Submodule K (ι → K)) :
    (⨅ a, V a).piBaseChange L = ⨅ a, (V a).piBaseChange L := by
  ext w
  simp only [mem_iInf, mem_piBaseChange_iff_forall_comp_mem]
  exact forall_comm

/-- Membership in the base change of an intersection of subspaces. -/
theorem mem_piBaseChange_sInf {S : Set (Submodule K (ι → K))} :
    w ∈ (sInf S).piBaseChange L ↔ ∀ V ∈ S, w ∈ V.piBaseChange L := by
  simp only [sInf_eq_iInf, piBaseChange_iInf, mem_iInf]

end Finite

variable [Fintype ι]

/-- Preimages commute with base change. -/
theorem mem_piBaseChange_comap_iff [Finite κ] {W : Submodule K (κ → K)} :
    w ∈ (W.comap A.mulVecLin).piBaseChange L ↔ A.map (algebraMap K L) *ᵥ w ∈ W.piBaseChange L := by
  simp [mem_piBaseChange_iff_forall_comp_mem, A.comp_map_mulVec]

variable (L A) in
/-- The base change of the kernel of a matrix over `K` is its kernel over `L`. -/
theorem piBaseChange_ker :
    A.mulVecLin.ker.piBaseChange L = (A.map (algebraMap K L)).mulVecLin.ker := by
  ext w
  simp only [mem_piBaseChange_iff_forall_comp_mem, LinearMap.mem_ker, mulVecLin_apply,
    ← comp_map_mulVec, funext_iff]
  exact forall_comm.trans (forall_congr' fun _ ↦ forall_dual_apply_eq_zero_iff K _)

variable (L A) in
/-- The base change of the image of a matrix over `K` is its image over `L`. -/
theorem piBaseChange_range :
    A.mulVecLin.range.piBaseChange L = (A.map (algebraMap K L)).mulVecLin.range := by
  rw [← map_top, piBaseChange_map, piBaseChange_top, map_top]

/-- Orthogonal complements commute with base change. -/
theorem _root_.Matrix.perp_piBaseChange [DecidableEq ι] (G : Matrix ι ι K) :
    (G.map (algebraMap K L)).perp (V.piBaseChange L) = (G.perp V).piBaseChange L := by
  -- Let the columns of `B` span `V`. The complement is the kernel of `Bᵀ G`, over `K` and over `L`.
  obtain ⟨B, rfl⟩ := exists_range_mulVecLin_eq V
  have kernel : G.perp B.mulVecLin.range = (Bᵀ * G).mulVecLin.ker := ext fun _ ↦ mem_perp_range
  ext a
  rw [kernel, piBaseChange_ker, piBaseChange_range, mem_perp_range, Matrix.map_mul]
  rfl

/-- A vector over `L` lies in the base change of `V` if and only if it satisfies every linear
equation over `K` that holds on `V`. -/
theorem mem_piBaseChange_iff_forall_sum_smul_eq_zero : w ∈ V.piBaseChange L ↔
    ∀ lam : ι → K, (∀ v ∈ V, ∑ i, lam i * v i = 0) → ∑ i, lam i • w i = 0 := by
  -- `V` is the orthogonal complement of its orthogonal complement.
  classical
  conv_lhs => rw [← perp_perp isUnit_one isSymm_one V, ← perp_piBaseChange, piBaseChange]
  simp [mem_perp_span, mem_perp (U := V), dotProduct, Algebra.smul_def, mul_comm]

end CommRing

/-! ### The span over a field -/

section Field

variable [Field L] [Algebra K L]

/-- Base change to an extension field preserves the dimension. -/
theorem finrank_piBaseChange [Finite ι] (V : Submodule K (ι → K)) :
    finrank L (V.piBaseChange L) = finrank K V := by
  -- A basis of `V` stays linearly independent over `L`.
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  conv_lhs => rw [← E.span_eq, piBaseChange_span, ← Set.range_comp', finrank_span_eq_card
    (linearIndependent_algebraMap_comp_iff.2 E.linearIndependent), Fintype.card_fin]

/-- **Descent.** Let `D a` be additive operators on `L` such that only elements `c` of `K` satisfy
`D a c = D a 1 * c` for all `a`; for automorphisms this equation says that `c` is fixed, and for
derivations that `c` is constant. A subspace `V` stable under all `D a` is spanned by its points
over `K`: it lies in every subspace `W` that contains those points. -/
theorem le_of_stable_of_forall_algebraMap_comp_mem {α : Type*} [Finite ι] (D : α → L →+ L)
    (constants : ∀ c, (∀ a, D a c = D a 1 * c) → c ∈ Set.range (algebraMap K L))
    {V W : Submodule L (ι → L)} (stable : ∀ a, ∀ v ∈ V, D a ∘ v ∈ V)
    (rational : ∀ c, algebraMap K L ∘ c ∈ V → algebraMap K L ∘ c ∈ W) : V ≤ W := by
  -- For a row `e` of a reduced echelon basis, `D ∘ e` and `D 1 • e` agree at the pivots.
  obtain ⟨E⟩ := V.nonempty_echelonBasis
  choose c hc using fun s i ↦ constants (E.row s i) fun a ↦ by
    have eigen : D a ∘ E.row s = D a 1 • E.row s := by
      simpa [E.row_pivot, apply_ite (D a)] using E.eq_sum _ (stable a _ (E.mem s))
    exact congrFun eigen i
  exact E.le_iff.2 fun s ↦ by simpa [Function.comp_def, hc, E.mem] using rational (c s)

end Field

/-! ### Rational subspaces -/

variable {U : Submodule ℚ (ι → ℚ)}

/-- For a homomorphism `φ : K → E` of fields of characteristic zero, `φ ∘ x` lies in the `E`-span of
a rational subspace if and only if `x` lies in its `K`-span. -/
theorem ringHom_comp_mem_piBaseChange_iff [CharZero K] {E : Type*} [Field E] [CharZero E]
    (φ : K →+* E) {x : ι → K} : φ ∘ x ∈ U.piBaseChange E ↔ x ∈ U.piBaseChange K := by
  let := φ.toAlgebra
  rw [← piBaseChange_piBaseChange (F := K)]
  exact algebraMap_comp_mem_piBaseChange_iff

/-- The complex span of a rational subspace is stable under `Aut ℂ`. -/
theorem ringEquiv_comp_mem_complexSpan {a : ι → ℂ} (ha : a ∈ U.complexSpan) (φ : ℂ ≃+* ℂ) :
    φ ∘ a ∈ U.complexSpan :=
  (ringHom_comp_mem_piBaseChange_iff φ.toRingHom).2 ha

end Submodule
