import Lib.LinearAlgebra.Determinant.BestBasis

/-!
# Reduced echelon bases

This file constructs bases with small entries for a subspace `V` of `L ^ ι`, where `L` is a field
and `ι` is finite. A basis `e` of `V` is a reduced echelon basis with pivot columns `π` if its
entries in these columns form the identity matrix (`Submodule.EchelonBasis`); the pivots need not
be ordered. Given an absolute value or valuation `v` on `L` and nonzero numbers `x i`, there is
such a basis with `v (e s i) ≤ v (x i) / v (x (π s))`
(`Submodule.exists_echelonBasis_entry_le_weight_div`). The pivots are the columns of a largest
maximal minor in the coordinates `y i / x i`, and Cramer's rule gives the bound. So the entries
can be taken in any given valuation ring of `L`. For each point, the columns of some such basis are
equations of `V` that measure its distance from `V` (`Submodule.exists_add_eq_equation`).

The file also shows that on a finite-dimensional space a family of linear forms without common
nonzero zero includes the coordinates of a basis (`Module.Basis.exists_range_coord_subset`). Echelon
bases are used throughout the library, for example in `Lib.NumberField.Adelic.Volume`.
-/

open Module Set Submodule

/-! ### Coordinates among given functionals -/

/-- If linear forms `ℓ i` on a finite-dimensional space have no common zero but `0`, then any
independent set `s` of them can be completed among the `ℓ i` to the coordinate functions of a basis,
indexed like a given basis. -/
theorem Module.Basis.exists_range_coord_subset {K V ι κ : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Finite ι] (e : Basis ι K V) {ℓ : κ → Dual K V}
    (separates : ∀ x, (∀ i, ℓ i x = 0) → x = 0) {s} (hs : LinearIndepOn K id s)
    (subset : s ⊆ range ℓ) : ∃ b : Basis ι K V, s ⊆ range b.coord ∧ range b.coord ⊆ range ℓ := by
  -- The forms span the dual space. Extend `s` to a basis `f` of it, and take the dual basis `b`.
  classical
  have := e.finiteDimensional_of_finite
  have spans : span K (range ℓ) = ⊤ :=
    span_eq_top_of_ne_zero fun x ne ↦ by simpa using mt (separates x) ne
  obtain ⟨f, hf⟩ := e.dualBasis.exists_subset_range_subset hs subset spans.ge
  let b := f.dualBasis.map (evalEquiv K V).symm
  have coord : b.coord = f := by ext; simp [b]
  exact ⟨b, by rwa [coord]⟩

/-! ### Reduced echelon bases -/

section Echelon

variable {L ι M : Type*} [Field L] [AddCommGroup M] [Module L M] (V : Submodule L (ι → L))

theorem Submodule.finrank_le_card [Fintype ι] : finrank L V ≤ Fintype.card ι := by
  simpa using V.finrank_le

/-- A reduced echelon basis of `V`: a basis whose matrix is the identity in a choice of `dim V`
pivot columns, in any order. The pivots name an affine chart of the Grassmannian that contains `V`,
and the entries are the coordinates of `V` in it. There is none if `V` has infinite dimension. -/
@[ext] structure Submodule.EchelonBasis where
  /-- The basis vectors. -/
  row : Fin (finrank L V) → ι → L
  /-- The column in which the row `s` is one and the other rows are zero. -/
  pivot : Fin (finrank L V) → ι
  /-- The rows span `V`. -/
  span_eq : span L (range row) = V
  /-- The pivot columns form the identity matrix. -/
  row_pivot : ∀ s s', row s (pivot s') = if s = s' then 1 else 0

namespace Submodule.EchelonBasis

variable {V} (E : V.EchelonBasis)

/-- A subspace contains `V` if and only if it contains the rows. -/
theorem le_iff {W : Submodule L (ι → L)} : V ≤ W ↔ ∀ s, E.row s ∈ W := by
  simpa only [E.span_eq, range_subset_iff] using! span_le (s := range E.row) (p := W)

theorem mem (s) : E.row s ∈ V := E.le_iff.1 le_rfl s

theorem sum_smul_mem (c : _ → L) : ∑ s, c s • E.row s ∈ V := V.sum_smul_mem _ fun s _ ↦ E.mem s

/-- The coordinates of a vector of `V` in the basis are its entries in the pivot columns. -/
theorem eq_sum (v) (hv : v ∈ V) : v = ∑ s, v (E.pivot s) • E.row s := by
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun L).1 (E.span_eq.ge hv)
  simp [E.row_pivot]

/-- A vector of `V` that vanishes in the pivot columns is zero. -/
theorem eq_zero_of_pivot {v : ι → L} (hv : v ∈ V) (zero : ∀ s, v (E.pivot s) = 0) : v = 0 :=
  (E.eq_sum v hv).trans (by simp [zero])

theorem linearIndependent : LinearIndependent L E.row :=
  Fintype.linearIndependent_iff.2 fun c hc s ↦ by simpa [E.row_pivot] using congrFun hc (E.pivot s)

/-- Let `f i` be vectors such that the vector `φ (f i)` lies in `V` for every linear form `φ`. Then
`f` has the expansion of the vectors of `V` in an echelon basis. -/
theorem eq_sum_smul {f : ι → M} (mem : ∀ φ : Dual L M, φ ∘ f ∈ V) (i : ι) :
    f i = ∑ s, E.row s i • f (E.pivot s) :=
  eval_apply_injective L <| LinearMap.ext fun φ ↦ by
    simpa [mul_comm] using congrFun (E.eq_sum _ (mem φ)) i

end Submodule.EchelonBasis

/-- Every subspace of finite dimension of `L ^ ι` has a reduced echelon basis. -/
theorem Submodule.nonempty_echelonBasis [FiniteDimensional L V] : Nonempty V.EchelonBasis := by
  -- The pivots are the columns of a nonzero maximal minor of any basis.
  let b := finBasis L V
  obtain ⟨π, ne : (Matrix.of (b · : _ → ι → L)).maximalMinor π ≠ 0⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (b.linearIndependent.map' _ V.ker_subtype)
  obtain ⟨e, pivot, -⟩ := b.exists_echelon_of_maximalMinor_ne_zero V.subtype ne fun _ ↦ rfl
  exact ⟨(e ·), π, (span_range_subtype_eq_top_iff V fun s ↦ (e s).2).1 e.span_eq, pivot⟩

section Small

variable [Finite ι] {F Γ : Type*} [CommGroupWithZero Γ] [LinearOrder Γ] [PosMulStrictMono Γ]
  [ZeroLEOneClass Γ] [FunLike F L Γ] [MonoidWithZeroHomClass F L Γ] (v : F)

/-- **Small echelon bases.** Let `v` be an absolute value or a valuation on `L`, and weigh the
coordinates by the sizes of nonzero numbers `x i`. Every subspace of `L ^ ι` has a reduced echelon
basis with rows `e s` and pivot columns `π s` such that `v (e s i) ≤ v (x i) / v (x (π s))`. -/
theorem Submodule.exists_echelonBasis_entry_le_weight_div {x : ι → L} (pos : ∀ i, 0 < v (x i)) :
    ∃ E : V.EchelonBasis, ∀ s i, v (E.row s i) ≤ v (x i) / v (x (E.pivot s)) := by
  -- Take a small echelon basis `b` in the coordinates `y i / x i`, and divide `b s` by `x (π s)`.
  have ne (i) : x i ≠ 0 := (map_ne_zero v).1 (pos i).ne'
  let φ : V →ₗ[L] ι → L := .mulLeft L x⁻¹ ∘ₗ V.subtype
  have injective : Function.Injective φ := fun _ _ eq ↦ by
    ext i
    simpa [φ, ne] using congrFun eq i
  obtain ⟨b, π, small : ∀ s i, v ((x i)⁻¹ * (b s).1 i) ≤ 1,
      pivot : ∀ s t, (x (π t))⁻¹ * (b s).1 (π t) = _⟩ :=
    (finBasis L V).exists_echelon_le_one v injective
  let e := b.isUnitSMul fun s ↦ (ne (π s)).isUnit.inv
  have entry (s i) : (e s).1 i = (x (π s))⁻¹ * (b s).1 i := by simp [e, b.isUnitSMul_apply]
  have span_eq := (span_range_subtype_eq_top_iff V fun s ↦ (e s).2).1 e.span_eq
  refine ⟨⟨(e ·), π, span_eq, fun s t ↦ ?_⟩, fun s i ↦ ?_⟩
  · by_cases same : s = t <;> simpa [entry, ne, same] using pivot s t
  · simpa [entry, div_eq_inv_mul, inv_mul_le_one₀, pos] using small s i

/-- **Auerbach's lemma for a family of vectors.** Let `v` be an absolute value or a valuation on
`L`. A finite family `a` has an independent subfamily `a (p j)` of which each `a i` is a combination
with coefficients `c j i` of size `v (c j i) ≤ 1`. -/
theorem Module.exists_linearIndependent_coeff_le_one (a : ι → M) :
    ∃ (m : ℕ) (c : Fin m → ι → L) (p : Fin m → ι),
      LinearIndependent L (a ∘ p) ∧ ∀ i, (∀ j, v (c j i) ≤ 1) ∧ a i = ∑ j, c j i • a (p j) := by
  -- View the `a i` as the columns of a matrix. Its row space consists of the vectors `φ (a i)`, for
  -- linear forms `φ`. In echelon form the pivot columns are a basis and the entries are
  -- coordinates.
  let row : Dual L M →ₗ[L] ι → L := .pi fun i ↦ Dual.eval L M (a i)
  obtain ⟨E, small⟩ :=
    row.range.exists_echelonBasis_entry_le_weight_div v (x := 1) (by simp)
  choose φ row_eq using E.mem
  have dual (j l) : φ j (a (E.pivot l)) = if j = l then 1 else 0 :=
    (congrFun (row_eq j) _).trans (E.row_pivot j l)
  have independent : LinearIndependent L (a ∘ E.pivot) :=
    .of_pairwise_dual_eq_zero_one _ φ (fun _ _ ne ↦ by simp [dual, ne]) (by simp [dual])
  exact ⟨_, E.row, E.pivot, independent,
    fun i ↦ ⟨by simpa using (small · i), E.eq_sum_smul (fun φ ↦ ⟨φ, rfl⟩) i⟩⟩

end Small

/-- Every subspace of `L ^ ι` has a reduced echelon basis with entries in a given valuation ring
`O`. -/
theorem ValuationSubring.exists_echelonBasis_integral (O : ValuationSubring L) [Finite ι] :
    ∃ E : V.EchelonBasis, ∀ s i, E.row s i ∈ O := by
  simpa [O.valuation_le_one_iff] using
    V.exists_echelonBasis_entry_le_weight_div O.valuation (x := 1) (by simp)

open Matrix in
/-- For every subspace `V` of `L ^ ι`, some projection `Q` along `V` has its entries in a given
valuation ring `O`. It is Gaussian elimination by an integral echelon basis of `V`. -/
theorem ValuationSubring.exists_integral_projection_along (O : ValuationSubring L) [Fintype ι] :
    ∃ Q : Matrix ι ι L, (∀ i j, Q i j ∈ O) ∧ (∀ x, x - Q *ᵥ x ∈ V) ∧ ∀ x ∈ V, Q *ᵥ x = 0 := by
  classical
  obtain ⟨E, integral⟩ := O.exists_echelonBasis_integral V
  let Q := 1 - ∑ s, vecMulVec (E.row s) (Pi.single (E.pivot s) 1)
  have value (x) : Q *ᵥ x = x - ∑ s, x (E.pivot s) • E.row s := by
    simp [Q, sub_mulVec, sum_mulVec, vecMulVec_mulVec]
  have entries : Q ∈ O.toSubring.matrix := sub_mem (Subring.one_mem _) <| sum_mem fun s _ i j ↦
    O.mul_mem _ _ (integral s i) (by simp [Pi.single_apply, ite_mem])
  refine ⟨Q, entries, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · rw [value, sub_sub_cancel]
    exact E.sum_smul_mem _
  · rw [value, ← E.eq_sum x hx, sub_self]

/-! ### All echelon bases of a subspace -/

namespace Submodule

variable {V}

/-- Two echelon bases of `V` with the same pivot columns are equal. -/
theorem EchelonBasis.pivot_injective : Function.Injective (pivot (V := V)) := by
  intro E E' same
  -- Expand the rows of `E'` in the basis `E`.
  exact EchelonBasis.ext
    (funext fun a ↦ by simpa [same, E'.row_pivot] using (E.eq_sum _ (E'.mem a)).symm) same

noncomputable instance [Fintype ι] : Fintype (EchelonBasis V) :=
  .ofInjective _ EchelonBasis.pivot_injective

/-- The column `l` of an echelon basis gives the equation `x l - ∑ b, row b l * x (pivot b) = 0` of
`V`. These are its coefficients, for the coordinate `l` (at `none`) and the pivots. -/
def EchelonBasis.equation (E : EchelonBasis V) (l : ι) : Option (Fin (finrank L V)) → L :=
  (·.elim 1 (-E.row · l))

theorem EchelonBasis.equation_dotProduct (E : EchelonBasis V) (l : ι) {x : ι → L} (hx : x ∈ V) :
    E.equation l ⬝ᵥ x ∘ (·.elim l E.pivot) = 0 := by
  simpa [equation, dotProduct, add_neg_eq_zero, mul_comm] using
    congrFun (E.eq_sum x hx) l

variable (V)

/-- **Integral equations measure the distance from a subspace.** For an absolute value `v` and a
point `ξ`, some echelon basis of `V` has equations with coefficients of size at most `1` whose
values at `ξ` are the entries of a translate of `ξ` by `V`. -/
theorem exists_add_eq_equation [Finite ι] (v : AbsoluteValue L ℝ) (ξ : ι → L) :
    ∃ E : EchelonBasis V, (∀ l o, v (E.equation l o) ≤ 1) ∧
      ∃ ζ ∈ V, ∀ l, (ξ + ζ) l = E.equation l ⬝ᵥ ξ ∘ (·.elim l E.pivot) := by
  -- Clear the entries of `ξ` at the pivots of a basis with entries of size at most `1`.
  obtain ⟨E, small⟩ : ∃ E : EchelonBasis V, ∀ b l, v (E.row b l) ≤ 1 := by
    simpa using V.exists_echelonBasis_entry_le_weight_div v (x := 1) (by simp)
  let η := ∑ b, ξ (E.pivot b) • E.row b
  refine ⟨E, fun l ↦ ?_, -η, neg_mem (E.sum_smul_mem _), fun l ↦ ?_⟩
  · -- The coefficients are `1` and the `-E.row b l`.
    rintro (_ | b) <;> simp [EchelonBasis.equation, small]
  · -- Both sides are `ξ l - ∑ b, E.row b l * ξ (E.pivot b)`.
    simp [η, EchelonBasis.equation, dotProduct, mul_comm]

/-- The point of affine space that lists the entries of all echelon bases of `V`: the entry `i` of
the row `a` of the basis `b`. It gives `V` in all charts of the Grassmannian at once, for use
where each absolute value needs its own small basis. For the line through `(p, q, r)` in `L³`, with
`p q r ≠ 0`, the bases are `(1, q / p, r / p)`, `(p / q, 1, r / q)` and `(p / r, q / r, 1)`. -/
def echelonPoint : EchelonBasis V × Fin (finrank L V) × ι → L := fun (b, a, i) ↦ b.row a i

end Submodule

end Echelon
