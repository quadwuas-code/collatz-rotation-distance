import Mathlib

/-!
# Rank and minors

This file relates linear independence and rank to the nonvanishing of minors, for a matrix `A` over
a field `K` with finitely many columns; the set of rows may be infinite.

The rank of `A` is at least `r` if and only if `A` has a nonzero minor of size `r`
(`le_rank_iff_exists_submatrix_det_ne_zero`). The proof chooses a basis among the columns and then a
basis among the rows. A nonzero minor with rows from given sets is found by expanding a determinant
(`exists_forall_mem_det_ne_zero`), and a nonzero minor with the cheapest rows sees each row only
modulo the cheaper ones (`det_eq_of_sub_mem_span_cheaper`). These facts are used wherever a system
is solved by Cramer's rule or a rank condition is expressed by polynomials. The file also defines
subspaces that are spanned by their vectors with a given property (`Submodule.IsSpannedBy`), and the
orthogonal complement for the bilinear form of a matrix (`perp`). Over a principal ideal domain,
every submodule of `Rⁿ` is the column space of a matrix (`exists_range_mulVecLin_eq`).
-/

open Module Function

namespace Module.Basis

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] (e : Basis ι K V) {s t : Set V}
include e

/-- An independent subset `s` of a spanning set `t` extends to a basis in `t`, which may be indexed
like a given basis. -/
theorem exists_subset_range_subset (hs : LinearIndepOn K id s) (subset : s ⊆ t)
    (spans : ⊤ ≤ Submodule.span K t) : ∃ b : Basis ι K V, s ⊆ .range b ∧ .range b ⊆ t := by
  let b := extendLe hs subset spans
  use b.reindex (b.indexEquiv e)
  rw [range_reindex]
  exact ⟨subset_extendLe .., extendLe_subset ..⟩

/-- A spanning set contains a basis, which may be indexed like a given basis. -/
theorem exists_forall_mem_of_span_eq_top (spans : Submodule.span K s = ⊤) :
    ∃ b : Basis ι K V, ∀ i, b i ∈ s := by
  simpa [Set.range_subset_iff] using
    e.exists_subset_range_subset (linearIndepOn_empty ..) s.empty_subset spans.ge

end Module.Basis

open Set in
/-- Let `ψ` map a nonempty set `A` to `K ^ τ`, with `τ` finite. Then the span of `ψ '' A` is already
spanned by the images of a family of elements of `A` indexed by `τ`. -/
theorem Submodule.exists_span_image_le {K V τ : Type*} [Field K] [Fintype τ] {A : Set V}
    {a : V} (ha : a ∈ A)
    (ψ : V → τ → K) : ∃ v : τ → V, (∀ b, v b ∈ A) ∧ span K (ψ '' A) ≤ span K (range (ψ ∘ v)) := by
  -- Index a basis of the span by members of `A`, embed the index set in `τ`, fill up with `a`.
  obtain ⟨κ, b, -, spans, independent⟩ := exists_linearIndependent' K fun x : A ↦ ψ x
  obtain ⟨e⟩ : Nonempty (κ ↪ τ) :=
    Cardinal.lift_mk_le'.1 (by simpa using independent.cardinal_lift_le_rank)
  obtain ⟨v, rfl : v ∘ e = b⟩ := e.injective.surjective_comp_right' (fun _ ↦ ⟨a, ha⟩) b
  rw [image_eq_range, ← spans]
  exact ⟨(v ·), fun t ↦ (v t).2, span_mono (range_comp_subset_range e fun t ↦ ψ (v t))⟩

/-- The subspace `M` is spanned by those of its vectors that have the property `p`, typically a
bound for their size. -/
def Submodule.IsSpannedBy {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (M : Submodule K V)
    (p : V → Prop) : Prop :=
  M ≤ span K {x ∈ M | p x}

namespace Submodule.IsSpannedBy

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {M : Submodule K V} {p p' : V → Prop}

theorem span_eq (h : M.IsSpannedBy p) : span K {x ∈ M | p x} = M :=
  le_antisymm (span_le.2 (Set.sep_subset ..)) h

/-- In a finite-dimensional space, a subspace spanned by vectors with the property `p` has a basis
of them. -/
theorem exists_basis [Module.Finite K V] (h : M.IsSpannedBy p) : ∃ b : Fin (Module.finrank K M) → V,
    (∀ i, p (b i)) ∧ Submodule.span K (Set.range b) = M ∧ LinearIndependent K b := by
  obtain ⟨b, mem, basis⟩ := h.span_eq ▸ exists_fun_fin_finrank_span_eq K {x ∈ M | p x}
  exact ⟨b, fun i ↦ (mem i).2, basis⟩

theorem mono (h : M.IsSpannedBy p) (imp : ∀ x, p x → p' x) : M.IsSpannedBy p' :=
  h.trans (span_mono fun x ↦ .imp_right (imp x))

protected theorem sup {N : Submodule K V} (h : M.IsSpannedBy p) (h' : N.IsSpannedBy p) :
    (M ⊔ N).IsSpannedBy p :=
  sup_le (h.trans (span_mono fun _ ↦ .imp_left mem_sup_left))
    (h'.trans (span_mono fun _ ↦ .imp_left mem_sup_right))

protected theorem span {S : Set V} (hS : ∀ x ∈ S, p x) : (span K S).IsSpannedBy p :=
  span_mono fun x hx ↦ ⟨subset_span hx, hS x hx⟩

protected theorem map (h : M.IsSpannedBy p) (f : V →ₗ[K] W) {q : W → Prop}
    (imp : ∀ x, p x → q (f x)) : (M.map f).IsSpannedBy q :=
  map_le_iff_le_comap.2 <| h.trans <| span_le.2 fun x hx ↦
    subset_span ⟨mem_map_of_mem hx.1, imp x hx.2⟩

end Submodule.IsSpannedBy

/-- If a multilinear map takes the families with `x k ∈ G k` into a submodule, then it does so for
the families in the spans of the `G k`. -/
theorem MultilinearMap.map_mem_of_mem_span {R κ M N : Type*} [CommRing R] [Fintype κ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : (κ → M) →ₘₗ[R] N) {G : κ → Set M} {W : Submodule R N}
    (hG : ∀ x, (∀ k, x k ∈ G k) → f x ∈ W) {y : κ → M}
    (hy : ∀ k, y k ∈ Submodule.span R (G k)) : f y ∈ W := by
  classical
  choose n c g eq using fun k ↦ Submodule.mem_span_set'.1 (hy k)
  rw [← funext eq, f.map_sum]
  refine sum_mem fun r _ ↦ ?_
  rw [f.map_smul_univ]
  exact W.smul_mem _ (hG _ fun k ↦ (g k (r k)).2)

namespace Submodule

variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']

/-- The rank-nullity theorem for the restriction of a linear map to a subspace. -/
theorem finrank_map_add_finrank_inf_ker (W : Submodule K V) [Module.Finite K W] (f : V →ₗ[K] V') :
    finrank K (W.map f) + finrank K ↥(W ⊓ LinearMap.ker f) = finrank K W := by
  simpa [← finrank_eq_rank, ← Nat.cast_add] using f.lift_rank_map_add_rank_inf_ker W

/-- A linear map that kills no nonzero vector of a subspace keeps its dimension. -/
theorem finrank_map_of_forall_eq_zero {W : Submodule K V} {f : V →ₗ[K] V'}
    (separates : ∀ x ∈ W, f x = 0 → x = 0) : finrank K (W.map f) = finrank K W := by
  rw [← f.range_domRestrict, LinearMap.finrank_range_of_inj]
  simpa [injective_iff_map_eq_zero]

/-- If `f` vanishes at every vector of `E` at which `g` vanishes, then `dim f(E) ≤ dim g(E)`. -/
theorem rank_map_le_of_ker {K V U W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W] {E : Submodule K V}
    {f : V →ₗ[K] U} {g : V →ₗ[K] W} (zero : ∀ x ∈ E, g x = 0 → f x = 0) :
    Module.rank K (E.map f) ≤ Module.rank K (E.map g) := by
  -- The images are quotients of `E` by kernels, and the first is a quotient of the second.
  have le : (g.domRestrict E).ker ≤ (f.domRestrict E).ker := fun x ↦ zero x x.2
  rw [← f.range_domRestrict, ← g.range_domRestrict, ← (LinearMap.quotKerEquivRange _).rank_eq,
    ← (LinearMap.quotKerEquivRange _).rank_eq]
  exact (factor le).rank_le_of_surjective (factor_surjective le)

end Submodule

namespace Matrix

/-! ### Column spaces -/

section ColumnSpace

variable {R m r : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype m] [Fintype r]

/-- Over a principal ideal domain, a submodule of `R^m` of rank at most `r` is spanned by the
columns of a matrix with `r` columns. -/
theorem exists_range_mulVecLin_eq_of_finrank_le {L : Submodule R (m → R)}
    (le : Module.finrank R L ≤ Fintype.card r) : ∃ C : Matrix m r R, C.mulVecLin.range = L := by
  classical
  -- Take an isomorphism of `R^r` with `L × R^k`, and project onto `L`.
  obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le le
  let e : (r → R) ≃ₗ[R] L × (Fin k → R) := .ofFinrankEq _ _ (by simp [eq])
  refine ⟨(L.subtype ∘ₗ .fst R L _ ∘ₗ e.toLinearMap).toMatrix', ?_⟩
  simp [← toLin'_apply', LinearMap.range_comp, Submodule.map_top]

/-- Over a principal ideal domain, every submodule of `R^m` is spanned by the columns of a square
matrix. -/
theorem exists_range_mulVecLin_eq (L : Submodule R (m → R)) :
    ∃ C : Matrix m m R, C.mulVecLin.range = L :=
  exists_range_mulVecLin_eq_of_finrank_le (by simpa using L.finrank_le)

end ColumnSpace

/-! ### Orthogonal complements -/

section Complement

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] {G : Matrix ι ι R}
  {U : Submodule R (ι → R)} {a : ι → R}

variable (G U) in
/-- The orthogonal complement of `U` for the bilinear form with matrix `G`: the vectors `a` with
`xᵀ G a = 0` for all `x ∈ U`. The form need not be symmetric. For `G = 1` it is the dot product. -/
def perp : Submodule R (ι → R) := G.toBilin'.orthogonal U

/-- A vector `a` lies in the orthogonal complement of `U` if and only if `xᵀ G a = 0` for all
`x ∈ U`. -/
theorem mem_perp : a ∈ G.perp U ↔ ∀ x ∈ U, x ⬝ᵥ G *ᵥ a = 0 := by
  simp [perp, toBilin'_apply']

/-- A vector is orthogonal to a span if and only if it is orthogonal to the generators. -/
theorem mem_perp_span {S : Set (ι → R)} : a ∈ G.perp (.span R S) ↔ ∀ x ∈ S, x ⬝ᵥ G *ᵥ a = 0 :=
  Submodule.mem_orthogonalBilin_span.trans (by simp [toBilin'_apply'])

/-- A vector `a` is orthogonal to the column space of `B` if and only if `Bᵀ G a = 0`. -/
theorem mem_perp_range {κ : Type*} [Fintype κ] {B : Matrix ι κ R} :
    a ∈ G.perp B.mulVecLin.range ↔ (Bᵀ * G) *ᵥ a = 0 := by
  rw [range_mulVecLin, mem_perp_span, Set.forall_mem_range, ← mulVec_mulVec, funext_iff]
  rfl

/-- For an invertible symmetric matrix over a field, every subspace is the orthogonal complement of
its orthogonal complement. -/
theorem perp_perp {K : Type*} [Field K] {G : Matrix ι ι K} (unit : IsUnit G) (symm : G.IsSymm)
    (W : Submodule K (ι → K)) : G.perp (G.perp W) = W :=
  LinearMap.BilinForm.orthogonal_orthogonal
    (LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' _
      ((isUnit_iff_isUnit_det _).1 unit).ne_zero) (isSymm_toBilin'_iff_isSymm.2 symm).isRefl W

end Complement

variable {α ι K : Type*} [Fintype ι] [Field K]

/-! ### Maximal minors -/

section Maximal

variable [DecidableEq ι]

/-- Over a domain, a square matrix with linearly independent rows has nonzero determinant. -/
theorem _root_.LinearIndependent.det_ne_zero {R : Type*} [CommRing R] [IsDomain R] {v : ι → ι → R}
    (hv : LinearIndependent R v) : (of v).det ≠ 0 :=
  nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row hv)

/-- Among vectors that span `K ^ ι` one can choose the rows of a square matrix with nonzero
determinant. -/
theorem exists_det_ne_zero_of_span_eq_top {g : α → ι → K}
    (span_eq : Submodule.span K (Set.range g) = ⊤) : ∃ p : ι → α, (of fun i ↦ g (p i)).det ≠ 0 := by
  obtain ⟨e, mem⟩ := (Pi.basisFun K ι).exists_forall_mem_of_span_eq_top span_eq
  choose p eq using mem
  use p
  simpa only [eq] using! e.linearIndependent.det_ne_zero

/-- Vectors are linearly independent if and only if some maximal minor is nonzero. -/
theorem _root_.linearIndependent_iff_exists_det_ne_zero {v : ι → α → K} :
    LinearIndependent K v ↔ ∃ r : ι → α, (of fun i j ↦ v i (r j)).det ≠ 0 := by
  refine ⟨fun independent ↦ ?_, fun ⟨r, det_ne⟩ ↦
    (linearIndependent_rows_of_det_ne_zero det_ne).of_comp (LinearMap.funLeft K K r)⟩
  -- The columns of the matrix with rows `v i` span, so some of them form a basis.
  obtain ⟨r, det_ne⟩ :=
    exists_det_ne_zero_of_span_eq_top (span_flip_eq_top_iff_linearIndependent.2 independent)
  exact ⟨r, by rwa [← det_transpose]⟩

/-- Let `M` have a nonzero determinant, and let its `i`-th row be a combination of the rows of `A`
with numbers in `S i`. Then `A` has a nonzero maximal minor whose `i`-th row is taken from `S i`. -/
theorem exists_forall_mem_det_ne_zero_of_mem_span {R : Type*} [CommRing R] {A : Matrix α ι R}
    {S : ι → Set α} {M : Matrix ι ι R} (ne : M.det ≠ 0)
    (mem : ∀ i, M i ∈ Submodule.span R (A '' S i)) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  -- The determinant of `M` is a combination of the minors in question.
  contrapose! ne
  refine detRowAlternating.toMultilinearMap.map_mem_of_mem_span (W := ⊥) (fun C hC ↦ ?_) mem
  choose p hp eq using hC
  exact funext eq ▸ ne p hp

/-- Let `M` have a nonzero determinant, and let the equations `A a ⬝ᵥ x = 0` with numbers `a` in
`S i` imply `M i ⬝ᵥ x = 0`, for each `i`. Then `A` has a nonzero maximal minor whose `i`-th row is
taken from `S i`. -/
theorem exists_forall_mem_det_ne_zero {A : Matrix α ι K} {S : ι → Set α} {M : Matrix ι ι K}
    (ne : M.det ≠ 0) (implied : ∀ i x, (∀ a ∈ S i, A a ⬝ᵥ x = 0) → M i ⬝ᵥ x = 0) :
    ∃ p : ι → α, (∀ i, p i ∈ S i) ∧ (A.submatrix p id).det ≠ 0 := by
  -- By duality the `i`-th row of `M` is a combination of the rows in `S i`.
  refine exists_forall_mem_det_ne_zero_of_mem_span ne fun i ↦ ?_
  rw [← perp_perp isUnit_one isSymm_one (.span ..), mem_perp]
  simp only [mem_perp_span, one_mulVec]
  exact fun x hx ↦ dotProduct_comm x _ ▸ implied i x fun a ha ↦ hx _ ⟨a, ha, rfl⟩

variable {R C : Type*} [CommRing R] [Preorder C] {A : Matrix α ι R} {cost : α → C} {r : ι → α}
  (best : MinimalFor (fun r ↦ (A.submatrix r id).det ≠ 0) (cost ∘ ·) r)
include best

/-- Give each row of `A` a cost. Let the rows `r i` have a nonzero determinant, which becomes zero
whenever some of them are replaced by cheaper rows and the others by rows of the same cost (`best`).
Then this determinant does not change if one adds to each row a combination of cheaper rows. -/
theorem det_eq_of_sub_mem_span_cheaper {B : Matrix ι ι R}
    (hB : ∀ i, B i - A (r i) ∈ Submodule.span R (A '' {a | cost a < cost (r i)})) :
    B.det = (A.submatrix r id).det := by
  -- Write `B = E + M`, with the given rows in `M`, and expand the determinant by rows.
  let M (i) := A (r i)
  let E (i) := B i - M i
  have expand : B.det = ∑ t : Finset ι, det (t.piecewise E M) := by
    rw [← sub_add_cancel B M]
    exact detRowAlternating.toMultilinearMap.map_add_univ E M
  -- A nonzero term that takes the rows `t ≠ ∅` from `E` would give a cheaper nonzero minor.
  have mixed (t : Finset ι) (ht : t ≠ ∅) : det (t.piecewise E M) = 0 := by
    by_contra ne
    let S (i) := {a | cost a ≤ cost (r i) ∧ (i ∈ t → cost a < cost (r i))}
    have mem (i) : t.piecewise E M i ∈ Submodule.span R (A '' S i) := by
      by_cases hi : i ∈ t
      · simpa [S, hi, and_iff_right_of_imp le_of_lt] using hB i
      · exact Submodule.subset_span ⟨r i, by simp [S, hi, M]⟩
    obtain ⟨p, hp, minor_ne⟩ := exists_forall_mem_det_ne_zero_of_mem_span ne mem
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 ht
    have cheaper : cost ∘ p < cost ∘ r := Pi.lt_def.2 ⟨fun i ↦ (hp i).1, j, (hp j).2 hj⟩
    exact best.not_prop_of_lt cheaper minor_ne
  rw [expand, Fintype.sum_eq_single ∅ mixed, Finset.piecewise_empty]
  rfl

/-- Over a domain, no row of a nonzero minor with the cheapest rows (`best`) has a nonzero multiple
that is a combination of cheaper rows. -/
theorem smul_notMem_span_cheaper [IsDomain R] {c : R} (hc : c ≠ 0) (j : ι) :
    c • A (r j) ∉ Submodule.span R (A '' {a | cost a < cost (r j)}) := fun mem ↦ by
  -- Otherwise multiplying the row `j` by `c + 1` would not change the determinant.
  let M := A.submatrix r id
  have row (i) : M i = A (r i) := rfl
  have same : (M.updateRow j ((c + 1) • M j)).det = M.det :=
    det_eq_of_sub_mem_span_cheaper best fun i ↦ by
      by_cases i = j <;> simp [*, add_smul]
  simp [det_updateRow_smul, add_mul, hc, M, best.prop] at same

end Maximal

/-! ### The rank -/

/-- If a set `s` of vectors spans a space of finite dimension at least `r`, then some `r` members of
`s` are the columns of a matrix with a nonzero minor of size `r`. -/
theorem exists_det_ne_zero_of_le_finrank {s : Set (α → K)} {r : ℕ}
    [FiniteDimensional K (Submodule.span K s)] (le : r ≤ Module.finrank K (Submodule.span K s)) :
    ∃ c : Fin r → α → K, (∀ j, c j ∈ s) ∧ ∃ row : Fin r →
      α, (of fun i j ↦ c j (row i)).det ≠ 0 := by
  -- Choose `r` independent members; some `r` of their rows are independent.
  obtain ⟨b, mem, -, independent⟩ := Submodule.exists_fun_fin_finrank_span_eq K s
  obtain ⟨row, det_ne⟩ :=
    linearIndependent_iff_exists_det_ne_zero.1 (independent.comp _ (Fin.castLE_injective le))
  exact ⟨_, fun _ ↦ mem _, row, (det_transpose _).symm.trans_ne det_ne⟩

/-- **Rank and minors.** A matrix over a field has rank at least `r` if and only if it has a nonzero
minor of size `r`. -/
theorem le_rank_iff_exists_submatrix_det_ne_zero {A : Matrix α ι K} {r : ℕ} :
    r ≤ A.rank ↔ ∃ (row : Fin r → α) (col : Fin r → ι), (A.submatrix row col).det ≠ 0 := by
  refine ⟨fun le ↦ ?_, fun ⟨row, col, h⟩ ↦ by
    simpa [rank_of_det_ne_zero h] using rank_submatrix_le A row col⟩
  have := FiniteDimensional.span_of_finite K (Set.finite_range A.col)
  obtain ⟨c, mem, row, det_ne⟩ :=
    exists_det_ne_zero_of_le_finrank (le.trans_eq A.rank_eq_finrank_span_cols)
  choose col eq using mem
  obtain rfl : A.col ∘ col = c := funext eq
  exact ⟨row, col, det_ne⟩

end Matrix
