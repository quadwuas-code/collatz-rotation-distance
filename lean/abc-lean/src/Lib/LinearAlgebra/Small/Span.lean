import Lib.Height.Linear
import Lib.LinearAlgebra.Integral.Projection
import Lib.LinearAlgebra.BaseChange.RealSpan
import Lib.LinearAlgebra.Small.Matrix

/-!
# Rational subspaces spanned by small integer vectors

This file bounds integer generators of subspaces of `ℚ^ι` under the operations of linear algebra. A
subspace is spanned by vectors of size at most `X` (`SpanSizeLE`) if it is spanned by integer
vectors whose entries have absolute value at most `X`. Effective bounds are stated in a scale `σ`
(`GrowthScale`): two sequences `2 ≤ σ.dim s ≤ σ s` with `2 * σ.dim s ≤ σ.dim (s + 1)` and
`σ s ^ σ.dim s ≤ σ (s + 1)`. For `card ι ≤ σ.dim s`, call a subspace or matrix small if it has such
a bound `σ (s + k)` with an absolute constant `k`.

Sums of small subspaces and their images under small integer matrices are small, and the number of
small subspaces is bounded (`encard_spanSizeLE_le`). By Cramer's rule kernels of small matrices
are small (`spanSizeLE_of_mem_iff_mulVec_eq_zero`), hence orthogonal complements of small
subspaces for the dot product (`SpanSizeLE.perp_one`; `Matrix.perp` is the complement for any
form).
So a small subspace is the kernel of a small matrix (`SpanSizeLE.exists_ker_eq`), and these
equations show that intersections and preimages are small as well (`spanSizeLE_sInf`,
`SpanSizeLE.comap`). The notion is used to bound rational subspaces and subalgebras in
`Lib.GeometryOfNumbers`, `Lib.Hermitian` and `Lib.MixedDomain`.
-/

open Matrix

namespace Submodule

variable {ι κ : Type*}

/-- There are countably many rational subspaces, since each is spanned by a finite set. -/
instance [Finite ι] : Countable (Submodule ℚ (ι → ℚ)) :=
  Function.Surjective.countable (f := fun t : Finset (ι → ℚ) ↦ .span ℚ t) IsNoetherian.noetherian

/-- The subspace `U` of `K^ι` is *spanned by vectors of size at most `X`*: it is spanned by integer
vectors whose entries are at most `X` in absolute value. For `K = ℚ` this plays the role of a bound
for the height of `U`. -/
def SpanSizeLE {K : Type*} [Field K] (U : Submodule K (ι → K)) (X : ℕ) : Prop :=
  U.IsSpannedBy fun x ↦ ∃ a : ι → ℤ, x = (↑) ∘ a ∧ ∀ i, (a i).natAbs ≤ X

variable {U V : Submodule ℚ (ι → ℚ)} {X Y : ℕ} {σ : GrowthScale} {s : ℕ}

/-! ### Spanning sets -/

/-- The line through an integer vector with entries at most `X` in absolute value is spanned by
vectors of size at most `X`. -/
theorem spanSizeLE_span_singleton {a : ι → ℤ} (small : ∀ i, (a i).natAbs ≤ X) :
    (ℚ ∙ ((↑) ∘ a : ι → ℚ)).SpanSizeLE X :=
  IsSpannedBy.span fun _ eq ↦ ⟨a, eq, small⟩

/-- Clearing denominators: if each member of `S` has a positive multiple that is an integer vector
with entries at most `X` in absolute value, then the span of `S` is spanned by such vectors. -/
theorem spanSizeLE_span_of_nsmul {S : Set (ι → ℚ)}
    (small : ∀ x ∈ S, ∃ d > 0, ∃ a : ι → ℤ, (↑) ∘ a = d • x ∧ ∀ i, (a i).natAbs ≤ X) :
    (span ℚ S).SpanSizeLE X := by
  refine span_le.2 fun x hx ↦ ?_
  obtain ⟨d, pos, a, eq, a_le⟩ := small x hx
  rw [SetLike.mem_coe, ← smul_mem_iff _ (s := (d : ℚ)) (by positivity), Nat.cast_smul_eq_nsmul]
  exact subset_span ⟨nsmul_mem (subset_span hx) d, a, eq.symm, a_le⟩

/-- A subspace spanned by vectors of size at most `X` is the span of a set of integer vectors with
entries at most `X` in absolute value. -/
theorem SpanSizeLE.exists_eq_span (hU : U.SpanSizeLE X) :
    ∃ S : Set (ι → ℤ), (∀ a ∈ S, ∀ i, (a i).natAbs ≤ X) ∧
      U = span ℚ ((fun a => ((↑) ∘ a : ι → ℚ)) '' S) := by
  -- Take all small integer vectors of `U`.
  refine ⟨{a | (↑) ∘ a ∈ U ∧ ∀ i, (a i).natAbs ≤ X}, fun _ ↦ And.right, le_antisymm ?_ ?_⟩
  · refine hU.trans (span_mono ?_)
    rintro _ ⟨mem, a, rfl, small⟩
    exact ⟨a, ⟨mem, small⟩, rfl⟩
  · exact span_le.2 (Set.forall_mem_image.2 fun _ ↦ And.left)

theorem SpanSizeLE.mono (hU : U.SpanSizeLE X) (le : X ≤ Y) : U.SpanSizeLE Y :=
  IsSpannedBy.mono hU fun _ ⟨a, eq, small⟩ ↦ ⟨a, eq, fun i ↦ (small i).trans le⟩

theorem SpanSizeLE.sup (hU : U.SpanSizeLE X) (hV : V.SpanSizeLE X) :
    (U ⊔ V).SpanSizeLE X :=
  IsSpannedBy.sup hU hV

theorem spanSizeLE_bot : (⊥ : Submodule ℚ (ι → ℚ)).SpanSizeLE X := bot_le

/-- Let the linear map `f` send integer vectors of size at most `X` to integer vectors of size at
most `Y`. If `U` is spanned by vectors of size at most `X`, then its image is spanned by vectors of
size at most `Y`. -/
theorem SpanSizeLE.map_of_forall (hU : U.SpanSizeLE X) (f : (ι → ℚ) →ₗ[ℚ] κ → ℚ)
    (small : ∀ a : ι → ℤ, (∀ i, (a i).natAbs ≤ X) →
      ∃ c : κ → ℤ, f ((↑) ∘ a) = (↑) ∘ c ∧ ∀ k, (c k).natAbs ≤ Y) :
    (U.map f).SpanSizeLE Y :=
  IsSpannedBy.map hU f fun _ ⟨a, eq, ha⟩ ↦ eq ▸ small a ha

/-- If `U` is spanned by vectors of size at most `X`, so is its image under a map `x ↦ x ∘ e`, which
selects and repeats coordinates. -/
theorem SpanSizeLE.map_funLeft (hU : U.SpanSizeLE X) (e : κ → ι) :
    (U.map (LinearMap.funLeft ℚ ℚ e)).SpanSizeLE X :=
  hU.map_of_forall _ fun a small ↦ ⟨a ∘ e, rfl, fun k ↦ small (e k)⟩

/-- If `U ⊆ ℚ^ι` and `V ⊆ ℚ^κ` are spanned by vectors of size at most `X`, so is their direct
sum in `ℚ^μ`, where `e` divides the coordinates `μ` (by default `ι ⊕ κ`) into `ι` and `κ`. -/
theorem SpanSizeLE.sum {μ : Type*} {V : Submodule ℚ (κ → ℚ)} (hU : U.SpanSizeLE X)
    (hV : V.SpanSizeLE X) (e : ι ⊕ κ ≃ μ := by exact .refl _) :
    (U.comap (.funLeft ℚ ℚ (e ∘ .inl)) ⊓ V.comap (.funLeft ℚ ℚ (e ∘ .inr))).SpanSizeLE X := by
  -- The direct sum is spanned by the copies of `U` and `V` obtained by extending vectors by zero.
  -- Let `f` join a vector in `ℚ^ι` and one in `ℚ^κ` to a vector in `ℚ^μ`.
  let f := (LinearEquiv.funCongrLeft ℚ ℚ e ≪≫ₗ .sumArrowLequivProdArrow ..).symm.toLinearMap
  have left : (U.map (f ∘ₗ .inl ..)).SpanSizeLE X := hU.map_of_forall _ fun a small ↦
    ⟨Sum.elim a 0 ∘ e.symm, by simp [f, funext_iff, e.surjective.forall, small]⟩
  have right : (V.map (f ∘ₗ .inr ..)).SpanSizeLE X := hV.map_of_forall _ fun a small ↦
    ⟨Sum.elim 0 a ∘ e.symm, by simp [f, funext_iff, e.surjective.forall, small]⟩
  have sup_eq := calc U.map (f ∘ₗ .inl ..) ⊔ V.map (f ∘ₗ .inr ..)
    _ = (U.prod V).map f := by rw [LinearMap.prod_eq_sup_map, map_sup, map_comp, map_comp]
    _ = U.comap (.funLeft ℚ ℚ (e ∘ .inl)) ⊓ V.comap (.funLeft ℚ ℚ (e ∘ .inr)) :=
      map_equiv_eq_comap_symm ..
  exact sup_eq ▸ left.sup right

/-- Let the bilinear map `f` send pairs of integer vectors of size at most `X` to integer vectors of
size at most `Y`. If `U` is spanned by vectors of size at most `X`, then the span of `f(U, U)` is
spanned by vectors of size at most `Y`. -/
theorem SpanSizeLE.map₂ (hU : U.SpanSizeLE X) (f : (ι → ℚ) →ₗ[ℚ] (ι → ℚ) →ₗ[ℚ] κ → ℚ)
    (small : ∀ a b : ι → ℤ, (∀ i, (a i).natAbs ≤ X) → (∀ j, (b j).natAbs ≤ X) →
      ∃ c : κ → ℤ, f ((↑) ∘ a) ((↑) ∘ b) = (↑) ∘ c ∧ ∀ k, (c k).natAbs ≤ Y) :
    (Submodule.map₂ f U U).SpanSizeLE Y := by
  obtain ⟨S, S_small, rfl⟩ := hU.exists_eq_span
  rw [map₂_span_span, Set.image2_image_left, Set.image2_image_right]
  exact IsSpannedBy.span <| Set.forall_mem_image2.2 fun a ha b hb ↦
    small a b (S_small a ha) (S_small b hb)

variable [Fintype ι]

/-- The space of the vectors that vanish on the coordinates in `T` is spanned by vectors of size at
most `X`, for every `X ≥ 1`: the unit vectors of the other coordinates have size `1`. -/
theorem spanSizeLE_pi_bot (T : Set ι) (one_le : 1 ≤ X := by small) :
    (pi T fun _ ↦ (⊥ : Submodule ℚ ℚ)).SpanSizeLE X := by
  convert_to (Pi.spanSubset ℚ Tᶜ).SpanSizeLE X
  · simp [Submodule.ext_iff, Pi.mem_spanSubset_iff]
  classical
  refine IsSpannedBy.span (Set.forall_mem_image.2 fun i _ ↦ ⟨Pi.single i 1, ?_⟩)
  simp [funext_iff, Pi.single_apply, apply_ite (Int.natAbs · ≤ X), one_le]

/-- The whole space is spanned by vectors of size at most `X`, for every `X ≥ 1`. -/
theorem spanSizeLE_top (one_le : 1 ≤ X := by small) :
    (⊤ : Submodule ℚ (ι → ℚ)).SpanSizeLE X := by
  simpa using spanSizeLE_pi_bot ∅ one_le

/-- Let `σ` be a scale (`GrowthScale`). Let `U ⊆ ℚ^ι` be spanned by vectors of size at most `σ s`,
with `card ι ≤ σ.dim s`. Its image under an integer matrix with entries at most `σ s` in absolute
value is spanned by vectors of size at most `σ (s + 2)`. -/
theorem SpanSizeLE.map (hU : U.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    {A : Matrix κ ι ℤ} (small : ∀ i j, (A i j).natAbs ≤ σ s) :
    (U.map (A.map ((↑) : ℤ → ℚ)).mulVecLin).SpanSizeLE (σ (s + 2)) :=
  hU.map_of_forall _ fun a a_small ↦ ⟨A *ᵥ a, (A.intCast_comp_mulVec a).symm, fun i ↦ by small⟩

/-- For every scale `σ` and all large `s`, a given subspace of `ℚ^ι` is spanned by vectors of size
at most `σ s`. -/
theorem eventually_spanSizeLE (U : Submodule ℚ (ι → ℚ)) (σ : GrowthScale) :
    ∀ᶠ s in .atTop, U.SpanSizeLE (σ s) := by
  -- Clear the denominators of finitely many generators.
  obtain ⟨S, rfl⟩ := IsNoetherian.noetherian U
  choose d pos a eq using exists_intCast_eq_nsmul (ι := ι)
  have small : ∀ᶠ s in .atTop, ∀ x ∈ S, ∀ i, (a x i).natAbs ≤ σ s := by
    simp only [Filter.eventually_all_finset, Filter.eventually_all]
    exact fun _ _ _ ↦ σ.strictMono.tendsto_atTop.eventually_ge_atTop _
  exact small.mono fun _ le ↦ spanSizeLE_span_of_nsmul fun x hx ↦ ⟨_, pos x, _, eq x, le x hx⟩

/-! ### Small bases -/

/-- A subspace of `K^ι` spanned by integral vectors with a property `p` has a basis of such vectors,
the columns of an integer matrix with at most `card ι` columns. -/
theorem IsSpannedBy.exists_matrix_range_eq {K : Type*} [Field K] {U : Submodule K (ι → K)}
    {p : (ι → K) → Prop} (hU : U.IsSpannedBy fun x ↦ (∃ a : ι → ℤ, (↑) ∘ a = x) ∧ p x) :
    ∃ r ≤ Fintype.card ι, ∃ B : Matrix ι (Fin r) ℤ, (∀ j, p ((↑) ∘ B.col j)) ∧
      (B.map (↑)).mulVecLin.range = U ∧ (B.map ((↑) : ℤ → K)).mulVec.Injective := by
  obtain ⟨v, hv, spans, independent⟩ := hU.exists_basis
  choose integral property using hv
  choose a eq using integral
  obtain rfl := funext eq
  exact ⟨_, by simpa using independent.fintype_card_le_finrank, (of a)ᵀ, property,
    (range_mulVecLin _).trans spans, mulVec_injective_iff.2 independent⟩

/-- A subspace of `ℚ^ι` spanned by vectors of size at most `X` has a basis of such vectors, the
columns of an integer matrix with at most `card ι` columns. -/
theorem SpanSizeLE.exists_matrix_range_mulVecLin_eq (hU : U.SpanSizeLE X) :
    ∃ r ≤ Fintype.card ι, ∃ B : Matrix ι (Fin r) ℤ, (∀ i j, (B i j).natAbs ≤ X) ∧
      (B.map (↑)).mulVecLin.range = U ∧ (B.map ((↑) : ℤ → ℚ)).mulVec.Injective := by
  have spanned : U.IsSpannedBy fun x ↦ (∃ a : ι → ℤ, (↑) ∘ a = x) ∧ ∀ i, (x i).num.natAbs ≤ X :=
    IsSpannedBy.mono hU fun _ ⟨a, eq, small⟩ ↦ ⟨⟨a, eq.symm⟩, by simpa [eq]⟩
  simpa [forall_comm (α := ι)] using spanned.exists_matrix_range_eq

/-- A subspace spanned by vectors of size at most `X` is the range of a square integer matrix with
entries at most `X` in absolute value. -/
theorem SpanSizeLE.exists_range_eq (hU : U.SpanSizeLE X) :
    ∃ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ X) ∧ (A.map (↑)).mulVecLin.range = U := by
  -- The small integer vectors of `U` include `0`, and `card ι` of them span `U`. They are the
  -- columns.
  let S := {a : ι → ℤ | (↑) ∘ a ∈ U ∧ ∀ i, (a i).natAbs ≤ X}
  obtain ⟨A, mem, spans⟩ := exists_span_image_le (show 0 ∈ S by simp [S]) fun a ↦ ((↑) ∘ a : ι → ℚ)
  refine ⟨(of A)ᵀ, fun i j ↦ (mem j).2 i, (range_mulVecLin _).trans (span_eq_of_le U ?_ ?_)⟩
  · exact Set.range_subset_iff.2 fun i ↦ (mem i).1
  · exact hU.trans ((span_mono (by grind)).trans spans)

/-- If a subspace is spanned by vectors of size at most `X`, its orthogonal complement for the dot
product is the kernel of a square integer matrix with entries at most `X` in absolute value. -/
theorem SpanSizeLE.exists_ker_eq_perp [DecidableEq ι] (hU : U.SpanSizeLE X) :
    ∃ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ X) ∧ (A.map (↑)).mulVecLin.ker = perp 1 U := by
  -- The complement of the range of `A` is the kernel of its transpose.
  obtain ⟨A, small, rfl⟩ := hU.exists_range_eq
  refine ⟨Aᵀ, fun i j ↦ small j i, ext fun x ↦ ?_⟩
  simp [mem_perp_range, transpose_map, mulVec_transpose]

/-- Let `σ` be a scale (`GrowthScale`). If `card ι ≤ σ.dim s`, then at most `σ (s + 4)` subspaces of
`ℚ^ι` are spanned by vectors of size at most `σ s`. -/
theorem encard_spanSizeLE_le (card : Fintype.card ι ≤ σ.dim s) :
    {U : Submodule ℚ (ι → ℚ) | U.SpanSizeLE (σ s)}.encard ≤ σ (s + 4) := by
  -- Each is the range of a small square matrix.
  obtain ⟨T, card_le, mem⟩ := exists_finset_card_le_forall_mem_of_natAbs_le card
  let range (A : Matrix ι ι ℤ) : Submodule ℚ (ι → ℚ) := (A.map (↑)).mulVecLin.range
  calc _ ≤ (range '' T).encard := Set.encard_le_encard fun U hU =>
        (SpanSizeLE.exists_range_eq hU).imp fun A ↦ .imp_left (mem A)
    _ ≤ (T : Set (Matrix ι ι ℤ)).encard := Set.encard_image_le _ _
    _ ≤ σ (s + 4) := by simpa using card_le

/-! ### Equations -/

/-- **Cramer's rule** for kernels. Let `σ` be a scale (`GrowthScale`: bounds `σ s` for sizes and
`σ.dim s` for dimensions, with `σ s ^ σ.dim s ≤ σ (s + 1)`). Let `A` be an integer matrix with at
most `σ.dim s` columns and entries at most `σ s` in absolute value. Over any field its kernel `U` is
spanned by integer vectors with entries at most `σ (s + 3)`. -/
theorem spanSizeLE_of_mem_iff_mulVec_eq_zero {K : Type*} [Field K] {U : Submodule K (ι → K)}
    {A : Matrix κ ι ℤ} (card : Fintype.card ι ≤ σ.dim s) (small : ∀ k i, (A k i).natAbs ≤ σ s)
    (mem_iff : ∀ x, x ∈ U ↔ A.map (↑) *ᵥ x = 0) : U.SpanSizeLE (σ (s + 3)) := by
  -- The kernel is spanned by columns of adjugates of small integer matrices `G`. These are
  -- integral and small.
  classical
  let φ := Int.castRingHom K
  let T := (φ ∘ ·) '' {a : ι → ℤ | ∀ i, (a i).natAbs ≤ σ s}
  have units (i) : Pi.single i 1 ∈ T :=
    ⟨Pi.single i 1, by grind [σ.one_le s], funext (by simp [Pi.single_apply])⟩
  obtain rfl : U = (A.map φ).mulVecLin.ker := ext mem_iff
  refine ((A.map φ).isSpannedBy_adjugate_col (T := T) (fun k ↦ ⟨A k, small k, rfl⟩) units).mono ?_
  rintro _ ⟨G₀, rows, j, rfl⟩
  -- Row by row, `G₀` is the image of a small integer matrix `G`.
  choose G G_le eq using rows
  obtain rfl : φ.mapMatrix (of G) = G₀ := funext eq
  rw [← φ.map_adjugate]
  exact ⟨(of G).adjugate.col j, rfl, fun i ↦ (σ.natAbs_adjugate_le card G_le i j).trans (by small)⟩

/-- Let `σ` be a scale (`GrowthScale`). If `U ⊆ ℚ^ι` is spanned by vectors of size at most `σ s` and
`card ι ≤ σ.dim s`, then its orthogonal complement for the dot product is spanned by vectors of size
at most `σ (s + 3)`. -/
theorem SpanSizeLE.perp_one [DecidableEq ι] (hU : U.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : (perp 1 U).SpanSizeLE (σ (s + 3)) :=
  have ⟨_, small, eq⟩ := hU.exists_ker_eq_perp
  eq ▸ spanSizeLE_of_mem_iff_mulVec_eq_zero card small fun _ ↦ .rfl

/-- In dimension at most `σ.dim s`, a rational subspace spanned by integer vectors with entries at
most `σ s` is the kernel of a square integer matrix with entries at most `σ (s + 3)` in absolute
value. -/
theorem SpanSizeLE.exists_ker_eq (hU : U.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : ∃ A : Matrix ι ι ℤ, (∀ i j, (A i j).natAbs ≤ σ (s + 3)) ∧
      LinearMap.ker (A.map ((↑) : ℤ → ℚ)).mulVecLin = U := by
  -- It is the complement of its complement.
  classical
  simpa only [perp_perp isUnit_one isSymm_one] using (hU.perp_one card).exists_ker_eq_perp

/-- Let `σ` be a scale (`GrowthScale`). If each member of a set of subspaces of `ℚ^ι` is spanned by
vectors of size at most `σ s` and `card ι ≤ σ.dim s`, then their intersection is spanned by vectors
of size at most `σ (s + 6)`. -/
theorem spanSizeLE_sInf {S : Set (Submodule ℚ (ι → ℚ))}
    (small : ∀ U ∈ S, U.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s) :
    (sInf S).SpanSizeLE (σ (s + 6)) := by
  -- Collect the equations of all members in one matrix.
  choose A A_le ker using fun U : S ↦ (small U U.2).exists_ker_eq card
  refine spanSizeLE_of_mem_iff_mulVec_eq_zero (A := of fun p : S × ι ↦ A p.1 p.2) (by small)
    (fun _ _ ↦ A_le ..) fun x ↦ ?_
  simp [sInf_eq_iInf', ← ker, funext_iff, mulVec]

theorem SpanSizeLE.inf (hU : U.SpanSizeLE (σ s)) (hV : V.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) : (U ⊓ V).SpanSizeLE (σ (s + 6)) := by
  simpa using spanSizeLE_sInf (S := {U, V}) (by simp [hU, hV]) card

variable [Fintype κ] {W : Submodule ℚ (κ → ℚ)}

/-- Let `σ` be a scale (`GrowthScale`), and let `W` be spanned by vectors of size at most `σ s`. Let
the integer matrices `A t` have at most `σ.dim s` rows and columns and entries at most `σ s` in
absolute value. Then the space of vectors that all `A t` map into `W` is spanned by vectors of size
at most `σ (s + 8)`. -/
theorem SpanSizeLE.iInf_comap (hW : W.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (card' : Fintype.card κ ≤ σ.dim s) {τ : Type*} {A : τ → Matrix κ ι ℤ}
    (small : ∀ t i j, (A t i j).natAbs ≤ σ s) :
    (⨅ t, W.comap ((A t).map (↑)).mulVecLin).SpanSizeLE (σ (s + 8)) := by
  -- If `W` is the kernel of `B`, this is the common kernel of the `B (A t)`. Their entries are at
  -- most `σ (s + 5)`.
  obtain ⟨B, B_le, rfl⟩ := hW.exists_ker_eq card'
  refine spanSizeLE_of_mem_iff_mulVec_eq_zero (A := of fun p : τ × κ ↦ (B * A p.1) p.2)
    (by small) (fun _ _ ↦ by small) fun z ↦ ?_
  calc _ ↔ ∀ t, (B * A t).map (↑) *ᵥ z = 0 := by simp [map_mul_intCast]
    _ ↔ _ := by simp [funext_iff, mulVec]

/-- The case of one matrix: the preimage of a small subspace under a small matrix is small. -/
theorem SpanSizeLE.comap (hW : W.SpanSizeLE (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (card' : Fintype.card κ ≤ σ.dim s) {A : Matrix κ ι ℤ}
    (small : ∀ i j, (A i j).natAbs ≤ σ s) :
    (W.comap (A.map ((↑) : ℤ → ℚ)).mulVecLin).SpanSizeLE (σ (s + 8)) := by
  simpa using hW.iInf_comap card card' fun _ : Unit ↦ small

/-- **Transporters.** Let `σ` be a scale (`GrowthScale`), and let `ι` and `κ` have at most `σ.dim s`
elements. Let `W ⊆ ℚ^κ` and `T ⊆ ℚ^μ` be spanned by vectors of sizes at most `σ s` and `X`. Let the
linear map `m` from `ℚ^μ` to `κ × ι` matrices send each integer vector `a` to an integer matrix
`A a`, whose entries are at most `σ s` if `a` has size at most `X`. Then the space `U ⊆ ℚ^ι` of the
vectors that all `m a`, `a ∈ T`, map into `W` is spanned by vectors of size at most `σ (s + 8)`. -/
theorem SpanSizeLE.of_mem_iff_forall_mulVec_mem (hW : W.SpanSizeLE (σ s))
    (card : Fintype.card ι ≤ σ.dim s) (card' : Fintype.card κ ≤ σ.dim s)
    {μ : Type*} {T : Submodule ℚ (μ → ℚ)} (hT : T.SpanSizeLE X)
    (m : (μ → ℚ) →ₗ[ℚ] Matrix κ ι ℚ) {A : (μ → ℤ) → Matrix κ ι ℤ}
    (integral : ∀ a : μ → ℤ, (A a).map Int.cast = m (Int.cast ∘ a))
    (small : ∀ a, (∀ i, (a i).natAbs ≤ X) → ∀ i j, (A a i j).natAbs ≤ σ s)
    (mem_iff : ∀ z, z ∈ U ↔ ∀ a ∈ T, m a *ᵥ z ∈ W) : U.SpanSizeLE (σ (s + 8)) := by
  -- The condition is linear in `a`, so it is enough to ask it for the small generators of `T`.
  obtain ⟨S, S_small, rfl⟩ := hT.exists_eq_span
  convert hW.iInf_comap card card' fun a : S ↦ small a (S_small a a.2)
  ext z
  calc z ∈ U ↔ span ℚ _ ≤ W.comap ((mulVecBilin ℚ ℚ).flip z ∘ₗ m) := mem_iff z
    _ ↔ _ := by simp [span_le, Set.subset_def, integral]

end Submodule
