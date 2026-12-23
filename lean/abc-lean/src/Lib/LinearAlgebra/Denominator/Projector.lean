import Lib.LinearAlgebra.BaseChange.MatrixSpan
import Lib.LinearAlgebra.Spectrum.Real
import Lib.LinearAlgebra.PositiveForm.WeaklyReduced
import Lib.LinearAlgebra.Aeval
import Lib.LinearAlgebra.Rank.Factorization

/-!
# Orthogonal projections and their denominators

This file compares two heights of a subspace `U` of `ℚⁿ`: the size of integer vectors that span it,
and the denominator `N` of the projection `π` onto `U` along its orthogonal complement for a
bilinear form `G` (`Matrix.orthogonalProj`). Under the conditions below, if one is at most `X ≥ 2`,
the other is at most `X ^ (n ^ O(1))`. The statements write these bounds as `σ s` and `σ (s + c)`,
for a sequence `σ` with `σ s ^ σ.dim s ≤ σ (s + 1)` and `n ≤ σ.dim s` (a `GrowthScale`).

Generators bound `N` by Cramer's rule, if `G` has integer entries at most `X`
(`den_orthogonalProj_le_of_spanSizeLE`). For the converse, `π` must also be orthogonal for a
positive definite real form `Q`, as when `G` is a polarisation and `Q` its Hodge metric, and `Q`
must be reduced in a weak sense (`spanSizeLE_of_den_orthogonalProj_le`). If `π` is orthogonal
for two such forms, an integral isometry between them that is `1` modulo `3 N²` keeps `U`
(`mulVec_mem_of_isometry`). Users include `Lib.Hermitian.Basic` and
`Lib.Hermitian.Slice.Denominator`.
-/

noncomputable section

open Submodule

namespace Matrix

variable {ι κ R K : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] in
/-- Casting an integer matrix to a ring commutes with multiplication by a natural number. -/
theorem map_intCast_nsmul_eq_smul {R : Type*} [Ring R] (k : ℕ) (A : Matrix ι ι ℤ) :
    (k • A).map ((↑) : ℤ → R) = (k : R) • A.map (↑) := by
  ext
  simp [-nsmul_eq_mul]

/-! ### Orthogonal complements -/

section Ring

variable [CommRing R] {G : Matrix ι ι R} {G' : Matrix κ κ R} {U : Submodule R (ι → R)}
  {U' : Submodule R (κ → R)} {a : ι → R}

/-- Let `A'` be adjoint to `A`, in the sense that `G' A = A'ᵀ G`. If `A'` maps `U'` into `U`, then
`A` maps the orthogonal complement of `U` into that of `U'`. -/
theorem mulVec_mem_perp {A : Matrix κ ι R} {A' : Matrix ι κ R} (adjoint : G' * A = A'ᵀ * G)
    (maps : ∀ x ∈ U', A' *ᵥ x ∈ U) (ha : a ∈ G.perp U) : A *ᵥ a ∈ G'.perp U' :=
  mem_perp.2 fun x hx ↦ by
    rw [mulVec_mulVec, adjoint, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
      mem_perp.1 ha _ (maps x hx)]

/-- If `Aᵀ G = -G A` and `A` maps `U` into `W`, then `A` maps the orthogonal complement of `W` into
that of `U`. -/
theorem mulVec_mem_perp_of_skew {A : Matrix ι ι R} {W} (skew : Aᵀ * G = -(G * A))
    (maps : ∀ x ∈ U, A *ᵥ x ∈ W) (ha : a ∈ G.perp W) : A *ᵥ a ∈ G.perp U :=
  mulVec_mem_perp (A' := -A) (by simp [skew]) (by simpa [neg_mulVec] using maps) ha

variable (G U) in
/-- The form `G` is nondegenerate on `U`: no nonzero vector of `U` is orthogonal to all of `U`. -/
abbrev NondegenerateOn : Prop := Disjoint U (G.perp U)

end Ring

section Field

variable [Field K] {G : Matrix ι ι K} {G' : Matrix κ κ K} {U : Submodule K (ι → K)}
  {U' : Submodule K (κ → K)} {a x : ι → K} (L : Type)

variable [Field L] [Algebra K L]

/-- A form is nondegenerate on the span of `U` over an extension field if and only if it is
nondegenerate on `U`. -/
theorem nondegenerateOn_piBaseChange_iff :
    (G.map (algebraMap K L)).NondegenerateOn (U.piBaseChange L) ↔ G.NondegenerateOn U := by
  simp only [NondegenerateOn, perp_piBaseChange, disjoint_iff_inf_le, ← piBaseChange_inf]
  rw [← piBaseChange_bot (K := K), piBaseChange_le_piBaseChange_iff]

alias ⟨_, NondegenerateOn.piBaseChange⟩ := nondegenerateOn_piBaseChange_iff

/-! ### Projections -/

/-- If `G` is nondegenerate on `U`, the whole space is the direct sum of `U` and its orthogonal
complement. -/
theorem NondegenerateOn.isCompl (hU : G.NondegenerateOn U) : IsCompl U (G.perp U) :=
  ⟨hU, codisjoint_iff.2 <| eq_top_of_disjoint _ _
    (le_self_add.trans (G.toBilin'.finrank_add_finrank_orthogonal' U).ge) hU⟩

variable (G U) in
open Classical in
/-- The matrix of the projection onto `U` along its orthogonal complement for the form `G`. It is
defined to be zero if `G` degenerates on `U`. -/
protected def orthogonalProj : Matrix ι ι K :=
  if hU : G.NondegenerateOn U then (U.projection _ hU.isCompl).toMatrix' else 0

/-- The projection onto `U` is zero if `G` degenerates on `U`. -/
theorem orthogonalProj_eq_zero (hU : ¬ G.NondegenerateOn U) : G.orthogonalProj U = 0 :=
  dite_eq_right hU

/-- The projection of a vector lies in `U`. -/
theorem orthogonalProj_mem (x : ι → K) : G.orthogonalProj U *ᵥ x ∈ U := by
  rw [Matrix.orthogonalProj]
  split_ifs <;> simp

namespace NondegenerateOn

variable (hU : G.NondegenerateOn U)
include hU

/-- Let `G` be nondegenerate on `U`. The projection of `x` is `a` if and only if `a ∈ U` and `x - a`
is orthogonal to `U`. -/
theorem orthogonalProj_eq_iff : G.orthogonalProj U *ᵥ x = a ↔ a ∈ U ∧ x - a ∈ G.perp U := by
  have compl := hU.isCompl
  rw [Matrix.orthogonalProj, dite_eq_left hU, LinearMap.toMatrix'_mulVec]
  refine ⟨fun eq ↦ eq ▸ ⟨U.projection_apply_mem compl x, U.sub_projection_mem compl x⟩,
    fun ⟨mem, perp⟩ ↦ ?_⟩
  simpa [sub_eq_zero, U.projection_apply_of_mem_left compl mem] using
    U.projection_apply_of_mem_right compl perp

/-- If `G` is nondegenerate on `U`, a vector minus its projection is orthogonal to `U`. -/
theorem sub_orthogonalProj_mem (x : ι → K) :
    x - G.orthogonalProj U *ᵥ x ∈ G.perp U := (hU.orthogonalProj_eq_iff.1 rfl).2

/-- If `G` is nondegenerate on `U`, the projection fixes exactly the vectors of `U`. -/
theorem orthogonalProj_eq_self_iff : G.orthogonalProj U *ᵥ x = x ↔ x ∈ U := by
    simp [hU.orthogonalProj_eq_iff]

/-- If `G` is nondegenerate on `U`, a matrix that commutes with the projection onto `U` keeps
`U`. -/
theorem mulVec_mem_of_commute {A} (commute : Commute A (G.orthogonalProj U)) (hx : x ∈ U) :
    A *ᵥ x ∈ U := by
  rw [← hU.orthogonalProj_eq_self_iff.2 hx, mulVec_mulVec, commute, ← mulVec_mulVec]
  exact orthogonalProj_mem _

/-- If `G` is nondegenerate on `U`, the kernel of the projection is the orthogonal complement of
`U`. -/
theorem orthogonalProj_eq_zero_iff : G.orthogonalProj U *ᵥ x = 0 ↔ x ∈ G.perp U := by
    simp [hU.orthogonalProj_eq_iff]

/-- If `G` is nondegenerate on `U`, the image of the projection is `U`. -/
theorem range_orthogonalProj : (G.orthogonalProj U).mulVecLin.range = U :=
  le_antisymm (Set.forall_mem_range.2 orthogonalProj_mem) fun x hx ↦
    ⟨x, hU.orthogonalProj_eq_self_iff.2 hx⟩

/-- If `G` is nondegenerate on `U` and `a ∈ U`, the value `aᵀ G x` does not change when `x` is
replaced by its projection. -/
theorem dotProduct_orthogonalProj (ha : a ∈ U) (x : ι → K) :
    a ⬝ᵥ G *ᵥ G.orthogonalProj U *ᵥ x = a ⬝ᵥ G *ᵥ x := by
  rw [eq_comm, ← sub_eq_zero, ← dotProduct_sub, ← mulVec_sub,
    mem_perp.1 (hU.sub_orthogonalProj_mem x) a ha]

variable {B : Matrix ι κ K} (injective : Function.Injective B.mulVec)
    (range_eq : B.mulVecLin.range = U)
include injective range_eq

/-- If `G` is nondegenerate on `U` and the columns of `B` are a basis of `U`, the Gram matrix
`Bᵀ G B` has nonzero determinant. -/
theorem det_gram_ne_zero : (Bᵀ * G * B).det ≠ 0 := by
  rw [Ne, ← exists_mulVec_eq_zero_iff]
  rintro ⟨c, ne, zero⟩
  subst range_eq
  have image : B *ᵥ c = 0 := hU.le_bot ⟨⟨c, rfl⟩, mem_perp_range.2 (by rwa [mulVec_mulVec])⟩
  exact ne (injective (by rw [image, mulVec_zero]))

/-- **Gram's formula.** If `G` is nondegenerate on `U` and the columns of `B` are a basis of `U`,
the projection onto `U` is `B (Bᵀ G B)⁻¹ Bᵀ G`. -/
theorem orthogonalProj_eq_mul_inv_gram_mul :
    G.orthogonalProj U = B * ((Bᵀ * G * B)⁻¹ * (Bᵀ * G)) := by
  refine ext_iff_mulVec.2 fun x ↦ hU.orthogonalProj_eq_iff.2 ⟨range_eq.le ⟨_, mulVec_mulVec ..⟩, ?_⟩
  rw [← range_eq, mem_perp_range, mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc,
    mul_nonsing_inv_cancel_left _ _ (hU.det_gram_ne_zero injective range_eq).isUnit, sub_self]

end NondegenerateOn

variable (G U) in
/-- The projection is equal to its square. -/
theorem isIdempotentElem_orthogonalProj : IsIdempotentElem (G.orthogonalProj U) := by
  by_cases hU : G.NondegenerateOn U
  · exact ext_iff_mulVec.2 fun x ↦ by
      simpa using hU.orthogonalProj_eq_self_iff.2 (orthogonalProj_mem x)
  · exact orthogonalProj_eq_zero hU ▸ .zero

/-- For a symmetric or skew form the projection is self-adjoint. -/
theorem transpose_orthogonalProj_mul (symm : Gᵀ = G ∨ Gᵀ = -G) :
    (G.orthogonalProj U)ᵀ * G = G * G.orthogonalProj U := by
  -- If the form degenerates on `U`, the projection is zero.
  obtain hU | hU := em' (G.NondegenerateOn U)
  · simp [orthogonalProj_eq_zero hU]
  set π := G.orthogonalProj U
  have left : πᵀ * G * π = πᵀ * G := toBilin'.injective <| LinearMap.ext₂ fun x y ↦ by
    simpa [toBilin'_apply', dotProduct_mulVec x, vecMul_transpose, ← mulVec_mulVec] using
      hU.dotProduct_orthogonalProj (orthogonalProj_mem x) y
  have right : πᵀ * Gᵀ * π = Gᵀ * π := by simpa [mul_assoc] using congrArg transpose left
  obtain symm | symm := symm <;> simpa [symm, left] using right

/-- Let `A` map `U` into `U'` and the orthogonal complement of `U` into that of `U'`, and let the
forms be nondegenerate on both subspaces or on neither. Then `A π = π' A` for the projections `π`,
`π'` onto `U`, `U'`. -/
theorem mul_orthogonalProj_comm (iff : G'.NondegenerateOn U' ↔ G.NondegenerateOn U)
    {A : Matrix κ ι K} (maps : ∀ x ∈ U, A *ᵥ x ∈ U')
    (maps' : ∀ x ∈ G.perp U, A *ᵥ x ∈ G'.perp U') :
    A * G.orthogonalProj U = G'.orthogonalProj U' * A := by
  by_cases hU : G.NondegenerateOn U
  · refine ext_iff_mulVec.2 fun x ↦ ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, eq_comm, (iff.2 hU).orthogonalProj_eq_iff, ← mulVec_sub]
    exact ⟨maps _ (orthogonalProj_mem x), maps' _ (hU.sub_orthogonalProj_mem x)⟩
  · -- Both projections are zero.
    simp [orthogonalProj_eq_zero, hU, iff]

/-- A matrix `A` with `Aᵀ G = -G A` that maps `U` into itself commutes with the projection onto
`U`. -/
theorem commute_orthogonalProj_of_skew {A : Matrix ι ι K} (skew : Aᵀ * G = -(G * A))
    (maps : ∀ x ∈ U, A *ᵥ x ∈ U) : Commute A (G.orthogonalProj U) :=
  mul_orthogonalProj_comm .rfl maps fun _ ↦ mulVec_mem_perp_of_skew skew maps

/-- Let `g` be invertible with `gᵀ G' g = c G` and `c ≠ 0`. If it maps `U` onto `U'`, then it
conjugates the projection onto `U` for `G` to that onto `U'` for `G'`. -/
theorem semiconjBy_orthogonalProj {G' U'} {g : GL ι K} {c : K} (ne : c ≠ 0)
    (similitude : g.1ᵀ * G' * g.1 = c • G) (image : U.map g.1.mulVecLin = U') :
    SemiconjBy g.1 (G.orthogonalProj U) (G'.orthogonalProj U') := by
  -- It keeps orthogonality, so the forms are nondegenerate on both subspaces or on neither.
  subst image
  have perp {x} : g.1 *ᵥ x ∈ G'.perp (U.map g.1.mulVecLin) ↔ x ∈ G.perp U := by
    simp [mem_perp, ← dotProduct_transpose_mul_mul_mulVec, similitude, smul_mulVec, ne,
      -mulVec_mulVec]
  refine mul_orthogonalProj_comm ?_ (fun _ ↦ mem_map_of_mem) fun _ ↦ perp.2
  simp [disjoint_def, perp, (mulVec_injective_of_isUnit g.isUnit).eq_iff' (mulVec_zero _)]

variable (G U) in
/-- Projections commute with extension of scalars. -/
theorem map_orthogonalProj : (G.orthogonalProj U).map (algebraMap K L) =
    (G.map (algebraMap K L)).orthogonalProj (U.piBaseChange L) := by
  by_cases hU : G.NondegenerateOn U
  · -- Let `π` be the projection over `K`. We need `π x ∈ U_L` and `x - π x ∈ (U^⊥)_L`.
    refine ext_iff_mulVec.2 fun x ↦ .symm ?_
    rw [(hU.piBaseChange L).orthogonalProj_eq_iff, perp_piBaseChange]
    -- Their components along `φ : L →ₗ[K] K` are `π (φ x) ∈ U` and `φ x - π (φ x) ∈ U^⊥`.
    simp only [mem_piBaseChange_iff_forall_comp_mem, map_comp_sub, comp_map_mulVec]
    exact ⟨fun φ ↦ orthogonalProj_mem (φ ∘ x), fun φ ↦ hU.sub_orthogonalProj_mem (φ ∘ x)⟩
  · -- The form degenerates over `L` too, so both projections are zero.
    simp [orthogonalProj_eq_zero, hU, nondegenerateOn_piBaseChange_iff]

end Field

/-! ### Denominators -/

variable {U V : Submodule ℚ (ι → ℚ)} {σ : GrowthScale} {s : ℕ}

omit [DecidableEq ι] [DecidableEq κ] in
/-- The numerator of a rational matrix `A` is `A.den` times `A`, over any division ring of
characteristic zero. -/
theorem map_num_eq_smul [DivisionRing K] [CharZero K] (A : Matrix ι κ ℚ) :
    A.num.map (↑) = (A.den : K) • A.map ((↑) : ℚ → K) :=
  (map_num_eq_den_smul_map (Rat.castHom K) A).trans (Nat.cast_smul_eq_nsmul ..).symm

omit [DecidableEq ι] [DecidableEq κ] in
/-- The linear map of the numerator of a rational matrix `A` is `A.den` times that of `A`. -/
theorem mulVecLin_map_num (A : Matrix ι κ ℚ) :
    (A.num.map (↑)).mulVecLin = (A.den : ℚ) • A.mulVecLin :=
  LinearMap.ext fun _ ↦ by simp [map_num_eq_smul]

omit [DecidableEq ι] [DecidableEq κ] in
/-- If `A = d X` is an integer matrix and `d ≠ 0` is an integer, the denominator of `X` is at most
`|d|`, and each entry of its numerator is at most the corresponding entry of `A` in absolute
value. -/
theorem den_le_and_natAbs_num_le {X : Matrix ι κ ℚ} {A : Matrix ι κ ℤ} {d : ℤ} (ne : d ≠ 0)
    (multiple : A.map (↑) = (d : ℚ) • X) :
    X.den ≤ d.natAbs ∧ ∀ i j, (X.num i j).natAbs ≤ (A i j).natAbs := by
  -- The denominator divides `d`, as `|d| X = ± A` is integral. Let `k` be the quotient.
  obtain ⟨k, rfl⟩ : (X.den : ℤ) ∣ d := by
    refine Int.natCast_dvd.2 (den_dvd_iff_exists_map_intCast_eq_smul.2 ⟨d.sign • A, ?_⟩)
    rw [Matrix.map_smul _ _ (by simp), multiple, ← smul_assoc]
    simp [← Int.cast_mul]
  -- Then `A` is `k` times the numerator, and `|k| ≥ 1` gives both bounds.
  obtain rfl : A = k • X.num := map_injective (Int.cast_injective (α := ℚ)) <| by
    simp [Matrix.map_smul, multiple, map_num_eq_smul, ← smul_assoc, mul_comm]
  have pos : 0 < k.natAbs := Int.natAbs_pos.2 (right_ne_zero_of_mul ne)
  simp [Int.natAbs_mul, Nat.le_mul_of_pos_right _ pos, Nat.le_mul_of_pos_left _ pos]

/-- Let `S` be a ring that contains `ℚ` and a ring `R` of integral elements with `ℚ ∩ R = ℤ`, such
as `S = ℚ` and `R = ℤ`, or the finite adeles and `ℤ̂`. Rational matrices that are conjugate over `S`
under `GL ι R` have the same denominator. -/
theorem den_eq_of_semiconjBy {S : Type} [CommRing R] [CommRing S] {f : R →+* S} {φ : ℚ →+* S}
    (integer : ∀ q r, φ q = f r → ∃ m : ℤ, q = m) {A A' : Matrix ι ι ℚ} {g : GL ι R}
    (conj : SemiconjBy (g.map f).1 (A.map φ) (A'.map φ)) : A'.den = A.den := by
  suffices dvd : ∀ {A A' : Matrix ι ι ℚ} {g : GL ι R},
      SemiconjBy (g.map f).1 (A.map φ) (A'.map φ) → A'.den ∣ A.den from
    (dvd conj).antisymm (dvd (g := g⁻¹) conj.units_inv_symm_left)
  intro A A' g conj
  -- Multiplied by the denominator of `A`, the matrix `A' = g A g⁻¹` has its entries in `R`.
  have integral : (A.den • A').map φ = (g.1 * A.num.map Int.cast * g⁻¹.1).map f := by
    rw [Matrix.map_smul _ _ (map_nsmul φ _), ← (Units.mul_inv_eq_iff_eq_mul _).2 conj.eq]
    simp [map_num_eq_den_smul_map φ, Function.comp_def, ← map_inv, -nsmul_eq_mul, -coe_units_inv]
  refine den_dvd_iff.2 fun i j ↦ Rat.den_dvd_iff_exists_intCast_eq.2 ?_
  simpa [eq_comm] using integer _ _ (congrFun₂ integral i j)

/-- If an integral change of basis `g` is an isometry and maps `U` onto `V`, then the orthogonal
projections onto `U` and `V` have the same denominator. -/
theorem den_orthogonalProj_eq {G G' : Matrix ι ι ℚ} {g : GL ι ℤ}
    (isometry : (g.1.map (↑))ᵀ * G' * g.1.map (↑) = G)
    (image : U.map (g.1.map (↑)).mulVecLin = V) :
    (G'.orthogonalProj V).den = (G.orthogonalProj U).den :=
  den_eq_of_semiconjBy (f := Int.castRingHom ℚ) (φ := .id ℚ) (fun _ m eq ↦ ⟨m, eq⟩)
    (semiconjBy_orthogonalProj one_ne_zero (isometry.trans (one_smul ..).symm) image)

/-- If `G` is nondegenerate on `U`, the columns of the numerator of the projection onto `U` span `U`
over `ℚ`. -/
theorem NondegenerateOn.range_num_orthogonalProj {G : Matrix ι ι ℚ} (hU : G.NondegenerateOn U) :
    ((G.orthogonalProj U).num.map (↑)).mulVecLin.range = U := by
  rw [mulVecLin_map_num, LinearMap.range_smul _ _ (mod_cast den_ne_zero _), hU.range_orthogonalProj]

section Small

variable {G' : Matrix ι ι ℚ} {G : Matrix ι ι ℤ} (integral : G.map (↑) = G')
  (card : Fintype.card ι ≤ σ.dim s) (spanned : U.SpanSizeLE (σ s))
  (small : ∀ i j, (G i j).natAbs ≤ σ s)
include integral card spanned small

/-- **Gram's formula in integers.** Let the form `G'` with the integer matrix `G` be nondegenerate
on `U ⊆ ℚⁿ`, let `G` and some integer vectors spanning `U` have entries at most `σ s` in absolute
value, and let `n ≤ σ.dim s`, for a `GrowthScale` `σ`. Then the orthogonal projection onto `U` is
`B H / d` with `H B / d = 1`: it has the coordinates `H / d` in a basis `B` of `U`. Here `B` and `H`
are integer matrices with entries at most `σ s` and `σ (s + 8)`, and `d ≠ 0` is an integer at most
`σ (s + 6)`. -/
theorem NondegenerateOn.exists_small_mul_eq_smul_orthogonalProj (hU : G'.NondegenerateOn U) :
    ∃ r ≤ Fintype.card ι, ∃ (B : Matrix ι (Fin r) ℤ) (H : Matrix (Fin r) ι ℤ) (d : ℤ), d ≠ 0 ∧
      (H * B).map (↑) = (d : ℚ) • (1 : Matrix _ _ ℚ) ∧
      (B * H).map (↑) = (d : ℚ) • G'.orthogonalProj U ∧ d.natAbs ≤ σ (s + 6) ∧
        (∀ i k, (B i k).natAbs ≤ σ s) ∧ ∀ k i, (H k i).natAbs ≤ σ (s + 8) := by
  -- Let the columns of `B` be a small basis, with the Gram matrix `M`.
  subst integral
  obtain ⟨r, r_le, B, B_le, range_eq, injective⟩ := spanned.exists_matrix_range_mulVecLin_eq
  have r_small := r_le.trans card
  obtain ⟨M, M_eq⟩ : ∃ M, M = Bᵀ * G * B := ⟨_, rfl⟩
  have gram : (B.map ((↑) : ℤ → ℚ))ᵀ * G.map ((↑) : ℤ → ℚ) * B.map ((↑) : ℤ → ℚ) = M.map (↑) := by
    simp [M_eq, map_mul_intCast, transpose_map]
  have det_ne : M.det ≠ 0 := by
    simpa [gram, ← Int.cast_det] using hU.det_gram_ne_zero injective range_eq
  have M_le (k l) : (M k l).natAbs ≤ σ (s + 4) := M_eq ▸ by small
  have adjugate_le (k l) : (M.adjugate k l).natAbs ≤ σ (s + 6) :=
    σ.natAbs_adjugate_le (by small) M_le k l
  -- Take `H = adj(M) Bᵀ G` and `d = det M`.
  refine ⟨r, r_le, B, M.adjugate * (Bᵀ * G), M.det, det_ne, ?_, ?_,
    σ.natAbs_det_le (by small) M_le, B_le, by small⟩
  · -- `H B = adj(M) M = d`
    simp [Matrix.mul_assoc M.adjugate, ← M_eq, adjugate_mul, smul_one_eq_diagonal, -zsmul_eq_mul]
  · -- `B H = d B M⁻¹ Bᵀ G`
    simp [hU.orthogonalProj_eq_mul_inv_gram_mul injective range_eq, gram, inv_map_intCast, det_ne,
      map_mul_intCast, transpose_map]

/-- **Small generators give a small projection.** Let the form `G'` have the integer matrix `G`. Let
`G` and some integer vectors spanning `U ⊆ ℚⁿ` have entries at most `X = σ s` in absolute value.
Then the orthogonal projection onto `U` has denominator at most
`σ (s + 6)`, and its numerator has entries at most `σ (s + 10)` in absolute value. Here `σ s` and
`σ.dim s` are bounds for sizes and dimensions with `σ s ^ σ.dim s ≤ σ (s + 1)` (a `GrowthScale`),
and `n ≤ σ.dim s`. With the slowest such bounds, both results are `X ^ (n ^ O(1))`. -/
theorem den_orthogonalProj_le_of_spanSizeLE :
    letI π := G'.orthogonalProj U
    π.den ≤ σ (s + 6) ∧ ∀ i j, (π.num i j).natAbs ≤ σ (s + 10) := by
  -- If the form degenerates on `U`, the projection is zero. Otherwise `d π = B H` is integral.
  obtain hU | hU := em' (G'.NondegenerateOn U)
  · simp [orthogonalProj_eq_zero hU, σ.one_le]
  obtain ⟨r, r_le, B, H, d, ne, -, multiple, d_le, B_le, H_le⟩ :=
    hU.exists_small_mul_eq_smul_orthogonalProj integral card spanned small
  obtain ⟨den_le, num_le⟩ := den_le_and_natAbs_num_le ne multiple
  exact ⟨den_le.trans d_le, fun i j ↦ (num_le i j).trans (by small [r_le.trans card])⟩

end Small

variable {G : Matrix ι ι ℚ} {Q : Matrix ι ι ℝ}

/-- The real form `Q` is positive definite, and every real vector orthogonal to `U` for the rational
form `G` is orthogonal to `U` for `Q`. The two projections onto `U` then agree, so the projection is
rational and does not increase `Q`. The model is a sub-Hodge structure `U` of a Hodge structure with
polarization `G` and Hodge metric `Q` (`PosDef.sharesOrthogonalComplement`). -/
structure SharesOrthogonalComplement (G : Matrix ι ι ℚ) (Q : Matrix ι ι ℝ)
    (U : Submodule ℚ (ι → ℚ)) : Prop where
  /-- The real form is positive definite. -/
  posDef : Q.PosDef
  /-- A real vector orthogonal to `U` for `G` is orthogonal to `U` for `Q`. -/
  perp_le : (G.map (↑)).perp U.realSpan ≤ Q.perp U.realSpan

/-- A positive definite form is nondegenerate on every subspace. -/
theorem PosDef.nondegenerateOn (hQ : Q.PosDef) (W : Submodule ℝ (ι → ℝ)) : Q.NondegenerateOn W :=
  disjoint_def.2 fun x hx perp ↦ hQ.eq_zero_of_dotProduct_mulVec_self_eq_zero (mem_perp.1 perp x hx)

/-- If `Q(x, y) = G(C x, y)` is positive definite and `C` maps the real span of `U` into itself,
then the orthogonal complement of `U` for `G` is also orthogonal to `U` for `Q`. -/
theorem PosDef.sharesOrthogonalComplement (hQ : Q.PosDef) {C : Matrix ι ι ℝ}
    (eq : Q = Cᵀ * G.map (↑))
    (stable : ∀ x ∈ U.realSpan, C *ᵥ x ∈ U.realSpan) : G.SharesOrthogonalComplement Q U :=
  ⟨hQ, fun _ perp ↦ by simpa using mulVec_mem_perp (A := 1) (by simpa) stable perp⟩

namespace SharesOrthogonalComplement

variable (hU : G.SharesOrthogonalComplement Q U)
include hU

/-- The rational form `G` is nondegenerate on `U`. -/
theorem nondegenerateOn : G.NondegenerateOn U :=
  (nondegenerateOn_piBaseChange_iff ℝ).1 ((hU.posDef.nondegenerateOn _).mono_right hU.perp_le)

/-- The projection onto `U` for `G`, as a real matrix, is the projection onto its real span for
`Q`. -/
theorem map_orthogonalProj : (G.orthogonalProj U).map (↑) = Q.orthogonalProj U.realSpan := by
  -- Its values lie in the span, and a vector minus its value is orthogonal to it for `G`, so for
  -- `Q`.
  have regular := hU.nondegenerateOn.piBaseChange ℝ
  refine (G.map_orthogonalProj U ℝ).trans (ext_iff_mulVec.2 fun x ↦ .symm ?_)
  exact (hU.posDef.nondegenerateOn _).orthogonalProj_eq_iff.2
    ⟨orthogonalProj_mem x, hU.perp_le (regular.sub_orthogonalProj_mem x)⟩

/-- The projection onto `U` is self-adjoint for `Q`. -/
theorem transpose_orthogonalProj_mul :
    ((G.orthogonalProj U).map (↑))ᵀ * Q = Q * (G.orthogonalProj U).map (↑) :=
  hU.map_orthogonalProj ▸ Matrix.transpose_orthogonalProj_mul (.inl hU.posDef.isHermitian)

/-- The projection `π` onto `U` satisfies `Q(π v) ≤ Q(v)`. -/
theorem form_orthogonalProj_le (v : ι → ℝ) :
    (G.orthogonalProj U).map (↑) *ᵥ v ⬝ᵥ Q *ᵥ (G.orthogonalProj U).map (↑) *ᵥ v ≤ v ⬝ᵥ Q *ᵥ v := by
  -- Pythagoras: `Q(π v) + Q(v - π v) = Q(v)`.
  have regular := hU.posDef.nondegenerateOn U.realSpan
  have symm := hU.posDef.isHermitian.isSymm
  have rest := hU.posDef.posSemidef.dotProduct_mulVec_nonneg (v - Q.orthogonalProj U.realSpan *ᵥ v)
  rw [star_trivial, symm.sub_dotProduct_mulVec_sub, symm.dotProduct_mulVec_comm] at rest
  rw [hU.map_orthogonalProj]
  linarith [regular.dotProduct_orthogonalProj (Q.orthogonalProj_mem v) v]

/-- If the projection onto `U` has numerator `e` and denominator `N`, then `Q(e v) ≤ N² Q(v)`. -/
theorem form_num_le (v : ι → ℝ) :
    (G.orthogonalProj U).num.map (↑) *ᵥ v ⬝ᵥ Q *ᵥ (G.orthogonalProj U).num.map (↑) *ᵥ v ≤
    (G.orthogonalProj U).den ^ 2 * (v ⬝ᵥ Q *ᵥ v) := by
  grw [← hU.form_orthogonalProj_le v]
  simp [map_num_eq_smul, smul_mulVec, mulVec_smul, sq, mul_assoc]

/-- **A small denominator gives small generators.** In dimension at most `σ.dim s`, let `Q` be
positive definite, with the same orthogonal complement of `U` as `G`, and weakly reduced with
constant `σ s`, that is, `|Q(m, eᵢ)| ≤ σ s · Q(m, m)` for all integer vectors `m`. If the projection
onto `U` has denominator at most `σ s`, then `U` is spanned by integer vectors with entries at most
`σ (s + 10)` in absolute value. Each step of the scale `σ`, from `s` to `s + 1`, allows raising the
bound to the power `σ.dim s`. -/
theorem spanSizeLE_of_den_orthogonalProj_le (card : Fintype.card ι ≤ σ.dim s)
    (reduced : Q.IsWeaklyReduced (σ s))
    (den : (G.orthogonalProj U).den ≤ σ s) : U.SpanSizeLE (σ (s + 10)) := by
  -- The columns of the numerator `e` span `U`. It is self-adjoint for `Q` and `tr e²` is small, so
  -- its entries are small.
  set e := (G.orthogonalProj U).num
  have adjoint : (e.map (↑))ᵀ * Q = Q * e.map (↑) := by
    simp [e, map_num_eq_smul, hU.transpose_orthogonalProj_mul]
  have idem := Q.isIdempotentElem_orthogonalProj U.realSpan
  have trace_le : trace (R := ℝ) (e.map (↑) * e.map (↑)) ≤
      (G.orthogonalProj U).den ^ 2 * Fintype.card ι := by
    grw [map_num_eq_smul, hU.map_orthogonalProj, smul_mul_smul, idem.eq, trace_smul,
      idem.trace_eq_rank, smul_eq_mul, ← sq, rank_le_card_width]
  have entry (j i) : (e i j).natAbs ≤ σ (s + 10) := Int.natAbs_le_iff_abs_cast_le.2 <|
    (reduced.abs_le_of_adjoint card reduced adjoint trace_le i j).trans (by small)
  rw [← hU.nondegenerateOn.range_num_orthogonalProj, range_mulVecLin]
  exact IsSpannedBy.span (Set.forall_mem_range.2 fun j ↦ ⟨e.col j, rfl, entry j⟩)

/-- **Rigidity.** Let `U` have the same complement for `G` and for the positive definite forms `Q`
and `Q'`, and let `d` be the denominator of the projection onto `U`. An integral isometry from `Q`
to `Q'` that is `1` modulo `3 d²` maps the complex span of `U` into itself. -/
theorem mulVec_mem_of_isometry {Q'} (hU' : G.SharesOrthogonalComplement Q' U) {g : GL ι ℤ}
    (isometry : Q'.gramCols g.1 = Q)
    (level : g.1.map ((↑) : ℤ → ZMod (3 * (G.orthogonalProj U).den ^ 2)) = 1) {x}
    (hx : x ∈ U.complexSpan) : g.1.map (↑) *ᵥ x ∈ U.complexSpan := by
  -- Let `π` be the projection. The reflection `ρ = 1 - 2 π` is an isometry of both forms.
  have regular := hU.nondegenerateOn
  set π := G.orthogonalProj U
  let ρ := 1 - 2 • π
  have square : ρ * ρ = 1 := by
    simp only [ρ, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      (G.isIdempotentElem_orthogonalProj U).eq, π]
    module
  have reflects {Q} (hU : G.SharesOrthogonalComplement Q U) :
      (ρ.map (↑))ᵀ * Q * ρ.map (↑) = Q := by
    have adjoint : (ρ.map (↑))ᵀ * Q = Q * ρ.map (↑) := by
      simp [ρ, π, Matrix.map_sub, Matrix.map_add, two_smul, sub_mul, mul_sub, add_mul, mul_add,
        hU.transpose_orthogonalProj_mul]
    simp [adjoint, mul_assoc, ← map_mul_ratCast, square]
  -- As `d ρ` is integral and `g` is `1` modulo `3 d²`, `h = ρ g ρ` is `1 + 3 B` with `B` integral.
  have den : ρ.den ∣ π.den := den_dvd_iff_exists_map_intCast_eq_smul.2 ⟨π.den • 1 - 2 • π.num, by
    simp [ρ, Matrix.map_sub, map_intCast_nsmul_eq_smul, map_num_eq_smul, smul_sub, two_smul,
      Matrix.map_add, -nsmul_eq_mul, -nsmul_one]⟩
  obtain ⟨B, B_eq⟩ := exists_mul_mul_eq_add_smul den den level
  let h := 1 + 3 • B
  have h_eq (K : Type) [Field K] [CharZero K] :
      h.map ((↑) : ℤ → K) = ρ.map (↑) * g.1.map (↑) * ρ.map (↑) := by
    simp [h, B_eq, square, map_one_add_nsmul, -nsmul_eq_mul]
  -- It is again an isometry from `Q` to `Q'`.
  have isometry' := calc Q'.gramCols h
    _ = (ρ.map (↑))ᵀ * gramCols ((ρ.map (↑))ᵀ * Q' * ρ.map (↑)) g.1 * ρ.map (↑) := by
      simp only [gramCols, h_eq, transpose_mul, mul_assoc]
    _ = Q := by rw [reflects hU', isometry, reflects hU]
  -- So `T = g⁻¹ h` is an isometry of `Q` that is `1` modulo `3`. It is `1` by Minkowski's lemma.
  obtain ⟨T, product⟩ : ∃ T, g.1 * T = h := ⟨_, g.mul_inv_cancel_left h⟩
  have congruent : T.map ((↑) : ℤ → ZMod 3) = 1 := by
    obtain ⟨A, g_eq⟩ := map_zmod_eq_one_iff.1 level
    simpa [g_eq, h, map_mul_intCast, map_one_add_nsmul, CharP.ofNat_eq_zero, -nsmul_eq_mul] using
      congr(($product).map ((↑) : ℤ → ZMod 3))
  have T_one : T = 1 := hU.posDef.eq_one_of_isometry_of_map_eq_one le_rfl congruent <| by
    rw [← isometry, ← gramCols_mul, product, isometry', isometry]
  -- Hence `g` commutes with `ρ` and with `π`, so it keeps `U`.
  have commute : π * g.1.map (↑) = g.1.map (↑) * π := by
    have reflected : g.1.map (↑) * ρ = ρ * g.1.map (↑) := by
      simpa [← product, T_one, mul_assoc, square] using congr($(h_eq ℚ) * ρ)
    simpa [ρ, mul_sub, sub_mul, -nsmul_eq_mul, eq_comm] using reflected
  rw [← map_intCast_map_ratCast]
  exact map_mulVec_mem_piBaseChange (fun _ ↦ regular.mulVec_mem_of_commute commute.symm) hx

end SharesOrthogonalComplement

end Matrix
