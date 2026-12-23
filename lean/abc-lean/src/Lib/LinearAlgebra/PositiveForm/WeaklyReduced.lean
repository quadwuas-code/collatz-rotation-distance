import Lib.Elimination.Tactic
import Lib.GeometryOfNumbers.SmallKernel
import Lib.LinearAlgebra.Determinant.Pivoting
import Lib.LinearAlgebra.PositiveForm.IntegralVectors
import Lib.LinearAlgebra.Small.Matrix

/-!
# Weakly reduced forms

This file gives a substitute for Siegel sets that is stable under orthogonal sums. A positive
definite form `Q` on `ℝⁿ` is weakly reduced with constant `C` if `|Q(m, eᵢ)| ≤ C Q(m, m)` for
all `m ∈ ℤⁿ` and all standard basis vectors `eᵢ`. Up to a factor `n` in the constant, this says that
its Voronoi cell, the set of points at least as near to `0` as to any point of `ℤⁿ`, contains the
cube `[-1 / (2 C), 1 / (2 C)]ⁿ`.

By Dirichlet's approximation theorem the cell of a weakly reduced form is also bounded
(`IsWeaklyReduced.norm_le_of_mem_cell`). Hence Siegel's bound: between two
weakly reduced bases, the adjoint of an integral map of bounded Hilbert–Schmidt norm has entries
bounded in terms of `C` and `n` (`IsWeaklyReduced.abs_le_of_adjoint`).
The bounds are stated with a scale (`GrowthScale`): increasing integer sequences `σ s`, for sizes,
and `σ.dim s`, for dimensions, with `σ s ^ σ.dim s ≤ σ (s + 1)`. Reduction theory in
`Lib.GeometryOfNumbers.Reduction` rests on this file.

Reference: Siegel; Borel, Introduction aux groupes arithmétiques, 1969, §15; for the height bound,
Orr, Height bounds and the Siegel property, arXiv 1609.01315, Thm 1.1.
-/

namespace Matrix

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} {R : Matrix κ κ ℝ} {C C' : ℝ}
  {σ : GrowthScale} {s : ℕ}

/-- A combination of `|κ|` vectors of square length at most `b`, with coefficients of absolute value
at most `T`, has square length at most `(|κ| T)² b`. -/
theorem PosSemidef.dotProduct_mulVec_sum_smul_le (hQ : Q.PosSemidef) {v : κ → ι → ℝ}
    {t : κ → ℝ} {b T : ℝ} (short : ∀ k, v k ⬝ᵥ Q *ᵥ v k ≤ b) (ht : ∀ k, |t k| ≤ T) :
    (∑ k, t k • v k) ⬝ᵥ Q *ᵥ ∑ k, t k • v k ≤ (Fintype.card κ * T) ^ 2 * b := by
  -- The entries of the Gram matrix `G` are at most `b`.
  let G := (of v)ᵀᵀ * Q * (of v)ᵀ
  have gram : G.PosSemidef := hQ.conjTranspose_mul_mul_same _
  have entry_le : ∀ k l, |G k l| ≤ b :=
    gram.abs_apply_le fun k => (dotProduct_mulVec ..).ge.trans (short k)
  calc _ = t ⬝ᵥ G *ᵥ t := by
        simp only [G, dotProduct_transpose_mul_mul_mulVec, mulVec_transpose, vecMul_eq_sum]
        rfl
    _ ≤ _ := dotProduct_mulVec_self_le entry_le ht

/-- The vectors `v` with `Q(v, m) ≤ c Q(m, m)` for all integral `m`. For `c = 1 / 2` this is the
Voronoi cell of `ℤⁿ`, the set of points at least as near to `0` as to any other point of `ℤⁿ`. -/
def cell (Q : Matrix ι ι ℝ) (c : ℝ) : Set (ι → ℝ) :=
  {v | ∀ m : ι → ℤ, v ⬝ᵥ Q *ᵥ (↑) ∘ m ≤ c * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)}

/-- If `p` is not short and `v` is not long, then `|Q(v, p)| ≤ C Q(p, p)`, by Cauchy–Schwarz. -/
theorem PosSemidef.abs_dotProduct_mulVec_le_mul_self (hQ : Q.PosSemidef) {r : ℝ} {p v}
    (long : 1 ≤ r * (p ⬝ᵥ Q *ᵥ p)) (hv : r * (v ⬝ᵥ Q *ᵥ v) ≤ C ^ 2) (hC : 0 ≤ C) :
    |v ⬝ᵥ Q *ᵥ p| ≤ C * (p ⬝ᵥ Q *ᵥ p) := by
  have nonneg (v) : 0 ≤ v ⬝ᵥ Q *ᵥ v := hQ.dotProduct_mulVec_nonneg v
  set M := p ⬝ᵥ Q *ᵥ p
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg hC (nonneg _))
  calc _ ≤ v ⬝ᵥ Q *ᵥ v * M := hQ.dotProduct_mulVec_sq_le ..
    _ ≤ v ⬝ᵥ Q *ᵥ v * M * (r * M) := le_mul_of_one_le_right (mul_nonneg (nonneg _) (nonneg _)) long
    _ ≤ (C * M) ^ 2 := by linear_combination M ^ 2 * hv

/-- If no nonzero integral vector is short, the cell holds a ball. -/
theorem PosSemidef.mem_cell (hQ : Q.PosSemidef) {r : ℝ}
    (long : ∀ m : ι → ℤ, m ≠ 0 → 1 ≤ r * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)) {v}
    (hv : r * (v ⬝ᵥ Q *ᵥ v) ≤ C ^ 2) (hC : 0 ≤ C) : v ∈ Q.cell C := fun m => by
  obtain rfl | ne := eq_or_ne m 0
  · simp
  · exact le_of_abs_le (hQ.abs_dotProduct_mulVec_le_mul_self (long m ne) hv hC)

/-- An integral matrix `A` pulls the cell of `Q` back into the cell of `Aᵀ Q A`. -/
theorem mem_cell_gramCols {A : Matrix ι κ ℤ} {v} (mem : A.map (↑) *ᵥ v ∈ Q.cell C) :
    v ∈ (Q.gramCols A).cell C := fun m => by
  simpa only [gramCols, dotProduct_transpose_mul_mul_mulVec, intCast_comp_mulVec] using mem (A *ᵥ m)

/-- The form `Q` is weakly reduced with constant `C`: it is positive definite, and
`|Q(m, eᵢ)| ≤ C Q(m, m)` for all integral vectors `m` and standard basis vectors `eᵢ`. For `C > 0`
this says that the points `eᵢ / (2 C)` lie in the Voronoi cell of `ℤⁿ` for `Q`. The notion imitates
membership in a Siegel set; a positive diagonal form is an example, with `C = 1`. -/
structure IsWeaklyReduced (C : ℝ) (Q : Matrix ι ι ℝ) : Prop where
  /-- The form is symmetric and positive definite. -/
  posDef : Q.PosDef
  /-- `|Q(m, eᵢ)| ≤ C Q(m, m)` for integral `m`. -/
  abs_le : ∀ (m : ι → ℤ) i, |(Q *ᵥ (↑) ∘ m) i| ≤ C * ((↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m)

/-- The Gram matrix of a basis of `ℤⁿ` that lies in the cell is weakly reduced. -/
theorem PosDef.isWeaklyReduced_gramCols [DecidableEq ι] (hQ : Q.PosDef) {P : GL ι ℤ}
    (mem : ∀ j, (↑) ∘ P.1.col j ∈ Q.cell C) : (Q.gramCols P.1).IsWeaklyReduced C where
  posDef := hQ.gramCols P
  abs_le m j := by
    -- The basis vector `eⱼ` lies in the cell of the Gram matrix. Test it against `m` and `-m`.
    have unit : Pi.single j 1 ∈ (Q.gramCols P.1).cell C :=
      mem_cell_gramCols (by simpa using! mem j)
    have neg : (↑) ∘ (-m) = -((↑) ∘ m : ι → ℝ) := by simp [funext_iff]
    exact abs_le'.2 ⟨by simpa using unit m, by simpa [neg, mulVec_neg] using unit (-m)⟩

namespace IsWeaklyReduced

/-! ### Multiples, changes of basis and orthogonal sums -/

theorem mono (hQ : Q.IsWeaklyReduced C) (le : C ≤ C') : Q.IsWeaklyReduced C' where
  posDef := hQ.posDef
  abs_le m i := (hQ.abs_le m i).trans
    (mul_le_mul_of_nonneg_right le (hQ.posDef.posSemidef.dotProduct_mulVec_nonneg _))

/-- In positive dimension the constant is at least `1`: test the basis vector `eᵢ` against
itself. -/
theorem one_le (hQ : Q.IsWeaklyReduced C) (i : ι) : 1 ≤ C := by
  classical
  have le : |Q i i| ≤ C * Q i i := by
    simpa [Function.comp_def, Pi.single_apply, mulVec, dotProduct] using hQ.abs_le (Pi.single i 1) i
  exact (le_mul_iff_one_le_left hQ.posDef.diag_pos).1 (le_of_abs_le le)

/-- If `Q` is weakly reduced with constant `C` and the basis `P` of `ℤⁿ` has entries at most `a` in
absolute value, then `Pᵀ Q P` is weakly reduced with constant `n a C`. -/
theorem gramCols [DecidableEq ι] (hQ : Q.IsWeaklyReduced C) {P : GL ι ℤ} {a : ℝ}
    (entry_le : ∀ i j, |(P.1 i j : ℝ)| ≤ a) :
    (Q.gramCols P.1).IsWeaklyReduced (Fintype.card ι * a * C) :=
  hQ.posDef.isWeaklyReduced_gramCols fun j m =>
    (le_of_abs_le (abs_dotProduct_le_card_mul (entry_le · j) (hQ.abs_le m))).trans_eq (by ring)

/-- Permuting the coordinates preserves weak reduction and its constant. -/
theorem submatrix (hQ : Q.IsWeaklyReduced C) (e : κ ≃ ι) : (Q.submatrix e e).IsWeaklyReduced C where
  posDef := hQ.posDef.submatrix e.injective
  abs_le m i := by
    simpa only [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct] using!
      hQ.abs_le (m ∘ e.symm) (e i)

/-- An orthogonal sum of two weakly reduced forms with constant `C` is weakly reduced with constant
`C`. -/
theorem fromBlocks_zero (hQ : Q.IsWeaklyReduced C) (hR : R.IsWeaklyReduced C) :
    (fromBlocks Q 0 0 R).IsWeaklyReduced C := by
  -- At `m = (a, b)` the form is `Q(a, a) + R(b, b)`, and its vector of pairings is `(Q a, R b)`.
  -- The index `i` lies in one of the blocks, so `C ≥ 1`.
  refine ⟨hQ.posDef.fromBlocks_zero hR.posDef, fun m i => ?_⟩
  have one_le : 1 ≤ C := i.rec hQ.one_le hR.one_le
  simp only [fromBlocks_mulVec, dotProduct_block (_ ∘ m), zero_mulVec, add_zero, zero_add, mul_add]
  obtain i | i := i
  · exact le_add_of_le_of_nonneg (hQ.abs_le (m ∘ .inl) i)
      (mul_nonneg (by positivity) (hR.posDef.posSemidef.dotProduct_mulVec_nonneg _))
  · exact le_add_of_nonneg_of_le
      (mul_nonneg (by positivity) (hQ.posDef.posSemidef.dotProduct_mulVec_nonneg _))
      (hR.abs_le (m ∘ .inr) i)

/-- A diagonal form with positive entries is weakly reduced with constant `1`. -/
theorem diagonal [DecidableEq ι] {d : ι → ℝ} (pos : ∀ i, 0 < d i) :
    (diagonal d).IsWeaklyReduced 1 := by
  refine ⟨.diagonal pos, fun m i => ?_⟩
  simp only [dotProduct, mulVec_diagonal, mul_left_comm _ (d _), ← sq, one_mul, abs_mul]
  calc |d i| * |(m i : ℝ)| ≤ d i * m i ^ 2 := by
        grw [abs_of_pos (pos i), Int.abs_cast_le_sq]
        exact (pos i).le
    _ ≤ ∑ j, d j * m j ^ 2 := by
        grw [← Finset.single_le_sum (fun j _ => by positivity [pos j]) (Finset.mem_univ i)]

/-! ### Unipotent changes of basis and perturbations -/

variable [DecidableEq ι]

/-- **Siegel sets with decreasing blocks consist of weakly reduced forms.** Divide the indices into
blocks by the value of `r`. Let `Q` be block diagonal and weakly reduced with constant `C`, with
decreasing blocks: `Q i i * Q⁻¹ j j ≤ 1` if `r j < r i`. Let the matrix `g` be block lower
triangular with identity blocks on the diagonal and entries at most `a` in absolute value. Then
`gᵀ Q g` is weakly reduced with constant `n a C`, in dimension `n`. -/
theorem transpose_mul_mul (hQ : Q.IsWeaklyReduced C) {r : ι → ℕ}
    (block : ∀ i j, r i ≠ r j → Q i j = 0)
    (gap : ∀ i j, r j < r i → Q i i * Q⁻¹ j j ≤ 1) {g : Matrix ι ι ℝ}
    (unipotent : ∀ i j, r i ≤ r j → g i j = (1 : Matrix ι ι ℝ) i j) {a : ℝ}
    (entry_le : ∀ i j, |g i j| ≤ a) : (gᵀ * Q * g).IsWeaklyReduced (Fintype.card ι * a * C) := by
  -- It suffices to bound the entries of `Q v` by `N = Q(v, v)`, for `v = g m`.
  have posDef := hQ.posDef
  have det_eq : g.det = 1 :=
    (blockTriangular_one.det_congr (b := OrderDual.toDual ∘ r) unipotent).trans det_one
  refine ⟨posDef.conjTranspose_mul_mul_same
    (mulVec_injective_of_det_ne_zero (det_eq.trans_ne one_ne_zero)), fun m j => ?_⟩
  rw [dotProduct_transpose_mul_mul_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  set v := g *ᵥ (↑) ∘ m
  set N := v ⬝ᵥ Q *ᵥ v
  have nonneg : 0 ≤ N := posDef.posSemidef.dotProduct_mulVec_nonneg v
  suffices entry : ∀ i, |(Q *ᵥ v) i| ≤ C * N from
    (abs_dotProduct_le_card_mul (entry_le · j) entry).trans_eq (by ring)
  -- On a block before which `m` vanishes, `v` equals `m`.
  have same (i) (zero : ∀ l, r l < r i → m l = 0) : v i = m i := calc
    ∑ l, g i l * m l = ∑ l, (1 : Matrix ι ι ℝ) i l * m l :=
      Finset.sum_congr rfl fun l _ => by
        obtain le | lt := le_or_gt (r i) (r l)
        · rw [unipotent i l le]
        · simp [zero l lt]
    _ = m i := by simp [Matrix.one_apply]
  intro i
  have one_le := hQ.one_le i
  by_cases! before : ∀ l, r l < r i → m l = 0
  · -- The part of `v` in the block of `i` is an integral vector `u`, which is no longer than `v`.
    let u (l) := if r l = r i then m l else 0
    set M := (↑) ∘ u ⬝ᵥ Q *ᵥ (↑) ∘ u
    have agree {j} (inside : r j = r i) : (Q *ᵥ v) j = (Q *ᵥ (↑) ∘ u) j := by
      refine Finset.sum_congr rfl fun l _ => show Q j l * v l = Q j l * u l from ?_
      by_cases eq : r l = r i
      · simp [u, eq, same l (by rwa [eq])]
      · simp [block j l (by omega)]
    have pairing : (↑) ∘ u ⬝ᵥ Q *ᵥ v = M :=
      Finset.sum_congr rfl fun l _ => by by_cases inside : r l = r i <;> simp [u, agree, inside]
    have schwarz : M ^ 2 ≤ M * N := by
      simpa only [pairing] using posDef.posSemidef.dotProduct_mulVec_sq_le ((↑) ∘ u) v
    have shorter : M ≤ N := by nlinarith
    grw [agree rfl, hQ.abs_le u i, ← shorter]
  · -- Let `k` be first with `m k ≠ 0`. As `v k` is a nonzero integer, `v` is not short. The later
    -- basis vector `eᵢ` is not long.
    obtain ⟨k, ⟨earlier, nonzero⟩, first⟩ := exists_minimalFor_of_wellFoundedLT _ r before
    have integer : v k = m k := same k fun l lt =>
      by_contra fun ne => lt.not_ge (first ⟨lt.trans earlier, ne⟩ lt.le)
    have long : 1 ≤ Q⁻¹ k k * N := by
      grw [← posDef.sq_apply_le_inv_diag_mul_dotProduct_mulVec, integer, one_le_sq_iff_one_le_abs]
      exact_mod_cast Int.one_le_abs nonzero
    have short : Q⁻¹ k k * Q i i ≤ C ^ 2 := by grw [mul_comm, gap i k earlier, ← one_le, one_pow]
    simpa using posDef.posSemidef.abs_dotProduct_mulVec_le_mul_self long (v := Pi.single i 1)
      (by simpa) (by positivity)

/-- If a form in `n` variables is weakly reduced with constant `C`, then all positive definite
forms near it are weakly reduced with constant `4 n C`. -/
theorem eventually (hQ : Q.IsWeaklyReduced C) :
    ∀ᶠ Q' in nhds Q, Q'.PosDef → Q'.IsWeaklyReduced (4 * Fintype.card ι * C) := by
  -- The matrix `Q' Q⁻¹` has small entries, and `Q` is at most twice `Q'`.
  have := hQ.posDef.isUnit.invertible
  have entries : ∀ᶠ Q' in nhds Q, ∀ i j, |(Q' * Q⁻¹) i j| ≤ 2 := by
    simp only [Filter.eventually_all]
    exact fun i j => (Continuous.tendsto (by fun_prop) Q).eventually_le_const
      (by simp [Matrix.one_apply, apply_ite abs, apply_ite (· < (2 : ℝ))])
  filter_upwards [entries, hQ.posDef.eventually_le_two_mul] with Q' entries le posDef
  refine ⟨posDef, fun m i => ?_⟩
  have one_le := hQ.one_le i
  set v : ι → ℝ := (↑) ∘ m
  calc |(Q' *ᵥ v) i| = |((Q' * Q⁻¹) *ᵥ Q *ᵥ v) i| := by simp
    _ ≤ Fintype.card ι * (2 * (C * (v ⬝ᵥ Q *ᵥ v))) :=
      abs_dotProduct_le_card_mul (entries i) (hQ.abs_le m)
    _ ≤ _ := by linear_combination 2 * Fintype.card ι * C * le v

/-! ### The Voronoi cell is bounded -/

omit [DecidableEq ι]

/-- **The Voronoi cell is bounded.** Let `Q` be a form in `n` variables that is weakly reduced with
an integer constant `C`. If `c ≥ 0` and `Q(v, m) ≤ c Q(m, m)` for all integral `m`, then the
coordinates of `v` are at most `2 (2 n C)ⁿ c` in absolute value. -/
theorem norm_le_of_mem_cell {C : ℕ} (hQ : Q.IsWeaklyReduced C) {v : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ Q.cell c) : ‖v‖ ≤ 2 * (2 * (Fintype.card ι * C) : ℕ) ^ Fintype.card ι * c := by
  -- By Dirichlet's theorem a multiple `q u` of the unit vector `u = v / ‖v‖` is so near to an
  -- integral vector `m ≠ 0` that it pairs with `m` about as `m` itself does.
  obtain rfl | ne := eq_or_ne v 0
  · grw [norm_zero, ← hc, mul_zero]
  let u := ‖v‖⁻¹ • v
  -- Approximate within `1 / N`, where `N = 2 n C`. As `v ≠ 0`, both `n` and `C` are positive.
  obtain ⟨i, -⟩ := Function.ne_iff.1 ne
  have : Nonempty ι := ⟨i⟩
  have C_pos : 0 < C := mod_cast hQ.one_le i
  let N := 2 * (Fintype.card ι * C)
  obtain ⟨q, ⟨q_pos, q_le⟩, close⟩ :=
    Real.exists_forall_abs_mul_sub_round_le (N := N) u (by positivity)
  let m (i) := round (q * u i)
  let w : ι → ℝ := (q : ℝ) • u - (↑) ∘ m
  have w_lt : ‖w‖ < 1 :=
    (pi_norm_lt_iff one_pos).2 fun i => (abs_sub_round _).trans_lt one_half_lt_one
  have m_ne : ((↑) ∘ m : ι → ℝ) ≠ 0 := fun zero => by
    simp [w, u, zero, norm_smul, ne, Nat.ne_of_gt q_pos] at w_lt
  set M := (↑) ∘ m ⬝ᵥ Q *ᵥ (↑) ∘ m
  have M_pos : 0 < M := hQ.posDef.dotProduct_mulVec_pos m_ne
  have error_le : |w ⬝ᵥ Q *ᵥ (↑) ∘ m| ≤ M / 2 :=
    calc _ ≤ Fintype.card ι * (1 / N * (C * M)) := abs_dotProduct_le_card_mul close (hQ.abs_le m)
      _ = M / 2 := by simp [N, field]
  refine le_of_mul_le_mul_right ?_ (half_pos M_pos)
  calc ‖v‖ * (M / 2) ≤ ‖v‖ * (M + w ⬝ᵥ Q *ᵥ (↑) ∘ m) := by
        grw [← neg_le_of_abs_le error_le, ← sub_eq_add_neg, sub_half]
    _ = q * (v ⬝ᵥ Q *ᵥ (↑) ∘ m) := by simp [w, u, M, field]
    _ ≤ N ^ Fintype.card ι * (c * M) := by grw [hv m, q_le, Nat.cast_pow]
    _ = _ := by ring

/-- The bound for the cell in a growth scale `σ`: four steps cover the factor `2 (2 n C)ⁿ`. -/
theorem norm_le_mul (hQ : Q.IsWeaklyReduced (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    {v} (hv : v ∈ Q.cell C) (hC : 0 ≤ C) : ‖v‖ ≤ σ (s + 4) * C :=
  (hQ.norm_le_of_mem_cell hC hv).trans (mul_le_mul_of_nonneg_right (by small) hC)

/-- **Siegel's bound for adjoints.** The adjoint `A` of an integer matrix `B` of bounded
Hilbert–Schmidt norm has bounded entries. Let `Q` be a form in `n ≤ σ.dim s` variables that is
weakly reduced with constant `σ s`, and let `R` be weakly reduced with constant `C`. If
`Q(A w, v) = R(w, B v)` and `tr (A B) ≤ T`, then `|A i j| ≤ σ (s + 4) C T`. Here `σ s` and `σ.dim s`
are bounds for sizes and dimensions with `σ s ^ σ.dim s ≤ σ (s + 1)` (a `GrowthScale`); the factor
`σ (s + 4)` comes from the bound on the Voronoi cell. -/
theorem abs_le_of_adjoint (hQ : Q.IsWeaklyReduced (σ s)) (card : Fintype.card ι ≤ σ.dim s)
    (hR : R.IsWeaklyReduced C) {A : Matrix ι κ ℝ}
    {B : Matrix κ ι ℤ} (adjoint : Aᵀ * Q = R * B.map ((↑) : ℤ → ℝ)) {T : ℝ}
    (trace_le : trace (A * B.map ((↑) : ℤ → ℝ)) ≤ T) (i : ι) (j : κ) :
    |A i j| ≤ σ (s + 4) * C * T := by
  -- The trace bounds the operator norm of `B`, so the columns of `A` lie in `C T` times the cell.
  classical
  have one_le := hR.one_le j
  have transposed : (B.map (↑))ᵀ * R = Q * A := by
    simpa [hR.posDef.isHermitian.isSymm.eq, hQ.posDef.isHermitian.isSymm.eq]
      using! congr(($adjoint)ᵀ).symm
  have form_le (v) : B.map (↑) *ᵥ v ⬝ᵥ R *ᵥ B.map (↑) *ᵥ v ≤ T * (v ⬝ᵥ Q *ᵥ v) := by
    grw [hQ.posDef.form_mulVec_le_trace_mul hR.posDef.posSemidef transposed,
      trace_mul_comm, trace_le]
    exact hQ.posDef.posSemidef.dotProduct_mulVec_nonneg _
  -- At the `i`-th unit vector `Q` is positive, so `T ≥ 0`.
  have nonneg : 0 ≤ T := nonneg_of_mul_nonneg_left
    ((hR.posDef.posSemidef.dotProduct_mulVec_nonneg _).trans (form_le (Pi.single i 1)))
    (by simpa using hQ.posDef.diag_pos)
  have cell : A.col j ∈ Q.cell (C * T) := fun m => by
    let v : ι → ℝ := (↑) ∘ m
    let w := B.map (↑) *ᵥ v
    calc A.col j ⬝ᵥ Q *ᵥ v = (R *ᵥ w) j := by
          rw [mulVec_mulVec, ← adjoint, ← mulVec_mulVec]
          rfl
      _ ≤ C * (w ⬝ᵥ R *ᵥ w) := by
          simpa only [intCast_comp_mulVec] using le_of_abs_le (hR.abs_le (B *ᵥ m) j)
      _ ≤ C * T * (v ⬝ᵥ Q *ᵥ v) := by grw [form_le v, mul_assoc]
  rw [mul_assoc]
  exact (norm_le_pi_norm _ i).trans (hQ.norm_le_mul card cell (by positivity))

end IsWeaklyReduced

end Matrix
