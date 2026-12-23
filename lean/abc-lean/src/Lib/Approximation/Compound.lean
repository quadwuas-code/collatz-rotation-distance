import Lib.Approximation.AdelicBox
import Lib.Combinatorics.CardBound

/-!
# Compound matrices and compound boxes

This file provides the passage to exterior powers in the proof of Schmidt's subspace theorem
(`New.Corollaries.Subspace.HyperplaneOfGap`), by which a subspace of dimension `p` becomes a single
vector. The `p`-th *compound* of an `n × n` matrix is the matrix of its `p × p` minors
(`Matrix.compound`); its columns are the wedges of `p` columns of the matrix. Over a number field,
`p < n` columns of an invertible matrix lie on a hyperplane of height at most that of their wedge
(`Matrix.exists_dotProduct_col_eq_zero`).

A *box* (`AdelicBox`) is given at each place by a matrix, its *frame*, and by bounds for the linear
forms in its rows; the logarithms of the bounds are its *sides*. A vector has *log length* at most
`t` if it lies in the box dilated by `exp t` at the infinite places. Compounds of the frames and
sums of the sides give the *compound box*, in which the log length of a wedge is at most the sum of
those of its factors plus `log p!` (`AdelicBox.IsShort.compound`). By the pigeonhole principle, for
some `p` one such sum is smaller than all the others by a given amount (`powersetCard.exists_gap`).

Reference: Mahler, On compound convex bodies I, 1955; Bombieri, Gubler, Heights in Diophantine
Geometry, 2006, §7.5.
-/

open Set Real Matrix Module exteriorPower NumberField

variable {F ι : Type} [Field F] [LinearOrder ι] {p : ℕ}

local notation "n" => Fintype.card ι
local notation "e" => Pi.basisFun F ι

/-! ### Sets of `p` indices -/

namespace Set.powersetCard

/-- The members of a set of `p` indices, in increasing order. -/
noncomputable abbrev members (I : powersetCard ι p) : Fin p → ι := ofFinEmbEquiv.symm I

/-- A sum over the members of `I`, listed in increasing order, is the sum over `I`. -/
theorem sum_members (I : powersetCard ι p) (f : ι → ℝ) :
    ∑ a, f (members I a) = ∑ i ∈ I.val, f i := by
  rw [← Finset.map_orderEmbOfFin_univ I.val I.prop, Finset.sum_map]
  rfl

/-- The set of `p` indices that remains of `p + 1` increasing indices `S` when `S a` is left out:
the `a`-th face of the simplex `S`. -/
def face (S : Fin (p + 1) ↪o ι) (a : Fin (p + 1)) : powersetCard ι p :=
  ofFinEmbEquiv (a.succAboveOrderEmb.trans S)

variable [Fintype ι]

/-- Every set of `p < n` indices is a face. -/
theorem exists_face_eq (J : powersetCard ι p) (lt : p < n) : ∃ S a, face S a = J := by
  -- Add a new index `l` to `J`, sort, and leave out `l` again.
  obtain ⟨l, -, notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card (J.prop.trans_lt lt)
  let S : Fin (p + 1) ↪o ι := (insert l J.val).orderEmbOfFin (by simp [notMem])
  obtain ⟨a, ha⟩ : l ∈ range S := by simp [S]
  have mem (b) : S (a.succAbove b) ∈ J.val :=
    Finset.mem_of_mem_insert_of_ne (Finset.orderEmbOfFin_mem ..) (by simp [← ha])
  exact ⟨S, a, ofFinEmbEquiv.eq_symm_apply.1 (Finset.orderEmbOfFin_unique' J.prop mem)⟩

omit [LinearOrder ι] in
/-- There are at most `2 ^ n` sets of `p` indices. -/
theorem card_le_two_pow : Fintype.card (powersetCard ι p) ≤ 2 ^ n :=
  (Fintype.card_le_of_injective _ Subtype.val_injective).trans_eq Fintype.card_finset

/-- Add up `f` over each of the `N` sets of `p` indices, and then over all these sets. If the sum of
`f` over all indices is at most `c ≥ 0`, the result is at most `N c`. -/
theorem sum_sum_le {f : ι → ℝ} {c : ℝ} (le : ∑ i, f i ≤ c) (hc : 0 ≤ c) :
    ∑ I : powersetCard ι p, ∑ i ∈ I.val, f i ≤ Fintype.card (powersetCard ι p) * c := by
  -- Every index lies in the same number `C ≤ N` of sets, because the sets that avoid an index are
  -- the sets of `p` among the other `n - 1` indices.
  let sets := (Finset.univ : Finset ι).powersetCard p
  have card_eq : sets.card = Fintype.card (powersetCard ι p) :=
    (Fintype.card_of_subtype sets (by simp [sets])).symm
  let C := sets.card - (n - 1).choose p
  have C_le : C ≤ Fintype.card (powersetCard ι p) := card_eq ▸ Nat.sub_le ..
  have avoid (i) : {s ∈ sets | i ∉ s} = (Finset.univ.erase i).powersetCard p := by grind
  have count (i) : {s ∈ sets | i ∈ s}.card = C := by
    simp [C, ← sets.card_filter_add_card_filter_not (i ∈ ·), avoid]
  calc _ = ∑ s ∈ sets, ∑ i ∈ s, f i := (sets.sum_subtype (by simp [sets]) (∑ i ∈ ·, f i)).symm
    _ = ∑ i, ∑ s ∈ sets with i ∈ s, f i := Finset.sum_comm' (by simp)
    _ = C * ∑ i, f i := by simp [count, Finset.mul_sum]
    _ ≤ _ := by grw [le, C_le]

/-- Let `t` be at most `μ` on the set `K` of `p` indices and at least `μ + γ` outside it, with
`γ ≥ 0`. Then the sum of `t` over any other set of `p` indices exceeds its sum over `K` by at least
`γ`. -/
theorem sum_add_le_sum {t : ι → ℝ} {μ γ : ℝ} (hγ : 0 ≤ γ) {I K : powersetCard ι p}
    (low : ∀ i ∈ K, t i ≤ μ) (high : ∀ i ∉ K, μ + γ ≤ t i) (ne : I ≠ K) :
    ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i := by
  -- Measure `t` from the level `μ`. Each index adds a nonnegative term to the difference.
  obtain ⟨b, mem, notMem⟩ := (exists_mem_notMem_iff_ne I K).1 ne
  let term (i) := (if i ∈ I.val then t i - μ else 0) - if i ∈ K.val then t i - μ else 0
  have le_sub := calc γ ≤ term b := by grind [mem_coe_iff]
    _ ≤ ∑ i, term i := Finset.single_le_sum (by grind [mem_coe_iff]) (Finset.mem_univ b)
    _ = ∑ i ∈ I.val, t i - ∑ i ∈ K.val, t i := by simp [term, card_eq]
  linarith

/-- Let `γ ≥ 0`, and take `n` real numbers `t i` and a level `s`. There is a set `K` of indices with
`t i ≤ s + n γ` on `K` and `t i ≥ s + γ` off `K`, such that the sum of `t` over any other set with
as many indices exceeds its sum over `K` by at least `γ`. -/
theorem exists_gap (t : ι → ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (s : ℝ) :
    ∃ (p : ℕ) (K : powersetCard ι p), (∀ i ∈ K, t i ≤ s + n * γ) ∧ (∀ i ∉ K, s + γ ≤ t i) ∧
      ∀ I ≠ K, ∑ i ∈ K.val, t i + γ ≤ ∑ i ∈ I.val, t i := by
  -- Go up from `s` in steps of `γ`, to a level `μ = s + k γ` with no number in `(μ, μ + γ]`. The
  -- set `K` consists of the indices with `t i ≤ μ`.
  obtain ⟨k, hk, gap⟩ : ∃ k ≤ n, ∀ i, t i ≤ s + (k + 1 : ℕ) * γ → t i ≤ s + k * γ :=
    ((Nat.mono_cast.mul_const hγ).const_add s).exists_gap t
  let K := ofCard (s := {i | t i ≤ s + k * γ}) rfl
  have mem_iff {i} : i ∈ K ↔ t i ≤ s + k * γ := Finset.mem_filter_univ i
  have high (i) (hi : i ∉ K) : s + k * γ + γ ≤ t i := by grind
  refine ⟨_, K, fun i hi ↦ ?_, fun i hi ↦ ?_, fun I ↦ sum_add_le_sum hγ (fun _ ↦ mem_iff.1) high⟩
  · grw [mem_iff.1 hi, hk]
  · linarith [high i hi, mul_nonneg k.cast_nonneg hγ]

end Set.powersetCard

open Set.powersetCard

/-! ### Compound matrices -/

namespace Matrix

variable {R : Type} [CommRing R] {A Y : Matrix ι ι F}

variable (p) in
/-- The `p`-th **compound** of a square matrix: the matrix of its `p × p` minors. -/
noncomputable def compound (A : Matrix ι ι R) : Matrix (powersetCard ι p) (powersetCard ι p) R :=
  of fun I J ↦ (A.submatrix (members I) (members J)).det

/-- Compounds commute with ring homomorphisms into a field. -/
theorem map_compound (f : R →+* F) (A : Matrix ι ι R) :
    (A.compound p).map f = (A.map f).compound p :=
  ext fun _ _ ↦ f.map_det _

/-- In `p + 1` rows `S`, the signed minors of `p` columns `K` are orthogonal to each of these
columns. -/
theorem sum_compound_face_mul (S : Fin (p + 1) ↪o ι) {K : powersetCard ι p} {k : ι} (mem : k ∈ K) :
    ∑ a, (-1) ^ a.val * Y.compound p (face S a) K * Y (S a) k = 0 := by
  -- This is the Laplace expansion of a determinant in which the column `k` occurs twice.
  obtain ⟨b, hb⟩ : k ∈ range (members K) := (mem_range_ofFinEmbEquiv_symm_iff_mem K k).2 mem
  calc _ = (Y.submatrix S (Fin.cons k (members K))).det := by
        rw [det_succ_column_zero]
        simp [compound, face, members, mul_right_comm _ (det _)]
    _ = 0 := det_zero_of_column_eq b.succ_ne_zero (by simp [hb])

variable [Fintype ι]

/-- The compound is the matrix of the map induced on the `p`-th exterior power. -/
theorem compound_eq_toMatrix : A.compound p =
    (exteriorPower.map p A.toLin').toMatrix ((e).exteriorPower p) ((e).exteriorPower p) := by
  -- Entry `(I, J)` on the right is the coordinate `I` of the wedge of the columns `J` of `A`, which
  -- is the determinant of the transposed minor.
  ext I J
  calc _ = (of fun a b ↦ A (members I b) (members J a)).det := (det_transpose _).symm
    _ = _ := by simp [LinearMap.toMatrix_apply, basis_repr_apply, ιMulti_family]

/-- The **Cauchy–Binet formula** for square matrices over a field: the compound of a product is the
product of the compounds. -/
theorem compound_mul : (A * Y).compound p = A.compound p * Y.compound p := by
  simp [compound_eq_toMatrix, map_comp, LinearMap.toMatrix_comp _ ((e).exteriorPower p)]

/-- The compounds of an invertible matrix are invertible. -/
theorem det_compound_ne_zero (hA : A.det ≠ 0) : (A.compound p).det ≠ 0 :=
  det_ne_zero_of_right_inverse <| calc A.compound p * A⁻¹.compound p
    _ = compound p 1 := by rw [← compound_mul, A.mul_nonsing_inv hA.isUnit]
    _ = 1 := by simp [compound_eq_toMatrix, -coe_basis]

variable [NumberField F]

/-- If the rows of `A` have height at most `η ≥ 1`, those of its compounds have height at most
`(n + 1) ^ 2 η`. -/
theorem absLogHeight_compound_le {η : ℝ} (one_le : 1 ≤ η) (le : ∀ i, absLogHeight (A i) ≤ η)
    (I : powersetCard ι p) : absLogHeight (A.compound p I) ≤ (n + 1) ^ 2 * η :=
  have hp : p ≤ n := nonempty_iff.1 ⟨I⟩
  calc _ ≤ p * (η + log p) := by
        simpa using! absLogHeight_det_le fun a ↦
          (absLogHeight_le_of_range_subset (by simp)).trans (le (members I a))
    _ ≤ p * (η + p * 1) := by grw [log_le_self p.cast_nonneg, mul_one]
    _ ≤ n * (η + n * η) := by gcongr
    _ ≤ _ := by nlinarith [(n).cast_nonneg (α := ℝ)]

/-- Let `Y` be invertible and `p < n`. The `p` columns of `Y` with indices in `K` lie on a
hyperplane whose height is at most that of their wedge. -/
theorem exists_dotProduct_col_eq_zero (hY : Y.det ≠ 0) (K : powersetCard ι p) (lt : p < n) :
    ∃ z ≠ 0, (∀ k ∈ K, z ⬝ᵥ Y.col k = 0) ∧
      absLogHeight z ≤ absLogHeight ((Y.compound p).col K) := by
  -- Take `p + 1` rows `S` that contain a nonzero minor of these columns. The coordinates of `z` are
  -- the signed minors in the rows `S`, and zero outside `S`.
  obtain ⟨J, ne⟩ : ∃ J, Y.compound p J K ≠ 0 :=
    not_forall.1 (mt (det_eq_zero_of_column_eq_zero K) (det_compound_ne_zero hY))
  obtain ⟨S, a₀, rfl⟩ := exists_face_eq J lt
  let minor (a : Fin (p + 1)) := (-1) ^ a.val * Y.compound p (face S a) K
  let z : ι → F := ∑ a, Pi.single (S a) (minor a)
  have z_eq (a) : z (S a) = minor a := by simp [z, Pi.single_apply]
  refine ⟨z, Function.ne_iff.2 ⟨S a₀, by simpa [z_eq, minor]⟩, fun k mem ↦ ?orthogonal, ?height⟩
  case orthogonal => simpa [z, sum_dotProduct] using sum_compound_face_mul S mem
  case height =>
    -- Squaring doubles both heights and removes the signs.
    suffices absLogHeight (fun i ↦ z i ^ 2) ≤ absLogHeight fun I ↦ Y.compound p I K ^ 2 by
      simpa [absLogHeight_pow] using! this
    refine absLogHeight_le_of_range_subset fun i ↦ ?_
    by_cases! mem : ∃ a, i = S a
    · obtain ⟨a, rfl⟩ := mem
      exact .inr ⟨face S a, by simp [z_eq, minor, mul_pow, pow_right_comm _ _ 2]⟩
    · exact .inl (by simp [z, mem])

end Matrix

/-! ### The compound box -/

namespace Subspace.AdelicBox

variable {φ : Type} [NumberField F] [Fintype ι] {Λ : ℝ} (B : AdelicBox F ι φ Λ)

include B in
/-- The bound for the data of the compound box is at least that of the box. -/
theorem le_sq_mul : Λ ≤ (n + 1) ^ 2 * Λ :=
  le_mul_of_one_le_left B.bound_nonneg (one_le_pow₀ (by simp))

variable (p) in
/-- The **compound box**, a box in the `p`-th exterior power that stands in for Mahler's compound
body. Its frames are the compounds of
the frames of `B`. The bound for a wedge of linear forms is the product of the bounds for its
factors; so the sides, which are the logarithms of the bounds, add up. -/
noncomputable def compound : AdelicBox F (powersetCard ι p) φ ((n + 1) ^ 2 * Λ) where
  A c := (B.A c).compound p
  chart := B.chart
  side w I := ∑ i ∈ I.val, B.side w i
  det_ne c := by
    rw [map_compound]
    exact det_compound_ne_zero (B.det_ne c)
  A_mem c I J := ⟨trivial, And.right <| isIntegral_and_house_le_iff.2 fun w ↦
    -- An entry is a minor of a frame of `B`.
    (congrArg w.abs (RingHom.map_det ..)).trans_le <|
      B.abs_det_submatrix_le (by simpa using nonempty_iff.1 ⟨I⟩) w c ..⟩
  side_nonneg w _ := Finset.sum_nonneg fun i _ ↦ B.side_nonneg w i
  field_le := B.field_le.trans B.le_sq_mul
  primes_le :=
    have ⟨T, finite, count_le, outside⟩ := B.primes_le
    ⟨T, finite, count_le.trans B.le_sq_mul, by simp +contextual [outside, funext_iff]⟩

/-- The frames of the compound box are the compounds of the frames. -/
theorem frame_compound (c : φ) : (B.compound p).frame c = (B.frame c).compound p :=
  map_compound ..

/-- The log volume `logSize` of the compound box (the sum of its sides, averaged over the places)
adds up the mean sides of the box over each set of `p` indices, and then over all these sets. -/
theorem logSize_compound : logSize (B.compound p).side =
    ∑ I : powersetCard ι p, ∑ i ∈ I.val, placeAverage (B.side · i) :=
  Finset.sum_congr rfl fun _ _ ↦ placeAverage_sum ..

variable {B} in
/-- If each column `i` of `Y` has log length at most `t i` in a box, then the wedge of the columns
with indices in `K` has log length at most `∑ i ∈ K, t i + log p!` in the compound box. -/
theorem IsShort.compound {Y : Matrix ι ι F} {t : ι → ℝ} (short : B.IsShort t Y) :
    (B.compound p).IsShort (fun K ↦ ∑ i ∈ K.val, t i + log p.factorial) (Y.compound p) := by
  -- By the Cauchy–Binet formula the values of the forms at the wedge are minors of `A * Y`, where
  -- `A` is the frame at `w`. Apply the Leibniz bound to them.
  intro K w I
  let A := B.frame (B.chart w)
  calc _ = w.abs ((A.compound p * Y.compound p) I K) := by
        rw [← frame_compound]
        rfl
    _ ≤ exp (∑ i, B.side w (members I i) + ∑ a, w.arch * t (members K a) +
          w.arch * log p.factorial) := by
        rw [← compound_mul]
        simpa using! w.abs.det_le_exp fun i a ↦ short (members K a) w (members I i)
    _ = exp (∑ i ∈ I.val, B.side w i + w.arch * (∑ a ∈ K.val, t a + log p.factorial)) := by
        simp [← sum_members, Finset.mul_sum, mul_add, add_assoc]

end Subspace.AdelicBox
