import Lib.LinearAlgebra.Rank.Basic
import Lib.NumberField.Adelic.Volume
import Lib.NumberField.Approximation.Strong

/-!
# Minkowski's second theorem, Siegel's lemma and Kronecker's theorem

This file has the main theorems of the geometry of numbers over a number field `K`. They serve
the subspace theorem (`Lib.Approximation.AdelicBox`) and the short tangent theorem
(`New.Vojta.TangentVectors`). Let `N` be an adelic norm on a finite-dimensional space `V`: a
norm at each place whose unit ball is a box, cut out by `m ≥ dim V` *defining forms*. A vector has
*log length* at most `t` (`IsShort t`) if its norm is at most `1` at the primes and at most `exp t`
at the infinite places. The *height* of a linear form is the average of its log operator norms
(`IsFormOfHeightLE`). The errors are powers of `m + 1` times `logDegreeRootDiscr K`, which is
`8 (1 + log d) + log |D| / d` for `K` of degree `d` and discriminant `D`.

Some basis has log lengths that add up to at most the height of `V` (`height`, in place of the
log covolume), plus an error (`exists_basis_isShort_sum_le_height`; for the maximum norm on a
subspace of `Kⁿ` this is the theorem of Bombieri and Vaaler with a larger error). The proof is an
induction on the dimension: by transference, a short vector lies outside a hyperplane of almost
least height. Applied to the common kernel of a few forms of small height, it gives Siegel's lemma
(`exists_ne_zero_isShort_map_eq_zero`).
Transference also shows that, if `(1, Y)` has no linear relation of small height, the
vector `Y` is nearly parallel to each member of some basis of small integral vectors
(`exists_basis_abs_minor_le`, a form of Kronecker's theorem).

Reference: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps global, 2008, Thm 5.19;
McFeat, Geometry of numbers in adele spaces, 1971, §6; Bombieri, Vaaler, On Siegel's lemma, 1983,
Thm 3; for transference, Thiel, Adelic geometry and polarity, arXiv 1111.4097, Thm 1.1.
-/

open Module Real Function Submodule Filter Finset Fintype

namespace NumberField.AdelicNorm

variable {K V ι κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Fintype ι] [Fintype κ]
  (N : AdelicNorm K V κ)

include N in
/-- A norm has at least as many defining forms as the space has dimensions. -/
theorem finrank_le_card : finrank K V ≤ card κ := by
  simpa using
    LinearMap.finrank_le_finrank_of_injective (N.injective (.infinite (Classical.arbitrary _)))

variable [FiniteDimensional K V]

/-- The inductive step of Minkowski's second theorem. In a nonzero space there are a hyperplane and
a vector outside it whose log length (`IsShort`) is at most the height of the space, minus that of
the hyperplane, plus `(m + 2) * logDegreeRootDiscr K`. Here `m` is the number of linear forms that
define the norm, and the last factor depends on the degree and discriminant of `K` only. -/
theorem exists_isShort_height_sub [Nontrivial V] : ∃ (φ : Dual K V) (x : V), φ x ≠ 0 ∧
    N.IsShort (N.height ⊤ - N.height φ.ker + (card κ + 2) * logDegreeRootDiscr K) x := by
  -- Fix `y ≠ 0`. The heights of the hyperplanes that avoid `y` are bounded below, as adjoining `y`
  -- gives the whole space. Let `ker φ` have an almost least height.
  obtain ⟨y, y_ne⟩ := exists_ne (0 : V)
  let A := (N.height ·.ker) '' {φ : Dual K V | φ y ≠ 0}
  let r := placeAverage fun w ↦ log (N w y)
  have bounded (φ : Dual K V) (ne : φ y ≠ 0) :
      N.height ⊤ - (r + finrank K V) ≤ N.height φ.ker := by
    grw [← φ.span_singleton_sup_ker_eq_top ne, sup_comm, N.meanLogDistLE_log.height_le ne,
      φ.ker.finrank_le, add_sub_cancel_right]
  obtain ⟨ψ, ψ_ne⟩ := Projective.exists_dual_ne_zero K y_ne
  obtain ⟨_, ⟨φ, ne, rfl⟩, almost⟩ : ∃ a ∈ A, a < sInf A + 1 :=
    exists_lt_of_csInf_lt ⟨_, ψ, ψ_ne, rfl⟩ (lt_add_one _)
  -- The kernel of a form of height `s` has a smaller height, so it contains `y`.
  let s := N.height φ.ker - N.height ⊤ - 1
  have killed (ψ) (short : N.IsFormOfHeightLE ⊤ s ψ) : ψ y = 0 := by_contra fun ne ↦ by
    have kernel_le : N.height ψ.ker ≤ N.height ⊤ + s := by
      simpa using short.height_inf_ker_le N mem_top ne
    linarith [csInf_le (s := A) ⟨_, Set.forall_mem_image.2 bounded⟩ ⟨ψ, ne, rfl⟩]
  -- Hence `y` is a combination of short vectors, and `φ` does not vanish at one of them.
  have mem : y ∈ span K {x ∈ ⊤ |
      N.IsShort (N.height ⊤ - N.height φ.ker + (card κ + 2) * logDegreeRootDiscr K) x} :=
    N.mem_span_isShort .id mem_top (s := s) (by simpa using killed)
      (by linarith [one_le_logDegreeRootDiscr K])
  obtain ⟨x, ⟨-, hx⟩, outside⟩ := exists_apply_ne_zero_of_mem_span mem φ ne
  exact ⟨φ, x, outside, hx⟩

/-- **Minkowski's second theorem** over a number field. The space has a basis whose log lengths
`t j` add up to at most its height plus `(m + 1) ^ 2 * logDegreeRootDiscr K`. Here `ι` indexes the
basis, and `m = card κ` is the number of defining forms.

In increasing order the `t j` bound the logarithms of the successive minima, so this is the upper
bound for the product of the minima. The lower bound, with the loss `(dim V) ^ 2`, is Hadamard's
inequality (`height_le_sum` in `Adelic.Volume`). -/
theorem exists_basis_isShort_sum_le_height (hι : card ι = finrank K V) :
    ∃ (x : Basis ι K V) (t : ι → ℝ), (∀ j, N.IsShort (t j) (x j)) ∧
      ∑ j, t j ≤ N.height ⊤ + (card κ + 1) ^ 2 * logDegreeRootDiscr K := by
  -- Number the indices, and induct on the dimension `n ≤ m`. Each step loses the same amount.
  have one_le := one_le_logDegreeRootDiscr K
  have σ := (Fintype.equivFin ι).symm
  generalize card ι = n at *
  suffices ∃ (x : Basis (Fin n) K V) (t : Fin n → ℝ), (∀ j, N.IsShort (t j) (x j)) ∧
      ∑ j, t j ≤ N.height ⊤ + n * (card κ + 2) * logDegreeRootDiscr K by
    obtain ⟨x, t, short, sum_le⟩ := this
    have error_le : (n * (card κ + 2) : ℝ) ≤ (card κ + 1) ^ 2 :=
      mod_cast by grw [hι, N.finrank_le_card]; lia
    grw [error_le] at sum_le
    exact ⟨x.reindex σ, t ∘ σ.symm, by simp [short], (σ.symm.sum_comp t).trans_le sum_le⟩
  clear σ
  induction n generalizing V with
  | zero =>
    have trivial : (⊤ : Submodule K V) = ⊥ := by simp [← Submodule.finrank_eq_zero, ← hι]
    exact ⟨finBasisOfFinrankEq K V hι.symm, 0, nofun, by simp [trivial]⟩
  | succ n ih =>
    -- Add a short vector `y` to a basis of a hyperplane.
    have := nontrivial_of_finrank_eq_succ hι.symm
    obtain ⟨φ, y, ne, short⟩ := N.exists_isShort_height_sub
    have rank : finrank K φ.ker + 1 = finrank K V :=
      φ.finrank_ker_add_one_of_ne_zero (DFunLike.ne_iff.2 ⟨y, ne⟩)
    obtain ⟨x, t, x_short, sum_le⟩ := ih (N.restrict φ.ker) (by omega)
    let b := Basis.mkFinCons y x (fun c z hz eq ↦ by simpa [φ.mem_ker.1 hz, ne] using congr(φ $eq))
      fun z ↦ ⟨-(φ z / φ y), by simp [ne]⟩
    refine ⟨b, Fin.cons _ t, Fin.cases (by simpa [b] using short) (by simpa [b] using! x_short), ?_⟩
    grw [Fin.sum_cons, sum_le, height_comap, map_subtype_top, Nat.cast_succ]
    exact le_of_eq (by ring)

/-- **Siegel's lemma.** Let `U` be a subspace of dimension `n`, and let `card ι` linear forms `φ a`
have heights at most `C a ≥ 0` (`short`, `nonneg`). Let `m = card κ` be the number of forms that
define the norm. If `L ≥ 0` and

  `height U + ∑ a, C a + (m + 1) ^ 2 * logDegreeRootDiscr K < (n - card ι) L`,

then the `φ a` vanish at a nonzero vector of `U` of log length at most `L`. The last term on the
left is the loss in Minkowski's second theorem. -/
theorem exists_ne_zero_isShort_map_eq_zero (U : Submodule K V) {φ : ι → Dual K V} {C : ι → ℝ}
    (short : ∀ a, N.IsFormOfHeightLE ⊤ (C a) (φ a)) (nonneg : ∀ a, 0 ≤ C a) {L : ℝ} (hL : 0 ≤ L)
    (room : N.height U + ∑ a, C a + (card κ + 1) ^ 2 * logDegreeRootDiscr K <
      (finrank K U - card ι) * L) :
    ∃ u ∈ U, u ≠ 0 ∧ (∀ a, φ a u = 0) ∧ N.IsShort L u := by
  -- The common kernel `R` of the forms in `U` has a large dimension and a small height. So its
  -- minima cannot all exceed `L`.
  let R := U ⊓ ⨅ a, (φ a).ker
  have le_rank : finrank K U ≤ card ι + finrank K R := by
    grw [← U.finrank_map_add_finrank_inf_ker (.pi φ), LinearMap.ker_pi, Submodule.finrank_le,
      finrank_pi]
  have low : N.height R ≤ N.height U + ∑ a, C a := height_inf_iInf_ker_le short nonneg U
  obtain ⟨x, t, x_short, t_le⟩ :=
    (N.restrict R).exists_basis_isShort_sum_le_height (Fintype.card_fin _)
  rw [height_comap, map_subtype_top] at t_le
  have sum_lt : ∑ j, t j < ∑ _j : Fin (finrank K R), L :=
    calc ∑ j, t j < (finrank K U - card ι) * L := by grw [t_le, low, room]
      _ ≤ finrank K R * L := by grw [le_rank, Nat.cast_add, add_sub_cancel_left]
      _ = ∑ _j : Fin (finrank K R), L := by simp
  obtain ⟨j, -, lt⟩ := exists_lt_of_sum_lt sum_lt
  obtain ⟨mem, kernel⟩ := (x j).2
  exact ⟨x j, mem, by simpa using x.ne_zero j, (mem_iInf _).1 kernel, (x_short j).mono lt.le⟩

end NumberField.AdelicNorm

/-! ### Kronecker's theorem -/

namespace NumberField

variable {F μ : Type*} [Field F] [NumberField F] [Fintype μ] {Y : Option μ → F}

/-- **A form of Kronecker's approximation theorem** with bounds: a point without small relations is
approximated by a whole basis. Let `Y ∈ Fⁿ⁺¹` have the first entry `1` (at `none`) and the
logarithmic height `h`, and let `g ≥ (n + 2) ^ 2 * logDegreeRootDiscr F`. If `Y` satisfies no
nontrivial linear relation of logarithmic height at most `2 g`, then `Fⁿ` has a basis of vectors `z`
such that the minors of `Y` and `(0, z)`, that is the `z j` and the `Y i * z j - Y j * z i`, are
algebraic integers of absolute value at most `exp (h - g)` at every infinite place.

The point is the gain `exp (-g)`. Take `F = ℚ` and `Y = (1, a / q, b / q)`, with `|a|, |b| ≤ q` and
`gcd (a, b, q) = 1`, so that `h = log q`. The lattice of the integer pairs with `a y ≡ b x` modulo
`q` contains `(q, 0)` and `(0, q)`. If `Y` has no such relation, the theorem gives two independent
members with entries at most `q exp (-g)`. -/
theorem exists_basis_abs_minor_le (one : Y none = 1) {g : ℝ}
    (hg : (card μ + 2) ^ 2 * logDegreeRootDiscr F ≤ g)
    (no_relation : ¬ ∃ c ≠ 0, absLogHeight c ≤ 2 * g ∧ c ⬝ᵥ Y = 0) :
    ∃ z : Module.Basis μ F (μ → F), ∀ b (w : Place F) (i j : Option μ),
      w.abs (Y i * j.elim 0 (z b) - Y j * i.elim 0 (z b)) ≤
        exp (w.arch * (absLogHeight Y - g)) := by
  -- Apply transference to the maximum norm and the map `z ↦ p (0, z)`, where `p u = Y ∧ u`. It has
  -- the image of `p`, which vanishes at `Y`.
  classical
  let p := Matrix.wedge Y
  let ι : (μ → F) →ₗ[F] Option μ → F := .pi (Option.elim · 0 .proj)
  have ι_apply (z i) : ι z i = i.elim 0 z := by cases i <;> rfl
  have mem_image (u : Option μ → F) : p u ∈ Submodule.map (p ∘ₗ ι) ⊤ := by
    have shift : ι ((u - u none • Y) ∘ some) = u - u none • Y := by
      ext (_ | _) <;> simp [ι_apply, one]
    exact ⟨(u - u none • Y) ∘ some, mem_top, by simp [shift, p, Matrix.wedge_self]⟩
  set h := absLogHeight Y
  let N := AdelicNorm.supNorm F (Option μ × Option μ)
  have one_le := one_le_logDegreeRootDiscr F
  have forms : (card (Option μ × Option μ) + 1 : ℝ) ≤ (card μ + 2) ^ 2 :=
    mod_cast by simpa using by lia
  have loss_le : (card (Option μ × Option μ) + 1) * logDegreeRootDiscr F ≤ 2 * g - h + (h - g) := by
    grw [forms, hg]
    linarith
  -- A form `φ ≠ 0` of height at most `2 g - h` on the image would give a relation `c = φ ∘ p` for
  -- `Y`. The height of `c` is at most `2 g`, as the minors of a unit vector are entries of `Y`.
  have killed (u φ) (short : N.IsFormOfHeightLE (map (p ∘ₗ ι) ⊤) (2 * g - h) φ) : φ (p u) = 0 := by
    by_contra ne
    let c (k : Option μ) := φ (p (Pi.single k 1))
    have hc (u) : c ⬝ᵥ u = φ (p u) := by
      -- Expand `u` in the unit vectors.
      conv_rhs => rw [pi_eq_sum_univ' u]
      simp [c, dotProduct, mul_comm]
    have c_ne_zero : c ≠ 0 := fun eq ↦ ne (by simp [← hc, eq])
    let size (w : Place F) := log (⨆ i, w.abs (Y i))
    have unit_le (w : Place F) (k) : N w (p (Pi.single k 1)) ≤ exp (size w) := by
      refine (AdelicNorm.supNorm_apply_le_iff w).2 fun (i, j) ↦ ?_
      -- The minor at `(i, j)` is `0`, `-Y j`, `Y i` or `0`.
      by_cases hi : i = k <;> by_cases hj : j = k <;>
        simp [p, size, Matrix.wedge_apply, hi, hj, w.abs_le_exp_log_iSup, exp_nonneg]
    obtain ⟨β, _, average : placeAverage β ≤ 2 * g - h, bounded⟩ := short
    have c_le (w : Place F) (k) : w.abs (c k) ≤ exp (β w + size w) := by
      grw [bounded w _ (mem_image _), unit_le, exp_add]
    have height_le := calc absLogHeight c
      _ ≤ placeAverage fun w ↦ β w + size w := absLogHeight_le_placeAverage c_ne_zero c_le
      _ = placeAverage β + h := by rw [placeAverage_add, ← absLogHeight_eq_placeAverage]
      _ ≤ 2 * g := by linarith
    exact no_relation ⟨c, c_ne_zero, height_le, by rw [hc, Matrix.wedge_self, map_zero]⟩
  -- So the vectors with small minors span the space, and contain a basis.
  have span_eq : span F {z ∈ ⊤ | N.IsShort (h - g) (p (ι z))} = ⊤ :=
    eq_top_iff'.2 fun z ↦ N.mem_span_isShort (p ∘ₗ ι) mem_top (killed _) loss_le
  obtain ⟨z, mem⟩ := (Pi.basisFun F μ).exists_forall_mem_of_span_eq_top span_eq
  refine ⟨z, fun b w i j ↦ ?_⟩
  simpa [p, Matrix.wedge_apply, ι_apply] using
    (AdelicNorm.supNorm_apply_le_iff w).1 ((mem b).2 w) (i, j)

end NumberField

