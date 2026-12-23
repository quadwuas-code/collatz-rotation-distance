import Lib.Height.Linear
import Lib.LinearAlgebra.Determinant.AlternatingMap
import Lib.LinearAlgebra.Determinant.MaximalMinors
import Lib.LinearAlgebra.Subspace.EchelonBasis
import Lib.NumberField.Adelic.Norm

/-!
# The height of a subspace for an adelic norm

This file defines the covolume in Minkowski's second theorem over a number field `K`. Let `N` be an
adelic norm on a space `V` over `K`: at each place `w`, `N w x` is the largest absolute value of
finitely many *defining forms*, each divided by a bound. For a basis `u` of an `m`-dimensional
subspace `U`, let `maxMinor w u` be the largest `m × m` minor of these normalised forms. The
*height* of `U` (`height`) is `∑_w [K_w : ℚ_p] / [K : ℚ] * log (maxMinor w u)`; by the product
formula it does not depend on the basis. For the maximum norm it is the height of the Plücker
coordinates of `U` (`height_supNorm_span`): Schmidt's height, with the maximum norm at infinity in
place of the Euclidean norm. In general it is minus the Arakelov degree of the line `⋀^m U`, for the
norm given by the largest minor, divided by `[K : ℚ]`. Gaudron's degree, defined by the Haar measure
of the unit ball, is not compared with it here.

Volume is base times altitude, by Cramer's rule and Laplace's expansion: adjoining `x ∉ U` raises
the height by the mean log distance of `x` from `U`, up to `m` (`meanLogDistLE_height_sub`,
`MeanLogDistLE.height_le`). So the height of a linear form, that is, its mean log operator norm,
bounds the height gained in its kernel (`IsFormOfHeightLE.height_inf_ker_le`). Adjoining one vector
at a time gives Hadamard's inequality with the loss `m ^ 2` (`height_le_sum`), and passing to one
kernel at a time bounds the height of the kernel of several forms. These results serve Minkowski's
theorem, Siegel's lemma and the estimates for spaces of tangent vectors in `New.Vojta`.

Reference: Gaudron, Pentes des fibrés vectoriels adéliques sur un corps global, 2008, Déf 4.1, Prop
4.13, 4.22; Schmidt, On heights of algebraic subspaces and diophantine approximations, 1967;
Bombieri, Vaaler, On Siegel's lemma, 1983; Bost, Algebraic leaves of algebraic foliations over
number fields, 2001, Prop 4.6.
-/

open Module Real Function Matrix Submodule Set exteriorPower

/-! ### Preliminaries on subspaces -/

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {U H : Submodule K V}

/-- If a linear form does not vanish at `x ∈ H`, then `H` is spanned by `x` and the kernel of the
form on `H`. -/
theorem inf_ker_sup_span {φ : Dual K V} {x : V} (hx : x ∈ H) (ne : φ x ≠ 0) :
    H ⊓ φ.ker ⊔ K ∙ x = H := by
  rw [inf_sup_assoc_of_le _ (by simpa), sup_comm, φ.span_singleton_sup_ker_eq_top ne, inf_top_eq]

variable [FiniteDimensional K V]

variable (U) in
/-- A subspace of a finite-dimensional space is the span of finitely many independent vectors. -/
theorem exists_linearIndependent_span_eq :
    ∃ (m : ℕ) (u : Fin m → V), LinearIndependent K u ∧ span K (range u) = U :=
  have ⟨u, _, span_eq, hu⟩ := exists_fun_fin_finrank_span_eq K (U : Set V)
  ⟨_, u, hu, span_eq.trans U.span_eq⟩

/-- Let each subspace between `U` and `H`, other than `H`, have a vector of `H` outside it whose
adjunction raises the function `F` by at most `t`. Then `F H` exceeds `F U` by at most
`(dim H - dim U) t`. -/
theorem le_add_finrank_sub_mul_of_adjoin {F : Submodule K V → ℝ} {t : ℝ} (le : U ≤ H)
    (step : ∀ T, U ≤ T → T < H → ∃ x ∈ H, x ∉ T ∧ F (T ⊔ K ∙ x) ≤ F T + t) :
    F H ≤ F U + (finrank K H - finrank K U) * t := by
  induction U using WellFoundedGT.induction with | ind U ih
  obtain rfl | lt := le.eq_or_lt
  · simp
  obtain ⟨x, hx, notMem, first⟩ := step U le_rfl lt
  have rest : F H ≤ F (U ⊔ K ∙ x) + (finrank K H - (finrank K U + 1)) * t := by
    simpa [finrank_sup_span_singleton notMem] using
      ih (U ⊔ K ∙ x) (by simpa) (by simp [le, hx]) fun T hT ↦ step T (le_sup_left.trans hT)
  linarith

end Submodule

namespace NumberField.AdelicNorm

variable {K V W ι : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [Finite ι] (N : AdelicNorm K V ι) (w : Place K) {m : ℕ}

/-! ### The exterior powers of a norm -/

variable (m) in
/-- The `m`-th exterior power of an adelic norm. Its defining forms are the products
`ℓ_{p 0} ∧ … ∧ ℓ_{p (m - 1)}` of `m` defining forms of `N`, and their bounds are the products of the
bounds. For the maximum norm on `Kⁿ` they are the Plücker coordinates. -/
@[simps side] noncomputable def exteriorPower : AdelicNorm K (⋀[K]^m V) (Fin m → ι) where
  forms w := .pi (fun p ↦ pairingDual K _ m (ιMulti K m (.proj ∘ p))) ∘ₗ map m (N.forms w)
  side w p := ∑ j, N.side w (p j)
  injective w ξ η eq := by
    -- The forms for increasing `p` are the coordinates in a basis of the exterior power of `ι → K`.
    classical
    let : LinearOrder ι := linearOrderOfSTO WellOrderingRel
    refine map_injective_field (N.injective w) <|
      ((Pi.basisFun K ι).exteriorPower m).ext_elem fun s ↦ ?_
    simpa only [basis_repr_apply] using! congrFun eq (powersetCard.ofFinEmbEquiv.symm s)
  finite_range := by
    simpa only [← range_comp'] using N.finite_range.image (_ ∘ₗ map m ·)
  hasFiniteSupport_side :=
    N.hasFiniteSupport_side.subset fun w ↦ mt fun zero ↦ by simp [zero, Pi.zero_def]
  side_mem w p := sum_mem fun j _ ↦ N.side_mem w (p j)

/-- The forms of the exterior power at `u 0 ∧ … ∧ u (m - 1)` are the `m × m` minors of the values
of the forms of `N`. -/
@[simp] theorem forms_exteriorPower (u : Fin m → V) (p : Fin m → ι) :
    (N.exteriorPower m).forms w (ιMulti K m u) p = (of fun i j ↦ N.forms w (u i) (p j)).det := by
  simp [exteriorPower, pairingDual_ιMulti_ιMulti]

/-- The largest minor of the vectors `u` at `w`: the norm of `u 0 ∧ … ∧ u (m - 1)`. It is the
largest absolute value of an `m × m` determinant of the defining forms of `N` on `u`, each form
divided by its bound. It measures the parallelepiped spanned by `u`; for `m = 1` it is the norm of
the vector. -/
noncomputable abbrev maxMinor (u : Fin m → V) : ℝ := N.exteriorPower m w (ιMulti K m u)

variable {u : Fin m → V} {x z : V}

/-- Adding to the first vector a combination of the others does not change the largest minor. -/
theorem maxMinor_cons_add (hz : z ∈ span K (range u)) :
    N.maxMinor w (vecCons (x + z) u) = N.maxMinor w (vecCons x u) := by
  have zero : ιMulti K _ (vecCons z u) = 0 :=
    AlternatingMap.map_linearDependent _ _ fun hzu ↦ (linearIndependent_finCons.1 hzu).2 hz
  rw [maxMinor, AlternatingMap.map_vecCons_add, zero, add_zero]

/-- The largest minor of linearly independent vectors is positive. -/
theorem maxMinor_pos (hu : LinearIndependent K u) : 0 < N.maxMinor w u :=
  map_pos_of_ne_zero _ hu.ιMulti_ne_zero

/-- **Laplace's expansion** along the first row. The largest minor of `x, u` is at most the norm of
`x` times the largest minor of `u`, times the number `m + 1` of terms if the place is infinite. -/
theorem maxMinor_cons_le : N.maxMinor w (vecCons x u) ≤
    (m + 1) ^ w.arch * (N w x * N.maxMinor w u) := by
  refine (le_iff _).2 fun p ↦ ?_
  -- Each of the `m + 1` terms is a value at `x` times a minor of `u`. The bounds of the forms in
  -- the two factors are together those of the forms `p`.
  let minor := (N.exteriorPower m).forms w (ιMulti K m u)
  let term (j : Fin (m + 1)) := (-1) ^ (j : ℕ) * N.forms w x (p j) * minor (p ∘ j.succAbove)
  have term_le (j) : w.abs (term j) ≤ exp (∑ i, N.side w (p i)) * (N w x * N.maxMinor w u) := by
    grw [map_mul, map_mul, abs_forms_le, abs_forms_le, j.sum_univ_succAbove, exp_add]
    simp [mul_mul_mul_comm]
  have expansion : (N.exteriorPower _).forms w (ιMulti K _ (vecCons x u)) p = ∑ j, term j := by
    simp only [term, minor, forms_exteriorPower, det_succ_row_zero]
    rfl
  grw [expansion, w.abs.sum_le_card_pow_arch_mul (by positivity) fun j _ ↦ term_le j, mul_left_comm]
  simp

/-- The largest minor of independent vectors is a nonzero determinant, that of some forms `p`. -/
theorem exists_det_eq_maxMinor (hu : LinearIndependent K u) : ∃ p : Fin m → ι,
    (of fun i j ↦ N.forms w (u i) (p j)).det ≠ 0 ∧ exp (-∑ j, N.side w (p j)) *
      w.abs (of fun i j ↦ N.forms w (u i) (p j)).det = N.maxMinor w u := by
  simpa only [forms_exteriorPower, exteriorPower_side] using
    exists_forms_eq _ (N.maxMinor_pos w hu)

/-- **Cramer's rule.** For independent vectors `u`, some translate of `x` by their span has norm at
most the largest minor of `x, u` divided by the largest minor of `u`. -/
theorem exists_mul_maxMinor_le (hu : LinearIndependent K u) (x : V) :
    ∃ z ∈ span K (range u), N w (x + z) * N.maxMinor w u ≤ N.maxMinor w (vecCons x u) := by
  -- Let `det A` be a largest minor, of the forms `p`.
  obtain ⟨p, ne, largest⟩ := N.exists_det_eq_maxMinor w hu
  set A := of fun i j ↦ N.forms w (u i) (p j)
  -- Choose `z` so that the forms `p` vanish at `x + z`.
  obtain ⟨c, hc : c ᵥ* A = fun j ↦ -N.forms w x (p j)⟩ :=
    vecMul_surjective_iff_isUnit.2 (A.isUnit_iff_isUnit_det.2 ne.isUnit) _
  let z := ∑ i, c i • u i
  have hz : z ∈ span K (range u) := (mem_span_range_iff_exists_fun K).2 ⟨_, rfl⟩
  have zero (j) : N.forms w (x + z) (p j) = 0 := by
    simpa [z, A, vecMul, dotProduct, eq_neg_iff_add_eq_zero, add_comm] using congrFun hc j
  -- So the minor of the forms `k, p` at `x + z, u` is the value of the form `k` times `det A`.
  let minor := (N.exteriorPower _).forms w (ιMulti K _ (vecCons (x + z) u))
  have value_le (k) := calc exp (-N.side w k) * w.abs (N.forms w (x + z) k) * N.maxMinor w u
    _ = exp (-∑ j, N.side w (vecCons k p j)) * w.abs (minor (vecCons k p)) := by
      simp [← largest, minor, det_succ_row_zero, Fin.sum_univ_succ, zero, exp_add,
        submatrix, A, mul_mul_mul_comm, mul_comm, -map_add]
    _ ≤ N.maxMinor w (vecCons (x + z) u) := Finite.le_ciSup_of_le _ le_rfl
    _ = N.maxMinor w (vecCons x u) := N.maxMinor_cons_add w hz
  exact ⟨z, hz, (iSup_mul_of_nonneg (by positivity) _).trans_le
    (Real.iSup_le value_le (by positivity))⟩

/-! ### The height -/

variable [FiniteDimensional K V] {U H : Submodule K V}

variable (U) in
/-- The height of a subspace `U` for the norm `N`: the average over the places of the logarithm of
the largest minor of a basis. It takes the place of the log covolume for the adelic unit ball of
`U`, and is an analogue of minus the Arakelov degree of `U` divided by `[K : ℚ]`; no discriminant
enters. For the maximum norm it is the height of the Plücker coordinates of `U`. -/
noncomputable def height : ℝ := placeAverage fun w ↦ log (N.maxMinor w ((↑) ∘ finBasis K U))

/-- The height does not depend on the basis. For any independent vectors, that of their span is the
average over the places of the logarithm of their largest minor. -/
theorem height_span (hu : LinearIndependent K u) :
    N.height (span K (range u)) = placeAverage fun w ↦ log (N.maxMinor w u) := by
  generalize span_eq : span K (range u) = U
  obtain rfl : m = finrank K U := by rw [← span_eq, finrank_span_eq_card hu, Fintype.card_fin]
  -- The basis `b` in the definition is `g u` for an invertible matrix `g`.
  let b : _ → V := (↑) ∘ finBasis K U
  have hb : LinearIndependent K b := (finBasis K U).linearIndependent.map' _ U.ker_subtype
  obtain ⟨g, ne : g.det ≠ 0, eq : ∀ i, ∑ j, g i j • u j = b i⟩ :=
    hb.exists_det_ne_zero_of_mem_span fun i ↦ span_eq.ge (coe_mem _)
  have log_eq (w : Place K) : log (N.maxMinor w b) = log (w.abs g.det) + log (N.maxMinor w u) := by
    rw [← funext eq, maxMinor, AlternatingMap.map_sum_smul_eq_det_smul, smul_eq,
      log_mul (w.abs.ne_zero ne) (N.maxMinor_pos w hu).ne']
  rw [height, funext log_eq, placeAverage_add, placeAverage_log_abs, zero_add]

@[simp] theorem height_bot : N.height ⊥ = 0 := by
  simpa [apply_eq] using N.height_span (u := ![]) linearIndependent_empty_type

/-- For the norm pulled back along an injective map, a subspace has the height of its image. -/
@[simp] theorem height_comap [FiniteDimensional K W] {f : W →ₗ[K] V} (hf : Injective f)
    (U : Submodule K W) : (N.comap f hf).height U = N.height (U.map f) := by
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  rw [map_span, ← range_comp, height_span _ hu,
    N.height_span (hu.map' f (LinearMap.ker_eq_bot.2 hf))]
  simp [apply_eq, comap]

/-- **The covolume of a box.** Let the unit ball on `Kⁿ` be given at each place by `n` inequalities
`|ℓᵢ x| ≤ bᵢ`. The height of `Kⁿ` is the average over the places of `log (|det ℓ| / ∏ bᵢ)`. -/
theorem height_top_eq {ι : Type*} [Fintype ι] (N : AdelicNorm K (ι → K) ι) :
    N.height ⊤ = placeAverage fun w ↦ log (w.abs (N.forms w).det) - ∑ i, N.side w i := by
  -- The largest minor of the standard basis `u` is not zero, so its forms `p` are distinct. Hence
  -- they are all the forms, in some order `σ`, and the minor is the determinant up to a sign.
  classical
  let e := Fintype.equivFin ι
  let u := (Pi.basisFun K ι).reindex e
  rw [← u.span_eq, N.height_span u.linearIndependent]
  congr with w
  obtain ⟨p, ne, largest⟩ := N.exists_det_eq_maxMinor w u.linearIndependent
  have injective : Injective p := fun i j eq ↦
    by_contra fun ne' ↦ ne (det_zero_of_column_eq ne' (by simp [eq]))
  obtain ⟨σ, rfl⟩ : ∃ σ : _ ≃ ι, ⇑σ = p :=
    ⟨.ofBijective p (injective.bijective_of_nat_card_le (by simp)), rfl⟩
  have minor_eq : (of fun i j ↦ N.forms w (u i) (σ j)) =
      (N.forms w).toMatrix'ᵀ.reindex e σ.symm := by simp [u, submatrix]
  rw [← largest, log_mul (exp_ne_zero _) (w.abs.ne_zero ne), minor_eq, det_reindex]
  simp [neg_add_eq_sub, σ.sum_comp]

/-! ### Adjoining vectors to a subspace -/

/-- The height of the span of independent vectors `u` and one more vector `x`. -/
theorem height_span_sup (hu : LinearIndependent K u) (hx : x ∉ span K (range u)) :
    N.height (span K (range u) ⊔ K ∙ x) =
      placeAverage fun w ↦ log (N.maxMinor w (vecCons x u)) := by
  simpa [span_insert, sup_comm] using N.height_span (u := vecCons x u) (hu.finCons hx)

variable {N} {s t : ℝ} {φ : Dual K V}

/-- **The altitude is at most volume over base.** The mean log distance of `x` from `U` is at most
the height of `U + K x` minus that of `U`. -/
theorem meanLogDistLE_height_sub : N.MeanLogDistLE U (N.height (U ⊔ K ∙ x) - N.height U) x := by
  by_cases hx : x ∈ U
  · exact meanLogDistLE_of_mem hx
  -- Average Cramer's rule for a basis `u` of `U`.
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  rw [N.height_span_sup hu hx, N.height_span hu, ← placeAverage_sub]
  refine ⟨_, by fun_prop, le_rfl, fun w ↦ ?_⟩
  have pos := N.maxMinor_pos w hu
  obtain ⟨z, hz, le⟩ := N.exists_mul_maxMinor_le w hu x
  exact ⟨z, hz, by grw [exp_sub, exp_log pos, le_div_iff₀ pos, le, ← le_exp_log]⟩

/-- **The volume is at most base times altitude.** If `x ∉ U` has mean log distance at most `t` from
`U`, then adjoining `x` raises the height by at most `t + dim U`. -/
theorem MeanLogDistLE.height_le (near : N.MeanLogDistLE U t x) (hx : x ∉ U) :
    N.height (U ⊔ K ∙ x) ≤ N.height U + (t + finrank K U) := by
  -- Average Laplace's expansion for a basis `u` of `U` and a short translate of `x`.
  obtain ⟨m, u, hu, rfl⟩ := U.exists_linearIndependent_span_eq
  obtain ⟨μ, _, average, near⟩ := near
  have log_le (w : Place K) :
      log (N.maxMinor w (vecCons x u)) ≤ w.arch * m + (μ w + log (N.maxMinor w u)) := by
    obtain ⟨z, hz, norm_le⟩ := near w
    have pos := N.maxMinor_pos w hu
    refine (log_le_iff_le_exp (N.maxMinor_pos w (hu.finCons hx))).2 ?_
    grw [exp_add, exp_add, exp_log pos, exp_nat_mul, ← add_one_le_exp, ← norm_le]
    exact (N.maxMinor_cons_add w hz).ge.trans (N.maxMinor_cons_le w)
  grw [N.height_span_sup hu hx, placeAverage_mono log_le, placeAverage_add, placeAverage_add,
    placeAverage_arch_mul, average, N.height_span hu, finrank_span_eq_card hu, Fintype.card_fin]
  exact le_of_eq (by ring)

/-! ### Corollaries -/

variable (N) in
/-- Let `φ` be a linear form that is not zero on `H` and has height at most `s` there. The height of
`H ⊓ ker φ` exceeds that of `H` by at most `s`. -/
theorem IsFormOfHeightLE.height_inf_ker_le (short : N.IsFormOfHeightLE H s φ) (hx : x ∈ H)
    (ne : φ x ≠ 0) :
    N.height (H ⊓ φ.ker) ≤ N.height H + s := by
  have near : N.MeanLogDistLE (H ⊓ φ.ker) _ x := meanLogDistLE_height_sub
  rw [inf_ker_sup_span hx ne] at near
  linarith [short.add_nonneg near hx ne]

/-- Let each form `φ a` have height at most `C a ≥ 0`. Passing from `H` to its vectors that all the
forms kill raises the height by at most `∑ a, C a`. This is the step from Minkowski's theorem to
Siegel's lemma. -/
theorem height_inf_iInf_ker_le {α : Type*} [Fintype α] {φ : α → Dual K V} {C : α → ℝ}
    (short : ∀ a, N.IsFormOfHeightLE ⊤ (C a) (φ a)) (nonneg : ∀ a, 0 ≤ C a) (H : Submodule K V) :
    N.height (H ⊓ ⨅ a, (φ a).ker) ≤ N.height H + ∑ a, C a := by
  -- Pass to the kernels one at a time.
  classical
  suffices ∀ s : Finset α, N.height (H ⊓ ⨅ a ∈ s, (φ a).ker) ≤ N.height H + ∑ a ∈ s, C a by
    simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simp
  | insert a s notMem ih =>
    set U := H ⊓ ⨅ a ∈ s, (φ a).ker
    have step : N.height (U ⊓ (φ a).ker) ≤ N.height U + C a := by
      by_cases! zero : ∀ x ∈ U, φ a x = 0
      · simpa [inf_of_le_left (b := (φ a).ker) zero] using nonneg a
      obtain ⟨x, hx, ne⟩ := zero
      exact ((short a).mono le_top).height_inf_ker_le N hx ne
    rw [Finset.iInf_insert, Finset.sum_insert notMem, inf_comm (φ a).ker, ← inf_assoc]
    linarith

/-- **Hadamard's inequality.** If `n` independent vectors `u i` have log length at most `t i`
(`IsShort`), then the height of their span is at most `∑ i, t i + n ^ 2`. -/
theorem height_le_sum {σ : Type*} [Fintype σ] {u : σ → V} (hu : LinearIndependent K u) {t : σ → ℝ}
    (short : ∀ i, N.IsShort (t i) (u i)) :
    N.height (span K (range u)) ≤ ∑ i, t i + Fintype.card σ ^ 2 := by
  -- Adjoin the vectors one at a time.
  suffices ∀ s : Finset σ, N.height (span K (u '' s)) ≤ ∑ i ∈ s, (t i + Fintype.card σ) by
    simpa [Finset.sum_add_distrib, sq] using this .univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    have rank_le : finrank K (span K (u '' s)) ≤ Fintype.card σ :=
      (Set.finrank_mono (image_subset_range ..)).trans (finrank_range_le_card u)
    grw [Finset.coe_cons, image_insert_eq, span_insert, sup_comm, Finset.sum_cons,
      (short i).meanLogDistLE.height_le (hu.notMem_span_image hi), ih, rank_le, add_comm]

/-- If `U ≤ H`, and `H` is spanned by vectors of mean log distance at most `t` from `U`, then each
added dimension adds at most `t + dim V ≤ s` to the height. Summed along a filtration, this takes
the place of Bost's slope inequality, with bounds for generators instead of slopes. -/
theorem height_le_of_isSpannedBy (spans : H.IsSpannedBy (N.MeanLogDistLE U t)) (le : U ≤ H)
    (hs : t + finrank K V ≤ s) : N.height H ≤ N.height U + (finrank K H - finrank K U) * s := by
  -- Adjoin such vectors to `U`, one at a time.
  refine le_add_finrank_sub_mul_of_adjoin (F := N.height) le fun T hT lt ↦ ?_
  obtain ⟨x, ⟨hx, near⟩, notMem : x ∉ T⟩ :=
    not_subset.1 fun subset ↦ lt.not_ge (spans.trans (span_le.2 subset))
  exact ⟨x, hx, notMem, by grw [(near.mono le_rfl hT).height_le notMem, T.finrank_le, hs]⟩

/-! ### The maximum norm -/

variable {ι : Type*} [Finite ι] {B : Matrix (Fin m) ι K}

/-- **Schmidt's height, for the maximum norm.** For this norm, the height of the span of independent
vectors is the height of their maximal minors, the Plücker coordinates. Schmidt takes the Euclidean
norm at infinity, not the maximum norm. -/
theorem height_supNorm_span (hB : LinearIndependent K B.row) :
    (supNorm K ι).height (span K (range B.row)) = absLogHeight B.maximalMinor := by
  rw [height_span _ hB, absLogHeight_eq_placeAverage]
  simp [apply_eq, supNorm, maximalMinor, submatrix]

theorem height_supNorm_nonneg (U : Submodule K (ι → K)) : 0 ≤ (supNorm K ι).height U := by
  obtain ⟨m, B, hB, rfl⟩ := U.exists_linearIndependent_span_eq
  exact (absLogHeight_nonneg _).trans_eq (height_supNorm_span hB).symm

/-- Let `E` be a reduced echelon basis of a subspace `U` of `K ^ ι`. The `i`-th coordinate of its
`a`-th vector has absolute logarithmic Weil height at most the height of `U` for the maximum norm,
which is the height of its Plücker coordinates (`height_supNorm_span`). -/
theorem _root_.Submodule.EchelonBasis.absLogHeight₁_le {U : Submodule K (ι → K)}
    (E : U.EchelonBasis) (a i) : absLogHeight₁ (E.row a i) ≤ (supNorm K ι).height U := by
  -- They are quotients of Plücker coordinates.
  let B := Matrix.of E.row
  have pivots : B.submatrix id E.pivot = 1 := Matrix.ext E.row_pivot
  calc absLogHeight₁ (B a i)
      = absLogHeight₁ (B.maximalMinor (update E.pivot a i) / B.maximalMinor E.pivot) := by
        rw [← B.adjugate_submatrix_mul_apply_eq_maximalMinor, maximalMinor, pivots]
        simp
    _ ≤ absLogHeight B.maximalMinor := absLogHeight₁_div_le_absLogHeight ..
    _ = _ := (height_supNorm_span E.linearIndependent).symm.trans (congrArg _ E.span_eq)

end NumberField.AdelicNorm

