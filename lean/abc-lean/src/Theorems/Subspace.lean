import Theorems.Bridge.Subspace

/-!
# Schmidt's subspace theorem

Let `L₁, …, Lₙ` be linearly independent linear forms in `n ≥ 2` variables with algebraic
coefficients, and `ε > 0`. The integer points at which the product of the forms is smaller than
`‖x‖ ^ (-ε)` lie in finitely many proper subspaces of `ℚ ^ n` (`schmidt_subspace`). Schlickewei's
form allows a number field `K` and finitely many primes (`schmidt_subspace_numberField`), and
`schmidt_subspace_effective` puts every solution of large height on a hyperplane of explicitly
bounded height.

A linear form on `K ^ n` is given by the vector `l` of its coefficients, so that its value at `x` is
`l ⬝ᵥ x`. The absolute values `w ^ w.mult` at the infinite places and `v` at the finite places
satisfy the product formula, `⨆ j, v (x j)` is the max norm, `mulHeight` is the projective height
relative to `K`, and `logHeight x / [K : ℚ]` is the absolute logarithmic height.
-/

open Height NumberField Module

namespace Theorems

/-- **Schmidt's subspace theorem** (1972). Let `L₁, …, Lₙ`, `n ≥ 2`, be linearly independent linear
forms with algebraic coefficients `L i j`, and `‖x‖` the largest of the `|x j|`. The nonzero integer
points with `∏ |Lᵢ x| < ‖x‖ ^ (-ε)`, for a fixed `ε > 0`, lie in finitely many proper subspaces
of `ℚ ^ n`. -/
theorem schmidt_subspace {n : ℕ} (two_le : 2 ≤ n) (L : Fin n → Fin n → ℂ)
    (algebraic : ∀ i j, IsAlgebraic ℚ (L i j)) (independent : LinearIndependent ℂ L)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (Fin n → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧ ∀ x : Fin n → ℤ, x ≠ 0 →
      ∏ i, ‖∑ j, L i j * x j‖ < (‖x‖ : ℝ) ^ (-ε) → ∃ V ∈ T, (fun j ↦ (x j : ℚ)) ∈ V := by
  -- At each infinite place `w` of `K` take the forms `M w i` that the embedding of `w` sends to
  -- `L i`, so that every place sees `|Lᵢ x|`, and apply the subspace theorem over `K`.
  obtain ⟨K, _, _, mem_range⟩ := Bridge.exists_numberField_forall_mem_range
    (a := fun ij : Fin n × Fin n ↦ L ij.1 ij.2) fun ij ↦ algebraic ij.1 ij.2
  choose M hM using fun (w : InfinitePlace K) i j ↦ mem_range w.embedding (i, j)
  have independent_M (w : InfinitePlace K) : LinearIndependent K (M w) := by
    have det_eq : w.embedding (Matrix.of (M w)).det = (Matrix.of L).det := by
      rw [RingHom.map_det]
      congr 1
      ext i j
      exact hM w i j
    have det_ne : (Matrix.of L).det ≠ 0 :=
      Matrix.nonsingular_iff_det_ne_zero.1 (.of_linearIndependent_row independent)
    exact Matrix.linearIndependent_rows_of_det_ne_zero (A := .of (M w)) fun h ↦ by
      simp [← det_eq, h] at det_ne
  obtain ⟨T, finite, top_notMem, hT⟩ :=
    Bridge.exists_finite_subspaces (S := ∅) (M := 0) independent_M (by simp) hε two_le
  obtain ⟨T', proper, hT'⟩ := Bridge.exists_finset_submodule_rat finite top_notMem
  refine ⟨T', proper, fun x hx small ↦ hT' _ ?_⟩
  have hxK : (fun j ↦ (x j : K)) ≠ 0 := by simpa [funext_iff] using hx
  have norm_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
  have form_eq (w : InfinitePlace K) (i : Fin n) :
      w (M w i ⬝ᵥ fun j ↦ (x j : K)) = ‖∑ j, L i j * x j‖ := by
    simp [← w.norm_embedding_eq, dotProduct, hM]
  simp only [Rat.cast_intCast]
  refine hT _ hxK ?_
  calc _ = ((∏ i, ‖∑ j, L i j * x j‖) / ‖x‖ ^ n) ^ finrank ℚ K := by
        simp only [form_eq, Bridge.iSup_infinitePlace_intCast]
        simp [Finset.prod_pow, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    _ ≤ (‖x‖ ^ (-ε) / ‖x‖ ^ n) ^ finrank ℚ K := by gcongr
    _ = (‖x‖ ^ finrank ℚ K) ^ (-(n + ε)) := by
        rw [← Real.rpow_sub_natCast norm_pos.ne', Real.rpow_pow_comm norm_pos.le]
        ring_nf
    _ ≤ mulHeight (fun j ↦ (x j : K)) ^ (-(n + ε)) :=
        Real.rpow_le_rpow_of_nonpos (mulHeight_pos _) (Bridge.mulHeight_intCast_le hxK)
          (neg_nonpos.2 (by positivity))

/-- **The subspace theorem of Schmidt and Schlickewei** (1977). Let `K` be a number field, `S` a
finite set of primes of `K`, `n ≥ 2` and `ε > 0`. At each infinite place `w` and each `v ∈ S` take
`n` linearly independent linear forms `L w i`, `M v i` with coefficients in `K`. The nonzero points
of `K ^ n` with `∏ |Lᵢ x|_v / |x|_v ≤ H(x) ^ (-n - ε)`, the product over these places and forms, lie
in finitely many proper subspaces. Here `H` is the projective height relative to `K`, `|x|_v` is the
max norm, and the absolute values are those of the product formula (squared at complex places).
Coefficients outside `K` are not treated. -/
theorem schmidt_subspace_numberField {K : Type} [Field K] [NumberField K] {n : ℕ} (two_le : 2 ≤ n)
    (S : Finset (FinitePlace K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (Fin n → K)), (∀ V ∈ T, V ≠ ⊤) ∧ ∀ x : Fin n → K, x ≠ 0 →
      (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
        ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ mulHeight x ^ (-(n + ε)) →
      ∃ V ∈ T, x ∈ V := by
  obtain ⟨T, finite, top_notMem, hT⟩ :=
    Bridge.exists_finite_subspaces infinite_independent finite_independent hε two_le
  lift T to Finset (Submodule K (Fin n → K)) using finite
  exact ⟨T, fun V hV ↦ ne_of_mem_of_not_mem hV top_notMem, hT⟩

/-- **The subspace theorem with explicit bounds.** In the setting of
`schmidt_subspace_numberField`, for any `n`, let `d = [K : ℚ]` and `ε = 1 / (t + 1)`, and let `h` be
the absolute logarithmic height. Let the forms be taken from a set of `R` forms whose coefficient
vectors `l` have `h(1 : l) ≤ η`. Put
`C = 2 ^ ((16 (n + R + 1)) ^ (3 n + 37) (t + 1) ^ 4 (⌊log₂ ((d + 1) (t + 1))⌋ + 1) ^ 3)`. Let `H`
be a real number with `log H / d ≥ C (1 + η + log |disc K| + ∑_{v ∈ S} log N(v) / d)`. A point
`x ≠ 0` of relative height at most `H` with `∏ |Lᵢ x|_v / |x|_v ≤ H ^ (-n - ε)` lies on a hyperplane
`y ⬝ᵥ x = 0` over `K` with `h(y) ≤ 4 ^ n (n + 1) ^ 2 (1 + η)`. If `H` is the height of `x`, then
`log H / d = h(x)`: a solution of Schmidt's inequality has bounded height or lies on a hyperplane
of bounded height.
Vojta (1989) found effective subspaces that hold all but finitely many solutions; the classical
proofs do not bound the heights of the exceptions. -/
theorem schmidt_subspace_effective {K : Type} [Field K] [NumberField K] {d n R : ℕ}
    (degree : finrank ℚ K = d) (forms : Finset (Fin n → K)) (card : forms.card = R) {η : ℝ}
    (height_le : ∀ l ∈ forms, logHeight (Fin.cons 1 l : Fin (n + 1) → K) / d ≤ η)
    (S : Finset (FinitePlace K))
    (L : InfinitePlace K → Fin n → Fin n → K) (M : FinitePlace K → Fin n → Fin n → K)
    (infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms)
    (finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v))
    (t : ℕ) {x : Fin n → K} (hx : x ≠ 0) {H : ℝ} (le_H : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large :
      2 ^ ((16 * (n + R + 1)) ^ (3 * n + 37) * (t + 1) ^ 4 *
          (Nat.log 2 ((d + 1) * (t + 1)) + 1) ^ 3) *
        (1 + η + Real.log |(discr K : ℝ)| +
          (∑ v ∈ S, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)) / d) ≤ Real.log H / d) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ logHeight y / d ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η) := by
  -- Pass to absolute heights.
  subst degree card
  simp only [← absLogHeight_eq_logHeight_div_finrank,
    ← affineAbsLogHeight_eq_absLogHeight_cons] at height_le ⊢
  refine Subspace.exists_hyperplane_of_prod_le infinite_mem finite_mem infinite_independent
    finite_independent height_le t hx le_H small ?_
  rwa [Subspace.subspaceThreshold, Nat.cast_pow, Nat.cast_ofNat]

end Theorems
