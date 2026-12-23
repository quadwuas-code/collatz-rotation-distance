import New.Foundations.RankModule.Definable

/-!
# Codimension bounds and continuity of the operations

This file gives the metric facts on which completion, dimension theory and places rest (steps 3 and
4 of the overview take limits of subspaces throughout). Let `M` be a `ValuedModule` over a
commutative ring `R`. Its subspaces `M.Sub ι` of `W ^ ι` (`M.Sub Unit` for `W` itself) have a value
`val`, a dimension or log volume. The number `relVal A B = val A - val (A ∩ B)` is the codimension
of `A ∩ B` in `A`, and the distance of `A` and `B` is `relVal A B + relVal B A`.

Main result (`relVal_le_sum`): if `t j x ∈ C j` for all `x ∈ X`, the conditions `t j x ∈ B j` cut
the value of `X` by at most `∑ j, relVal (C j) (B j)`; a refinement covers triangular systems. For
the projections of a product it gives `relVal_pi_le`, so a box `∏ i, U i` is a Lipschitz function of
its sides. The operations `t A + B` and `A ∩ t⁻¹ B` are continuous too. `RankModule.Dimension`
applies the bounds to rank modules.
-/

namespace ValuedModule

open MetricLattice

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J]

/-! ### The codimension of a system of conditions -/

/-- If `t` maps `X` into `C`, the condition `t x ∈ B` cuts the value of `X` by at most the
codimension of `C ∩ B` in `C`. -/
theorem relVal_infComap_le {X : M.Sub ι} {t : Matrix κ ι R} {B C : M.Sub κ} (maps : t ∈ X.hom C) :
    relVal X (X.infComap t B) ≤ relVal C B := by
  -- By the modular law the cost is what `t X` adds to `B`.
  have image : X.mapSup t B ≤ C ⊔ B :=
    Sub.mapSup_le_iff.2 ⟨Sub.hom_mono le_rfl le_sup_left maps, le_sup_right⟩
  rw [relVal_of_ge (Sub.infComap_le_left ..), relVal_eq_val_sup_sub]
  linarith [val_mono image, val_mapSup_add_val_infComap X t B]

/-- **Conditions one at a time.** Let `X`, `Y`, `B j`, `C j` be subspaces and `t j` matrices. Impose
the conditions `t j x ∈ B j`, `j ∈ s`, on the `x ∈ X`, and let `Y` contain all solutions;
`(t j).onTuples x` is `t j x`. If always `t j x ∈ C j`, the codimension `relVal X Y` of `X ∩ Y` in
`X` is at most the sum of the codimensions of the `C j ∩ B j` in the `C j`. This is the case of
constant `g`. In general `t j x ∈ C j` is needed only for the `x` that obey the conditions `k` with
`g k < g j`, which are imposed first; `g` need not be injective. For example, let
`X = {(x₁, x₂) : x₁ - x₂ ∈ U}` and impose `x₂ ∈ B₂` first. This confines `x₁` to `C₁ = U + B₂`, so
the condition `x₁ ∈ B₁` then costs at most the codimension of `C₁ ∩ B₁` in `C₁`. For `B j = 0` and
`Y = 0` this is the count by echelon form: a space of polynomials has at most the total dimension of
its spaces `C j` of first nonzero coefficients. -/
theorem relVal_le_sum {J α : Type} [LinearOrder α] {μ : J → Type} [∀ j, Fintype (μ j)]
    (s : Finset J) (g : J → α) (t : ∀ j, Matrix (μ j) ι R) {B C : ∀ j, M.Sub (μ j)} {X Y : M.Sub ι}
    (bound : ∀ x ∈ X, ∀ j ∈ s, (∀ k ∈ s, g k < g j → (t k).onTuples x ∈ B k) →
      (t j).onTuples x ∈ C j)
    (solutions : ∀ x ∈ X, (∀ j ∈ s, (t j).onTuples x ∈ B j) → x ∈ Y) :
    relVal X Y ≤ ∑ j ∈ s, relVal (C j) (B j) := by
  classical
  induction s using Finset.induction_on_min_value g generalizing X with
  | empty => exact relVal_nonpos_iff.2 (by simpa using! solutions)
  | insert j s notMem first ih =>
    -- The first condition cuts out `X'`.
    let X' := X.infComap (t j) (B j)
    have cut : relVal X X' ≤ relVal (C j) (B j) :=
      relVal_infComap_le (Sub.mem_hom.2 fun x hx => bound x hx j (by simp) (by grind))
    -- On `X'` the other conditions remain.
    have rest : relVal X' Y ≤ ∑ k ∈ s, relVal (C k) (B k) := by
      simp only [Finset.forall_mem_insert] at bound solutions
      exact ih (by grind [Sub.mem_infComap]) (by grind [Sub.mem_infComap])
    grw [relVal_triangle X X', cut, rest, Finset.sum_insert notMem]

/-- For finite products `A = ∏ j, A j` and `B = ∏ j, B j`, the codimension `val A - val (A ∩ B)` is
at most the sum of the codimensions `val (A j) - val (A j ∩ B j)`. The bijection `e` only numbers
the coordinates of the product. -/
theorem relVal_pi_le {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ)
    (A B : ∀ j, M.Sub (μ j)) :
    relVal (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, relVal (A j) (B j) :=
  relVal_le_sum _ (fun _ => 0) (fun j => .selectionMatrix R (e ∘ .mk j)) (by simp) (by simp)

/-! ### Continuity of the operations -/

/-- For a fixed matrix `t`, the subspace `t A + B` depends continuously on `(A, B)`. -/
@[fun_prop]
theorem continuous_mapSup (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.mapSup t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_mapSup

/-- For a fixed matrix `t`, the subspace `A ∩ t⁻¹ B` depends continuously on `(A, B)`. -/
@[fun_prop]
theorem continuous_infComap (t : Matrix κ ι R) :
    Continuous fun p : M.Sub ι × M.Sub κ => p.1.infComap t p.2 :=
  UniformContinuous.continuous (α := M.Sub ι × M.Sub κ) M.uniformContinuous_infComap

/-- A product depends continuously on its factors. -/
theorem continuous_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ κ) :
    Continuous (Sub.pi (M := M) e) := by
  refine (LipschitzWith.of_dist_le' (K := Fintype.card J) fun A B => ?_).continuous
  have le : dist (Sub.pi e A) (Sub.pi e B) ≤ ∑ j, dist (A j) (B j) := by
    simpa only [dist_eq_relVal_add_relVal, Finset.sum_add_distrib] using
      add_le_add (relVal_pi_le e A B) (relVal_pi_le e B A)
  grw [le, dist_le_pi_dist A B]
  simp

/-- A box depends continuously on its sides. -/
@[fun_prop]
theorem continuous_box : Continuous (Sub.box : (ι → M.Sub Unit) → M.Sub ι) := continuous_pi _

end ValuedModule
