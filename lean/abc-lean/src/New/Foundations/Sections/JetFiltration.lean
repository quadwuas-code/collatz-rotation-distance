import New.Foundations.Sections.Parabolic

/-!
# The jet filtration: weights of sections at a point

This file is the local step of Riemann–Roch (`HarderNarasimhan`): it counts the sections of
`O(e - 1) ⊗ W` on `ℙ¹` by their weight at one point `s`. `W` is a module whose subspaces have a real
dimension, `dim W = 1`, and `z` a filtration of `W`, the weighted flag at `s`; the weight of `w` is
the largest `a` with `w ∈ z_a`. With `t` the local parameter, a section `∑ w_j t ^ j` has the weight
`min_j (weight of w_j + j)` (`jetFiltration`). The total weight of a space `A` of sections is the
sum of its weights, counted with dimension: `⟪indicator A, jetFiltration s e z⟫`. For the total
weight of its values at `s`, a value gets the largest weight of a section in `A` that has it.

Main result (`IsSaturatedAt.inner_jetFiltration`): if `f ∈ c e ↔ t f ∈ c (e + 1)` for all `e`, as
for the sections of a subbundle, the total weight of `c e` is the sum over `k < e` of `dim (c k)`
plus the total weight of the values of `c (k + 1)`; divide repeatedly by `t`. Example: if one
section `σ` of weight `g` generates a line subbundle, `t ^ j σ` has weight `j + g`. The `j` give the
first terms, which do not depend on `z`. The `g` give the second, whose limit is the local degree
(`LocalDegree`).
-/

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

/-! ### The weight of all sections

In this section `A` is a commutative ring; `New.Lift.Pencil.DiscPairing` takes a ring of integers
and modules such as `o / π ^ n o`. The expansion of a section at `s` is the list of its jets, its
Taylor coefficients (`jetMatrix`).
-/

section Ring

variable {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A) (e : ℕ) (z z' : M.Filtration)

/-- The coefficients of a section lie in a step of `z` if and only if those of its expansion do. -/
theorem map_expansionHom_pow : (z.pow (Fin e)).map (expansionHom s e) = z.pow (Fin e) :=
  (eq_of_le_of_mean_le (fun _ => Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..))
    (mean_map ..).le).symm

/-- The inner product of the coefficientwise filtration `z.pow` with the jet filtration of `z'`: the
`j`-th coefficient contributes `⟪z, z'⟫` plus `j` times the total weight of `z`. -/
theorem inner_pow_jetFiltration :
    ⟪z.pow (Fin e), jetFiltration s e z'⟫ = e * ⟪z, z'⟫ + ∑ j : Fin e, j * z.mean := by
  rw [← map_expansionHom_pow s, jetFiltration, (isConeEmbedding_map _ (Sub.comap_inf _)).map_inner]
  simp [Filtration.inner_pi, inner_shift, Finset.sum_add_distrib]

/-- Adding `z'` to the weights adds the coefficientwise filtration `z'.pow` to the jet
filtration. -/
theorem jetFiltration_coneAdd :
    jetFiltration s e (z ∔ z') = jetFiltration s e z ∔ z'.pow (Fin e) := by
  -- On the expansions the sum is taken term by term, and expanding does not change `z'.pow`.
  calc jetFiltration s e (z ∔ z')
    _ = ((Filtration.box fun j : Fin e => z.shift j) ∔ z'.pow _).map (expansionHom s e) := by
        simp only [jetFiltration, ← shift_coneAdd, Filtration.pi_coneAdd]
    _ = _ := by
        rw [(isConeEmbedding_map _ (Sub.comap_inf _)).map_coneAdd,
          map_expansionHom_pow, jetFiltration]

end Ring

/-! ### The weights of the values -/

variable {K : Type} [Field K] {M : RankModule K} {s : OnePoint K} {z : M.Filtration} {e : ℕ}
  {c : ∀ e, M.Sub (Fin e)}

/-- **The total weight of the values.** Let `z` be a weighted flag at the point `s`; it gives each
section a weight (`jetFiltration`). Let `A` be a space of sections, and give a value at `s` the
largest weight of a section in `A` with that value. The values of weight at least `a` then have the
dimension `v (Γ a)`, where `Γ a` is the space of sections of weight at least `a` and `v U` is the
dimension of the values of `A ∩ U`. So their total weight is `lovasz v`, the integral of `v` over
the steps of the jet filtration. If `z` has integer jumps in `[-R, R]`, it equals
`∑ v (Γ a) - R · v ⊤`, summed over the integers `-R < a ≤ R`. The sum stops at `R`, as sections of
larger weight vanish at `s`. -/
theorem lovasz_dim_valuesAt {R : ℕ} (hz : z.HasIntegerJumps R) (A : M.Sub (Fin e)) :
    letI v (U) := dim ((A ⊓ U).valuesAt s)
    lovasz v (jetFiltration s e z) =
      ∑ j ∈ .range (2 * R), v ((jetFiltration s e z).step (R - j)) - R * v ⊤ := by
  -- The jumps of the jet filtration `J` are integers, and a weight up to `-R` is no condition.
  set J := jetFiltration s e z
  let v (U) := dim ((A ⊓ U).valuesAt s)
  have integer (a : ℝ) : J.step ⌈a⌉ = J.step a := by
    simp [J, step_jetFiltration, ← hz.step_ceil (_ - _)]
  have low : const (-R) ≤ J :=
    const_le_iff.2 (step_jetFiltration_eq_top_of_step_eq_top (hz.isBounded.top _ le_rfl))
  -- Sections of weight above `R` vanish at `s`.
  have high (a) (lt : a > (R : ℝ)) : v (J.step a) = 0 := by
    have vanish : (A ⊓ J.step a).valuesAt s ≤ ⊥ := by
      grw [inf_le_right, Sub.valuesAt, map_jetRow_step_jetFiltration_le,
        hz.isBounded.bot _ (by simpa)]
    simp [v, le_bot_iff.1 vanish, dim_bot]
  simpa [lovasz, two_mul, v] using
    integral_mul_sub_eq_sum integer (by simp [v, dim_bot]) low high continuous_one

/-- The values of weight at least `a`: the subspace of `W` spanned by the values at `s` of the
sections of weight at least `a` in all the spaces `c e`. For the sections of a subbundle of finite
degree these subspaces form a weighted flag on its fibre at `s`. Its step `a` lies in the meet of
the fibre with `z_a` and may be smaller (`LocalDegree`). -/
noncomputable def valuesOfWeight (c : ∀ e, M.Sub (Fin e)) (s : OnePoint K) (z : M.Filtration)
    (a : ℝ) : M.Sub Unit :=
  ⨆ e, (c e ⊓ (jetFiltration s e z).step a).valuesAt s

/-- If `K` is infinite and `c` is saturated at all but finitely many points, the values at `s` of
the sections in `c k` of weight at least `a` grow with `k`: multiply by the local parameter of
another point, which keeps the weight and scales the value by a nonzero constant. So their
dimensions tend to that of their span `valuesOfWeight`. -/
theorem tendsto_dim_valuesOfWeight [Infinite K] (generic : ∀ᶠ t in cofinite, IsSaturatedAt c t)
    (a : ℝ) :
    Tendsto (fun k => dim ((c (k + 1) ⊓ (jetFiltration s _ z).step a).valuesAt s)) atTop
      (𝓝 (dim (valuesOfWeight c s z a))) :=
  let ⟨_, ht, ne⟩ := (generic.and (eventually_cofinite_ne s)).exists
  have grows := (ht.inf (isSaturatedAt_step_jetFiltration ne.symm)).monotone_valuesAt ne.symm
  (continuous_val.tendsto _).comp ((tendsto_atTop_iSup grows).comp (tendsto_add_atTop_nat 1))

namespace IsSaturatedAt

variable (hc : IsSaturatedAt c s)
include hc

/-- **Division by the local parameter.** Let `c` be saturated at `s`. A section in `c (e + 1)` of
weight at least `a` that vanishes at `s` is the local parameter times a section in `c e` of weight
at least `a - 1`. So the sections of weight at least `a` in `c (e + 1)` have the dimension of those
of weight at least `a - 1` in `c e`, plus that of their values at `s`. -/
theorem dim_inf_step_jetFiltration_succ (a : ℝ) (e : ℕ) :
    dim (c (e + 1) ⊓ (jetFiltration s _ z).step a) =
      dim (c e ⊓ (jetFiltration s e z).step (a - 1)) +
        dim ((c (e + 1) ⊓ (jetFiltration s _ z).step a).valuesAt s) := by
  rw [dim_eq_dim_comap_add_dim_valuesAt s, Sub.comap_inf, hc,
    comap_localParameter_step_jetFiltration]

/-- **The total weight of a saturated space.** Let `c` be saturated at `s`, and `v k U` the
dimension of the values at `s` of the sections in `c (k + 1) ∩ U`. The total weight of `c e`, the
inner product of its indicator with the jet filtration, is the sum over `k < e` of `dim (c k)` and
the total weight of the values of `c (k + 1)` (`lovasz_dim_valuesAt`). The term `dim (c k)`
arises as multiplication by the local parameter raises weights by one. -/
theorem inner_jetFiltration (e : ℕ) :
    letI v (k U) := dim ((c (k + 1) ⊓ U).valuesAt s)
    ⟪indicator (c e), jetFiltration s e z⟫ =
      ∑ k ∈ .range e, (dim (c k) + lovasz (v k) (jetFiltration s (k + 1) z)) := by
  induction e with
  | zero => simp [Subsingleton.elim (c 0) ⊥, inner_indicator_bot]
  | succ e ih =>
    -- Integrate the division over all weights `a`.
    let v (U) := dim ((c (e + 1) ⊓ U).valuesAt s)
    let J := jetFiltration s (e + 1) z
    let J' := (jetFiltration s e z).shift 1
    have step (a) : val (c (e + 1) ⊓ J.step a) - val (c e ⊓ J'.step a) = v (J.step a) :=
      sub_eq_of_eq_add' (hc.dim_inf_step_jetFiltration_succ a e)
    have divided : ⟪indicator (c (e + 1)), J⟫ - ⟪indicator (c e), J'⟫ = lovasz v J := by
      simp only [inner_indicator_eq_lovasz_val_inf, lovasz, ← MeasureTheory.integral_sub,
        integrable_val_inf_sub]
      congr with a
      rw [sub_sub_sub_comm, step, step_zero, step_zero]
      split_ifs <;> simp [v, hc.dim_valuesAt, dim_bot]
    rw [Finset.sum_range_succ, ← ih, ← divided, inner_shift, mean_indicator]
    ring

/-- If `c` is saturated at `s`, the total order of vanishing at `s` of the space `c e` is the sum of
the dimensions of the `c k` with `k < e`. -/
theorem inner_jetFiltration_zero (e : ℕ) :
    ⟪indicator (c e), jetFiltration s e 0⟫ = ∑ k ∈ Finset.range e, dim (c k) := by
  simp [hc.inner_jetFiltration, lovasz_dim_valuesAt .zero]

end IsSaturatedAt

end ParabolicBundle
