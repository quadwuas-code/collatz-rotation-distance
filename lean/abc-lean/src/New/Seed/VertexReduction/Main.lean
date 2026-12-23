import New.Seed.VertexReduction.PatchReplacement
import New.Seed.VertexReduction.Truncation

/-!
# One reduction step: dividing the number of vertices by a constant

This is the main file of `VertexReduction`, the half of step 1 (Seed) that draws the consequence of
the assumption to be refuted. A *functional* is a rank-like size of tensors over `𝓞 K`,
the integers of a number field; it takes the value `m ^ d` on an `m × m` identity matrix between two
points, for a distance `d`. The assumption `¬HasNonTreeFunctional K` is that all these distances
have `d₀₂ + d₁₃ ≤ max (d₀₁ + d₂₃) (d₀₃ + d₁₂)`, as in a tree.

`ReducesVertices g₀ t₀ t` says: for each `V`, copies of a disc model (`DiscModel`, a weighted count
of plane graphs) of size `t₀`, with only two exponents and fewer than `V / 4` legs in all,
counted up to `g₀ V` vertices, have within `2 ^ (-V)` modulo one the value of copies of a model of
size `t`, counted up to `V` vertices. The size is the bit length of names of edges. Main result
(`eventually_reducesVertices_mul`): under the assumption this implies
`ReducesVertices (g₀ g) t₀ (16 t)`, for each `g ≥ 2` and large `t`.
`New.Seed.Main` iterates this from the trivial case `g₀ = 1`, `t₀ = t`. Here
`g` is the factor of the reduction and `G = 2 ^ r` the gain of the division into patches. Idea:
graphs have at most `g V` vertices and `V / 4` legs. Cut them into bounded *patches* with at most
`8 g V / G + V / 4 ≤ V / 2` *ports* (half-edges that leave a patch, legs included), for a *gain*
`G ≥ 32 g`, and redraw these (`PatchReplacement`). Three new exponents get the same cap. That on the
ports drops nothing (`DiscModel.read_patchValue_eq`), that on the new credit drops integers
(`read_cons_of_mem_twoAdic`), and that on the new power of `1 / 2` drops tiny terms (`Truncation`).
-/

open Finset Circuit
open Matrix (vecCons)

namespace PlaneNet

open Weight Tensor VertexModel

variable {I e c t g V : ℕ}

/-- **The cap on the ports drops nothing.** Take `I` copies of `𝒟`, of size `t > 0`, with at most
`V / 4` legs in all, and their value with `g V` sites.
Cut the graphs into patches with a gain `2 ^ r ≥ 32 g`, so that a
graph with `i` vertices has at most `8 i / 2 ^ r` half-edges that lead to another patch (`Patches`
writes `g` for `r`). These and the legs are the *ports*, at most `V / 2` in all. So if each adds
`2 n` to a new first exponent (`patchValue`), the cap `n V` on it does not change the reading. -/
theorem DiscModel.read_patchValue_eq {r n : ℕ} (𝒟 : DiscModel e t c) (ht : 0 < t)
    (gain : 32 * g ≤ 2 ^ r) (legs : 4 * (I * (e + 1)) ≤ V) (cap) (x : Fin I → _) :
    read (vecCons (n * V) (caps t (g * V) cap)) (∏ i, 𝒟.patchValue r (2 * n) (x i)) =
      𝒟.valueModOne cap (g * V) x := by
  classical
  -- A configuration `K` of the copy `i` has `cut i K` ports.
  choose cut (cut_le : ∀ i, ∀ K ∈ 𝒟.configurations (x i),
    2 ^ r * cut i K ≤ 8 * #K + 2 ^ r * (e + 1)) divided using
    fun i => 𝒟.exists_patchValue_eq r (2 * n) (x i)
  -- Multiply out: each family `K` of configurations gives one term, as in the product of values.
  have expand : ∏ i, 𝒟.patchValue r (2 * n) (x i) =
      ∑ K ∈ Fintype.piFinset (𝒟.configurations <| x ·),
        portTerm (2 * n * ∑ i, cut i (K i)) (∑ s ∈ univ.sigma K, 𝒟.exponent s.2) := by
    simp only [divided, prod_univ_sum, prod_portTerm, sum_sigma', ← mul_sum]
  rw [expand, valueModOne, 𝒟.prod_value, map_sum, map_sum]
  refine sum_congr rfl fun K hK => ?_
  -- The readings of the two terms of `K` agree if the new exponent `2 n ℓ` is within its cap
  -- whenever the old exponents are `within` theirs.
  set ℓ := ∑ i, cut i (K i)
  refine read_cons_dyadic fun within => Int.ofNat_le.2 (?_ : 2 * n * ℓ ≤ n * V)
  -- Then the family has few sites, and sites and legs give at most `V / 4` ports each.
  have few_sites : #(univ.sigma K) ≤ g * V := 𝒟.card_le_of_le_caps ht within
  have ports := calc 2 ^ r * (4 * ℓ)
    _ ≤ 4 * ∑ i, (8 * #(K i) + 2 ^ r * (e + 1)) := by
        grw [← sum_le_sum fun i _ => cut_le i _ (Fintype.mem_piFinset.1 hK i), ← mul_sum,
          mul_left_comm]
    _ = 32 * #(univ.sigma K) + 2 ^ r * (4 * (I * (e + 1))) := by
        simp [sum_add_distrib, ← mul_sum]
        ring
    _ ≤ 2 ^ r * (V + V) := by grw [few_sites, ← mul_assoc 32, gain, legs, mul_add]
  have few_ports : 4 * ℓ ≤ V + V := le_of_mul_le_mul_left ports r.two_pow_pos
  linarith [Nat.mul_le_mul_left n few_ports]

/-- **Reduction step.** Suppose that no functional over `𝓞 K` breaks the four-point condition of
tree metrics, and let `g ≥ 2`. For all large `t`, `ReducesVertices g₀ t₀ t` implies
`ReducesVertices (g₀ g) t₀ (16 t)`. The hypothesis says: for each `V` there are caps on fewer than
`t` further exponents such that for any copies of a disc model of size `t₀` with only two exponents,
and with fewer than `V / 4` legs in all, the value with `g₀ V` sites is, modulo one, within
`2 ^ (-V)` of the value with `V` sites of copies of a model of size `t`, for all bits on the legs.
The factor `16` is room for old names, data and labels in the new data (`DiscModel`). -/
theorem eventually_reducesVertices_mul {K : Type} [Field K] [NumberField K]
    (h : ¬HasNonTreeFunctional K) (hg : 2 ≤ g) : ∀ᶠ t in Filter.atTop, ∀ {g₀ t₀ : ℕ},
      ReducesVertices g₀ t₀ t → ReducesVertices (g₀ * g) t₀ (16 * t) := by
  -- The tolerance does not grow. Apply the hypothesis with `g V` in place of `V`; as `g V ≥ V + 1`,
  -- the old error is at most `2 ^ (-V - 1)`, and so is the new one.
  -- Divide into patches with a gain of at least `32 g`, and redraw these.
  filter_upwards [DiscModel.eventually_exists_rewrite (32 * g) h] with t rewrite g₀ t₀ old V
  obtain ⟨c, hc, cap, old⟩ := old (g * V)
  -- The three new exponents have the same cap `a`.
  let a := (16 * t) ^ 4 * V
  let cap' := vecCons a (DiscModel.caps t (g * V) cap)
  refine ⟨c + 3, by omega, cap', fun I e 𝒟₀ legs => ?_⟩
  have fewer : V < g * V := lt_mul_of_one_lt_left legs.pos hg
  obtain ⟨𝒟, near⟩ := old I 𝒟₀ (by omega)
  obtain ⟨𝒟', redrawn⟩ := rewrite 𝒟 hc
  refine ⟨𝒟', fun x => ?_⟩
  -- The cap on the credit drops integers, and the cap on the ports drops nothing.
  have same := calc read (vecCons a cap') (forget (∏ i, 𝒟'.value (x i)))
    _ = read cap' (forget (forget (∏ i, 𝒟'.value (x i)))) :=
        read_cons_of_mem_twoAdic (cap := cap') (by simp [prod_mem, redrawn])
    _ = read cap' (∏ i, 𝒟.patchValue (32 * g) (2 * (16 * t) ^ 4) (x i)) := by
        simp only [map_prod, redrawn]
    _ = 𝒟.valueModOne cap (g * V) x :=
        𝒟.read_patchValue_eq (by omega) Nat.lt_two_pow_self.le legs.le cap x
  -- The cap on the power of `1 / 2` drops at most `ε`.
  let ε : ℝ := (2 ^ (V + 1))⁻¹
  have new_error : ‖𝒟'.valueModOne cap' V x - 𝒟.valueModOne cap (g * V) x‖ ≤ ε := by
    rw [← same]
    exact 𝒟'.norm_valueModOne_sub_le (by omega) (by nlinarith only [legs]) cap' x
  -- The old model is used with more sites, which halves its error bound.
  have old_error : ‖𝒟.valueModOne cap (g * V) x - 𝒟₀.valueModOne ![] (g₀ * g * V) x‖ ≤ ε := by
    rw [mul_assoc]
    exact (near x).trans (inv_pow_le_inv_pow_of_le one_le_two fewer)
  calc _ ≤ ε + ε := (norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add new_error old_error)
    _ = (2 ^ V)⁻¹ := by ring

end PlaneNet
