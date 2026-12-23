import New.WittVanishing.JetDuality.WittAction.Translation

/-!
# Interpolation

This file proves the part `JetDuality.distributionsAt_le` of jet duality, for `Annihilator`: a
zero lemma for polynomials gives an inclusion of subspaces. It is an approximate form of a fact of
linear algebra: if every polynomial of bounded degree that vanishes to high order at the points of a
family `(w g)` vanishes at `z`, then on such polynomials the Dirac mass at `z` is a sum of
distributions at the `w g`. `OneDenominator.Negligible` feeds in the zero lemma of
`JetElimination.Line`, to pass from a point of a graph to its points over small integers.

`X : DistributionModel` gives subspaces `D z θ` of a module `M` over `K = 𝔽̄_p` that imitate the
distributions at `z` of order at most `θ` in a set `T` of blocks (`distributionsAt`; the block
`β = (l, i)` is the set of Witt coordinates `(l, j)`, `j ≤ i`), weights `y β`, and operators
`U ξ / U z` (`translation`) that move `z` to `ξ` with an error `Δ`. The result is
`D z θ ≤ ∑ g, D (w g) (θ + 2 Δ) + {∑ y β ≥ N}` for points `w g` with coordinates in `ℤ_p`, if the
order `Δ` is high enough (`distributionsAt_le_of_forall_eval_eq_zero`). Let `m ∈ D z θ`, and let a
linear form `φ` vanish on the right side. Apply the product over the blocks of the `U ξ / U z` to
`m`, then `φ`. This is a polynomial in `ξ`. It has degree at most `N`, as higher terms raise the
total weight beyond `N`, and order at least `Δ` at `w g`, as a term of degree at most `Δ` of the
expansion there raises the order `θ` by at most `2 Δ`. So its value `φ m` at `z` is zero. The last
level `R`, on which orders are not controlled, is heavy as `R ≥ N`.
-/

open MvPolynomial WittJet ValuedModule RankModule Set Pointwise
open WittVector (ofPadicInt)

noncomputable section

namespace LocalComparison.DistributionModel

variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : RankModule 𝔽̄_[p]} {S : Margins p ι n} (X : DistributionModel M S)
  {T : Finset (WittIndex ι n)} {θ : ℝ}

local notation "K" => 𝔽̄_[p]

local notation "wt" => Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)

/-- **Interpolation.** Give the `j`-th Witt coordinate of the variable `l` the degree
`p ^ (j + 1 - n)` (the argument `1` is the factor of each variable); `N` and `Δ` are the degree
scale and the error of `Margins`. Suppose that every polynomial of degree at most `N` and of order
at least `Δ` at each point `w g` vanishes at `z`. Then the distributions at `z` of order at most
`θ` in the blocks of `T` lie in the sum of those at the `w g` of order at most `θ + 2 Δ` and
of the subspaces `⋂ {y β ≥ r β}` with `∑ r β ≥ N`, that is, in each `J` that holds these (`near`,
`heavy`). The case `θ = 0` is the Dirac mass; a general `θ` lets one apply the theorem again at
the `w g`. The `w g` are `p`-adic integers, because gradings are given only at integer centres. -/
theorem distributionsAt_le_of_forall_eval_eq_zero {G : Type} {w : G → ι → ℤ_[p]}
    {z : ι → WittVector p K} (vanish : ∀ F ∈ weightLE K (normalizedWeight p 1) S.N,
      (∀ g, F ∈ vanishingOrderGE (ofPadicInt p K <| w g ·) (normalizedWeight p 1) S.Δ) →
        eval K n z F = 0)
    {J : M.Sub Unit} (heavy : ∀ r : _ → ℝ, S.N ≤ ∑ β, r β → ⨅ β, (X.y β).step (r β) ≤ J)
    (near : ∀ g, X.distributionsAt T (ofPadicInt p K <| w g ·) (θ + 2 * S.Δ) ≤ J) :
    X.distributionsAt T z θ ≤ J := by
  -- Let `m` be a distribution at `z`, and let the form `φ` kill `J`. The claim is `φ m = 0`.
  refine Sub.toSubmodule_le_toSubmodule.1 fun m hm =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ m).1 fun φ killed => ?_
  rw [Submodule.mem_dualAnnihilator] at killed
  -- Move `m` from `z` to `ξ` in all blocks. The polynomial `F y` is the expansion at `ξ = y` of the
  -- value of `φ`. Its terms come from the images `c y E` of `m` under products of Taylor
  -- coefficients `u β y I`.
  choose u raises expansion using fun β y => (X.translation_div_mem β y z).1
  let c (y) (E : _ → _) := orderedProduct K (fun β => u β y (E β)) m
  let F (y) : JetRing K ι n :=
    ∑ E ∈ Fintype.piFinset (fun β => (u β y).support), monomial (∑ β, E β) (φ (c y E))
  have value (y ε) : eval K n ε (F y) =
      φ (orderedProduct K (fun β => (X.translation β (y + ε) / X.translation β z).val) m) := by
    simp [F, c, ← congrFun (expansion _ y) ε, map_polynomialMap, monomial_sum_index,
      mul_comm (φ _)]
  have block {y} {E : _ → _} (β) : u β y (E β) ∈ X.blockOperators β := (raises β y _).1.1
  -- Project each factor of a term to a level `ω β`. If the levels add up to `N` or more, the result
  -- is heavy. So only the other levels need a look.
  have killed_of_low {y E} (o) (low : ∀ ω, ∑ β, (ω β : ℝ) < S.N →
      X.projectedProduct o ω (fun β => u β y (E β)) m ∈ J.toSubmodule) : φ (c y E) = 0 := by
    refine killed _ (X.mem_of_forall_projectedProduct_mem o fun ω => ?_)
    obtain lt | le := lt_or_ge (∑ β, (ω β : ℝ)) S.N
    · exact low ω lt
    · exact heavy _ le <| mem_iInf.2 fun β =>
        projectedProduct_mem_weightAtLeast block ((X.mem_distributionsAt.1 hm).1 β)
  -- To bound the monomials of `F y`, show that the other terms are killed.
  have support {y s} (zero : ∀ E : _ → _, ∑ β, E β ∉ s → φ (c y E) = 0) :
      F y ∈ restrictSupport K s :=
    sum_mem fun E _ => (monomial_mem_restrictSupport K).2 (or_iff_not_imp_left.2 (zero E))
  -- A term of degree above `N` has no component on low levels.
  have degree : F 0 ∈ weightLE K (normalizedWeight p 1) S.N := by
    refine support fun E large => killed_of_low 0 fun ω low => ?_
    by_cases zero : X.projectedProduct 0 ω (fun β => u β 0 (E β)) = 0
    · simp [zero]
    have light (β) : wt (E β) ≤ ω β :=
      (weight_le_of_projectedProduct_ne_zero (raises β 0 _).2 zero).2
    have small : wt (∑ β, E β) ≤ S.N := by grw [map_sum, light, low]
    exact absurd small large
  -- On low levels a term at `y = w g` of degree below `Δ` is a distribution at `y`.
  have high (g) : F (ofPadicInt p K <| w g ·) ∈ weightGE K (normalizedWeight p 1) S.Δ := by
    set y := (ofPadicInt p K <| w g ·)
    refine support fun E notMem => killed_of_low (fun β => (w g β.1).appr n) fun ω low => near g ?_
    have small : wt (∑ β, E β) < S.Δ := not_le.1 notMem
    have moves (β) : u β y (E β) ∈ X.moving β (z β.1) (y β.1) (2 * S.Δ) := by
      have light : wt (E β) ≤ S.Δ := by
        grw [← small, map_sum, ← Finset.single_le_sum (by simp [weight_nonneg]) (Finset.mem_univ β)]
      exact moving_mono (by linarith) (raises β y _).1
    have ne (β) : ω β ≠ .last _ := fun top => by
      -- The last level `p ^ (a + 1)` exceeds `N`.
      have le : (p : ℝ) ^ (S.a + 1) ≤ ∑ γ, (ω γ : ℝ) := by
        simpa [top] using
          Finset.single_le_sum (fun γ _ => (ω γ).1.cast_nonneg (α := ℝ)) (Finset.mem_univ β)
      nlinarith [S.mul_add_le_pow_div_two, S.le_ρ, S.N_pos]
    exact X.projectedProduct_mem_distributionsAt moves ne hm
  -- So `F 0`, whose expansion at `y` is `F y`, vanishes at `z`. But its value there is `φ m`.
  have shift (y) : WittJet.translate n y (F 0) = F y := eval_injective (p := p) <| by
    simp only [eval_translate_eq_eval_add, value, zero_add]
  calc φ m = eval K n z (F 0) := by simp [value]
    _ = 0 := vanish _ degree fun g => by simpa only [mem_vanishingOrderGE, shift] using high g

end LocalComparison.DistributionModel
