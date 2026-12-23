import New.Lift.FullNorm.Rules
import New.Lift.Height.Lipschitz

/-!
# Heights of digit points: independent summands and cuts of the weight

This file of step 6 (*Lift*) gives two inequalities between heights of digit points. Let `A` be the
filtration cone over a number field `F`, a CAT(0) cone of limits of filtrations with sum `∔` (twice
the midpoint), and `H Λ` the `Λ`-Lipschitz envelope of the Arakelov height (`lipschitzHeight`). A
random vector `V` of integers of `F` and weights `a` on base-`P` digits give a filtration modulo
each large prime `P`. The *digit point* `ζ a V` (`digitPoint`) is the centered point of `A` whose
reduction is nearest to their limit, and `V` has *full norm* (`HasFullNorm`) if this limit has the
largest possible norm `‖a‖`, as for a uniform residue. Let `V` have full norm, `W` be independent.

* `H Λ (ζ a V) ≤ H Λ (ζ a (V + W))`, also with a further centered summand `∔ y`, if `y` and `W`
  depend only on a variable independent of one that determines `V`, and for heights with local terms
  that meet an invariance and a sign condition (`lipschitzHeight_le_of_independent`).
* `H Λ (ζ b W ∔ ζ a V) ≤ H Λ (ζ (b + a) (V + W))` if `b = min (b + a) θ` for a number `θ`, and `W`,
  `V + W` have full norm for `b`, `b + a` (`HasFullNorm.lipschitzHeight_coneAdd_le_of_cut`).

Idea: the point `𝓘(Z)` of a random variable `Z` (`info`, of squared norm the entropy of `Z`) has
height zero. If `W` is a function of `Z`, then `ζ a (V + W) ∔ ϱ 𝓘(Z) = ζ a V ∔ ϱ 𝓘(Z)` for `a ≤ ϱ`
and `Z` independent of `V` (`FullNorm.Rules`). Neither adding such terms nor removing them, by a
projection or an opposite point, raises `H`. Used in `WittVanishing.DigitHeight`,
`WittVanishing.FractionHeight` and `Zeta.HeightUpperBound.Cut`.
-/

open NumberField Discrete CatZeroCone ModP
open scoped NNReal

namespace FiltrationCone

variable {F α : Type} [Field F] [NumberField F] {A : FiltrationCone F} {Λ : ℝ≥0} {T : A → ℝ} {y : A}

local notation "H" => @lipschitzHeight _ _ _ _

/-- **Independent summands do not lower the height.** Write `ζ V` for the point of `A` that gives
the digits of the random vector `V` modulo large primes the weights `a` (`digitPoint`), and let
these digits behave like uniform ones (`HasFullNorm`). The sum in the cone `A` is `∔`, and `𝓘(Z)` is
the point of squared norm the entropy of `Z` (`info`). Let `U`, `Z` be independent, `V` a function
of `U`, `W` a function of `Z`, and `y` a centered point (the analogue of mean zero, `IsCentered`)
fixed by the local permutations of the sample space (`LocalPerm`) that fix `Z`
(`DependsOnVar`). Then `H Λ (ζ V) T ≤ H Λ (ζ (V + W) ∔ y) T`. Here `H Λ · T` is the height after
moving the lattices at finitely many primes, which lowers heights by `T` (`IsLocalSum`). The
function `T` must be invariant under the permutations that fix `U`, so that projecting to the points
that depend only on `U` does not raise the height, and nonnegative at `𝓘(Z)`, so that adding
multiples of `𝓘(Z)` does not raise it; both hold for `T = 0`. -/
theorem lipschitzHeight_le_of_independent [hT : IsLocalSum Λ T] {κ β : Type} [Fintype κ]
    {a : κ → DigitProfile} {V W} {U : SampleSpace → β} {Z : SampleSpace → α} (h : A.HasFullNorm a V)
    (known : V.FactorsThrough U) (indep : Independent U Z) (hW : W.FactorsThrough Z)
    [IsCentered y] (hy : DependsOnVar y Z)
    (invariant : ∀ g : LocalPerm, g • U = U → ∀ x, T (g • x) = T x := by simp)
    (acute : 0 ≤ T (info A Z) := by simp) :
    H Λ (A.digitPoint a V) T ≤ H Λ (A.digitPoint a (V + W) ∔ y) T := by
  -- Add `o = ϱ 𝓘(Z)` with `a ≤ ϱ`, then project to the points that depend only on `U`. Neither
  -- step raises the height.
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  set ξ := A.digitPoint a V
  set s := A.digitPoint a (V + W) ∔ y
  let o := ϱ • info A Z
  have on_Z : DependsOnVar o Z := dependsOnVar_info.nnreal_smul ϱ
  have on_U : DependsOnVar ξ U := dependsOnVar_digitPoint.mono known
  -- Beside `o` the summand `W` may be dropped: `s ∔ o = ξ ∔ (y ∔ o)`. The projection removes
  -- `y ∔ o`, which depends only on the independent `Z`.
  have projection : condProj U (s ∔ o) = ξ := by
    rw [h.digitPoint_add_coneAdd_coneAdd_info (indep.mono known .rfl) hW bounded hy, coneAdd_comm,
      indep.symm.condProj_coneAdd_eq_right (hy.coneAdd on_Z) on_U]
  have free : H Λ (info A Z) T ≤ -T (info A Z) := by
    simpa [lipschitzHeight_info] using hT.lipschitzHeight_le_sub (Λ := 0) (x := info A Z)
  calc H Λ ξ T ≤ H Λ (s ∔ o) T := projection ▸ lipschitzHeight_condProj_le _ invariant
    _ ≤ H Λ s T := by
      grw [lipschitzHeight_coneAdd_le, lipschitzHeight_smul, free, ← acute]
      simp

/-- **Cutting does not raise heights.** Split a weight `b + a` on digits at the number `θ` into the
lower part `b = min (b + a) θ` and the upper part `a`. Let `V` and `W` be independent, and let `V`,
`W` and `V + W` have full norm for `a`, `b` and `b + a`: the weighted digits modulo large primes
behave like uniform ones (`HasFullNorm`). Then the sum `∔` of the points of `A` that weigh the
digits of `W` by `b` and of `V` by `a` (`digitPoint`) has at most the height of the point that
weighs those of `V + W` by `b + a`. -/
theorem HasFullNorm.lipschitzHeight_coneAdd_le_of_cut {κ : Type} [Fintype κ]
    {a b : κ → DigitProfile} {V W} {θ : ℝ≥0} (h : A.HasFullNorm a V) (hb : A.HasFullNorm b W)
    (sum : A.HasFullNorm (b + a) (V + W)) (level : ∀ k, b k = (b k + a k) ⊓ θ • 1)
    (indep : Independent V W) : H Λ (A.digitPoint b W ∔ A.digitPoint a V) ≤
      H Λ (A.digitPoint (b + a) (V + W)) := by
  -- Let independent uniform `U`, `E` determine `V`, `W`. Their points `𝓘(U)`, `𝓘(E)` have height
  -- zero, and adding multiples of them makes the two sides equal (`lifts_and_coneAdd_info_eq`).
  obtain ⟨_, _, U, E, u, e, joint, rfl, rfl⟩ := indep
  have apart : Independent U E := joint.independent
  obtain ⟨C, le⟩ := exists_le_smul_one (b + a)
  set x := A.digitPoint a (u ∘ U)
  set y := A.digitPoint b (e ∘ E)
  set z := A.digitPoint (b + a) (u ∘ U + e ∘ E)
  -- Beside `θ 𝓘(U)` the weights `b ≤ θ` do not see `V`, and beside `(θ + C) 𝓘(E)` the weights
  -- `b + a ≤ C` do not see `W`.
  have cut : z ∔ θ • info A U ∔ (θ + C) • info A E =
      (x ∔ θ • info A U) ∔ (y ∔ (θ + C) • info A E) :=
    (h.lifts_and_coneAdd_info_eq hb sum level (le.trans (by simp [add_smul])) joint
      (.comp_left .rfl u) (.comp_left .rfl e) sum.reduce_digitPoint).2
  have hx : DependsOnVar x U := dependsOnVar_digitPoint_comp
  have hy : DependsOnVar y E := dependsOnVar_digitPoint_comp
  have on_U (θ : ℝ≥0) : DependsOnVar (θ • info A U) U := dependsOnVar_info.nnreal_smul θ
  have on_E : DependsOnVar ((θ + C) • info A E) E := dependsOnVar_info.nnreal_smul _
  -- Raise the multiple of `𝓘(U)` to `θ + C` too, so that the two join to a multiple of `𝓘(U, E)`.
  -- Terms on the independent `U` and `E` may be regrouped.
  have padded := calc z ∔ θ • info A U ∔ (θ + C) • info A E ∔ C • info A U
    _ = (x ∔ (θ + C) • info A U) ∔ (y ∔ (θ + C) • info A E) := by
        rw [cut, apart.coneAdd_right_comm (hx.coneAdd (on_U _)) (hy.coneAdd on_E) (on_U _),
          coneAdd_smul_coneAdd_smul]
    _ = x ∔ y ∔ (θ + C) • info A (pair U E) := by
        rw [info_pair apart, smul_coneAdd, apart.coneAdd_coneAdd_coneAdd_comm hx hy (on_U _) on_E]
  -- The last term on the right may be removed, and the terms added to `z` cost nothing.
  calc H Λ (y ∔ x) ≤ H Λ (x ∔ y ∔ (θ + C) • info A (pair U E)) := by
        rw [coneAdd_comm y]
        exact lipschitzHeight_le_coneAdd_smul_info joint
          ((hx.pair_left E).coneAdd (hy.pair_right U)) _
    _ ≤ H Λ z := by
        grw [← padded, lipschitzHeight_coneAdd_le, lipschitzHeight_coneAdd_le,
          lipschitzHeight_coneAdd_le]
        simp [lipschitzHeight_smul, lipschitzHeight_info]

end FiltrationCone
