import Lib.Analysis.Normed.MarkovKakutani
import New.Model.Gaussian.Spreading.Contraction

/-!
# Liouville's bound survives spreading by one set

This file has the main theorem of the folder, which step 3 (Gaussian model) needs to pass from
Liouville's bound to Hadamard's. Let `F` be a homogeneous geodesic functional on tensors over a ring
of integers, with `log (F T) ≤ P` for every adelic log bound `P = ∑ w i u i + λ log ∑ ‖μ‖`
(`adelicLogBounds`: weights `w i`, local bounds `u i`, coefficients `μ` of `T`, the house `‖·‖`). To
spread `T` by compact sets `k q` is to copy the leg at each point `q` of a finite set `Q` to
`q + k q` and to drop the other legs; `SpreadSizeLE F 𝒱 Q k` says that the log size is still at most
`P`. The vector of `m` ones at `q` has size one and `P = λ log m`, a charge for the number of terms
that Hadamard's bound does not make. Spread, it is the unit tensor on `q + k q`, of log size
`V(k q) log m` for the GHZ rate `V`. So `V(k q) ≤ λ`, and if `V(k q) = λ` the gain on the left
cancels the charge.

Main result (`exists_spreadSizeLE`): one compact set `Λ` with `V(Λ) = λ` keeps the bound for all
`Q`. Idea: by `Spreading.Contraction` a set with `V(k q) < λ` takes one more point. Take an index of
`m` values known at `q`, and call `S ⊇ q + k q` tight if telling the index to all of `S` leaves the
log size at most `P + (V(S) - λ) log m`. A large disc is tight. A minimal convex tight set has
`V(S) ≥ λ`, so it has an extreme point `v` outside `q + k q`, and by minimality telling `v` is free:
`v - q` can be added to `k q`. So for each `Q` a maximal family has `V(k q) = λ` on `Q`
(`exists_forall_mem_ghzRateOn_eq`). Compactness gives families that serve all `Q`
(`spreadsOfFullRate_nonempty`). They form a compact set, convex for Minkowski combinations, on which
the translations `k ↦ k (· + b)` act. A common fixed point is constant; the Markov–Kakutani theorem
in `Lib` needs no subtraction, so it applies to compact sets. Used in
`ProductFormula.LocalFunctional` and `ProductFormula.Rank`.
-/

open Tensor Partitions Real Classical Metric Filter TopologicalSpace NonemptyCompacts NumberField
open Function (update)

noncomputable section

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K}

variable (F 𝒱) in
/-- The families of compact sets `k q ∋ 0` whose GHZ rates `V(k q)` (`ghzRateOn`) have the largest
possible value `λ = 𝒱.massCoeff`, and for which Liouville's bound `log (F T) ≤ P` survives copying
the leg of `T` at each point `q` of any finite set `Q` to `q + k q` (`SpreadSizeLE`). -/
def spreadsOfFullRate : Set (Plane → NonemptyCompacts Plane) :=
  {k | (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) = 𝒱.massCoeff) ∧ ∀ Q, SpreadSizeLE F 𝒱 Q k}

variable (F) in
/-- The families `q ↦ k q` of compact sets of the plane that contain zero and have their GHZ rates
(`ghzRateOn`) in a closed set `s` bounded above form a compact set, by the theorems of Blaschke and
Tychonoff. -/
theorem isCompact_forall_ghzRateOn_mem {s : Set ℝ} (hs : IsClosed s) (bounded : BddAbove s) :
    IsCompact {k : Plane → NonemptyCompacts Plane | ∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ∈ s} := by
  -- The set is a power of `C`, so it is enough that `C` is compact. It is closed, and its members
  -- lie in one ball, because the rate bounds the diameter.
  let C := {S : NonemptyCompacts Plane | 0 ∈ S ∧ F.ghzRateOn S ∈ s}
  have closed : IsClosed C := (isClosed_setOfPred_mem.preimage (.prodMk_right 0)).inter
    (hs.preimage F.continuous_ghzRateOn)
  obtain ⟨l, le⟩ := bounded
  obtain ⟨d, diam_le⟩ := F.exists_forall_diam_le l
  have inside : C ⊆ {S | ↑S ⊆ closedBall (0 : Plane) d} := fun S ⟨zero, rate⟩ p hp =>
    (dist_le_diam_of_mem S.isCompact.isBounded hp zero).trans (diam_le S (le rate))
  have blaschke : IsCompact {S : NonemptyCompacts Plane | ↑S ⊆ closedBall (0 : Plane) d} :=
    isCompact_subsets_of_isCompact (isCompact_closedBall 0 d)
  exact isCompact_pi_infinite fun _ => blaschke.of_isClosed_subset closed inside

/-- The families of full rate form a compact set for pointwise convergence in the Hausdorff
metric. -/
theorem isCompact_spreadsOfFullRate : IsCompact (spreadsOfFullRate F 𝒱) := by
  -- Among the families with rates in `{λ}`, the bounds are a closed condition.
  have keeps : IsClosed {k | ∀ Q, SpreadSizeLE F 𝒱 Q k} :=
    Set.ofPred_forall _ ▸ isClosed_iInter fun _ => isClosed_spreadSizeLE
  exact (isCompact_forall_ghzRateOn_mem F isClosed_singleton bddAbove_singleton).inter_right keeps

variable [F.IsHomogeneous] (hF : F.ObeysLiouville)
include hF

/-- For a finite set `Q` there are compact sets `k q ∋ 0`, of GHZ rate (`ghzRateOn`) at most
`λ = 𝒱.massCoeff`, and equal to `λ` for `q ∈ Q`, such that Liouville's bound `log (F T) ≤ P`
survives copying the leg of `T` at each `q ∈ Q` to `q + k q` (`SpreadSizeLE`). -/
theorem exists_forall_mem_ghzRateOn_eq (Q : Finset Plane) :
    ∃ k, (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ≤ 𝒱.massCoeff) ∧ SpreadSizeLE F 𝒱 Q k ∧
      ∀ q ∈ Q, F.ghzRateOn (k q) = 𝒱.massCoeff := by
  -- The families `C` with the first two properties form a nonempty compact set. Take a maximal one.
  let C := {k : Plane → NonemptyCompacts Plane |
    (∀ q, 0 ∈ k q ∧ F.ghzRateOn (k q) ≤ 𝒱.massCoeff) ∧ SpreadSizeLE F 𝒱 Q k}
  have compact : IsCompact C :=
    (isCompact_forall_ghzRateOn_mem F isClosed_Iic bddAbove_Iic).inter_right isClosed_spreadSizeLE
  have zero_mem : 0 ∈ C := ⟨fun q => ⟨rfl,
    (spreadSizeLE_zero hF).ghzRateOn_le (Finset.mem_singleton_self q)⟩, spreadSizeLE_zero hF⟩
  obtain ⟨k, -, maximal⟩ : ∃ k, 0 ≤ k ∧ Maximal (· ∈ C) k :=
    compact.exists_le_minimal (α := (Plane → _)ᵒᵈ) zero_mem
  obtain ⟨bounded, keeps⟩ := maximal.prop
  -- If `k q` had a rate below `λ`, it would take one more point `a`; this gives a larger `k' ∈ C`.
  refine ⟨k, bounded, keeps, fun q hq => (bounded q).2.eq_of_not_lt fun narrow => ?_⟩
  obtain ⟨a, new, keeps'⟩ := SpreadSizeLE.exists_update keeps narrow
  set k' := update k q (k q ⊔ {a})
  have lt : k < k' := by simpa [k']
  have rate (q') : F.ghzRateOn (k' q') ≤ 𝒱.massCoeff := by
    obtain rfl | ne := eq_or_ne q' q
    · exact keeps'.ghzRateOn_le hq
    · simpa [k', ne] using (bounded q').2
  have mem : k' ∈ C := ⟨fun q' => ⟨lt.le q' (bounded q').1, rate q'⟩, keeps'⟩
  exact maximal.not_prop_of_gt lt mem

/-- Some family of compact sets `k q ∋ 0`, all of rate `λ`, keeps the bound `SpreadSizeLE` for all
finite sets of points. -/
theorem spreadsOfFullRate_nonempty : (spreadsOfFullRate F 𝒱).Nonempty := by
  -- The families `k Q` have a cluster point as `Q` grows, and closed conditions pass to it.
  choose k bounded keeps full using exists_forall_mem_ghzRateOn_eq (𝒱 := 𝒱) hF
  obtain ⟨k', bounded', limit⟩ :=
    (isCompact_forall_ghzRateOn_mem F isClosed_Iic bddAbove_Iic).exists_mapClusterPt
      (f := atTop) (tendsto_principal.2 (.of_forall bounded))
  refine ⟨k', fun q => ⟨(bounded' q).1, ?rate⟩, fun Q => ?keeps⟩
  case rate =>
    refine (isClosed_eq (f := (F.ghzRateOn <| · q)) (by fun_prop)
      continuous_const).mem_of_mapClusterPt limit ?_
    exact (eventually_finset_mem_atTop q).mono fun Q => full Q q
  case keeps =>
    -- Dropping legs does not raise the size.
    refine isClosed_spreadSizeLE.mem_of_mapClusterPt limit ?_
    filter_upwards [eventually_ge_atTop Q] with Q' le T P price
    exact (size_spread_mono le fun _ _ => le_rfl).trans (keeps Q' T P price)

variable (𝒱) in
/-- **Spreading by one set.** Let `F` be homogeneous and obey Liouville's inequality
`log (F T) ≤ P`, whose right side `P` charges `λ = 𝒱.massCoeff` times the log of the total mass of
the coefficients of the tensor `T`. Then there is one compact set `Λ ⊆ ℝ²` of rate `ghzRateOn Λ = λ`
such that, for all `T` and finite sets `Q`, the inequality remains true when on the left the factor
of `T` at each point `q ∈ Q` is copied to all points of `q + Λ` and the other factors are dropped
(`SpreadSizeLE`). -/
theorem exists_spreadSizeLE : ∃ Λ : NonemptyCompacts Plane,
    F.ghzRateOn Λ = 𝒱.massCoeff ∧ ∀ Q, SpreadSizeLE F 𝒱 Q fun _ => Λ := by
  -- The families of full rate form a convex set `C`, as sizes are log-convex and rates add.
  let C := spreadsOfFullRate F 𝒱
  have convex : Convex ℝ C := by
    intro k ⟨full, keeps⟩ k' ⟨full', keeps'⟩ θ θ' hθ hθ' sum
    refine ⟨fun q => ⟨?zero, ?rate⟩, fun Q T P price => ?keeps⟩
    case zero => exact mem_smul_add_smul.2 ⟨0, (full q).1, 0, (full' q).1, by simp⟩
    case rate => simp [F.ghzRateOn_add, F.ghzRateOn_smul, hθ, hθ', full, full', ← add_mul, sum]
    case keeps =>
      -- Sublevel sets of a convex function are convex.
      exact ((convexOn_size_spread ..).convex_le _ ⟨trivial, keeps Q T P price⟩
        ⟨trivial, keeps' Q T P price⟩ hθ hθ' sum).2
  -- Translations keep `C`, as they keep sizes and log bounds.
  have invariant (b) : ∀ k ∈ C, k ∘ (· + b) ∈ C := by
    refine fun k ⟨full, keeps⟩ => ⟨fun q => full _, fun Q T P price => ?_⟩
    -- Spreading by `k (· + b)` and moving by `b` is moving by `b` and spreading by `k`.
    calc _ ≤ ((T.partitions.push (· + b)).spread (Q.image (· + b)) k).size F T.weight :=
          size_le_of_add F b fun p s t known (q : Q) hq => push_apply.1 (known ⟨q + b, by simp⟩
            (by simpa using hq)) q rfl
      _ ≤ exp P := keeps _ ⟨T.partitions.push (· + b), T.weight⟩ P
          (F.push_add_mem_adelicLogBounds _ price b)
  -- By the Markov–Kakutani theorem `C` contains a family that all translations fix, a constant.
  obtain ⟨k, ⟨full, keeps⟩, fixed⟩ := isCompact_spreadsOfFullRate.exists_forall_comp_eq convex
    (spreadsOfFullRate_nonempty hF) (fun _ _ _ => add_right_comm ..) invariant
  have constant : k = fun _ => k 0 := funext fun q => by simpa using congrFun (fixed q) 0
  exact ⟨k 0, (full 0).2, by rwa [← constant]⟩

end Gaussian.Layout
