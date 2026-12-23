import New.Model.Gaussian.Spreading.CutTightSet
import Lib.Topology.CompactMinimal

/-!
# The contraction lemma

This file proves the inductive step of `Spreading.Main`, which step 3 (Gaussian model) needs to pass
from Liouville's bound to Hadamard's: the bound survives copying a leg to one more point. The name
refers to the proof, which shrinks an auxiliary set. Let `P = ∑ w i u i + λ log ∑ ‖μ‖` run over the
adelic log bounds of step 2 (`adelicLogBounds`), and let them survive copying the leg at each point
`p` of a finite set to `p + k p` (`SpreadSizeLE`). The unit tensor of `m` terms on `S` has size
`m ^ V(S)`.

Main result (`SpreadSizeLE.exists_update`), for homogeneous `F`: if `V(k q) < λ`, the bound
survives adding some new point to `k q`. Idea: a message is a spread tensor with a function of `m`
values known at `q`. Call `S` tight if the log size is at most `P + (V(S) - λ) log m` after any
message is told to `S`; a bare index attains this if `S ⊇ q + k q`. A large disc is tight
(`isTight_of_support_le`). Contract it to a minimal convex tight set `S ⊇ q + k q`. As
`V(S) ≥ λ > V(q + k q)` (`HasPrice.nonneg`), it has an extreme point `v` outside `q + k q`. Cut
off a small cap `B ∋ v`. The rest is not tight, by minimality, so telling `B` costs at most
`V(B) log m` (`Spreading.CutTightSet`). As the cap shrinks, `V(B) → 0` and telling `v` is free
(`exists_notMem_hasPrice_zero`). Telling `v` the class at `q` is adding `v - q` to `k q`.
-/

open Tensor Real Classical Metric TopologicalSpace NonemptyCompacts NumberField
open Function (update)

noncomputable section

namespace Gaussian

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} [F.IsHomogeneous]

namespace PointedSpread

variable {𝒩 : PointedSpread F}

/-- **One more point can learn what `q` knows, at no cost.** Let `F` be homogeneous. In the setting
`𝒩` (`PointedSpread`), Liouville's bound `P` on the log size of a tensor survives copying its factor
(leg) at each point `p` of a finite set to `p + k p`. Let the set `D = q + k q` of copies of the
chosen point `q` have `V(D) < λ`, where `m ^ V(D)` is the size of the unit tensor of `m` terms on
`D` (`ghzRateOn`) and `λ = 𝒩.𝒱.massCoeff` is the coefficient of the log mass in `P`. Then some point
`v ∉ D` has the price `0` (`HasPrice`): the log size is still at most `P` if the partition of the
samples at `v` is refined by the fibres of any function, to a finite set, that is constant on the
parts of the partition at `q`. -/
theorem exists_notMem_hasPrice_zero (narrow : F.ghzRateOn 𝒩.copies < 𝒩.𝒱.massCoeff) :
    ∃ v ∉ 𝒩.copies, 𝒩.HasPrice {v} 0 := by
  -- A large disc `E` contains `D` and all copies of legs, and has a rate above `λ`. It is tight.
  let E₀ := spreadSupport 𝒩.Q 𝒩.k
  obtain ⟨d, small⟩ := F.exists_forall_diam_le 𝒩.𝒱.massCoeff
  obtain ⟨ρ, large, contains⟩ := (𝒩.copies ⊔ E₀).isCompact.isBounded.subset_closedBall_lt d 0
  have radius : 0 ≤ ρ := nonempty_closedBall.1 ((𝒩.copies ⊔ E₀).nonempty.mono contains)
  let E : NonemptyCompacts Plane := ⟨⟨_, isCompact_closedBall 0 ρ⟩, nonempty_closedBall.2 radius⟩
  obtain ⟨left, right⟩ : 𝒩.copies ≤ E ∧ E₀ ≤ E := sup_le_iff.1 contains
  have wide : 𝒩.𝒱.massCoeff < F.ghzRateOn E := lt_of_not_ge fun le => by
    linarith [(diam_closedBall_eq 0 radius).symm.trans_le (small E le)]
  have pos : 0 < 𝒩.𝒱.massCoeff := (F.ghzRateOn_nonneg _).trans_lt narrow
  -- Take a minimal convex tight set `S ⊇ D` in `E`. Its rate exceeds that of `D`.
  have compact : IsCompact {S ∈ Set.Icc 𝒩.copies E | Convex ℝ (S : Set Plane) ∧ 𝒩.IsTight S} :=
    isCompact_Icc.inter_right (isClosed_setOf_convex.inter (isClosed_hasPrice (by fun_prop)))
  obtain ⟨S, inside, ⟨⟨holds, -⟩, convex, tight⟩, minimal⟩ := compact.exists_le_minimal
    ⟨⟨left, le_rfl⟩, convex_closedBall .., isTight_of_support_le pos wide.le right⟩
  have larger : F.ghzRateOn 𝒩.copies < F.ghzRateOn S := narrow.trans_le (sub_nonneg.1 tight.nonneg)
  obtain ⟨v, new, limit⟩ := exists_small_cap
    (mt F.ghzRateOn_le_of_subset_convexHull larger.not_ge) convex holds
  -- The point `v` is a limit of caps `B`. Each has the price `V(B)`, as the rest is not tight.
  suffices 𝒩.HasPrice {v} (F.ghzRateOn {v}) from ⟨v, new, by simpa⟩
  refine closure_minimal ?_ (isClosed_hasPrice F.continuous_ghzRateOn) limit
  rintro B ⟨R, ⟨rest, proper⟩, convex', rfl⟩
  have loose : ¬𝒩.IsTight R := fun tight' =>
    proper.not_ge (minimal ⟨⟨rest, proper.le.trans inside⟩, convex', tight'⟩ proper.le)
  exact tight.hasPrice_of_not_isTight convex rest loose

end PointedSpread

namespace Layout

variable {𝒱 : WeightedValuedPoints K} {Q : Finset Plane} {k : Plane → NonemptyCompacts Plane}
  {q : Plane}

/-- **A set of small rate takes one more point** (the contraction lemma). Let `F` be homogeneous.
Copy the partition of a tensor at each point `p` of a finite set `Q` to all points of `p + k p`.
Suppose that Liouville's bound `P = ∑ w i u i + λ log ∑ ‖μ‖` still holds for the logarithms of the
sizes (`SpreadSizeLE`). If for some point `q` the set `k q` has a GHZ rate below `λ`, then the bound
remains true when a suitable point `a ∉ k q` is added to `k q`. -/
theorem SpreadSizeLE.exists_update (keeps : SpreadSizeLE F 𝒱 Q k)
    (narrow : F.ghzRateOn (k q) < 𝒱.massCoeff) :
    ∃ a ∉ k q, SpreadSizeLE F 𝒱 Q (update k q (k q ⊔ {a})) := by
  -- The point `q` may tell its class to a point `v` outside `q + k q`.
  let 𝒩 : PointedSpread F := ⟨keeps, q⟩
  obtain ⟨v, new, free⟩ := 𝒩.exists_notMem_hasPrice_zero (by simpa [𝒩])
  refine ⟨v - q, mt mem_singleton_add.2 new, fun T P price => ?_⟩
  -- The message is the class at `q`, with one more value in case there are no samples.
  let σ : 𝒩.Message (Option (Quotient (T.partitions q))) :=
    { T with
      hasLogBound := price
      value s := some ⟦s⟧
      knows _ _ same := congrArg some (Quotient.sound same) }
  have told : (σ.told {v}).size F σ.weight ≤ exp P := by simpa using free _ σ
  -- A point `p` of the new set `q' + k q'` lies in the old set or is `v`; it knows the class at
  -- `q'`.
  refine (size_le_of_partitionAt F ?_).trans told
  rintro p s t ⟨old, same⟩ q' copied
  obtain rfl | ne := eq_or_ne q'.1 q
  · obtain now | before : p = v ∨ p ∈ 𝒩.copies := by simpa [𝒩, or_comm] using copied
    · exact Quotient.exact (Option.some.inj (same now))
    · exact old q' before
  · exact old q' (by simpa [ne] using copied)

end Layout

end Gaussian

