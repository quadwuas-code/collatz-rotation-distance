import Lib.Topology.MinkowskiSum
import New.Model.Geodesic.Basic

/-!
# The GHZ rate of a compact set of the plane

This file opens the folder `Layout`, which prepares step 3 (the Gaussian model): it extends the
functional of step 2 from tensors with legs at finitely many points to tensors whose legs fill
regions of the plane. The folder `Rank` then draws the rows of a matrix along one segment and the
columns along another, and takes the value as a rank. Read `GHZRate` (the rate `V(S)` of a compact
set), `Basic` (layouts, which are such tensors, and their values, called sizes), `Comparison` (three
tools), `TwistedProduct` and `RateAdditivity` (`V` is additive), then `Sums`, the main file: for
layouts on a region `S`, `size ^ (1 / V(S))` has the laws of a matrix rank.

A geodesic functional `F` (`GeodesicFunctional`) gives a real value, multiplicative under Kronecker
products and log-convex in the positions, to each tensor over `K` whose legs (factors) sit at points
of ℝ². The unit or GHZ (Greenberger–Horne–Zeilinger) tensor `∑ i < m, e i ⊗ ⋯ ⊗ e i` with legs at
points `y` has the value `m ^ g`, and `g` is the GHZ rate of `y`. For two points `p`, `q` this is
the `m × m` identity matrix, and `g = F.norm (q - p)` for a norm `F.norm` (the wire metric).
`V(S) = ghzRateOn S` is the supremum over the finite sequences in `S`. Think of half the perimeter
of the convex hull; this is proved for two points and, in `Rank.Edge`, for two segments that point
to `0`, if `F` is homogeneous and `K` the integers of a number field. `V(S)` depends
only on the convex hull of `S` (`ghzRateOn_le_of_subset_convexHull`) and is convex for Minkowski
means, so continuous (`continuous_ghzRateOn`); for homogeneous `F` it scales and is subadditive for
Minkowski sums (`ghzRateOn_add_le`). The supremum norm of `ℝ × ℝ` serves only for the topology.
-/

open Real TopologicalSpace NonemptyCompacts Metric

namespace Tensor.GeodesicFunctional

variable {K : Type} [ValuedSeminormedRing K] {ι : Type} [Fintype ι] [Nonempty ι]
  (F : GeodesicFunctional K) {S T : NonemptyCompacts Plane} {y : ι → Plane}

/-- The GHZ rate is a convex function of the family of points: it is convex along geodesics of the
wire metric `F.dist` (`ghzRate_le_of_isBetween`), and straight segments are geodesics. -/
theorem convexOn_ghzRate : ConvexOn ℝ Set.univ fun y : ι → Plane => F.ghzRate y := by
  refine ⟨convex_univ, fun y _ y' _ s r hs hr sum => ?_⟩
  obtain rfl : s = 1 - r := eq_sub_of_add_eq sum
  have mem : r ∈ Set.Icc (0 : ℝ) 1 := ⟨hr, sub_nonneg.1 hs⟩
  exact F.ghzRate_le_of_isBetween mem fun v => F.isBetween _ _ r mem

/-- A family of points in the convex hull of `C` has at most the GHZ rate of some family in `C`, as
the rate is convex. -/
theorem exists_ghzRate_le {C : Set Plane} (h : ∀ v, y v ∈ convexHull ℝ C) :
    ∃ z : ι → Plane, (∀ v, z v ∈ C) ∧ F.ghzRate y ≤ F.ghzRate z := by
  simpa using F.convexOn_ghzRate.exists_ge_of_mem_convexHull (t := Set.univ.pi fun _ => C) (by simp)
    (by simpa [convexHull_pi] using h)

/-- The GHZ rate `V(S)` of a nonempty compact set `S ⊆ ℝ²`: the supremum of the GHZ rates of the
finite sequences of its points. So `m ^ V(S)` is the supremum of the values of `F` on the unit
tensors `∑ i < m, e i ⊗ ⋯ ⊗ e i` with factors at points of `S`. It imitates half the perimeter of
the convex hull. For two points it is their distance (`ghzRateOn_pair`); on a triangle it is at most
half the perimeter (`two_mul_ghzRateOn_triangle_le`); for homogeneous `F` it is subadditive for
Minkowski sums (`ghzRateOn_add_le`), and additive if `K` is the ring of integers of a number field
(`ghzRateOn_add`). -/
noncomputable def ghzRateOn (S : NonemptyCompacts Plane) : ℝ :=
  ⨆ y : Σ n, Fin (n + 1) → S, F.ghzRate fun i => (y.2 i : Plane)

@[bound] theorem ghzRateOn_nonneg (S) : 0 ≤ F.ghzRateOn S :=
  Real.iSup_nonneg fun _ => F.ghzRate_nonneg _

/-- A finite family of points of `S` has at most the rate of `S`. The proof shows that the supremum
in `ghzRateOn` is finite. -/
theorem ghzRate_le_ghzRateOn (h : ∀ v, y v ∈ S) : F.ghzRate y ≤ F.ghzRateOn S := by
  -- The rates are bounded by that of the corners `C` of a polygon around `S`.
  obtain ⟨C, around, -⟩ := (convex_convexHull ℝ _)
    |>.exists_subset_interior_convexHull_finset_of_isCompact S.isCompact.convexHull Filter.univ_mem
  have polygon : ↑S ⊆ convexHull ℝ (C : Set Plane) :=
    (subset_convexHull ..).trans (around.trans interior_subset)
  have bound (z : Σ n, Fin (n + 1) → S) :
      F.ghzRate (z.2 · : _ → Plane) ≤ F.ghzRate fun c : C => c :=
    have ⟨_, corners, le⟩ := F.exists_ghzRate_le fun i => polygon (z.2 i).2
    le.trans (F.ghzRate_mono (by simpa [Set.range_subset_iff] using corners))
  -- Number the family `y`.
  let e := Fintype.equivFinOfCardEq (Nat.succ_pred_eq_of_pos (Fintype.card_pos (α := ι))).symm
  refine le_ciSup_of_le ⟨_, Set.forall_mem_range.2 bound⟩ ⟨_, fun i => ⟨_, h (e.symm i)⟩⟩ ?_
  exact F.ghzRate_mono (e.symm.surjective.range_comp y).ge

/-- A subset of the convex hull of `T` has at most the rate of `T`. -/
theorem ghzRateOn_le_of_subset_convexHull (h : ↑S ⊆ convexHull ℝ (T : Set Plane)) :
    F.ghzRateOn S ≤ F.ghzRateOn T :=
  ciSup_le fun z =>
    have ⟨_, mem, le⟩ := F.exists_ghzRate_le fun i => h (z.2 i).2
    le.trans (F.ghzRate_le_ghzRateOn mem)

@[gcongr] theorem ghzRateOn_mono (h : S ≤ T) : F.ghzRateOn S ≤ F.ghzRateOn T :=
  F.ghzRateOn_le_of_subset_convexHull (.trans h (subset_convexHull ..))

/-- The rate of two points is their distance. -/
theorem ghzRateOn_pair (p q : Plane) : F.ghzRateOn {p, q} = F.dist p q := by
  refine le_antisymm (ciSup_le fun z => F.ghzRate_mono ?_) (F.ghzRate_le_ghzRateOn (by simp))
  rw [Matrix.range_cons_cons_empty]
  exact Set.range_subset_iff.2 fun i => (z.2 i).2

@[simp] theorem ghzRateOn_singleton (p : Plane) : F.ghzRateOn {p} = 0 := by
  simpa [insert] using F.ghzRateOn_pair p p

@[simp] theorem ghzRateOn_zero : F.ghzRateOn 0 = 0 := F.ghzRateOn_singleton 0

/-- Sets of bounded rate have bounded diameter. -/
theorem exists_forall_diam_le (l : ℝ) :
    ∃ d, ∀ S, F.ghzRateOn S ≤ l → diam (S : Set Plane) ≤ d := by
  -- The rate of two points is their distance in `F.norm`, which is at least `c` times the usual
  -- one.
  obtain ⟨c, pos, normed⟩ := F.exists_mul_norm_le
  refine ⟨l / c, fun S rate =>
    diam_le_of_forall_dist_le_of_nonempty S.nonempty fun p hp q hq => (le_div_iff₀' pos).2 ?_⟩
  calc c * dist p q ≤ F.ghzRateOn {p, q} := by
        grw [dist_eq_norm', normed, F.ghzRateOn_pair, F.dist_eq_norm_sub]
    _ ≤ F.ghzRateOn S := F.ghzRateOn_mono (Set.pair_subset hp hq)
    _ ≤ l := rate

/-- **Convexity.** The Minkowski mean `a S + b T` has at most the mean of the rates. -/
theorem convexOn_ghzRateOn : ConvexOn ℝ .univ F.ghzRateOn := by
  refine ⟨convex_univ, fun S _ T _ a b ha hb sum => ciSup_le fun x => ?_⟩
  choose y hy z hz eq using fun i => mem_smul_add_smul.1 (x.2 i).2
  grw [← funext eq, ← F.ghzRate_le_ghzRateOn hy, ← F.ghzRate_le_ghzRateOn hz]
  exact F.convexOn_ghzRate.2 trivial trivial ha hb sum

/-- **Continuity.** The rate is continuous for the Hausdorff distance. -/
@[fun_prop] theorem continuous_ghzRateOn : Continuous F.ghzRateOn :=
  continuous_of_convexOn F.ghzRateOn_nonneg (fun _ _ => F.ghzRateOn_mono) F.convexOn_ghzRateOn

/-! ### Dilates and sums

From here on `F` is homogeneous (`IsHomogeneous`): moving the legs of a tensor from `y` to `t • y`,
`t > 0`, raises its value to the power `t`. The functional of step 2 has this property
(`exists_obeysLiouville`). On nonempty compact sets `S + T` is the Minkowski sum, with `0 = {0}`,
and `t • S` is the dilate (`Lib.Topology.MinkowskiSum`). -/

variable [F.IsHomogeneous] (S T)

/-- Dilating the points by `t > 0` multiplies the GHZ rate by `t`. -/
theorem ghzRate_smul (y : ι → Plane) {t : ℝ} (ht : 0 < t) :
    F.ghzRate (t • y) = t * F.ghzRate y := by
  rw [Functional.ghzRate, IsHomogeneous.comap_smul y _ ht,
    logb_rpow_eq_mul_logb_of_pos (by simp [F.comap_ghz, exp_pos])]
  rfl

/-- Dilating a compact set `S` by `t ≥ 0` multiplies its GHZ rate by `t`: `V(t S) = t V(S)`. -/
theorem ghzRateOn_smul {t : ℝ} (ht : 0 ≤ t) : F.ghzRateOn (t • S) = t * F.ghzRateOn S := by
  -- The dilates `t y` of the finite families in `S` lie in `t S`. Apply this to `t` and to `t⁻¹`.
  have ge (S) {t : ℝ} (pos : 0 < t) : t * F.ghzRateOn S ≤ F.ghzRateOn (t • S) := by
    rw [ghzRateOn, mul_iSup_of_nonneg pos.le]
    exact ciSup_le fun y => (F.ghzRate_smul _ pos).ge.trans <|
      F.ghzRate_le_ghzRateOn fun i => Set.smul_mem_smul_set (y.2 i).2
  obtain rfl | pos := ht.eq_or_lt
  · simp
  refine le_antisymm ?_ (ge S pos)
  simpa [pos.ne', inv_mul_le_iff₀ pos] using ge (t • S) (inv_pos.2 pos)

/-- **Subadditivity.** The rate of a Minkowski sum `S + T` is at most the sum of the rates, as
`S + T` is the mean of `2 S` and `2 T`. Equality, over the integers of a number field, is
`ghzRateOn_add`. -/
theorem ghzRateOn_add_le : F.ghzRateOn (S + T) ≤ F.ghzRateOn S + F.ghzRateOn T := by
  have mean : F.ghzRateOn ((2⁻¹ : ℝ) • (2 : ℝ) • S + (2⁻¹ : ℝ) • (2 : ℝ) • T) ≤ _ :=
    F.convexOn_ghzRateOn.2 trivial trivial (by simp) (by simp) (by norm_num)
  simpa [F.ghzRateOn_smul, smul_smul] using mean

/-- The rate is invariant under translation: by subadditivity no translation raises it. -/
@[simp] theorem ghzRateOn_singleton_add (c : Plane) : F.ghzRateOn ({c} + S) = F.ghzRateOn S := by
  have le (S c) : F.ghzRateOn ({c} + S) ≤ F.ghzRateOn S := by simpa using F.ghzRateOn_add_le {c} S
  have back : S ≤ {-c} + ({c} + S) := fun p hp => by simpa
  exact (le S c).antisymm ((F.ghzRateOn_mono back).trans (le ..))

end Tensor.GeodesicFunctional

