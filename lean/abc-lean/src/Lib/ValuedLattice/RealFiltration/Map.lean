import Lib.CatZero.Embedding
import Lib.ValuedLattice.RealFiltration.IntegerJumps

/-!
# Push-forward of filtrations

This file applies a map of lattices to a filtration, step by step. The proof reduces filtrations
modulo a prime in this way (steps 4 and 6 of the overview). Let `f : MetricLatticeHom L L'` be a
monotone map of complete metric lattices that preserves the dimension `val` and `⊤`; it need not
preserve joins or meets. The *push-forward* `x.map f` has the steps `f x_a`. It preserves means and
norms and is 1-Lipschitz (`isNormPreservingContraction_map`), because `f` does not increase the
dimension of one element modulo another. If `f` also preserves meets, the push-forward preserves
inner products, distances and the sum `∔` (`isConeEmbedding_map`).

The extension of scalars of subspaces preserves meets. The reduction `S ↦ (S ∩ ℤⁿ) mod p` of
subspaces of `ℚⁿ` does not, and can lower distances: the lines through `(1, 0)` and `(1, p)` have
the same reduction.

Reference: for lattices of finite length, Cornut, *On Harder-Narasimhan filtrations and their
compatibility with tensor products*, 2018 (arXiv 1703.08047), 2.2.5, 2.3.2.
-/

open Filter Topology Set MeasureTheory MetricLattice CompleteMetricLattice CatZeroCone
open scoped NNReal RealInnerProductSpace

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

namespace RealFiltration

variable (f : MetricLatticeHom L L') (x y : RealFiltration L)

/-- The push-forward of `x`, with the steps `f (x_a)`, along a monotone map `f` that preserves the
dimension `val` and `⊤`. -/
noncomputable def map : RealFiltration L' :=
  x.mapLipschitz f.toBoundedOrderHom f.lipschitzWith

theorem step_map (a : ℝ) : (x.map f).step a = f (x.step a) := rfl

/-! ### Operations and push-forward -/

/-- The push-forward of the indicator of `S` is the indicator of `f S`. -/
theorem map_indicator (S : L) : (indicator S).map f = indicator (f S) := by
  ext a
  simp only [step_map, step_indicator, apply_ite f.toFun, f.map_top', f.map_bot']

theorem map_zero : (0 : RealFiltration L).map f = 0 :=
  (map_indicator f ⊥).trans (congrArg indicator f.map_bot')

/-- The Lovász extension of `χ` at the push-forward of `x` is that of `χ ∘ f` at `x`. -/
theorem lovasz_map (χ : L' → ℝ) : lovasz χ (x.map f) = lovasz (fun a => χ (f a)) x :=
  lovasz_mapLipschitz ..

/-- The push-forward preserves means. -/
theorem mean_map : (x.map f).mean = x.mean := by simp only [mean, lovasz_map, f.val_map]

/-- The push-forward preserves norms, as it preserves tails. -/
theorem norm_map : ‖x.map f‖ = ‖x‖ := by
  have tails (a) : tail (x.map f).step a = tail x.step a := by
    simp only [tail_eq, step_map, ← f.map_top', f.val_map]
  exact (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simp only [dist_zero_sq_eq_integral, tails])

/-- The push-forward commutes with translation. -/
theorem map_shift (c : ℝ) : (x.shift c).map f = (x.map f).shift c := rfl

/-- The push-forward of the constant `c` is the constant `c`. -/
theorem map_const (c : ℝ) : (const c : RealFiltration L).map f = const c := by
  rw [const, const, map_shift, map_zero]

/-- The push-forward preserves the order of filtrations. -/
theorem map_mono : Monotone (map f) := fun _ _ le a => f.monotone' (le a)

variable {x}

/-- If `x` has finitely many steps, so has its push-forward. -/
theorem IsFinite.map (h : x.IsFinite) : (x.map f).IsFinite :=
  (h.image f).subset (range_comp f x.step).subset

/-- If `x` has integer jumps in `[-R, R]`, so has its push-forward. -/
theorem HasIntegerJumps.map {R : ℕ} (h : x.HasIntegerJumps R) : (x.map f).HasIntegerJumps R where
  step_ceil a := congrArg f (h.step_ceil a)
  isBounded := by simpa only [IsBounded, map_const] using (map_mono f).mapsTo_Icc h.isBounded

variable (x)

/-! ### Distances and inner products -/

/-- The push-forward does not increase the distance between filtrations. -/
theorem dist_map_le : dist (x.map f) (y.map f) ≤ dist x y := dist_mapLipschitz_le f.lipschitzWith

theorem lipschitzWith_map : LipschitzWith 1 (map f) :=
  LipschitzWith.mk_one (dist_map_le f)

@[fun_prop] theorem continuous_map : Continuous (map f) := (lipschitzWith_map f).continuous

/-- **The push-forward is a contraction**: it preserves norms and is 1-Lipschitz. -/
theorem isNormPreservingContraction_map :
    IsNormPreservingContraction (map f) := ⟨norm_map f, dist_map_le f⟩

/-- The push-forward commutes with multiplying all jumps by `t ≥ 0`. -/
theorem map_smul (t : ℝ≥0) (x : RealFiltration L) : (t • x).map f = t • x.map f :=
  (isNormPreservingContraction_map f).map_smul ..

/-- If `f` preserves meets, the push-forward is a cone embedding: it preserves inner products, and
hence distances and sums. -/
theorem isConeEmbedding_map (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) : IsConeEmbedding (map f) :=
  ⟨fun _ _ => by simp only [inner_eq_lovasz_lovasz, lovasz_map, ← map_inf, f.val_map]⟩

end RealFiltration
