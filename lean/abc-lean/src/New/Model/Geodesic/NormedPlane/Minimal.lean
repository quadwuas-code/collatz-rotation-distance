import Lib.Convex.SecondOrder
import New.Model.Geodesic.NormedPlane.Existence

/-!
# Minimal geodesic functionals

This file ends the geometric half of step 2 (geodesic functional): it chooses, on a normed plane,
the functional for which `Geodesic.Main` proves Liouville's inequality. `𝓞 K` is the ring of
integers of a number field. A geodesic functional `F` is a rank function of tensors over `𝓞 K` with
legs at points of `ℝ²` whose distance, read off from identity matrices, is `ν (q - p)` for a norm
`ν` (`Basic`). It is minimal if every functional `H ≤ F` with the same distances equals `F`.
`Geodesic.Main` builds such an `H` that obeys the inequality, so `F` obeys it.

Main result (`HasNonTreeFunctional.exists_isCurved_isMinimal`): if the distance of some functional
breaks the four-point condition of trees, some geodesic functional is minimal, and its norm has
`ν (t, 1) = 1 + t ^ 2 + o(t ^ 2)`; the square gives the Gaussian factors of step 3. `Existence`
gives a normed plane. By Alexandrov's theorem the norm has a second-order expansion somewhere; with
this point and its tangent as axes, `ν (t, 1) = 1 + κ t ^ 2 + o(t ^ 2)`. For a polygonal norm
`κ = 0`, but for a functional approximate midpoints are close, so `κ > 0` (`curvature_pos`), and
scaling the first axis makes `κ = 1`. Compactness gives a minimal functional with these distances.
It is homogeneous (`IsMinimal.isHomogeneous`): moving the legs of a tensor from `y` to `t • y`
raises its value to the power `t`, for `t > 0`.
-/

open Filter Topology NumberField

namespace Tensor

variable {K : Type} [Field K] [NumberField K]

namespace Functional

variable (f : Functional (𝓞 K) Plane)

/-- No functional with the distances of `f` lies strictly below `f`, tensor by tensor. -/
def IsMinimal : Prop := MinimalFor (·.dist = f.dist) (⇑) f

/-- The functionals with the distances of `f` form a compact set for pointwise convergence
(`isCompact_of_dist_le`), so one of them is minimal. -/
theorem exists_isMinimal : ∃ g : Functional (𝓞 K) Plane, g.dist = f.dist ∧ g.IsMinimal := by
  have closed : IsClosed {g : Functional (𝓞 K) Plane | g.dist = f.dist} :=
    isClosed_eq (by fun_prop) continuous_const
  have compact := isCompact_of_dist_le closed 0 fun p => ⟨_, fun _ eq => (congrFun₂ eq 0 p).le⟩
  -- Its image in the space of all functions on tensors, ordered pointwise, has a minimal member.
  obtain ⟨_, -, ⟨g, same : g.dist = f.dist, rfl⟩, minimal⟩ :=
    (compact.image continuous_induced_dom).exists_le_minimal ⟨f, rfl, rfl⟩
  exact ⟨g, same, rfl, fun h eq => minimal ⟨h, eq.trans same, rfl⟩⟩

end Functional

/-- Let `F.comap y a` be the value of the tensor `a` with its legs placed at `y`. Moving the legs to
`t • y` with `t ≥ 1` raises it to at least the power `t`. For the value is log-convex in the
placement (`comap_le_rpow_mul_rpow`), and with all legs at the origin it is at most one. -/
theorem GeodesicFunctional.rpow_le_comap_smul (F : GeodesicFunctional (𝓞 K)) {V} (y : V → Plane) (a)
    {t : ℝ} (ht : 1 ≤ t) : F.comap y a ^ t ≤ F.comap (t • y) a := by
  have pos : 0 < t := by linarith
  have rest : 0 ≤ 1 - t⁻¹ := sub_nonneg.2 (inv_le_one_of_one_le₀ ht)
  have free : F.comap 0 a ≤ 1 := F.le_one_of_rel (a.push_const_isAsympRestriction_scalar_one 0)
  rw [← Real.le_rpow_inv_iff_of_pos (by bound) (by bound) pos]
  calc _ ≤ F.comap 0 a ^ (1 - t⁻¹) * F.comap (t • y) a ^ t⁻¹ := by
        simpa [pos.ne'] using F.comap_le_rpow_mul_rpow a 0 (t • y) rest (inv_pos.2 pos).le (by simp)
    _ ≤ _ := mul_le_of_le_one_left (by bound) (Real.rpow_le_one (by bound) free rest)

/-- **Minimal implies homogeneous.** If `F` is minimal, moving the legs of a tensor from `y` to
`t • y` with `t > 0` raises its value to exactly the power `t`. -/
theorem Functional.IsMinimal.isHomogeneous {F : GeodesicFunctional (𝓞 K)} (minimal : F.IsMinimal) :
    F.IsHomogeneous := by
  refine ⟨fun y a (t : ℝ) pos => ?_⟩
  wlog large : 1 ≤ t generalizing y t
  · have back : F.comap y a = F.comap (t • y) a ^ t⁻¹ := by
      simpa [pos.ne'] using this (t • y) _ (inv_pos.2 pos) ((one_le_inv₀ pos).2 (by linarith))
    rw [back, Real.rpow_inv_rpow (nonneg ..) pos.ne']
  -- Let `g` move the legs from `p` to `p / t` and take the `t`-th power of the value. It has the
  -- same distances as `F` and lies below it, so by minimality it is `F`.
  let g := F.magnify 0 (inv_pos.2 pos)
  have same : g.dist = F.dist := funext₂ fun p q => by
    simp [g, F.dist_eq_norm_sub, ← smul_sub, map_smul_eq_mul, abs_of_pos pos, pos.ne']
  have below : ⇑g ≤ F.toFunctional := fun b => by
    simpa [g, Pi.smul_def, pos.ne'] using F.rpow_le_comap_smul (t⁻¹ • ·) b large
  have eq : ⇑F.toFunctional = g := (minimal.le_of_le same below).antisymm below
  simpa [g, Function.comp_def, pos.ne'] using congrFun eq (a.push (t • y))

/-- **A minimal curved functional.** If the metric of some functional on four points breaks the
four-point condition of trees, some geodesic functional `F` is minimal among the functionals with
the same distances, and `F.norm (t, 1) = 1 + t ^ 2 + o(t ^ 2)` (`IsCurved`). -/
theorem HasNonTreeFunctional.exists_isCurved_isMinimal (h : HasNonTreeFunctional K) :
    ∃ F : GeodesicFunctional (𝓞 K), F.IsCurved ∧ F.IsMinimal := by
  -- For some independent vectors `e`, `u` the norm of a normed plane has a second-order coefficient
  -- `κ`, which is positive.
  obtain ⟨G⟩ := h.nonempty_geodesicFunctional
  obtain ⟨e, u, κ, independent, unit, expansion⟩ := G.norm.exists_tendsto_mul_sub G.norm_pos
  have pos : 0 < κ := G.curvature_pos (independent.ne_zero 0) unit expansion
  -- Take `e / √κ` and `u` as axes, and a minimal functional with the distances in these axes.
  let A : Plane →ₗ[ℝ] Plane :=
    .coprod (.toSpanSingleton _ _ ((√κ)⁻¹ • e)) (.toSpanSingleton _ _ u)
  have axes (p : Plane) : A p = ((√κ)⁻¹ * p.1) • e + p.2 • u := by simp [A, smul_smul, mul_comm]
  have injective (p) (zero : A p = 0) : p = 0 := by
    simpa [Prod.ext_iff, pos.le, pos.ne'] using
      independent.eq_zero_of_pair ((axes p).symm.trans zero)
  obtain ⟨g, same, minimal⟩ := (G.comap A).exists_isMinimal
  let F : GeodesicFunctional (𝓞 K) :=
    { toFunctional := g
      norm := G.norm.comp A
      norm_pos p ne := G.norm_pos _ (mt (injective p) ne)
      dist_eq_norm_sub := by simp [same, G.dist_eq_norm_sub] }
  have square (x) : κ * ((√κ)⁻¹ * x) ^ 2 = x ^ 2 := by simp [mul_pow, pos.le, pos.ne']
  refine ⟨F, ⟨by simpa [F, axes], fun x => ?_⟩, minimal⟩
  simpa only [F, Seminorm.comp_apply, axes, square] using expansion ((√κ)⁻¹ * x)

end Tensor
