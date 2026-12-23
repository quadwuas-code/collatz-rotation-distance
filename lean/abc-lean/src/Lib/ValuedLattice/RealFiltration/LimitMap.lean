import Lib.CatZero.Ultralimit
import Lib.ValuedLattice.RealFiltration.Map

/-!
# Push-forward in an ultralimit of filtrations

This file extends the push-forward of filtrations to ultralimits. The proof uses it to take the
fibre of a limit of filtrations by subbundles at a point of `ℙ¹` (step 5 of the overview, Digits),
and to reduce a limit of filtrations modulo a fixed prime (step 6, Lift). A point of the ultrapower
(`Ultrapower`) is a bounded sequence of filtrations, two sequences being identified when their
distance tends to zero along a fixed nonprincipal ultrafilter on `ℕ`.

Let `f : MetricLatticeHom L L'` be a monotone map of complete metric lattices that preserves the
dimension `val` and `⊤`. Applying `f` to every step of every term gives a map of ultralimits
(`MetricLatticeHom.mapUltralimit`). It preserves norms and is 1-Lipschitz, as on each term
(`isNormPreservingContraction_mapUltralimit`), so by the law of cosines it does not decrease inner
products. It may increase them, as `f` need not preserve meets: two distinct lines in `ℚ²` can have
the same reduction modulo `p`. The file also names the limits of filtrations with integer jumps,
divided by given scales (`RealFiltration.IsIntegralApproximation`).
-/

open Filter Topology CatZeroCone CatZeroCone.Ultralimit
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace MetricLatticeHom

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']
  (f : MetricLatticeHom L L') (ξ : Ultrapower (RealFiltration L)) {x : ℕ → RealFiltration L}

/-- The push-forward of a point of an ultralimit of filtrations: apply `f` to every step of every
term of a chosen representative. The choice does not matter (`represents_mapUltralimit`). -/
def mapUltralimit : Ultrapower (RealFiltration L') := ξ.map fun _ => RealFiltration.map f

variable {ξ} in
/-- If the bounded sequence `x` has the class `ξ`, the sequence of its push-forwards is bounded and
has the class `mapUltralimit f ξ`. -/
theorem represents_mapUltralimit (hx : Represents x ξ) :
    Represents (fun i => (x i).map f) (mapUltralimit f ξ) :=
  hx.map (fun _ => RealFiltration.lipschitzWith_map f) fun _ => RealFiltration.map_zero f

variable {f} in
/-- Push-forwards compose: if `h` is `g` after `f`, the same holds on ultralimits. -/
theorem mapUltralimit_mapUltralimit {L'' : Type*} [CompleteMetricLattice L'']
    {g : MetricLatticeHom L' L''} {h : MetricLatticeHom L L''} (eq : ∀ a, g (f a) = h a) :
    g.mapUltralimit (f.mapUltralimit ξ) = h.mapUltralimit ξ :=
  (g.represents_mapUltralimit (f.represents_mapUltralimit ξ.represents_out)).unique
    (h.represents_mapUltralimit ξ.represents_out) fun _ => RealFiltration.ext fun _ => eq _

/-- **The push-forward of ultralimits is a contraction**: it preserves norms and does not increase
distances. So it commutes with scaling and does not decrease inner products. -/
theorem isNormPreservingContraction_mapUltralimit :
    IsNormPreservingContraction f.mapUltralimit where
  map_norm ξ := tendsto_nhds_unique (represents_mapUltralimit f ξ.represents_out).tendsto_norm <| by
    simpa only [RealFiltration.norm_map] using ξ.represents_out.tendsto_norm
  dist_le ξ η := by
    simpa using! dist_map_le (fun _ => RealFiltration.lipschitzWith_map f)
      (fun _ => RealFiltration.map_zero f) ξ η

end MetricLatticeHom

/-! ### Integral approximations -/

namespace RealFiltration

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L'] {q : ℕ → ℝ≥0}
  {ξ : Ultrapower (RealFiltration L)} {w : ℕ → RealFiltration L} {R : ℕ → ℕ}

variable (q ξ w R) in
/-- The filtrations `w i`, with integer jumps in `[-R i, R i]`, are an *integral approximation* of
the limit `ξ` at the scales `q i`: the quotients `w i / q i` have the ultralimit `ξ` (`Represents`).
Example: if `ξ = lim x_i` and `q i → ∞`, cut the jumps of `q i • x_i` off at `± R i` for a large
`R i` and round them down. Statements on real weights are proved for such families and pass to the
limit.
-/
structure IsIntegralApproximation : Prop where
  hasIntegerJumps i : (w i).HasIntegerJumps (R i)
  /-- The `w i`, divided by `q i`, are bounded and have the ultralimit `ξ`. -/
  represents : Represents (fun i => (q i)⁻¹ • w i) ξ

namespace IsIntegralApproximation

variable (h : IsIntegralApproximation q ξ w R)
include h

theorem map (f : MetricLatticeHom L L') :
    IsIntegralApproximation q (f.mapUltralimit ξ) (fun i => (w i).map f) R :=
  ⟨fun i => (h.hasIntegerJumps i).map f, by
    simpa only [map_smul] using f.represents_mapUltralimit h.represents⟩

theorem natCast_smul (m : ℕ) :
    IsIntegralApproximation q ((m : ℝ≥0) • ξ) (fun i => (m : ℝ≥0) • w i) (m * R ·) :=
  ⟨fun i => (h.hasIntegerJumps i).natCast_smul m, by
    simpa only [smul_comm (m : ℝ≥0)] using h.represents.smul m⟩

end IsIntegralApproximation

end RealFiltration
