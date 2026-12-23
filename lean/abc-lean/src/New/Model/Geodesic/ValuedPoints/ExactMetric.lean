import New.Model.Geodesic.Basic

/-!
# From bounded errors to an exact metric

This file removes bounded errors from the distances of a functional, for the arithmetic half of step
2 (geodesic functional). `O` is any `ValuedSeminormedRing`, in use a ring of integers. A functional
`f` gives a real value to each tensor over `O` with legs at points of `ℝ²`, and a wire (`2 × 2`
identity matrix) from `p` to `q` has the value
`2 ^ f.dist p q`. Fix a seminorm `ν` on the plane and a set `U` of log bounds, pairs `(T, x)` that
ask for `f T ≤ exp x`. We look at the `f` all of whose translates obey `U`. In `Geodesic.Main`, `ν`
is the norm and `U` holds the adelic log bounds of a minimal geodesic functional; `Segments` gives
the hypotheses.

Main result (`IsLong.exists_dist_eq`). Let `U` bound the length of each vector `v` by `ν v + e`, and
for each finite family of segments, from `p_b` to `p_b + v_b`, let one `f` have total length at
least `∑ (ν v_b - c)` (`IsLong`). Then some functional that itself obeys `U` has the distances
`ν (q - p)`. By compactness it suffices to come close on finitely many segments at a time; one `f`
for each segment would not do. In an extension of `f` to random points (`RandomPoint`), the
midpoints of `p`, `p + v` and of `p + v`, `p + 2 v` are at most half as far apart as `p` and
`p + 2 v`, by Busemann convexity for two geodesics from `p + v` (`dist_le_of_isBetween`). Moving to
midpoints makes a bounded loss only. So half a bound for `2 v` may be added as a bound for `v`, and
the *excess* `e` can be halved again and again. The *loss* `c` grows, but it can be made small
again, as long segments are made of many translates of short ones. With a small loss and excess each
segment has nearly the right length.
-/

open Filter Topology Finset Function Real

namespace Tensor.Functional

open RandomPoint
open Fintype (card)

variable {O : Type} [ValuedSeminormedRing O] {ν : Seminorm ℝ Plane} {c d e x ε : ℝ} {v : Plane}
  {U : Set (TensorClass O Plane × ℝ)}

variable (U) in
/-- The functionals all of whose translates obey the log bounds `U`. -/
def translatesObey : Set (Functional O Plane) := {f | ∀ a, U ⊆ (f.comap (· + a)).logBounds}

theorem isClosed_translatesObey : IsClosed (translatesObey U) := by
  simp only [translatesObey, Set.subset_def, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (Functional.continuous_apply _) continuous_const

variable (O x v) in
/-- The log bound which says that the vector `v` has length at most `x`: the wire (`2 × 2` identity
matrix) from `0` to `v` has a value of at most `2 ^ x`. -/
noncomputable abbrev lengthBound : TensorClass O Plane × ℝ := (.wire O 0 v, x * log 2)

/-- The translate of `f` by `p` obeys the bound for the length of `v` if and only if the segment
from `p` to `p + v` has length at most `x`. -/
theorem lengthBound_mem_logBounds {f : Functional O Plane} {p} :
    lengthBound O x v ∈ (f.comap (· + p)).logBounds ↔ f.dist p (p + v) ≤ x := by
  simp [add_comm v, log_pos]

variable (ν U) in
/-- The bounds `U` shorten segments by at most `c` (the *loss*), on average: for each finite family
of segments, from `p b` to `p b + v b`, some functional whose translates obey `U` gives them a total
length of at least `∑ (ν (v b) - c)`. The name refers to the segments, which stay long under `U`. -/
def IsLong (c : ℝ) : Prop := ∀ (B : Type) [Fintype B] (p v : B → Plane),
  ∃ f ∈ translatesObey U, ∑ b, (ν (v b) - c) ≤ ∑ b, f.dist (p b) (p b + v b)

/-- **A bounded loss is a small loss.** If the bounds `U` have some loss `c` (`IsLong`), then they
have the loss `ε` for every `ε > 0`. -/
theorem IsLong.of_pos (h : IsLong ν U c) (hε : 0 < ε) : IsLong ν U ε := by
  -- Translate the family by the points `a k = ∑ k b • v b`, `0 ≤ k b < N`, of a grid. The
  -- translates of `p b` lie on lines of `N` points in the direction `v b`.
  intro B _ p v
  classical
  obtain ⟨N, large⟩ := exists_lt_nsmul hε |c|
  have : NeZero N := ⟨by rintro rfl; simpa using large.not_ge⟩
  let a (k : B → Fin N) := ∑ b, (k b).val • v b
  let Line (b : B) := {b' // b' ≠ b} → Fin N
  let start (b) (r : Line b) := p b + ∑ b', (r b').val • v b'.1
  have lines (b) (g : Plane → ℝ) :
      ∑ k, g (p b + a k) = ∑ r, ∑ j ∈ range N, g (start b r + j • v b) := by
    rw [sum_comm, sum_range, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (.funSplitAt b _) _ _ fun k => ?_
    simp [a, start, Fintype.sum_eq_add_sum_subtype_ne _ b, add_comm, add_left_comm]
  -- The translates of the segment `b` along a line form a segment `N` times as long, which still
  -- loses only `c`.
  obtain ⟨f, hf, long⟩ := h (Σ b, Line b) (Sigma.uncurry start) (N • v ·.1)
  have chain (x w n) :
      f.dist x (x + n • w) ≤ ∑ j ∈ range n, f.dist (x + j • w) (x + j • w + w) := by
    induction n with
    | zero => simp
    | succ n ih => grw [sum_range_succ, ← ih, ← f.dist_triangle, succ_nsmul, add_assoc]
  -- So on average a translate of the family loses at most `c / N` for each segment.
  let slack (b x) := f.dist x (x + v b) - (ν (v b) - ε)
  have mean := calc ∑ _k : B → Fin N, 0
    _ ≤ ∑ b, ∑ r, (f.dist (start b r) (start b r + N • v b) - N * (ν (v b) - ε)) := by
        -- A long segment has the seminorm `N ν (v b)`, and `c ≤ N ε`.
        grw [le_abs_self c, large.le] at long
        simpa [Fintype.sum_sigma, ← Nat.cast_smul_eq_nsmul ℝ, map_smul_eq_mul, ← mul_sub]
          using! long
    _ ≤ ∑ b, ∑ r, ∑ j ∈ range N, slack b (start b r + j • v b) := by
        -- Cut each long segment into its `N` pieces.
        grw [chain]
        simp [slack, mul_sub]
    _ = ∑ k, ∑ b, slack b (p b + a k) := by simp only [← lines, sum_comm (γ := B)]
  -- For some `k` the total slack is not negative. Translate `f` by `a k`.
  obtain ⟨k, -, le⟩ := exists_le_of_sum_le univ_nonempty mean
  exact ⟨f.comap (· + a k), fun a' => by simpa [comp_def, add_assoc] using hf (a' + a k),
    by simpa [slack, add_right_comm] using le⟩

/-- **Midpoints.** Let `U` contain the bound `d` for the length of the vector `v` (`lengthBound`).
If `U` with the bound `2 x` for the length of `2 v` shortens segments by at most `c` on average
(`IsLong`), then `U` with the bound `x` for the length of `v` shortens them by at most `c + d`. -/
theorem IsLong.insert_half (h : IsLong ν (insert (lengthBound O (2 * x) (v + v)) U) c)
    (near : lengthBound O d v ∈ U) : IsLong ν (insert (lengthBound O x v) U) (c + d) := by
  -- Move each leg from `p` to the random point `m p` that is `p` or `p + v` with probability
  -- `1 / 2`, a metric midpoint for an extension `E` of `f`.
  intro B _ p w
  obtain ⟨f, hf, long⟩ := h B p w
  obtain ⟨E, hE⟩ := f.exists_isMeanExtension
  have half : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := by norm_num
  let m (p : Plane) := along p (p + v) (1 / 2)
  have middle (p) : E.IsBetween (1 / 2) (of p) (m p) (of (p + v)) := hE.isBetween_along half ..
  refine ⟨E.comap m, fun a => Set.insert_subset ?new fun y hy => ?old, ?long⟩
  case new =>
    -- The two segments have the end `a + v` in common. Run through the first one backwards.
    have backwards : E.IsBetween (1 / 2) (of (a + v)) (m a) (of a) := by
      constructor <;> rw [E.dist_comm, E.dist_comm (of (a + v))] <;>
        linarith [(middle a).left, (middle a).right]
    have halved : (E.comap m).dist a (a + v) ≤ x := by
      grw [dist_comap, E.dist_le_of_isBetween half backwards (middle _), dist_self, hE.dist_of,
        add_assoc, lengthBound_mem_logBounds.1 (hf a (.inl rfl))]
      linarith
    exact lengthBound_mem_logBounds.2 halved
  case old =>
    -- The value is at most the geometric mean of those for two translates of `f`.
    simpa [m, comp_def, add_assoc, ← add_mul] using
      hE.comap_along_le half (hf a (.inr hy)) (hf (a + v) (.inr hy))
  case long =>
    -- Each point moves by at most `d / 2`, so the loss grows by `d`.
    have moved (p) : E.dist (of p) (m p) ≤ 1 / 2 * d := by
      grw [(middle p).left, hE.dist_of, lengthBound_mem_logBounds.1 (hf p (.inr near))]
    have shorter (p q) : f.dist p q ≤ E.dist (m p) (m q) + d := by
      grw [← hE.dist_of, E.dist_triangle _ (m q), E.dist_triangle _ (m p), moved,
        E.dist_comm _ (of q), moved]
      linarith
    grw [shorter] at long
    simpa [sum_add_distrib, mul_add, ← sub_sub] using long

variable (long : IsLong ν U c) (short : ∀ v, lengthBound O (ν v + e) v ∈ U)
include long short

/-- **Halving the excess.** Let `U` make the loss `c > 0` and bound the length of each vector `v` by
`ν v + e`. Then the bound `ν v + e / 2 ^ n` for one vector may be added at the same
loss. -/
theorem IsLong.insert_div_pow (pos : 0 < c) (n : ℕ) (v) :
    IsLong ν (insert (lengthBound O (ν v + e / 2 ^ n) v) U) c := by
  induction n generalizing v with
  | zero => simpa [short]
  | succ n ih =>
    have double : ν (v + v) + e / 2 ^ n = 2 * (ν v + e / 2 ^ (n + 1)) := by
      simp [← two_smul ℝ v, map_smul_eq_mul, pow_succ, field]
    -- Halve the bound for `2 v`, and bring the loss back to `c`.
    exact (insert_half (double ▸ ih (v + v)) (short v)).of_pos pos

/-- Let `U` make a bounded loss and bound the length of each vector `v` by `ν v + e`. For a
finite family of segments, from `p b` to `p b + v b`, and `ε > 0`, some functional whose translates
obey `U` gives each segment the length `ν (v b)` up to `ε`. -/
theorem IsLong.exists_forall_abs_sub_le (hε : 0 < ε) {B : Type} [Fintype B] (p v : B → Plane) :
    ∃ f ∈ translatesObey U, ∀ b, |f.dist (p b) (p b + v b) - ν (v b)| ≤ ε := by
  -- Make the excess and the loss at most `δ`. No segment is too long by more than `δ` and the total
  -- is nearly right, so no segment is too short by more than `2 #B δ`.
  classical
  obtain ⟨δ, hδ, small⟩ := exists_pos_mul_lt hε (2 * card B + 1)
  obtain ⟨n, excess⟩ : ∃ n : ℕ, e / 2 ^ n ≤ δ :=
    ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop e).eventually_le_const hδ
      |>.exists
  let bound (b) := lengthBound O (ν (v b) + e / 2 ^ n) (v b)
  have sharp (J : Finset B) : IsLong ν (bound '' J ∪ U) δ := by
    induction J using Finset.induction_on with
    | empty => simpa using long.of_pos hδ
    | insert b J _ ih =>
      simpa [Set.image_insert_eq, Set.insert_union] using
        ih.insert_div_pow (.inr <| short ·) hδ n (v b)
  obtain ⟨f, hf, total⟩ := sharp univ B p v
  let slack (b) := ν (v b) + δ - f.dist (p b) (p b + v b)
  have nonneg (b) : 0 ≤ slack b := by
    grw [sub_nonneg, ← excess]
    exact lengthBound_mem_logBounds.1 (hf (p b) (.inl ⟨b, by simp, rfl⟩))
  have sum_le : ∑ b, slack b ≤ 2 * card B * δ := by
    simp [slack, sum_add_distrib] at total ⊢
    linarith
  refine ⟨f, fun a => Set.subset_union_right.trans (hf a), fun b => ?_⟩
  have le : slack b ≤ ∑ b, slack b := single_le_sum (fun b _ => nonneg b) (mem_univ b)
  exact abs_le.2 ⟨by linarith, by linarith [nonneg b]⟩

/-- **Removal of bounded errors.** Let `c` and `e` be real constants. For each finite family of
segments, from `p b` to `p b + v b`, let one functional whose translates obey the log bounds `U`
give them a total length of at least `∑ (ν (v b) - c)` (`long`, see `IsLong`). Let `U` bound the
length of each vector `v` by `ν v + e` (`short`, see `lengthBound`). Then some functional that obeys
`U` has exactly the distances `ν (q - p)`. -/
theorem IsLong.exists_dist_eq :
    ∃ H : Functional O Plane, U ⊆ H.logBounds ∧ ∀ p q, H.dist p q = ν (q - p) := by
  -- The errors `f.dist p (p + v) - ν v` form a compact set of functions, with zero in its
  -- closure.
  have compact : IsCompact (translatesObey U) :=
    isCompact_of_dist_le isClosed_translatesObey 0 fun p =>
      ⟨_, fun f hf => by simpa using lengthBound_mem_logBounds.1 (hf 0 (short p))⟩
  let error (f : Functional O Plane) (s : Plane × Plane) := f.dist s.1 (s.1 + s.2) - ν s.2
  have limit : 0 ∈ closure (error '' translatesObey U) := by
    -- It suffices to come within `ε` on a finite set `J` of segments.
    have basis := (Metric.nhds_basis_closedBall (x := (0 : ℝ))).pi_self (ι := Plane × Plane)
    rw [← nhds_pi] at basis
    refine (mem_closure_iff_nhds_basis basis).2 fun (J, ε) ⟨finite, hε⟩ => ?_
    have := finite.fintype
    obtain ⟨f, hf, close⟩ := long.exists_forall_abs_sub_le short hε (B := J) (·.1.1) (·.1.2)
    exact ⟨_, ⟨f, hf, rfl⟩, fun t ht => mem_closedBall_zero_iff.2 (close ⟨t, ht⟩)⟩
  obtain ⟨H, hH, zero⟩ := (compact.image (by fun_prop)).isClosed.closure_subset limit
  refine ⟨H, by simpa using hH 0, fun p q => ?_⟩
  simpa [error, sub_eq_zero] using congrFun zero (p, q - p)

end Tensor.Functional
