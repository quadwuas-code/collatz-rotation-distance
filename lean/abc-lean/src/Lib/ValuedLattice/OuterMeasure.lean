import Lib.ValuedLattice.Closure

/-!
# An outer measure with values in a metric lattice

This file extends a family of subspaces from intervals to measurable sets, as one builds Lebesgue
measure or a spectral measure. The subspaces form a *complete metric lattice* `L`: a complete
lattice with a strictly increasing modular *dimension* `val : L → ℝ`, zero at `⊥`, complete for the
metric `val (a ⊔ b) - val (a ⊓ b)`. Its *mass* is the total dimension `val ⊤`. Let `e u v ∈ L` be
given for each interval `[u, v]`. The *part* over `U ⊆ ℝ` (`outerPart e U`) is the meet of the
elements that contain `e u v` for all small intervals centred at points of `U ∩ [0, 1]`. The part
over `U ∪ V` is the join of the parts over `U` and `V`.
If `e` grows with the interval and short intervals get at
most their share of the mass, the part over `U` has dimension at most `val ⊤ * volume (U ∩ [0, 1])`
(`val_outerPart_le`). `New.ModP.Arc.ArcPart` constructs such an `e` whose parts span `⊤`, which
makes the bound an equality for measurable `U`.

Reference: the construction is as in Halmos, Measure Theory, 1950, and Halmos, Introduction to
Hilbert Space and the Theory of Spectral Multiplicity, 1951.
-/

open Set Filter Topology MeasureTheory Metric MetricLattice CompleteMetricLattice

variable {L ι : Type*} [CompleteMetricLattice L] {e : ℝ → ℝ → L} {U V : Set ℝ}

/-- The dimension is subadditive on arbitrary joins: if all finite sums of the `val (z i)` are at
most `C`, then the join of the `z i` has dimension at most `C`. -/
theorem CompleteMetricLattice.val_iSup_le {z : ι → L} {C : ℝ}
    (le : ∀ F : Finset ι, ∑ i ∈ F, val (z i) ≤ C) : val (⨆ i, z i) ≤ C :=
  le_of_tendsto' ((continuous_val.tendsto _).comp (tendsto_finsetSup_iSup z))
    fun F => (val_finset_sup_le_sum F z).trans (le F)

variable (e U) in
/-- Think of `e u v` as the spectral subspace of an operator for the interval `[u, v]`. The *part*
over a set `U` is the meet of all `b` that contain `e (x - δ) (x + δ)` for each point `x` of
`U ∩ [0, 1]` and all small `δ > 0`. It imitates the spectral subspace for `U ∩ [0, 1]`, and is
defined for all sets, like an outer measure. For example, let `L` consist of the measurable subsets
of the circle `ℝ / ℤ` up to null sets, and let `e u v` be the image of `[u, v]`. -/
noncomputable def outerPart : L :=
  sInf {b | ∀ x ∈ U ∩ Icc 0 1, ∀ᶠ δ in 𝓝[>] 0, e (x - δ) (x + δ) ≤ b}

theorem outerPart_mono : Monotone (outerPart e) := fun _ _ subset =>
  sInf_le_sInf fun _ bound x mem => bound x ⟨subset mem.1, mem.2⟩

/-- If `y ≤ b ⊔ w` for each `b` in the definition of the part over `U`, then the same holds for
their meet. -/
theorem le_outerPart_sup {y w : L}
    (le : ∀ b, (∀ x ∈ U ∩ Icc 0 1, ∀ᶠ δ in 𝓝[>] 0, e (x - δ) (x + δ) ≤ b) → y ≤ b ⊔ w) :
    y ≤ outerPart e U ⊔ w := by
  -- The condition is closed, and these `b` are closed under meets.
  have closed : IsClosed {b | y ≤ b ⊔ w} := isClosed_le (by fun_prop) (by fun_prop)
  refine closed.sInf_mem_of_directedOn le ⟨⊤, by simp⟩
    (InfClosed.codirectedOn fun b hb b' hb' x mem => ?_)
  filter_upwards [hb x mem, hb' x mem] with δ using le_inf

/-- The part over a union is the join of the parts. -/
theorem outerPart_union : outerPart e (U ∪ V) = outerPart e U ⊔ outerPart e V := by
  -- The join of a `b` for `U` and a `c` for `V` serves for `U ∪ V`. Pass to both meets in turn.
  refine le_antisymm (le_outerPart_sup fun b hb => ?_) (outerPart_mono.le_map_sup U V)
  rw [sup_comm b]
  refine le_outerPart_sup fun c hc => sInf_le ?_
  rintro x ⟨mem | mem, unit⟩
  · filter_upwards [hb x ⟨mem, unit⟩] with δ using le_sup_of_le_right
  · filter_upwards [hc x ⟨mem, unit⟩] with δ using le_sup_of_le_left

-- The Lebesgue measure on the unit interval.
local notation "ℓ" => Measure.real (volume.restrict (Icc (0 : ℝ) 1))

/-- Let `e u v` grow with the interval, and let intervals shorter than `2⁻ᵏ` get at most the
fraction `2⁻ᵏ` of the total dimension `val ⊤` (dyadic lengths suffice, and are what the application
provides). For any set `U`, the dimension of the part over `U` is at most `val ⊤` times the outer
Lebesgue measure of `U ∩ [0, 1]`. -/
theorem val_outerPart_le (mono : ∀ {u v u' v'}, u' ≤ u → v ≤ v' → e u v ≤ e u' v')
    (short : ∀ {u v} (k : ℕ), v < u + 2⁻¹ ^ k → val (e u v) ≤ 2⁻¹ ^ k * val (⊤ : L))
    (U) : val (outerPart e U) ≤ val (⊤ : L) * ℓ U := by
  -- It is enough to prove the bound `M * m` for `M > val ⊤` and `m > ℓ U`.
  refine le_mul_of_forall_lt₀ fun M hM m hm => ?_
  have pos : 0 < M := (val_nonneg ⊤).trans_lt hM
  -- Take the radii `r` for which a longer interval has at most `M` times the length of
  -- `[x - r, x + r]`. There are small ones: `2⁻ᵏ * val ⊤ / M < 2 r < 2 r' < 2⁻ᵏ`.
  let radii (x) := {r | ∃ r' > r, val (e (x - r') (x + r')) ≤ M * volume.real (closedBall x r)}
  have small (x) {δ} (hδ : 0 < δ) : ∃ r ∈ radii x, r ∈ Ioo 0 δ := by
    obtain ⟨k, small⟩ : ∃ k : ℕ, 2⁻¹ ^ k < δ := exists_pow_lt_of_lt_one hδ (by norm_num)
    obtain ⟨r, large, lt⟩ : ∃ r > 2⁻¹ ^ k * val (⊤ : L) / M / 2, r < 2⁻¹ ^ k / 2 :=
      exists_between (by simpa [field])
    obtain ⟨r', longer, fits⟩ := exists_between lt
    have hr : 0 < r := large.trans_le' (by positivity [val_nonneg (⊤ : L)])
    refine ⟨r, ⟨r', longer, ?_⟩, hr, by linarith⟩
    grw [short k (by linarith), Real.volume_real_closedBall hr.le, ← large.lt]
    exact le_of_eq (by field)
  -- By Besicovitch's theorem, such intervals cover `U ∩ [0, 1]` with little waste.
  obtain ⟨t, r, -, -, good : ∀ x ∈ t, r x ∈ radii x,
      cover : U ∩ Icc 0 1 ⊆ ⋃ x ∈ t, closedBall x (r x),
      total : ∑' x : t, volume (closedBall x.1 (r x)) ≤ volume (U ∩ Icc 0 1) + .ofReal (m - ℓ U)⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume
      (ENNReal.ofReal_pos.2 (sub_pos.2 hm)).ne' radii (U ∩ Icc 0 1) fun x _ _ => small x
  rw [← Measure.restrict_apply' measurableSet_Icc] at total
  -- The longer intervals contain the small intervals about the points of the shorter ones.
  choose! r' longer le using good
  have below : outerPart e U ≤ ⨆ x : t, e (x - r' x) (x + r' x) := sInf_le fun y mem => by
    obtain ⟨x, centre, near : |y - x| ≤ r x⟩ := mem_iUnion₂.1 (cover mem)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (longer x centre))] with δ ⟨_, small⟩
    exact le_iSup_of_le ⟨x, centre⟩ (mono (by grind) (by grind))
  refine (val_mono below).trans (val_iSup_le fun F => ?_)
  calc ∑ x ∈ F, val (e (x - r' x) (x + r' x))
    _ ≤ M * (∑ x ∈ F, volume (closedBall x.1 (r x))).toReal := by
      rw [ENNReal.toReal_sum fun _ _ => measure_closedBall_lt_top.ne, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => le x x.2
    _ ≤ M * m := by
      grw [(sum_le_tsum F).trans total, ENNReal.toReal_add_le, ENNReal.toReal_ofReal (by linarith),
        Measure.real, add_sub_cancel]
      finiteness
