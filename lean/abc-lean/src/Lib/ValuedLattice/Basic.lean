import Mathlib

/-!
# Lattices with a real dimension

The proof works with a module whose subspaces have a real dimension; from step 3 of the overview
(Gaussian model) on, random variables define filtrations of it. This folder has the lattice theory
for that. This file defines lattices with a real dimension, and the subfolder `RealFiltration`, read
next, shows that their filtrations form a CAT(0) cone (main file `RealFiltration.Sum`). The files
`Closure` and `OuterMeasure` (which uses `Closure`) are supplements that do not need the subfolder.

A *valued lattice* `L` (`ValuedLattice`) has an increasing *dimension* `val : L → ℝ` with
`val (a ⊔ b) + val (a ⊓ b) = val a + val b`. Think of the subspaces of `Kⁿ` with `dim / n`, or of
events up to null sets with their probability. Then `relVal a b = val a - val (a ⊓ b)` is the
dimension of `a` modulo `b`, and `val ⊤` is the total dimension. A *metric lattice*
(`MetricLattice`) also carries the metric `val (a ⊔ b) - val (a ⊓ b)`; there the dimension is
strictly increasing. Main results: joins and meets do not increase distances
(`IsSortingLattice`), and if the metric is complete and there are `⊥` and `⊤`
(`CompleteMetricLattice`), then every set has a supremum (`exists_isLUB`).

Reference: Birkhoff, Lattice Theory, 3rd ed., 1967, ch. X; von Neumann, Continuous Geometry, 1960;
cf. von Neumann, Examples of continuous geometries, 1936.
-/

open Filter Topology Set

/-! ### Preliminaries

These general lemmas involve no dimension, and can be skipped at first. They serve here and in
`Closure`, `New.Foundations` and `New.Model`. -/

/-- A function of two variables with `dist (f a b) (f a' b') ≤ dist a a' + dist b b'` is uniformly
continuous. -/
theorem uniformContinuous_uncurry_of_dist_le {α β γ : Type*} [PseudoMetricSpace α]
    [PseudoMetricSpace β]
    [PseudoMetricSpace γ] {f : α → β → γ}
    (h : ∀ a a' b b', dist (f a b) (f a' b') ≤
      dist a a' + dist b b') : UniformContinuous f.uncurry :=
  (LipschitzWith.uncurry (fun b => .mk_one fun a a' => by simpa using h a a' b b)
    fun a => .mk_one fun b b' => by simpa using h a a b b').uniformContinuous

/-- Let `a i` be a dense family and `b i` a family in a complete metric space, with
`dist (b i) (b j) ≤ dist (a i) (a j)`. Then some continuous map sends each `a i` to `b i`. -/
theorem DenseRange.exists_continuous_extension {ι α β : Type*} [PseudoMetricSpace α]
    [MetricSpace β] [CompleteSpace β] {a : ι → α} {b : ι → β} (dense : DenseRange a)
    (dist_le : ∀ i j, dist (b i) (b j) ≤ dist (a i) (a j)) :
    ∃ f : α → β, Continuous f ∧ ∀ i, f (a i) = b i := by
  -- Measure distances in `ι` through `a`. Then `b` is uniformly continuous, so it extends.
  let := PseudoMetricSpace.induced a inferInstance
  have inducing : IsUniformInducing a := ⟨rfl⟩
  have uniform : UniformContinuous b := (LipschitzWith.mk_one dist_le).uniformContinuous
  exact ⟨_, (uniformContinuous_uniformly_extend inducing dense uniform).continuous,
    uniformly_extend_of_ind inducing dense uniform⟩

/-- Let `e` be an order embedding of lattices. If `e x ⊓ e y ≤ e z ≤ e x ⊔ e y`, then
`x ⊓ y ≤ z ≤ x ⊔ y`, which is written `z ∈ uIcc x y`. -/
theorem Set.mem_uIcc_of_apply {α β : Type*} [Lattice α] [Lattice β] {e : α → β}
    (le_iff : ∀ {a b}, e a ≤ e b ↔ a ≤ b) {x y z : α} (mem : e z ∈ uIcc (e x) (e y)) :
    z ∈ uIcc x y :=
  have mono : Monotone e := fun _ _ => le_iff.2
  ⟨le_iff.1 ((mono.map_inf_le x y).trans mem.1), le_iff.1 (mem.2.trans (mono.le_map_sup x y))⟩

/-! ### Sorting lattices -/

/-- A lattice with a distance in which meets and joins behave like the minimum and the maximum of
random variables in `Lᵖ`:
`d(x ⊓ y, x' ⊓ y')ᵖ + d(x ⊔ y, x' ⊔ y')ᵖ ≤ d(x, x')ᵖ + d(y, y')ᵖ`. For real numbers this says that
sorting two pairs does not increase their `ℓᵖ` distance. Metric lattices satisfy it with `p = 1`,
filtrations and their ultralimits with `p = 2`. For `p = 0` it holds trivially. -/
class IsSortingLattice (X : Type*) [PseudoMetricSpace X] [Lattice X] (p : outParam ℕ) : Prop where
  /-- Sorting a pair into its meet and its join is `1`-Lipschitz for the `ℓᵖ` product metric. -/
  sort (x x' y y' : X) :
    dist (x ⊓ y) (x' ⊓ y') ^ p + dist (x ⊔ y) (x' ⊔ y') ^ p ≤ dist x x' ^ p + dist y y' ^ p

namespace IsSortingLattice

variable {X : Type*} [PseudoMetricSpace X] [Lattice X] {p : ℕ} [IsSortingLattice X p] [NeZero p]
include p

/-- A meet moves by at most the sum of the distances by which its terms move. -/
theorem dist_inf_le (x x' y y' : X) : dist (x ⊓ y) (x' ⊓ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_left (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))

/-- A join moves by at most the sum of the distances by which its terms move. -/
theorem dist_sup_le (x x' y y' : X) : dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' :=
  le_of_pow_le_pow_left₀ (NeZero.ne p) (by positivity) <|
    (le_of_add_le_of_nonneg_right (sort ..) (by positivity)).trans
      (pow_add_pow_le dist_nonneg dist_nonneg (NeZero.ne p))

instance (priority := 100) : TopologicalLattice X where
  continuous_inf := (uniformContinuous_uncurry_of_dist_le dist_inf_le).continuous
  continuous_sup := (uniformContinuous_uncurry_of_dist_le dist_sup_le).continuous

/-- If the distance separates points, the order is closed, as `a ≤ b` means `a ⊓ b = a`. -/
instance (priority := 100) [T2Space X] : OrderClosedTopology X :=
  ⟨by simpa only [← inf_eq_left] using isClosed_eq continuous_inf continuous_fst⟩

end IsSortingLattice

open IsSortingLattice

/-- **Birkhoff's criterion for completeness.** If all increasing and all decreasing Cauchy sequences
of a sorting lattice converge, the space is complete. -/
theorem completeSpace_of_monotone_or_antitone {L : Type*} [MetricSpace L] [Lattice L] {p : ℕ}
    [IsSortingLattice L p] [NeZero p]
    (converges : ∀ {u : ℕ → L}, Monotone u ∨ Antitone u → CauchySeq u →
      ∃ z, Tendsto u atTop (𝓝 z)) : CompleteSpace L := by
  refine Metric.complete_of_convergent_controlled_sequences (1 / 2 / 2 ^ ·) (fun _ => by positivity)
    fun u fast => ?_
  replace fast (n) : dist (u n) (u (n + 1)) < 1 / 2 / 2 ^ n := fast n _ _ le_rfl n.le_succ
  -- The joins `j n k` of `u n, …, u (n + k)` increase with `k`, and consecutive ones are at most
  -- as far apart as consecutive terms of `u`.
  let j (n : ℕ) := partialSups fun k => u (n + k)
  have slow (n k : ℕ) : dist (j n k) (j n (k + 1)) ≤ 1 / 2 ^ n / 2 / 2 ^ k :=
    calc _ = dist (j n k ⊔ u (n + k)) (j n k ⊔ u (n + k + 1)) := by
          rw [sup_of_le_left (le_partialSups (fun k => u (n + k)) k), partialSups_add_one,
            add_assoc]
      _ ≤ 1 / 2 / 2 ^ (n + k) := by grw [dist_sup_le, dist_self, zero_add, fast]
      _ = _ := by ring
  choose J limit using fun n =>
    converges (.inl (j n).monotone) (cauchySeq_of_le_geometric_two (slow n))
  -- Their limits `J n` are near `u n`.
  have near (n : ℕ) : dist (J n) (u n) ≤ 1 / 2 ^ n := by
    simpa [j, dist_comm] using dist_le_of_le_geometric_two_of_tendsto₀ (slow n) (limit n)
  have cauchy : CauchySeq J := cauchySeq_of_le_geometric_two (C := 4) fun n => by
    grw [dist_triangle4_right _ _ (u n), near, near, fast]
    exact le_of_eq (by ring)
  -- As `J n` is the supremum of the `u m` with `n ≤ m`, it decreases with `n`.
  have lub (n : ℕ) : IsLUB (Set.range fun k => u (n + k)) (J n) := by
    simpa only [IsLUB, j, upperBounds_range_partialSups] using
      isLUB_of_tendsto_atTop (j n).monotone (limit n)
  have anti : Antitone J := antitone_nat_of_succ_le fun n =>
    (lub _).mono (lub n) (Set.range_subset_iff.2 fun k => ⟨1 + k, by simp [add_assoc]⟩)
  obtain ⟨z, hz⟩ := converges (.inr anti) cauchy
  exact ⟨z, hz.congr_dist <| squeeze_zero (fun _ => dist_nonneg) near <|
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)⟩

/-- The failure `f x + f y - f (x ⊔ y) - f (x ⊓ y)` of the modular law for a real function `f` on a
lattice at `x`, `y`. It is `≥ 0` for submodular, `≤ 0` for supermodular and `0` for modular
functions, such as the dimension of subspaces. It is used for heights, from step 6 (Lift) on. -/
def submodularGap {α : Type*} [Lattice α] (f : α → ℝ) (x y : α) : ℝ :=
  f x + f y - f (x ⊔ y) - f (x ⊓ y)

/-! ### Valued lattices and metric lattices -/

/-- A *valued lattice*: a lattice with a monotone modular real function `val`, the *dimension*.
(Birkhoff calls it an isotone valuation; it is unrelated to valuations of fields.) Examples are
the subspaces of a finite-dimensional vector space, and the events of a probability space up to null
sets, with their probability. -/
class ValuedLattice (L : Type*) [Lattice L] where
  /-- The dimension of an element, a real number. -/
  val : L → ℝ
  /-- The dimension is modular, like the dimension of subspaces. -/
  val_sup_add_val_inf : ∀ a b, val (a ⊔ b) + val (a ⊓ b) = val a + val b
  /-- The dimension is monotone. -/
  val_mono : Monotone val

export ValuedLattice (val)

/-- A *metric lattice* in the sense of Birkhoff: a valued lattice with the metric
`val (a ⊔ b) - val (a ⊓ b)`. For events this is the probability of the symmetric difference. The
field `val_mono` is filled in by default, since distances are nonnegative. -/
class MetricLattice (L : Type*) [Lattice L] extends ValuedLattice L, MetricSpace L where
  /-- The distance of two elements is the dimension of their join minus that of their meet. -/
  dist_eq : ∀ a b, dist a b = val (a ⊔ b) - val (a ⊓ b)
  val_mono := fun a b le => by
    simpa [le] using (dist_nonneg (x := a) (y := b)).trans_eq (dist_eq a b)

/-- A *complete metric lattice*: a metric lattice with `⊥` and `⊤` and with `val ⊥ = 0` whose
metric is complete. It is then also complete as a lattice (`exists_isLUB`). -/
class CompleteMetricLattice (L : Type*) extends
    Lattice L, BoundedOrder L, MetricLattice L, CompleteSpace L where
  /-- The least element has dimension zero. -/
  val_bot : val (⊥ : L) = 0

namespace MetricLattice

export ValuedLattice (val val_sup_add_val_inf val_mono)

variable {L L' : Type*} [Lattice L] [Lattice L'] {a b c : L}

section Valued

variable [ValuedLattice L]

/-! ### The dimension -/

/-- The function `a ↦ val (u ⊓ a)` is supermodular: the sum of its values at `a` and `b` is at most
the sum of its values at `a ⊔ b` and `a ⊓ b`. -/
theorem val_inf_supermodular (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  rw [← val_sup_add_val_inf (u ⊓ a), ← inf_inf_distrib_left]
  exact add_le_add_left (val_mono le_inf_sup) _

/-! ### The dimension of one element modulo another -/

/-- The *relative dimension* `val a - val (a ⊓ b)`, the dimension of `a` modulo `b`. For events it
is the probability that `a` holds and `b` fails. In a metric lattice it is zero exactly when
`a ≤ b`. -/
def relVal (a b : L) : ℝ := val a - val (a ⊓ b)

/-- The relative dimension is nonnegative. -/
theorem relVal_nonneg (a b : L) : 0 ≤ relVal a b :=
  sub_nonneg.mpr (val_mono inf_le_left)

/-- The dimension of `a` modulo `b` is also `val (a ⊔ b) - val b`, as in the second isomorphism
theorem. -/
theorem relVal_eq_val_sup_sub (a b : L) : relVal a b = val (a ⊔ b) - val b := by
  rw [relVal]
  linarith [val_sup_add_val_inf a b]

/-- For `a ≤ b`, the dimension of `a` modulo `b` is zero. -/
theorem relVal_of_le (h : a ≤ b) : relVal a b = 0 := by
  rw [relVal, inf_of_le_left h, sub_self]

/-- For `b ≤ a`, the dimension of `a` modulo `b` is the difference of the dimensions. -/
theorem relVal_of_ge (h : b ≤ a) : relVal a b = val a - val b := by
  rw [relVal, inf_eq_right.mpr h]

/-- The difference of two dimensions is the difference of the two relative dimensions. -/
theorem val_sub_val (a b : L) : val a - val b = relVal a b - relVal b a := by
  rw [relVal, relVal, inf_comm b a]
  ring

/-- The triangle inequality for the relative dimension. -/
theorem relVal_triangle (a b c : L) : relVal a c ≤ relVal a b + relVal b c := by
  simp only [relVal, inf_comm a b]
  linarith [val_inf_supermodular b a c, val_mono (inf_le_left : b ⊓ (a ⊔ c) ≤ b),
    val_mono (inf_le_right : b ⊓ (a ⊓ c) ≤ a ⊓ c)]

/-- The relative dimension increases with its first argument and decreases with its second. -/
theorem relVal_mono {a a' b b' : L} (ha : a ≤ a') (hb : b' ≤ b) : relVal a b ≤ relVal a' b' := by
  linarith [relVal_triangle a a' b, relVal_triangle a' b' b, relVal_of_le ha, relVal_of_le hb]

/-- The dimension of `a` modulo a meet is at most the sum of its dimensions modulo the two terms. -/
theorem relVal_inf_le (a b b' : L) : relVal a (b ⊓ b') ≤ relVal a b + relVal a b' := by
  simp only [relVal]
  linarith [val_inf_supermodular a b b', val_mono (inf_le_left : a ⊓ (b ⊔ b') ≤ a)]

/-- If `a` lies in the join of `b` and `c`, then `a` is not larger than `b` modulo `c`. -/
theorem relVal_le_of_le_sup (h : a ≤ b ⊔ c) : relVal a c ≤ relVal b c :=
  (relVal_mono h le_rfl).trans_eq (by simp [relVal_eq_val_sup_sub])

/-- If the part of `a` in `b` lies in `c`, then `a` is not larger modulo `c` than modulo `b`. -/
theorem relVal_le_of_inf_le (h : a ⊓ b ≤ c) : relVal a c ≤ relVal a b :=
  (relVal_mono le_rfl h).trans_eq (by simp [relVal])

/-- The relative dimension is submodular on pairs: its values at the meets and at the joins add up
to at most the sum of its values at two pairs. -/
theorem relVal_inf_add_relVal_sup_le (a b a' b' : L) :
    relVal (a ⊓ a') (b ⊓ b') + relVal (a ⊔ a') (b ⊔ b') ≤ relVal a b + relVal a' b' := by
  have le : a ⊓ b ⊔ a' ⊓ b' ≤ (a ⊔ a') ⊓ (b ⊔ b') := by order
  simp only [relVal, inf_inf_inf_comm a a']
  linarith [val_mono le, val_sup_add_val_inf a a', val_sup_add_val_inf (a ⊓ b) (a' ⊓ b')]

/-- The dimension of `a` modulo a finite meet is at most the sum of its dimensions modulo the
terms. -/
theorem relVal_finset_inf_le_sum [OrderTop L] {ι : Type*} (s : Finset ι) (a : L) (b : ι → L) :
    relVal a (s.inf b) ≤ ∑ i ∈ s, relVal a (b i) :=
  s.apply_sup_le_sum (α := Lᵒᵈ) (f := relVal (L := L) a) (relVal_of_le le_top) (relVal_inf_le ..)

end Valued

variable [MetricLattice L] [MetricLattice L']

/-! ### The dimension is strictly increasing -/

/-- The distance of two comparable elements is the difference of their dimensions. -/
theorem dist_of_le (h : a ≤ b) : dist a b = val b - val a := by
  rw [dist_eq, sup_of_le_right h, inf_of_le_left h]

/-- In a metric lattice, if `a ≤ b` and `b` has at most the dimension of `a`, then `a = b`. -/
theorem eq_of_le_of_val_le (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  dist_le_zero.1 (by rwa [dist_of_le h, sub_nonpos])

/-- A metric lattice is modular. -/
instance (priority := 100) : IsModularLattice L where
  sup_inf_le_assoc_of_le {x} y z hxz := by
    -- One inclusion holds in every lattice. The two sides have the same join and the same meet with
    -- `y`, hence the same dimension.
    refine (eq_of_le_of_val_le (a := x ⊔ y ⊓ z) (by order) ?_).ge
    have join : (x ⊔ y) ⊓ z ⊔ y = x ⊔ y ⊓ z ⊔ y := by order
    have meet : (x ⊔ y) ⊓ z ⊓ y = (x ⊔ y ⊓ z) ⊓ y := by order
    rw [← add_le_add_iff_right (val y), ← val_sup_add_val_inf, join, meet, val_sup_add_val_inf]

/-- In a metric lattice, the dimension of `a` modulo `b` is at most zero (hence zero) if and only if
`a ≤ b`. -/
theorem relVal_nonpos_iff : relVal a b ≤ 0 ↔ a ≤ b :=
  ⟨fun h => inf_eq_left.1 (eq_of_le_of_val_le inf_le_left (sub_nonpos.1 h)),
    fun h => (relVal_of_le h).le⟩

/-! ### The lattice operations contract -/

/-- Elements comparable with `a` tend to `a` if and only if their dimensions tend to that of `a`. -/
theorem tendsto_iff_tendsto_val {ι : Type*} {l : Filter ι} {u : ι → L}
    (h : ∀ i, u i ≤ a ∨ a ≤ u i) :
    Tendsto u l (𝓝 a) ↔ Tendsto (val ∘ u) l (𝓝 (val a)) := by
  -- The distance of comparable elements is that of their dimensions.
  have dist_val (i) : dist (u i) a = dist (val (u i)) (val a) := by
    rw [dist_eq, Real.dist_eq, ← max_sub_min_eq_abs']
    obtain le | le := h i <;> simp [le, val_mono le]
  simp only [Metric.tendsto_nhds, dist_val, Function.comp_apply]

/-- The distance of `a` and `b` in terms of the dimensions of `a`, `b` and their meet. -/
theorem dist_eq_val_add_sub (a b : L) : dist a b = val a + val b - 2 * val (a ⊓ b) := by
  linarith [dist_eq a b, val_sup_add_val_inf a b]

/-- The triangle inequality for `a`, `c`, `b` is an equality if `(a ⊔ c) ⊓ b ≤ c ≤ a ⊔ b`. -/
theorem dist_add_dist_eq (low : (a ⊔ c) ⊓ b ≤ c) (high : c ≤ a ⊔ b) :
    dist a c + dist c b = dist a b := by
  -- This is the modular law for `a ⊔ c` and `b`.
  have modular := val_sup_add_val_inf (a ⊔ c) b
  rw [show (a ⊔ c) ⊓ b = c ⊓ b by order, show a ⊔ c ⊔ b = a ⊔ b by order] at modular
  simp only [dist_eq_val_add_sub]
  linarith [val_sup_add_val_inf a c, val_sup_add_val_inf a b]

/-- If `a ⊓ b ≤ c`, the defect in the triangle inequality does not fall when `a` falls to `a'`. The
reason is that it changes by twice the dimension of `a ⊓ c` less that of `a ⊓ b`, both modulo
`a'`. -/
theorem dist_add_dist_sub_le {a' : L} (le : a' ≤ a) (h : a ⊓ b ≤ c) :
    dist a c + dist c b - dist a b ≤ dist a' c + dist c b - dist a' b := by
  have change : relVal (a ⊓ b) a' ≤ relVal (a ⊓ c) a' := relVal_mono (le_inf inf_le_left h) le_rfl
  simp only [dist_eq_val_add_sub, relVal, inf_right_comm a _ a', inf_of_le_right le] at change ⊢
  linarith

/-- The dimension of `a` modulo `b` is the distance from `a ⊓ b` to `a`. -/
theorem relVal_eq_dist (a b : L) : relVal a b = dist (a ⊓ b) a := (dist_of_le inf_le_left).symm

/-- The distance of `a` and `b` is the dimension of `a` modulo `b` plus that of `b` modulo `a`. -/
theorem dist_eq_relVal_add_relVal (a b : L) : dist a b = relVal a b + relVal b a := by
  rw [dist_eq_val_add_sub, relVal, relVal, inf_comm b a]
  ring

/-- **Birkhoff's contraction inequality.** When `a` is replaced by `b` and `a'` by `b'`, the
distances by which the join and the meet move add up to at most `dist a b + dist a' b'`. -/
instance (priority := 100) : IsSortingLattice L 1 where
  sort a b a' b' := by
    simp only [pow_one, dist_eq_relVal_add_relVal]
    linarith [relVal_inf_add_relVal_sup_le a b a' b', relVal_inf_add_relVal_sup_le b a b' a']

/-- The dimensions of two elements differ by at most their distance. -/
theorem lipschitzWith_val : LipschitzWith 1 (val : L → ℝ) := .of_le_add fun a b => by
  linarith [val_sub_val a b, dist_eq_relVal_add_relVal a b, relVal_nonneg b a]

/-- The meet with a fixed element does not increase distances. -/
theorem lipschitzWith_inf (u : L) : LipschitzWith 1 (u ⊓ ·) :=
  .mk_one fun a b => by simpa using dist_inf_le u u a b

@[fun_prop] theorem continuous_val : Continuous (val : L → ℝ) := lipschitzWith_val.continuous

/-- A monotone map that does not increase the difference of the dimensions of `a ⊔ b` and `a ⊓ b`
does not increase the distance of `a` and `b`. -/
theorem dist_apply_le_of_val_sub_le {f : L → L'} (hf : Monotone f)
    (gap : val (f (a ⊔ b)) - val (f (a ⊓ b)) ≤ val (a ⊔ b) - val (a ⊓ b)) :
    dist (f a) (f b) ≤ dist a b := by
  grw [dist_eq, dist_eq, ← gap, val_mono (hf.le_map_sup a b), val_mono (hf.map_inf_le a b)]

/-! ### Completeness -/

/-- The order dual of a metric lattice, with the dimension `-val` and the same metric. It transfers
statements on decreasing nets to increasing ones. -/
instance : MetricLattice Lᵒᵈ where
  toMetricSpace := inferInstance
  val (a : L) := -val a
  val_sup_add_val_inf (a b : L) := by
    change -val (a ⊓ b) + -val (a ⊔ b) = -val a + -val b
    linarith [val_sup_add_val_inf a b]
  dist_eq (a b : L) := (dist_eq a b).trans (neg_sub_neg _ _).symm

variable [CompleteSpace L]

instance : CompleteSpace Lᵒᵈ := ‹CompleteSpace L›

section Net

variable {ι : Type*} [Nonempty ι] [Preorder ι] [IsDirectedOrder ι] {u : ι → L} {C : ℝ}

/-- If the metric is complete, a decreasing net whose dimensions are bounded below converges. -/
theorem exists_tendsto_of_antitone (anti : Antitone u) (le : ∀ i, C ≤ val (u i)) :
    ∃ b, Tendsto u atTop (𝓝 b) := by
  -- Take a term whose dimension is nearly least. All later terms are near it.
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun η pos => ?_⟩)
  obtain ⟨n, almost_inf⟩ : ∃ n, val (u n) < (⨅ i, val (u i)) + η / 2 :=
    exists_lt_of_ciInf_lt (by linarith)
  have near : ∀ᶠ j in atTop, dist (u j) (u n) < η / 2 := (eventually_ge_atTop n).mono fun j ge => by
    linarith [dist_of_le (anti ge), ciInf_le ⟨C, forall_mem_range.2 le⟩ j]
  exact ⟨Metric.ball (u n) (η / 2), near, fun _ h _ h' =>
    Metric.ball_half_subset _ (Metric.mem_ball_comm.1 h') h⟩

/-- If the metric is complete, an increasing net whose dimensions are bounded above converges. -/
theorem exists_tendsto_of_monotone (mono : Monotone u) (le : ∀ i, val (u i) ≤ C) :
    ∃ b, Tendsto u atTop (𝓝 b) :=
  exists_tendsto_of_antitone (L := Lᵒᵈ) mono fun i => neg_le_neg (le i)

end Net

/-- If the metric is complete, an increasing net converges to its supremum. -/
instance (priority := 100) : SupConvergenceClass L where
  tendsto_coe_atTop_isLUB a s ha := by
    obtain trivial | directed := eq_or_neBot (atTop : Filter s)
    · simp [trivial]
    obtain ⟨_, _⟩ := atTop_neBot_iff.1 directed
    obtain ⟨b, hb⟩ := exists_tendsto_of_monotone (Subtype.mono_coe (· ∈ s))
      fun x => val_mono (ha.1 x.2)
    rwa [ha.unique (by simpa using isLUB_of_tendsto_atTop (Subtype.mono_coe (· ∈ s)) hb)]

/-- If the metric is complete, a decreasing net converges to its infimum. -/
instance (priority := 100) : InfConvergenceClass L :=
  ⟨SupConvergenceClass.tendsto_coe_atTop_isLUB (α := Lᵒᵈ)⟩

/-- In a bounded metric lattice whose metric is complete, every set has a supremum. -/
theorem exists_isLUB [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  -- The supremum is the limit of the increasing net of finite joins.
  have mono : Monotone fun F : Finset s => F.sup Subtype.val := fun _ _ => Finset.sup_mono
  obtain ⟨b, limit⟩ := exists_tendsto_of_monotone mono fun _ => val_mono le_top
  exact ⟨b, fun a ha => by simpa using mono.ge_of_tendsto limit {⟨a, ha⟩},
    fun c upper => le_of_tendsto' limit fun F => Finset.sup_le fun a _ => upper a.2⟩

end MetricLattice

/-! ### Complete metric lattices -/

namespace CompleteMetricLattice

open MetricLattice

/-- A complete metric lattice is a complete lattice. -/
noncomputable instance (priority := 100) {L : Type*} [i : CompleteMetricLattice L] :
    CompleteLattice L where
  __ := i
  sSup s := (exists_isLUB s).choose
  sInf s := (exists_isLUB (lowerBounds s)).choose
  isLUB_sSup s := (exists_isLUB s).choose_spec
  isGLB_sInf s := isLUB_lowerBounds.1 (exists_isLUB (lowerBounds s)).choose_spec

variable {L : Type*} [CompleteMetricLattice L]

/-- In a complete metric lattice the dimension is nonnegative. -/
theorem val_nonneg (a : L) : 0 ≤ val a :=
  val_bot.symm.trans_le (val_mono bot_le)

/-- The dimension of an element is at most that of the whole space. -/
theorem val_le_val_top (a : L) : val a ≤ val (⊤ : L) :=
  val_mono le_top

/-- An element of dimension at most zero is `⊥`. -/
theorem eq_bot_of_val_nonpos {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (eq_of_le_of_val_le bot_le (by rwa [val_bot])).symm

/-- An element whose dimension is at least that of the whole space is `⊤`. -/
theorem eq_top_of_val_top_le {a : L} (h : val (⊤ : L) ≤ val a) : a = ⊤ :=
  eq_of_le_of_val_le le_top h

/-- In a complete metric lattice the dimension is subadditive on joins. -/
theorem val_sup_le (a b : L) : val (a ⊔ b) ≤ val a + val b := by
  linarith [val_sup_add_val_inf a b, val_nonneg (a ⊓ b)]

/-- The dimension of a finite join is at most the sum of the dimensions. -/
theorem val_finset_sup_le_sum {ι : Type*} (s : Finset ι) (a : ι → L) :
    val (s.sup a) ≤ ∑ i ∈ s, val (a i) :=
  s.apply_sup_le_sum val_bot (val_sup_le ..)

/-- Joining `c` to `b` lowers the dimension modulo `b` by at most the dimension of `c`. -/
theorem relVal_le_relVal_sup_add_val (a b c : L) : relVal a b ≤ relVal a (c ⊔ b) + val c := by
  have le : relVal c b ≤ val c := sub_le_self _ (val_nonneg _)
  grw [relVal_triangle a (c ⊔ b), relVal_le_of_le_sup le_rfl, le]

/-- The elements below `S` form a complete metric lattice, like the subspaces of a subspace. -/
noncomputable instance (S : L) : CompleteMetricLattice (Iic S) where
  val a := val a.1
  val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
  dist_eq a b := dist_eq a.1 b.1
  val_bot := val_bot
  toCompleteSpace := isClosed_Iic.completeSpace_coe

end CompleteMetricLattice

/-! ### Maps of complete metric lattices -/

section Hom

open MetricLattice CompleteMetricLattice

variable {L L' : Type*} [CompleteMetricLattice L] [CompleteMetricLattice L']

variable (L L') in
/-- A monotone map of complete metric lattices that preserves the dimension and `⊤`. Despite the
name it need not preserve joins or meets. The extension of scalars of subspaces preserves them. The
reduction `S ↦ (S ∩ ℤⁿ) mod p` of subspaces of `ℚⁿ` does not: the lines through `(1, 0)` and
`(1, p)` meet in `0`, but have the same reduction. -/
structure MetricLatticeHom extends BoundedOrderHom L L' where
  /-- The map preserves the dimension. -/
  val_map : ∀ a, val (toFun a) = val a
  -- The least element is the only one of dimension zero, so it is preserved.
  map_bot' := eq_bot_of_val_nonpos ((val_map ⊥).trans val_bot).le

instance : CoeFun (MetricLatticeHom L L') fun _ => L → L' := ⟨fun f => f.toFun⟩

/-- A monotone map that preserves the dimension does not increase distances. -/
theorem MetricLatticeHom.lipschitzWith (f : MetricLatticeHom L L') : LipschitzWith 1 (f : L → L') :=
  .mk_one fun _ _ => dist_apply_le_of_val_sub_le f.monotone' (by rw [f.val_map, f.val_map])

@[fun_prop]
theorem MetricLatticeHom.continuous (f : MetricLatticeHom L L') : Continuous (f : L → L') :=
  f.lipschitzWith.continuous

end Hom
