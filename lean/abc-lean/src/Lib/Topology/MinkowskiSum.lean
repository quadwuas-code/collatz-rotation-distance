import Lib.Combinatorics.CardBound

/-!
# Minkowski sums of compact sets

This file provides the algebra and topology of compact sets that are needed to study additive
functions of convex bodies. The nonempty compact subsets of a real topological vector space `E`,
with the Vietoris topology (that of the Hausdorff distance if `E` is normed), form a commutative
topological monoid under the Minkowski sum `S + T = {x + y | x ∈ S, y ∈ T}`. The real numbers act on
it continuously by dilation.

A closed property that is true of points and stable under unions is true of all these sets, as the
finite sets are dense (`induction_of_isClosed`). If `E` is Hausdorff and `R ∪ B` is convex, then
`R + B ⊆ (R ∪ B) + (R ∩ B)` (`exists_add_le_sup_add`). In finite dimension an arbitrarily small cap
can be cut off a compact convex set `S` so as to leave a convex set that contains a given compact
`D ⊆ S` with a smaller convex hull (`exists_small_cap`; the proof cuts at an extreme point), and a
nonnegative function that is monotone and convex for Minkowski means is continuous
(`continuous_of_convexOn`). The results are used in the folder `New.Model`, for functions of compact
subsets of the plane.

Reference: Schneider, Convex Bodies: the Brunn–Minkowski Theory, 2014.
-/

open Pointwise Filter Topology Metric

/-- In finite dimension the convex hull of a compact set is compact. -/
protected theorem IsCompact.convexHull {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  -- The hull of `dim E + 1` points is an image of the standard simplex. So the union of these hulls
  -- over the points of `K` is compact.
  let ι := Fin (Module.finrank ℝ E + 1)
  let simplex : Set (ι → ℝ) := convexHull ℝ (.range (Pi.single · 1))
  have hull (z : ι → E) : (fun w => ∑ i, w i • z i) '' simplex = convexHull ℝ (.range z) := by
    simpa [← Set.range_comp'] using!
      (Fintype.linearCombination ℝ z).image_convexHull (.range (Pi.single · 1))
  have compact : IsCompact (⋃ z ∈ Set.univ.pi fun _ : ι => K, convexHull ℝ (.range z)) := by
    simp only [← hull, Set.iUnion_image_right, ← Set.image_prod]
    exact (((Set.finite_range _).isCompact_convexHull ℝ).prod
      (isCompact_univ_pi fun _ => hK)).image (by fun_prop)
  -- By Carathéodory's theorem it is the whole hull.
  convert compact
  refine subset_antisymm (fun x hx => ?_)
    (by simp +contextual [convexHull_mono, Set.range_subset_iff])
  obtain ⟨t, independent, subset, mem⟩ : ∃ t : Finset E, AffineIndependent ℝ ((↑) : t → E) ∧
      ↑t ⊆ K ∧ x ∈ convexHull ℝ ↑t := by simpa using convexHull_eq_union.le hx
  have few : (t : Set E).ncard ≤ Module.finrank ℝ E + 1 := by
    grw [Set.ncard_coe_finset, ← Fintype.card_coe, independent.card_le_finrank_succ,
      Submodule.finrank_le]
  -- List the points of `t`, with repetitions.
  obtain ⟨z, eq⟩ := t.finite_toSet.exists_range_eq (convexHull_nonempty_iff.1 ⟨x, mem⟩) few
  exact Set.mem_iUnion₂.2 ⟨z, fun i _ => subset (eq.le ⟨i, rfl⟩), by rwa [eq]⟩

namespace TopologicalSpace.NonemptyCompacts

section Union

variable {E : Type*} [TopologicalSpace E]

/-- A point is added to a compact set, so that `{a, b, c}` denotes a compact set. -/
instance : Insert E (NonemptyCompacts E) := ⟨({·} ⊔ ·)⟩

@[simp, norm_cast] theorem coe_insert (p : E) (S : NonemptyCompacts E) :
    (↑(insert p S) : Set E) = insert p ↑S := rfl

@[simp] theorem mem_sup {p : E} {S T : NonemptyCompacts E} : p ∈ S ⊔ T ↔ p ∈ S ∨ p ∈ T := .rfl

@[simp] theorem mem_insert {p q : E} {S : NonemptyCompacts E} : p ∈ insert q S ↔ p = q ∨ p ∈ S :=
  .rfl

/-- A property of nonempty compact sets is true of all of them if it defines a closed set, is true
of all singletons, and passes from two sets to their union. -/
theorem induction_of_isClosed {p : NonemptyCompacts E → Prop} (closed : IsClosed {S | p S})
    (point : ∀ x, p {x}) (union : ∀ S, p S → ∀ T, p T → p (S ⊔ T)) (S) : p S := by
  -- Finite sets are dense, and they are unions of points.
  refine dense_setOfPred_finite.induction (fun S finite => ?_) closed S
  have points : S = finite.toFinset.sup' (by simpa using S.nonempty) ({·}) :=
    le_antisymm (fun x hx => singleton_le_iff.1 (Finset.le_sup' _ (by simpa))) (by simp)
  exact points ▸ Finset.sup'_induction _ _ union fun x _ => point x

instance [T1Space E] : CompactIccSpace (NonemptyCompacts E) :=
  ⟨fun {_ S} => (isCompact_subsets_of_isCompact S.isCompact).inter_left isClosed_Ici⟩

end Union

section Algebra

variable {E : Type*} [AddCommGroup E] [TopologicalSpace E]

instance : Zero (NonemptyCompacts E) := ⟨{0}⟩

@[simp] theorem mem_zero {p : E} : p ∈ (0 : NonemptyCompacts E) ↔ p = 0 := .rfl

variable [ContinuousAdd E]

instance : Add (NonemptyCompacts E) :=
  ⟨fun S T => ⟨⟨S + T, S.isCompact.add T.isCompact⟩, S.nonempty.add T.nonempty⟩⟩

@[simp, norm_cast] theorem coe_add (S T : NonemptyCompacts E) : (↑(S + T) : Set E) = ↑S + ↑T := rfl

theorem add_sup (S T U : NonemptyCompacts E) : S + (T ⊔ U) = (S + T) ⊔ (S + U) :=
  SetLike.coe_injective Set.add_union

instance : AddCommMonoid (NonemptyCompacts E) where
  add_assoc _ _ _ := SetLike.coe_injective (add_assoc ..)
  zero_add _ := SetLike.coe_injective (zero_add ..)
  add_zero _ := SetLike.coe_injective (add_zero ..)
  add_comm _ _ := SetLike.coe_injective (add_comm ..)
  nsmul := nsmulRec

/-- The set `{q} + S` is the translate of `S` by `q`. -/
@[simp] theorem mem_singleton_add {S : NonemptyCompacts E} {p q : E} : p ∈ {q} + S ↔ p - q ∈ S :=
  show p ∈ ({q} : Set E) + (S : Set E) ↔ _ by simp [neg_add_eq_sub]

variable [Module ℝ E] [ContinuousSMul ℝ E]

instance : DistribMulAction ℝ (NonemptyCompacts E) where
  smul t S := ⟨⟨t • S, S.isCompact.smul t⟩, S.nonempty.smul_set⟩
  one_smul _ := SetLike.coe_injective (one_smul ..)
  mul_smul _ _ _ := SetLike.coe_injective (mul_smul ..)
  smul_zero _ := SetLike.coe_injective (smul_zero ..)
  smul_add _ _ _ := SetLike.coe_injective (smul_add ..)

instance : SMulWithZero ℝ (NonemptyCompacts E) where
  zero_smul S := SetLike.coe_injective (Set.zero_smul_set S.nonempty)

instance : ContinuousAdd (NonemptyCompacts E) where
  continuous_add := (continuous_add.nonemptyCompacts_map.comp continuous_prod).congr fun _ =>
    SetLike.coe_injective (Set.add_image_prod ..)

instance : ContinuousSMul ℝ (NonemptyCompacts E) where
  continuous_smul := continuous_snd.nonemptyCompacts_map' (g := fun p x => p.1 • x) (by fun_prop)

@[simp, norm_cast] theorem coe_smul (t : ℝ) (S : NonemptyCompacts E) :
    (↑(t • S) : Set E) = t • ↑S := rfl

instance : IsOrderedAddMonoid (NonemptyCompacts E) where
  add_le_add_left _ _ le _ := Set.add_subset_add_right le

/-- For all real `a` and `b`, the dilate `(a + b) S` is contained in the Minkowski sum `a S + b
S`. -/
theorem add_smul_le (a b : ℝ) (S : NonemptyCompacts E) : (a + b) • S ≤ a • S + b • S :=
  Set.add_smul_subset ..

/-- The set `a S + b T` consists of the points `a x + b y` with `x ∈ S` and `y ∈ T`. -/
theorem mem_smul_add_smul {S T : NonemptyCompacts E} {a b : ℝ} {p : E} :
    p ∈ a • S + b • T ↔ ∃ x ∈ S, ∃ y ∈ T, a • x + b • y = p :=
  show p ∈ a • (S : Set E) + b • (T : Set E) ↔ _ by simp [Set.mem_add, Set.mem_smul_set]

variable [T2Space E]

/-- For Hausdorff `E`, the convex sets form a closed subset of the space of nonempty compact
sets. -/
theorem isClosed_setOf_convex : IsClosed {S : NonemptyCompacts E | Convex ℝ (S : Set E)} := by
  have closed (a b : ℝ) : IsClosed {S : NonemptyCompacts E | a • S + b • S ≤ S} :=
    isClosed_le (by fun_prop) continuous_id
  simp only [convex_iff_pointwise_add_subset, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact closed ..

/-- If `E` is Hausdorff and `R ∪ B` is convex, then there is a nonempty compact set `I ⊆ R ∩ B` with
`R + B ⊆ (R ∪ B) + I`. -/
theorem exists_add_le_sup_add {R B : NonemptyCompacts E} (convex : Convex ℝ (R ∪ B : Set E)) :
    ∃ I ≤ R, I ≤ B ∧ R + B ≤ R ⊔ B + I := by
  -- The segment from `r ∈ R` to `b ∈ B` is connected, so it has a point `i` in both sets.
  have meet {r b} (hr : r ∈ R) (hb : b ∈ B) : (segment ℝ r b ∩ (R ∩ B)).Nonempty :=
    isPreconnected_closed_iff.1 (convex_segment r b).isPreconnected _ _ R.isCompact.isClosed
      B.isCompact.isClosed (convex.segment_subset (.inl hr) (.inr hb))
      ⟨r, left_mem_segment .., hr⟩ ⟨b, right_mem_segment .., hb⟩
  refine ⟨⟨⟨_, R.isCompact.inter B.isCompact⟩,
    (meet R.nonempty.some_mem B.nonempty.some_mem).right⟩,
    Set.inter_subset_left, Set.inter_subset_right, ?_⟩
  -- The mirror image `r + b - i` lies on the segment too.
  rintro _ ⟨r, hr, b, hb, rfl⟩
  obtain ⟨_, ⟨s, t, hs, ht, sum, rfl⟩, both⟩ := meet hr hb
  have mirror : s • b + t • r ∈ R ⊔ B := convex (.inr hb) (.inl hr) hs ht sum
  exact ⟨_, mirror, _, both, by linear_combination (norm := module) sum • (r + b)⟩

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Monotone convex functions are continuous.** Let `f ≥ 0` be a function of families `k` of
nonempty compact sets in a finite-dimensional normed space, and `J` a finite set of indices. Let
`f k ≤ f k'` whenever `k q ⊆ k' q` for all `q ∈ J`, and let `f` be convex for Minkowski means. Then
`f` is continuous. -/
theorem continuous_pi_of_convexOn {ι : Type*} {J : Set ι} (hJ : J.Finite)
    {f : (ι → NonemptyCompacts E) → ℝ} (nonneg : ∀ k, 0 ≤ f k)
    (mono : ∀ k k', (∀ q ∈ J, k q ≤ k' q) → f k ≤ f k') (convex : ConvexOn ℝ .univ f) :
    Continuous f := by
  -- Let `B` be the unit ball. A set within `r` of `T` lies in `T + r B ⊆ (1 - r) T + r (T + B)`.
  let B : NonemptyCompacts E := ⟨⟨_, isCompact_closedBall 0 1⟩, by simp⟩
  have thick {S T : NonemptyCompacts E} {r} (near : dist S T < r) : S ≤ T + r • B := fun p hp => by
    obtain ⟨q, hq, lt⟩ := exists_dist_lt_of_hausdorffDist_lt hp near (edist_ne_top S T)
    have short : p - q ∈ r • closedBall (0 : E) 1 := by
      simpa [smul_unitClosedBall_of_nonneg (dist_nonneg.trans lt.le), dist_eq_norm] using lt.le
    exact ⟨q, hq, p - q, short, add_sub_cancel q p⟩
  have mean {S T U : NonemptyCompacts E} {r} (near : dist S T < r) (le : T ≤ U) :
      S ≤ (1 - r) • T + r • (U + B) :=
    calc S ≤ (1 - r + r) • T + r • B := by simpa using thick near
      _ ≤ (1 - r) • T + r • (T + B) := by grw [add_smul_le, smul_add, add_assoc]
      _ ≤ _ := add_le_add_right (Set.smul_set_mono (add_le_add_left le B)) _
  -- So within `r < 1` of `k` two values differ by at most `r f U`, where `U = k + B + B`.
  refine continuous_iff_continuousAt.2 fun k => Metric.tendsto_nhds.2 fun ε hε => ?_
  let U (q) := k q + (1 : ℝ) • B + B
  obtain ⟨r, pos, small⟩ := exists_pos_mul_lt hε (f U + ε)
  obtain ⟨error, short⟩ : r * f U < ε ∧ r < 1 := by constructor <;> nlinarith [nonneg U]
  have close {k₁ k₂} (near : ∀ q ∈ J, dist (k₁ q) (k₂ q) < r ∧ dist (k₂ q) (k q) < 1) :
      f k₁ - f k₂ < ε := by
    have le := calc f k₁
      _ ≤ f ((1 - r) • k₂ + r • U) :=
          mono _ _ fun q hq => mean (near q hq).1 (thick (near q hq).2)
      _ ≤ (1 - r) * f k₂ + r * f U := convex.2 trivial trivial (by linarith) pos.le (by ring)
    linarith [mul_nonneg pos.le (nonneg k₂)]
  filter_upwards [hJ.eventually_all.2 fun q _ =>
    Metric.tendsto_nhds.1 (continuousAt_apply q k) r pos] with k' near
  exact abs_sub_lt_iff.2 ⟨close (by simpa), close (by grind [dist_comm])⟩

/-- In finite dimension a function `f ≥ 0` of compact sets that is monotone and convex for Minkowski
means is continuous. -/
theorem continuous_of_convexOn {f : NonemptyCompacts E → ℝ} (nonneg : ∀ S, 0 ≤ f S)
    (mono : Monotone f) (convex : ConvexOn ℝ .univ f) : Continuous f :=
  -- Read `f` as a function of families with one index.
  have families : Continuous fun k : Unit → _ => f (k ()) :=
    continuous_pi_of_convexOn Set.finite_univ (fun _ => nonneg _)
      (fun _ _ le => mono (le () trivial)) ⟨convex_univ, fun _ _ _ _ => convex.2 trivial trivial⟩
  families.comp (continuous_pi fun _ => continuous_id)

/-- **A small cap can be cut off.** In finite dimension, let the compact convex set `S` contain `D`
and not lie in the convex hull of `D`. Call `B` a *cap* if `S = R ∪ B` for a compact convex set `R`
with `D ⊆ R ⊊ S`. Then some point outside `D` is a limit of caps, for the Hausdorff distance. -/
theorem exists_small_cap {S D : NonemptyCompacts E} (outside : ¬↑S ⊆ convexHull ℝ (D : Set E))
    (convex : Convex ℝ (S : Set E)) (le : D ≤ S) :
    ∃ v ∉ D, {v} ∈ closure {B | ∃ R ∈ Set.Ico D S, Convex ℝ (R : Set E) ∧ R ⊔ B = S} := by
  -- By the Krein–Milman theorem some extreme point `v` of `S` lies outside `D`.
  obtain ⟨v, extreme, new⟩ : ∃ v ∈ Set.extremePoints ℝ (S : Set E), v ∉ D := by
    contrapose! outside
    rw [← closure_convexHull_extremePoints S.isCompact convex]
    exact closure_minimal (convexHull_mono outside) D.isCompact.convexHull.isClosed
  obtain ⟨hv, punctured⟩ := convex.mem_extremePoints_iff_convex_sdiff.1 extreme
  refine ⟨v, new, (mem_closure_iff_nhds_basis nhds_basis_closedBall).2 fun r pos => ?_⟩
  -- Let `R` be the convex hull of `D` and `S ∖ ball v r`. It misses `v`, as `S ∖ {v}` is convex.
  let K : Set E := D ∪ S \ ball v r
  have compact : IsCompact K := D.isCompact.union (S.isCompact.diff isOpen_ball)
  have holds : K ⊆ convexHull ℝ K := subset_convexHull ℝ K
  have misses : convexHull ℝ K ⊆ ↑S \ {v} := convexHull_min
    (Set.union_subset (Set.subset_sdiff_singleton le new) (by gcongr; simpa)) punctured
  have near : v ∈ ↑S ∩ closedBall v r := ⟨hv, mem_closedBall_self pos.le⟩
  let R : NonemptyCompacts E := ⟨⟨_, compact.convexHull⟩, D.nonempty.inl.mono holds⟩
  let B : NonemptyCompacts E := ⟨⟨_, S.isCompact.inter_right isClosed_closedBall⟩, _, near⟩
  have proper : R < S := misses.trans_ssubset (Set.sdiff_singleton_ssubset.2 hv)
  have cover : R ⊔ B = S := le_antisymm (sup_le proper.le Set.inter_subset_left) fun x hx =>
    (le_total r (dist x v)).imp (fun far => holds (.inr ⟨hx, far.not_gt⟩)) (⟨hx, ·⟩)
  have small : dist B {v} ≤ r :=
    hausdorffDist_le_of_mem_dist pos.le (fun x hx => ⟨v, rfl, hx.2⟩) (forall_eq.2 ⟨v, near, near.2⟩)
  exact ⟨B, ⟨R, ⟨Set.subset_union_left.trans holds, proper⟩, convex_convexHull ℝ K, cover⟩, small⟩

end TopologicalSpace.NonemptyCompacts
