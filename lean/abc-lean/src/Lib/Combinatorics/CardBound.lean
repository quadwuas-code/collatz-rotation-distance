import Mathlib

/-!
# Bounds on the size of finite sets

This file collects elementary counting lemmas that are used throughout the development. The
predicate `Set.CardLE s x` says that the set `s` is finite and has at most `x` elements, for a real
number `x`. Such bounds add under unions and multiply under products, covers and fibrations
(`CardLE.union`, `CardLE.pi`, `CardLE.of_cover`, `CardLE.of_fibers`). A set that injects into the
bounded integer vectors is small (`InjOn.exists_finset_card_le_of_abs_le`).

There are two further counts. The integer points of a triangle are counted row by row
(`Int.abs_ncard_triangle_sub_le`). The real numbers of bounded logarithm fall into a bounded number
of classes of small relative diameter (`Real.exists_classes_mul_abs_sub_le`). The file ends with
three forms of the pigeonhole principle.
-/

namespace Set

variable {α β : Type*} {s t : Set α} {x y : ℝ}

/-- The set `s` is finite and has at most `x` elements. The bound `x` is a real number, so that it
can be combined with analytic estimates. -/
def CardLE (s : Set α) (x : ℝ) : Prop := s.Finite ∧ (s.ncard : ℝ) ≤ x

theorem cardLE_natCast_iff {n : ℕ} : s.CardLE n ↔ s.encard ≤ n := by
  rw [CardLE, Nat.cast_le, encard_le_coe_iff_finite_ncard_le]

/-- A bound passes to subsets and may be increased. -/
theorem CardLE.mono (h : t.CardLE x) (hst : s ⊆ t) (hxy : x ≤ y) : s.CardLE y :=
  ⟨h.1.subset hst, by grw [ncard_le_ncard hst h.1, h.2, hxy]⟩

/-- A union of sets with at most `x` and `y` elements has at most `x + y` elements. -/
theorem CardLE.union (hs : s.CardLE x) (ht : t.CardLE y) : (s ∪ t).CardLE (x + y) :=
  ⟨hs.1.union ht.1, by grw [ncard_union_le, Nat.cast_add, hs.2, ht.2]⟩

/-- A finite union of sets with at most `x i` elements has at most `∑ x i` elements. -/
theorem CardLE.biUnion {ι : Type*} (I : Finset ι) {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i ∈ I, (s i).CardLE (x i)) : (⋃ i ∈ I, s i).CardLE (∑ i ∈ I, x i) := by
  refine ⟨I.finite_toSet.biUnion fun i hi ↦ (h i hi).1, ?_⟩
  grw [I.set_ncard_biUnion_le, Nat.cast_sum]
  exact Finset.sum_le_sum fun i hi ↦ (h i hi).2

/-- An image of a set with at most `x` elements has at most `x` elements. -/
theorem CardLE.image (h : s.CardLE x) (f : α → β) : (f '' s).CardLE x :=
  ⟨h.1.image f, by grw [ncard_image_le h.1, h.2]⟩

/-- A set that injects into a set with at most `x` elements has at most `x` elements. -/
theorem CardLE.of_injOn {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (inj : InjOn f s) : s.CardLE x :=
  ⟨h.1.of_injOn maps inj, by grw [ncard_le_ncard_of_injOn f maps inj h.1, h.2]⟩

/-- A set covered by at most `x` sets with at most `y` elements each has at most `x * y`
elements. -/
theorem CardLE.of_cover {t : Set β} (h : t.CardLE x) {S : β → Set α} (hy : 0 ≤ y)
    (hS : ∀ b ∈ t, (S b).CardLE y) (cover : ∀ a ∈ s, ∃ b ∈ t, a ∈ S b) : s.CardLE (x * y) := by
  obtain ⟨T, rfl⟩ := h.1.exists_finset_coe
  exact (CardLE.biUnion T hS).mono (by simpa [subset_def]) (by grw [← h.2]; simp)

/-- If `s` maps to a set with at most `x` elements and each fibre has at most `y` elements, then `s`
has at most `x * y` elements. -/
theorem CardLE.of_fibers {t : Set β} (h : t.CardLE x) {f : α → β} (maps : MapsTo f s t)
    (hy : 0 ≤ y) (fiber : ∀ b ∈ t, {a ∈ s | f a = b}.CardLE y) : s.CardLE (x * y) :=
  h.of_cover hy fiber fun _ ha ↦ ⟨_, maps ha, ha, rfl⟩

/-- A finite product of sets with at most `x i` elements has at most `∏ x i` elements. -/
theorem CardLE.pi {ι : Type*} [Fintype ι] {s : ι → Set α} {x : ι → ℝ}
    (h : ∀ i, (s i).CardLE (x i)) : (univ.pi s).CardLE (∏ i, x i) := by
  refine ⟨Finite.pi fun i ↦ (h i).1, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.Set.univPi s), Nat.card_pi, Nat.cast_prod]
  gcongr with i
  exact (h i).2

/-- **Representatives.** If `f` maps `s` into a finite set `T`, then a subset of `s` with at most as
many elements as `T` contains a point of each fibre of `f` on `s`. -/
theorem MapsTo.exists_finset_representatives {f : α → β} {T : Finset β} (maps : MapsTo f s T) :
    ∃ S : Finset α, ↑S ⊆ s ∧ S.card ≤ T.card ∧ ∀ a ∈ s, ∃ b ∈ S, f b = f a := by
  obtain ⟨S, subset, bijective⟩ := s.exists_subset_bijOn f
  lift S to Finset α using T.finite_toSet.of_injOn (maps.mono_left subset) bijective.injOn
  exact ⟨S, subset, Finset.card_le_card_of_injOn f (maps.mono_left subset) bijective.injOn,
    fun a ha ↦ bijective.surjOn ⟨a, ha, rfl⟩⟩

/-- A finite nonempty set with at most `n` elements can be listed, with repetitions, in length
`n`. -/
theorem Finite.exists_range_eq (finite : s.Finite) (nonempty : s.Nonempty) {n : ℕ}
    (le : s.ncard ≤ n) : ∃ t : Fin n → α, range t = s := by
  have := finite.fintype
  obtain ⟨t, onto⟩ : ∃ t : Fin n → s, t.Surjective := Function.exists_surjective_iff.2
    ⟨⟨fun _ ↦ nonempty.to_subtype.some⟩, Function.Embedding.nonempty_of_card_le (by simpa)⟩
  exact ⟨(↑) ∘ t, by simp [onto.range_comp]⟩

/-! ### Integer points -/

/-- **Counting by bounded integer vectors.** If a set `s` injects into the integer vectors with `n`
entries, each at most `B` in absolute value, then it is a finite set with at most `(2 B + 1) ^ n`
elements. -/
theorem InjOn.exists_finset_card_le_of_abs_le {ι : Type*} [Fintype ι] {v : α → ι → ℤ} {B : ℕ}
    (inj : InjOn v s) (le : ∀ a ∈ s, ∀ i, |v a i| ≤ B) :
    ∃ S : Finset α, S = s ∧ S.card ≤ (2 * B + 1) ^ Fintype.card ι := by
  classical
  have box : MapsTo v s (Finset.Icc (-B : ι → ℤ) B) := by
    simpa [MapsTo, abs_le, Pi.le_def, forall_and] using le
  lift s to Finset α using (Finset.finite_toSet _).of_injOn box inj
  refine ⟨s, rfl, (Finset.card_le_card_of_injOn v box inj).trans_eq ?_⟩
  simp [Pi.card_Icc, show (B + 1 + B : ℤ).toNat = 2 * B + 1 by omega]

/-- The number of integers in a real interval differs from its length by at most one. -/
theorem _root_.Int.abs_card_Icc_ceil_floor_sub_le {a b : ℝ} (hab : a ≤ b) :
    |((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) - (b - a)| ≤ 1 := by
  have ceil_le : ⌈a⌉ ≤ ⌊b⌋ + 1 := (Int.ceil_mono hab).trans (Int.ceil_le_floor_add_one b)
  have card_eq : ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) = ⌊b⌋ + 1 - ⌈a⌉ :=
    mod_cast Int.card_Icc_of_le _ _ ceil_le
  rw [card_eq, abs_le]
  constructor
  · linarith [Int.lt_floor_add_one b, Int.ceil_lt_add_one a]
  · linarith [Int.floor_le b, Int.le_ceil a]

/-- The triangle `0 ≤ y`, `β y ≤ x`, `x + r y ≤ (β + r) n` meets `n + 1` rows of integer points, in
segments of total length `(β + r) n (n + 1) / 2`. The number of its integer points differs from this
length by at most one for each row. -/
theorem _root_.Int.abs_ncard_triangle_sub_le {β r : ℝ} (pos : 0 < β + r) (n : ℕ) :
    |{(u, v) : ℤ × ℤ | (0 ≤ v ∧ β * v ≤ u) ∧ u + r * v ≤ (β + r) * n}.ncard -
      (β + r) / 2 * n * (n + 1)| ≤ n + 1 := by
  -- The row `v`, for `v = 0, …, n`, has the length `(β + r) (n - v)`. Add up the errors of the
  -- rows.
  let row (v : ℕ) : Finset ℤ := Finset.Icc ⌈β * v⌉ ⌊(β + r) * n - r * v⌋
  have error (v) (hv : v ∈ Finset.range (n + 1)) : |(row v).card - (β + r) * (n - v)| ≤ 1 := by
    have v_le : (v : ℝ) ≤ n := mod_cast Finset.mem_range_succ_iff.1 hv
    convert Int.abs_card_Icc_ceil_floor_sub_le (a := β * v) (b := (β + r) * n - r * v)
      (by nlinarith) using 3
    ring
  have lengths : ∑ v ∈ Finset.range (n + 1), (β + r) * (n - v) = (β + r) / 2 * n * (n + 1) := by
    -- The sum telescopes.
    convert Finset.sum_range_sub' (fun v : ℕ ↦ (β + r) / 2 * (n - v) * (n + 1 - v)) (n + 1)
      using 2 <;> push_cast <;> ring
  have count : |((Finset.range (n + 1)).sigma row).card - (β + r) / 2 * n * (n + 1)| ≤ n + 1 := by
    grw [Finset.card_sigma, Nat.cast_sum, ← lengths, ← Finset.sum_sub_distrib,
      Finset.abs_sum_le_sum_abs, Finset.sum_le_sum error]
    simp
  -- The rows make up the triangle.
  convert count using 4
  rw [← ncard_coe_finset, eq_comm]
  refine ncard_congr (fun x _ ↦ (x.2, x.1)) ?maps (by grind) ?onto
  case maps => simp [row, Int.ceil_le, Int.le_floor, le_sub_iff_add_le]
  case onto =>
    rintro ⟨u, v⟩ ⟨⟨v_nonneg, left⟩, right⟩
    lift v to ℕ using v_nonneg
    have v_le : (v : ℤ) ≤ (n : ℝ) := by nlinarith
    exact ⟨⟨v, u⟩, by simp_all [row, Int.ceil_le, Int.le_floor, le_sub_iff_add_le], rfl⟩

end Set

/-- Real numbers of bounded logarithm can be divided into few sets of nearly equal numbers. Let
`L ≥ 1` be the bound for the logarithm and `1 / P ≤ 1` the relative error allowed. There is a map
`f`, whose fibres are these sets, that takes at most `18 L P` values on the `r` with
`|log |r|| ≤ L`, and such that `f r = f s` implies `P |r - s| ≤ |r|`. The number `0` is among these
`r`, as `log 0 = 0`. -/
theorem Real.exists_classes_mul_abs_sub_le {P L : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) :
    ∃ f : ℝ → SignType × ℤ, (f '' {r | |log r| ≤ L}).CardLE (18 * L * P) ∧
      ∀ r s, f r = f s → P * |r - s| ≤ |r| := by
  -- The class of `r` is given by its sign and the integer part of `2 P log |r|`.
  refine ⟨fun r ↦ (SignType.sign r, ⌊2 * P * log r⌋), ?few, fun r s same ↦ ?close⟩
  case few =>
    let x := 2 * P * L
    have large : 2 ≤ x := by nlinarith
    let box : Finset (SignType × ℤ) := .univ ×ˢ .Icc ⌊-x⌋ ⌊x⌋
    have card_eq : (box.card : ℤ) = 3 * (⌊x⌋ + 1 - ⌊-x⌋) := by
      rw [Finset.card_product, Nat.cast_mul,
        Int.card_Icc_of_le _ _ (Int.le_add_one (Int.floor_mono (by linarith)))]
      rfl
    refine Set.CardLE.mono ⟨box.finite_toSet, le_rfl⟩ (Set.image_subset_iff.2 fun r hr ↦ ?_) ?_
    · have le : |2 * P * log r| ≤ x := by grw [abs_mul, abs_of_pos (by positivity), hr.out]
      simpa [box] using ⟨Int.floor_mono (neg_le_of_abs_le le), Int.floor_mono (le_of_abs_le le)⟩
    · rify at card_eq
      rw [Set.ncard_coe_finset, card_eq]
      linarith [Int.floor_le x, Int.lt_floor_add_one (-x)]
  case close =>
    -- We have `s = r exp t`, where `2 P |t| < 1`.
    obtain ⟨sign_eq, floor_eq⟩ := Prod.mk.inj same
    let t := log s - log r
    have close : 2 * P * |t| < 1 := by
      simpa [← mul_sub, abs_mul, abs_of_pos (one_pos.trans_le hP)] using
        Int.abs_sub_lt_one_of_floor_eq_floor floor_eq.symm
    have polar (x : ℝ) : SignType.sign x * exp (log x) = x := by
      obtain rfl | ne := eq_or_ne x 0 <;> simp [*, exp_log_eq_abs]
    have s_eq := calc s = SignType.sign r * exp (log r + t) := by simp [t, sign_eq, polar]
      _ = r * exp t := by rw [exp_add, ← mul_assoc, polar]
    calc P * |r - s| = P * |exp t - 1| * |r| := by
          rw [s_eq, abs_sub_comm, ← mul_sub_one, abs_mul]
          ring
      _ ≤ P * (2 * |t|) * |r| := by grw [abs_exp_sub_one_le (by nlinarith [abs_nonneg t])]
      _ ≤ |r| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)

/-! ### The pigeonhole principle -/

/-- In characteristic zero, one of the numbers `0, …, |B|` lies outside the finite set `B`. -/
theorem Set.Finite.exists_natCast_notMem {R : Type*} [AddMonoidWithOne R] [CharZero R] {B : Set R}
    (hB : B.Finite) : ∃ n ≤ B.ncard, (n : R) ∉ B := by
  by_contra! mem
  exact Nat.not_succ_le_self _ <| Set.le_ncard_of_inj_on_range Nat.cast
    (fun n hn ↦ mem n (Nat.le_of_lt_succ hn)) (fun _ _ _ _ eq ↦ Nat.cast_injective eq) hB

/-- Given a monotone sequence `u` and `n` points, at one of the steps `j ≤ n` no point is passed:
those below `u (j + 1)` are below `u j`. In a linear order the interval `(u j, u (j + 1)]` contains
none of the points. -/
theorem Monotone.exists_gap {ι α : Type*} [Fintype ι] [Preorder α] {u : ℕ → α} (mono : Monotone u)
    (a : ι → α) : ∃ j ≤ Fintype.card ι, ∀ i, a i ≤ u (j + 1) → a i ≤ u j := by
  -- Otherwise choose a point `f j` that is passed at step `j`. No point is passed twice.
  by_contra! crowded
  choose f new old using fun j : Fin (Fintype.card ι + 1) ↦ crowded j j.is_le
  have injective : f.Injective :=
    .of_lt_imp_ne fun j k lt eq ↦ old k (by grw [← eq, new j, mono lt])
  simpa using Fintype.card_le_of_injective f injective

/-- **Thue's lemma.** Let `f` be a homomorphism from a lattice of rank `d > 0` to a finite group
with at most `t ^ d` elements, where `t ≥ 0`. Its kernel has a nonzero member whose coordinates in a
given basis are at most `t` in absolute value. -/
theorem Module.Basis.exists_map_eq_zero_abs_repr_le {κ M G : Type*} [Fintype κ] [Nonempty κ]
    [AddCommGroup M] [AddGroup G] [Finite G] (b : Basis κ ℤ M) (f : M →+ G) {t : ℝ} (nonneg : 0 ≤ t)
    (le : Nat.card G ≤ t ^ Fintype.card κ) : ∃ a ≠ 0, f a = 0 ∧ ∀ k, |(b.repr a k : ℝ)| ≤ t := by
  -- Two points with coordinates in `[0, t]` have the same image. Take their difference.
  choose point coord using fun u : κ → Fin (⌊t⌋₊ + 1) ↦ b.equivFun.surjective (u ·)
  replace coord (u k) : b.repr (point u) k = u k := congrFun (coord u) k
  have lt : Nat.card G < Nat.card (κ → Fin (⌊t⌋₊ + 1)) := by
    rify [Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := κ)]
    grw [le, ← Nat.lt_floor_add_one]
  obtain ⟨u, u', same : f (point u) = f (point u'), ne⟩ :=
    Function.not_injective_iff.1 (mt (Nat.card_le_card_of_injective (f ∘ point)) lt.not_ge)
  have close (k) : |b.repr (point u - point u') k| ≤ ⌊t⌋₊ := by grind [Finsupp.sub_apply]
  refine ⟨point u - point u', ?_, by simp [same],
    fun k ↦ (Nat.floor_le nonneg).trans' (mod_cast close k)⟩
  simpa [sub_eq_zero, b.ext_elem_iff, coord, Fin.val_inj, funext_iff] using ne
