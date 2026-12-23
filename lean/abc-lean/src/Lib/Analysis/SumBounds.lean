import Mathlib

/-!
# Elementary bounds for sums and products

This file collects elementary inequalities with explicit constants, for use in estimates of Gaussian
sums, theta series and Poincaré series. For finite sums it compares norms of vectors, a term with
the sum, and bounds two-sided geometric sums. From `1 + t ≤ exp t` it derives that a decaying
exponential times a power is bounded (`Real.exp_neg_mul_mul_pow_le`). For infinite series it bounds
the error of a finite partial sum (`norm_tsum_sub_sum_le`), and shows that a finite product of
absolutely convergent series may be multiplied out (`RCLike.hasSum_pi_prod`). This bounds sums over
a lattice (`Real.exists_hasSum_pi_prod_le`, `sum_inv_one_add_norm_pow_le`).
-/

open Finset

/-! ### Finite sums and exponentials -/

/-- The supremum norm is at most the sum of the norms of the coordinates. -/
theorem pi_norm_le_sum {ι E : Type*} [Fintype ι] [SeminormedAddGroup E] (x : ι → E) :
    ‖x‖ ≤ ∑ i, ‖x i‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    single_le_sum (fun j _ ↦ norm_nonneg (x j)) (mem_univ i)

/-- The square of the supremum norm of a real vector is at most the sum of the squares of its
coordinates. -/
theorem pi_norm_sq_le_dotProduct {ι : Type*} [Fintype ι] (x : ι → ℝ) : ‖x‖ ^ 2 ≤ x ⬝ᵥ x := by
  -- The square of the norm is the norm of the vector of the squares.
  grw [sq, ← CStarRing.norm_star_mul_self, pi_norm_le_sum]
  simp [dotProduct]

/-- If all terms of a sum are at least `-h`, then a term exceeds the sum by at most `h` for each of
the other terms. -/
theorem Finset.add_le_sum_add_card_mul {ι : Type*} {s : Finset ι} {t : ι → ℝ} {h : ℝ}
    (lower : ∀ b ∈ s, -h ≤ t b) {a : ι} (mem : a ∈ s) :
    t a + h ≤ ∑ b ∈ s, t b + #s * h := by
  simpa [sum_add_distrib] using
    single_le_sum (fun b hb ↦ neg_le_iff_add_nonneg.1 (lower b hb)) mem

namespace Real

/-- The weights `exp (-s |z|)` of distinct integers `z` add up to at most `1 + 2 / s`. -/
theorem sum_exp_neg_pow_natAbs_le {s : ℝ} (pos : 0 < s) (t : Finset ℤ) :
    ∑ z ∈ t, exp (-s) ^ z.natAbs ≤ 1 + 2 / s := by
  -- Add up two geometric series.
  set x := exp (-s)
  have x_le : x * (s + 1) ≤ 1 := by grw [add_one_le_exp, ← exp_add, neg_add_cancel, exp_zero]
  have geometric :=
    hasSum_geometric_of_lt_one (exp_nonneg _) (exp_lt_one_iff.2 (neg_neg_of_pos pos) : x < 1)
  have both : HasSum (fun z : ℤ => x ^ z.natAbs) ((1 - x)⁻¹ + (1 - x)⁻¹ * x) :=
    .of_nat_of_neg_add_one geometric (geometric.mul_right x)
  grw [sum_le_hasSum t (by bound) both, ← mul_one_add, inv_mul_le_iff₀ (by simpa [x])]
  field_simp
  linarith

/-- For `a > 0`, the function `exp (-a t) * (1 + t) ^ c` of `t ≥ 0` is at most `(1 + c / a) ^ c`. -/
theorem exp_neg_mul_mul_pow_le {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (c : ℕ) :
    exp (-(a * t)) * (1 + t) ^ c ≤ (1 + c / a) ^ c := by
  obtain rfl | pos := c.eq_zero_or_pos
  · simpa using mul_nonneg ha.le ht
  have base : 1 + t ≤ (1 + a * t / c) * (1 + c / a) :=
    le_of_le_of_eq (le_add_of_nonneg_right (by positivity : 0 ≤ a * t / c + c / a)) (by field)
  grw [base, mul_pow, one_add_div_pow_le_exp (by nlinarith), exp_neg,
    inv_mul_cancel_left₀ (exp_ne_zero _)]

/-- A sum of nonnegative terms over the positive multiples of `q` up to `M` is at most the sum over
the first `M` positive multiples of `q`. -/
theorem sum_Icc_filter_dvd_le {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) {q : ℕ} (hq : 0 < q) (M : ℕ) :
    ∑ m ∈ Icc 1 M with q ∣ m, f m ≤ ∑ k ∈ Icc 1 M, f (q * k) := by
  rw [← sum_image (mul_right_injective₀ hq.ne').injOn]
  refine sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) fun m _ _ ↦ hf m
  obtain ⟨hm, k, rfl⟩ := mem_filter.1 hm
  exact mem_image_of_mem _ (by grind [Nat.le_mul_of_pos_left k hq, Nat.pos_of_mul_pos_left])

end Real

/-! ### Infinite series -/

/-- If every finite sum of the norms `‖f i‖` over indices outside a finite set `A` is at most `B`,
then the sum of the series differs from its partial sum over `A` by at most `B`. -/
theorem norm_tsum_sub_sum_le {ι E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {f : ι → E}
    (A : Finset ι) {B : ℝ} (others : ∀ S : Finset ι, (∀ i ∈ S, i ∉ A) → ∑ i ∈ S, ‖f i‖ ≤ B) :
    ‖∑' i, f i - ∑ i ∈ A, f i‖ ≤ B := by
  have partial_le (S : Finset {i // i ∉ A}) : ∑ i ∈ S, ‖f i‖ ≤ B := by
    simpa using others (S.map (.subtype _)) fun _ => Finset.property_of_mem_map_subtype S
  have summable := summable_of_sum_le (fun _ => norm_nonneg _) partial_le
  rw [← (A.summable_compl_iff.1 summable.of_norm).sum_add_tsum_compl (s := A), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm summable).trans (summable.tsum_le_of_sum_le partial_le)

open MeasureTheory in
/-- A finite product of absolutely convergent real or complex series may be multiplied out: the
products of one term from each series are summable, and their sum is the product of the sums. -/
theorem RCLike.hasSum_pi_prod {𝕜 L κ : Type*} [RCLike 𝕜] [Fintype L] [Countable κ] {f : L → κ → 𝕜}
    {s : L → 𝕜} (hf : ∀ l, HasSum (f l) (s l)) :
    HasSum (fun n : L → κ ↦ ∏ l, f l (n l)) (∏ l, s l) := by
  -- This is Fubini's theorem for counting measures.
  let _ : MeasurableSpace κ := ⊤
  have count : Measure.pi (fun _ : L ↦ .count) = (.count : Measure (L → κ)) :=
    Measure.ext_of_singleton fun n ↦ by simp
  have integrable (l) : Integrable (f l) .count := integrable_count_iff.2 (hf l).summable.norm
  have product : Integrable (fun n : L → κ ↦ ∏ l, f l (n l)) .count :=
    count ▸ .fintype_prod integrable
  rw [(integrable_count_iff.1 product).of_norm.hasSum_iff]
  simpa [count, integral_countable, product, integrable, (hf _).tsum_eq] using
    integral_fintype_prod_eq_prod f (μ := fun _ ↦ .count)

/-- If the finite sums of the numbers `g k ≥ 0` are at most `B`, then the products `∏ g (n i)`, over
all families `n` indexed by `ι`, have a sum of at most `B ^ card ι`. -/
theorem Real.exists_hasSum_pi_prod_le (ι : Type*) {κ : Type*} [Fintype ι] [Countable κ] {g : κ → ℝ}
    {B} (nonneg : 0 ≤ g) (sum_le : ∀ t, ∑ k ∈ t, g k ≤ B) :
    ∃ G ≤ B ^ Fintype.card ι, HasSum (fun n : ι → κ ↦ ∏ i, g (n i)) G := by
  refine ⟨_, ?_, RCLike.hasSum_pi_prod fun _ ↦ (summable_of_sum_le nonneg sum_le).hasSum⟩
  grw [prod_const, Real.tsum_le_of_sum_le nonneg sum_le, card_univ]
  exact tsum_nonneg nonneg

/-- **A sum over a lattice.** The finite sums of `(1 + ‖x‖) ^ (-2 r)` over `x ∈ ℤ ^ r` are at most
`3 ^ r`. -/
theorem sum_inv_one_add_norm_pow_le {ι : Type*} [Fintype ι] (S : Finset (ι → ℤ)) :
    ∑ x ∈ S, (1 + ‖x‖)⁻¹ ^ (2 * Fintype.card ι) ≤ 3 ^ Fintype.card ι := by
  -- A term is at most the product of the `g (x i)`, and `g` has the sum `π² / 3 - 1 ≤ 3` over `ℤ`.
  let g (m : ℤ) := (1 + ‖m‖)⁻¹ ^ 2
  have half : HasSum (fun m : ℕ ↦ g m) (.pi ^ 2 / 6) := by
    simpa [g, add_comm] using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  have line : HasSum g (.pi ^ 2 / 6 + .pi ^ 2 / 6 - g 0) :=
    half.of_nat_of_neg (by simpa [g] using half)
  have sum_le (t) : ∑ m ∈ t, g m ≤ 3 := by
    grw [sum_le_hasSum t (by bound) line, Real.pi_lt_d2]
    norm_num [g]
  obtain ⟨G, G_le, product⟩ := Real.exists_hasSum_pi_prod_le ι (fun _ ↦ by positivity) sum_le
  grw [← G_le, ← sum_le_hasSum S (fun _ _ ↦ by positivity) product]
  simp only [pow_mul, ← card_univ, ← prod_const, g]
  gcongr with x _ i
  exact norm_le_pi_norm x i
