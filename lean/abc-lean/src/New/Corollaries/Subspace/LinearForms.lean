import New.Corollaries.Subspace.Main

/-!
# The effective subspace theorem for a product of linear forms

This file puts `Subspace.FormSystem.exists_hyperplane` into the classical form of the subspace
theorem of Schmidt and Schlickewei. Let `K` be a number field of degree `d`, with absolute values
normalised for the product formula, `|x|_v` the max norm on `Kⁿ` and `H` the height relative to `K`.
At each infinite place, and at each prime of a finite set `S`, take `n` independent linear forms
`Lᵢ`. A point `x ≠ 0` of large height with `∏ |Lᵢ(x)|_v / |x|_v ≤ H(x) ^ (-n - ε)` lies on a
hyperplane of small height (`exists_hyperplane_of_prod_le`), because a small product means large
proximities of `x` to the hyperplanes `Lᵢ = 0`. Read by `Theorems.schmidt_subspace_effective`.
-/

open NumberField Module Real Height

namespace Subspace

open FormSystem

variable {K : Type} [Field K] [NumberField K] {n : ℕ} {forms : Finset (Fin n → K)}
  {S : Finset (FinitePlace K)} {L : InfinitePlace K → Fin n → Fin n → K}
  {M : FinitePlace K → Fin n → Fin n → K}

variable (forms S L M) in
/-- At each infinite place `w` and at each prime `v` of `S`, the linear forms `L w i` and `M v i`
are independent and belong to the finite set `forms`. -/
private structure IsChoice : Prop where
  infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms
  finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms
  infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w)
  finite_independent : ∀ v ∈ S, LinearIndependent K (M v)

namespace IsChoice

variable (choice : IsChoice forms S L M)

open Classical in
/-- The linear forms and places, bundled as a `FormSystem`. The frames are all independent
`n`-tuples of members of `forms`, and the places are the infinite ones and the primes of `S`. At the
primes outside `S`, which play no part, we take the forms of some infinite place. -/
private noncomputable def formSystem :
    FormSystem K (Fin n) {f : Fin n → forms // LinearIndependent K fun i ↦ (f i).1} :=
  let atInfinity (w : InfinitePlace K) :=
    Subtype.mk (fun i ↦ ⟨L w i, choice.infinite_mem w i⟩) (choice.infinite_independent w)
  { frame f i := f.1 i
    independent f := f.2
    places := Finset.univ.image .infinite ∪ S.image fun v ↦ .finite v.maximalIdeal
    chart
      | .infinite w => atInfinity w
      | .finite v =>
        if hv : .mk v ∈ S then
          ⟨fun i ↦ ⟨M (.mk v) i, choice.finite_mem _ hv i⟩, choice.finite_independent _ hv⟩
        else atInfinity (Classical.arbitrary _) }

/-- A product over the places of `formSystem` splits into one over the infinite places and one over
the primes of `S`. -/
private theorem prod_places (f : Place K → ℝ) :
    ∏ w ∈ choice.formSystem.places, f w =
      (∏ w, f (.infinite w)) * ∏ v ∈ S, f (.finite v.maximalIdeal) := by
  classical
  rw [formSystem, Finset.prod_union (by simp [Finset.disjoint_left]),
    Finset.prod_image (by simp [Set.InjOn]),
    Finset.prod_image (by simp [Set.InjOn, FinitePlace.maximalIdeal_inj])]

/-- If no form of a frame vanishes at `x ≠ 0`, then the left side of Schmidt's inequality is at
least `exp (-d V)`. Here `V` is the sum over `i` of the proximities of `x` to `L_{w,i} = 0`,
averaged over the places `w` (`logSize`). -/
private theorem exp_neg_le_prod [NeZero n] {x : Fin n → K} (hx : x ≠ 0)
    (ne_zero : ∀ c i, choice.formSystem.frame c i ⬝ᵥ x ≠ 0) :
    exp (-(finrank ℚ K * logSize (choice.formSystem.proximity x))) ≤
      (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
        ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) := by
  -- At each place `exp (-proximity)` is at most the ratio `ρ = |Lᵢ(x)|_w / |x|_w`. Multiply these
  -- bounds, with the local degrees as powers.
  set F := choice.formSystem
  let ρ (w : Place K) (i) := w.abs (F.value x w i) / ⨆ l, w.abs (x l)
  have factor_le (w) (hw : w ∈ F.places) (i) : exp (-F.proximity x w i) ≤ ρ w i := by
    grw [← F.le_proximity x hw, neg_sub, exp_sub, exp_log (w.abs.iSup_apply_pos hx),
      exp_log (w.abs.pos (ne_zero _ i))]
  -- In the mean `V` a place has the weight of its local degree divided by `d`.
  have mean : finrank ℚ K * logSize (F.proximity x) =
      ∑ w ∈ F.places, w.localDegree * ∑ i, F.proximity x w i := by
    rw [logSize, ← placeAverage_sum,
      placeAverage_eq_sum (T := F.places) (by simp +contextual [proximity]),
      mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]
  -- At a prime the normalised absolute value is this power of `w.abs`.
  have at_prime (v) (hv : v ∈ S) (i) : ρ (.finite v.maximalIdeal) i ^
      (Place.finite v.maximalIdeal).localDegree = v (M v i ⬝ᵥ x) / ⨆ j, v (x j) := by
    simp [ρ, F, hv, div_pow, Real.iSup_pow, Place.abs_finite_pow_localDegree, value, formSystem,
      FinitePlace.mk_maximalIdeal, dotProduct]
  calc _ = ∏ w ∈ F.places, (∏ i, exp (-F.proximity x w i)) ^ w.localDegree := by
        simp [mean, ← exp_sum, ← exp_nat_mul]
    _ ≤ ∏ w ∈ F.places, (∏ i, ρ w i) ^ w.localDegree := by
        gcongr with w hw i
        exact factor_le w hw i
    _ = _ := by
        -- The factors at the infinite places agree by definition.
        simp only [F, prod_places, ← Finset.prod_pow]
        exact congrArg₂ _ rfl (Finset.prod_congr rfl fun v hv ↦ by simp [at_prime v hv])

/-- The truncated count of the primes of `formSystem` is the sum of `log N(v) / d` over `S`. -/
private theorem truncatedCount_eq : truncatedCount {v | .finite v ∈ choice.formSystem.places} =
    (∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal)) / finrank ℚ K := by
  let primes := S.map ⟨_, FinitePlace.maximalIdeal_injective⟩
  have eq : {v | .finite v ∈ choice.formSystem.places} = primes := by
    simp [formSystem, primes, Set.image]
  rw [eq, truncatedCount_coe, Finset.sum_map]
  rfl

end IsChoice

/-- **Effective subspace theorem, with the product of the forms.** At each infinite place and each
prime of `S` choose `n` independent forms `Lᵢ` from a finite set of `R` linear forms on `Kⁿ` of
affine heights at most `η`. Let `x ≠ 0` have height at most `H` relative to `K` and satisfy
`∏ |Lᵢ(x)|_v / |x|_v ≤ H ^ (-n - 1 / (t + 1))`.
If `log H / d` is at least `subspaceThreshold n R d t` times
`1 + η + log |disc K| + ∑_{v ∈ S} log N(v) / d`, then `x` lies on a hyperplane over `K` of height at
most `4 ^ n (n + 1) ^ 2 (1 + η)`. -/
theorem exists_hyperplane_of_prod_le
    (infinite_mem : ∀ (w : InfinitePlace K) (i : Fin n), L w i ∈ forms)
    (finite_mem : ∀ v ∈ S, ∀ i, M v i ∈ forms)
    (infinite_independent : ∀ w : InfinitePlace K, LinearIndependent K (L w))
    (finite_independent : ∀ v ∈ S, LinearIndependent K (M v)) {η : ℝ}
    (height_le : ∀ l ∈ forms, affineAbsLogHeight l ≤ η) (t : ℕ) {x : Fin n → K} (hx : x ≠ 0)
    {H : ℝ} (le_H : mulHeight x ≤ H)
    (small : (∏ w : InfinitePlace K, ∏ i, (w (L w i ⬝ᵥ x) / ⨆ j, w (x j)) ^ w.mult) *
      ∏ v ∈ S, ∏ i, v (M v i ⬝ᵥ x) / ⨆ j, v (x j) ≤ H ^ (-(n + 1 / (t + 1)) : ℝ))
    (large : subspaceThreshold n forms.card (finrank ℚ K) t * (1 + η + log |(discr K : ℝ)| +
      (∑ v ∈ S, log (Ideal.absNorm v.maximalIdeal.asIdeal)) / finrank ℚ K) ≤
        log H / finrank ℚ K) :
    ∃ y ≠ 0, y ⬝ᵥ x = 0 ∧ absLogHeight y ≤ 4 ^ n * (n + 1) ^ 2 * (1 + η) := by
  have : NeZero n := ⟨by rintro rfl; exact hx (Subsingleton.elim ..)⟩
  classical
  have choice : IsChoice forms S L M :=
    { infinite_mem, finite_mem, infinite_independent, finite_independent }
  let F := choice.formSystem
  have frame_le (c i) : affineAbsLogHeight (F.frame c i) ≤ η := height_le _ (c.1 i).2
  -- A form that vanishes at `x` is itself the hyperplane.
  by_cases! vanishing : ∃ c i, F.frame c i ⬝ᵥ x = 0
  · obtain ⟨c, i, orthogonal⟩ := vanishing
    have one_le : (1 : ℝ) ≤ 4 ^ n * (n + 1) ^ 2 := by bound
    refine ⟨F.frame c i, (F.independent c).ne_zero i, orthogonal,
      (absLogHeight_le_affineAbsLogHeight _).trans ?_⟩
    nlinarith [frame_le c i, affineAbsLogHeight_nonneg (F.frame c i)]
  -- Otherwise a small product means large proximities.
  have d_pos : (0 : ℝ) < finrank ℚ K := mod_cast finrank_pos
  have le_h : absLogHeight x ≤ log H / finrank ℚ K := by
    grw [absLogHeight_eq_logHeight_div_finrank, logHeight_eq_log_mulHeight, le_H]
  rw [rpow_def_of_pos ((mulHeight_pos x).trans_le le_H), ← mul_div_cancel₀ (log H) d_pos.ne']
    at small
  set h := log H / finrank ℚ K
  have near : (n + 1 / (t + 1)) * h ≤ logSize (F.proximity x) :=
    le_of_mul_le_mul_left
      (by linarith [exp_le_exp.1 ((choice.exp_neg_le_prod hx vanishing).trans small)]) d_pos
  have high := calc subspaceThreshold n forms.card (finrank ℚ K) t *
        (1 + η + log |(discr K : ℝ)| + truncatedCount {v | .finite v ∈ F.places})
    _ ≤ h := by rwa [choice.truncatedCount_eq]
    _ ≤ (n + 1 / (t + 1)) * h := le_mul_of_one_le_left ((absLogHeight_nonneg x).trans le_h)
      (le_add_of_le_of_nonneg (mod_cast NeZero.pos n) (by positivity))
    _ ≤ logSize (F.proximity x) := near
  have card_le : Fintype.card {f : Fin n → forms // LinearIndependent K fun i ↦ (f i).1} ≤
      forms.card ^ n := (Fintype.card_subtype_le _).trans (by simp)
  have subspace := F.exists_hyperplane (R := forms.card) (η := η) (x := x) t
  rw [Fintype.card_fin] at subspace
  exact subspace card_le frame_le high (by grw [le_h, near])

end Subspace
