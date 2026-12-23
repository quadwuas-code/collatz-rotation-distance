import Lib.Elimination.Root.ChangeOfBasis
import Lib.Growth.Ackermann

/-!
# The tactic `small`

The tactic `small` proves the routine bounds on degrees, heights and cardinalities in the effective
parts of the argument, above all from step 9 of the overview on. To read those proofs this head is
enough; the rest of the file is the implementation. Bounds come from a `GrowthScale` `σ`, two
increasing sequences `σ.dim t ≤ σ t` indexed by the *level* `t`; `σ t` is short for `σ.size t`.

The goals are `e ≤ σ t` (in `ℕ` or `ℝ`), `e ≤ σ.dim t`, `e ≤ 2 ^ σ t`, and that `e` is an element
(`smallPolyValues`), a polynomial (`smallPolysOver`), a quotient (`smallFractions`) or a root
(`smallPolyRoots`) *of size `σ t` over `S`*: it is obtained from the constants `S` with integer
polynomials of degree at most `σ t` and `ℓ¹`-norm at most `2 ^ σ t`. Each operation costs levels:
* a sum or product of natural numbers, elements or polynomials costs 1, so `a, b ≤ σ s` gives
  `a * b + a ≤ σ (s + 2)`; in `ℝ` the second factor must be nonnegative; a product below `σ.dim t`
  costs 2 and needs `σ.DimAbsorbs (2 ^ ·)` or `σ.Absorbs id`, and quotients are not added or
  multiplied;
* for roots `a`, `b` of size `σ s` in a domain it costs 10: `a + b` has size `σ (s + 10)`;
* with a hypothesis `σ.Absorbs id`, `a ≤ σ s` gives `2 ^ a ≤ σ (s + 2)`.

So `t` should be `s` plus a large enough numeral. The form `small [h₁, h₂]` adds facts to the
hypotheses. The rest is left as goals: from `a ≤ σ s` alone, `a * b ≤ σ (s + 1)` leaves `b ≤ σ s`.
-/

namespace Size

/-!
### Lemmas in the form that the tactic applies

A polynomial of size `g` over `S` is an element of size `g`, in the polynomial ring, over the
constants `C '' S` and the variables `range X`; the tactic works with this unfolded form. The lemmas
ending in `_of_le` or `_of_le_of_subset` say that a bound persists if the level is raised or `S` is
enlarged.
-/

section Unfolded

open MvPolynomial Set

variable {R τ : Type*} [CommRing R] {σ : GrowthScale} {s g : ℕ} {S : Set R}

theorem mem_smallPolyValues_of_le_of_subset {T : Set R} {t : ℕ} {a : R}
    (ha : a ∈ smallPolyValues (σ s) S)
    (hst : s ≤ t) (hST : S ⊆ T) : a ∈ smallPolyValues (σ t) T :=
  smallPolyValues_mono (σ.mono hst) hST ha

theorem mem_smallPolyRoots_of_le_of_subset {T : Set R} {t : ℕ} {a : R}
    (ha : a ∈ smallPolyRoots (σ s) S) (hst : s ≤ t) (hST : S ⊆ T) : a ∈ smallPolyRoots (σ t) T :=
  smallPolyRoots_mono (σ.mono hst) hST ha

/-- An integer polynomial of size `σ s` has size `σ t` over the variables, for `s ≤ t`. -/
theorem PolySizeLE.mem_smallPolyValues_of_le {P : MvPolynomial τ ℤ} {t : ℕ}
    (hP : PolySizeLE (σ s) P) (hst : s ≤ t) :
    P ∈ smallPolyValues (σ t) (range X) :=
  mem_smallPolyValues_range_X.2 (hP.mono (σ.mono hst))

theorem subset_smallPolyRoots_of_le {T : Set R} {t : ℕ} (hT : T ⊆ smallPolyRoots (σ s) S)
    (hst : s ≤ t) :
    T ⊆ smallPolyRoots (σ t) S :=
  fun _ ha => mem_smallPolyRoots_of_le (hT ha) hst

theorem _root_.GrowthScale.lt_size_succ_of_le_size {a : ℕ} (ha : a ≤ σ s) : a < σ (s + 1) :=
  ha.trans_lt (σ.strictMono s.lt_succ_self)

/-- The sequence `σ t` is increasing, stated as a disjunction on which linear arithmetic can
split. -/
theorem _root_.GrowthScale.size_le_size_or_lt (σ : GrowthScale) (s t : ℕ) : σ s ≤ σ t ∨ t < s :=
  (le_or_gt s t).imp_left fun le => σ.mono le

/-- Monotonicity of the dimensions, as a disjunction on which linear arithmetic can split. -/
theorem _root_.GrowthScale.dim_le_dim_or_lt (σ : GrowthScale) (s t : ℕ) :
    σ.dim s ≤ σ.dim t ∨ t < s :=
  (le_or_gt s t).imp_left fun le => σ.dim_mono le

/-- To prove a statement at the level `x + k`, one may replace `x` by a variable. -/
theorem of_forall_level {P : ℕ → Prop} {x k : ℕ} (h : ∀ v, x = v → P (v + k)) : P (x + k) :=
  h x rfl

end Unfolded

/-!
### Norms at most `σ s`

Here `size` in a name stands for the number `σ s`.
-/

section Norm

variable {E ι : Type*} {σ : GrowthScale} {s t : ℕ}

/-- A sum of at most `σ s` terms of norm at most `σ s` has norm at most `σ (s + 1)`. -/
theorem norm_sum_le_size [SeminormedAddCommGroup E] {I : Finset ι} {u : ι → E} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, ‖u i‖ ≤ σ s) : ‖∑ i ∈ I, u i‖ ≤ σ (s + 1) := by
  grw [norm_sum_le, I.sum_le_card_nsmul _ _ hu, nsmul_eq_mul]
  exact GrowthScale.mul_le_cast (GrowthScale.cast_le hI) le_rfl (by positivity)

theorem norm_apply_le_size [Fintype ι] [SeminormedAddGroup E] {u : ι → E} {i : ι} (hu : ‖u‖ ≤ σ s)
    (hst : s ≤ t) : ‖u i‖ ≤ σ t :=
  GrowthScale.le_cast_size_of_level_le ((norm_le_pi_norm u i).trans hu) hst

theorem natAbs_le_iff_norm_le {a : ℤ} {g : ℕ} : a.natAbs ≤ g ↔ ‖a‖ ≤ g := by
  simp [← Nat.cast_le (α := ℝ), Int.norm_eq_abs]

end Norm

/-!
### The steps of the tactic

The tactic is declared first, so that its helpers can call it, and is defined by the `macro_rules`
at the end of the file.
-/

/-- Proves that an expression is at most `σ t`, or has size `σ t` over a set of constants, by
recursion on the expression; see the head of this file. Inclusions are proved member by member,
cardinalities are bounded through unions, images and ranges, and norms and absolute values by the
triangle inequality. -/
syntax (name := tacticSmall) "small" : tactic

/-- Writes out entries of matrices and vectors. -/
macro "small_entries" : tactic => `(tactic| simp only [Matrix.mul_apply, Matrix.mulVec,
  Matrix.vecMul, dotProduct, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply,
  Matrix.smul_apply, Matrix.sum_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.trace,
  Matrix.diag, Matrix.of_apply, Matrix.col_apply, Matrix.row_apply, Matrix.submatrix_apply,
  Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Finset.sum_apply, Function.comp_apply,
  smul_eq_mul, nsmul_eq_mul, zsmul_eq_mul])

/-- Bounds a cardinality, a difference or a quotient by the obvious larger number. -/
macro "small_card" : tactic => `(tactic| with_reducible first
  | refine (Set.ncard_union_le _ _).trans ?_ | refine (Set.ncard_insert_le _ _).trans ?_
  | refine (Set.ncard_range_le_card _).trans ?_ | refine (Set.ncard_coe_finset _).trans_le ?_
  | refine (Set.ncard_singleton _).trans_le ?_ | refine (Set.ncard_empty _).trans_le ?_
  | refine (Set.ncard_image_le (by first | assumption | exact Set.toFinite _)).trans ?_
  | refine (Finset.card_union_le _ _).trans ?_ | refine (Finset.card_insert_le _ _).trans ?_
  | refine Finset.card_image_le.trans ?_ | refine (Finset.card_filter_le _ _).trans ?_
  | refine (Nat.sub_le _ _).trans ?_ | refine (Nat.div_le_self _ _).trans ?_)

namespace Levels

-- With these patterns `grind` compares any two terms `σ s`, `σ t`, or `σ.dim s`, `σ.dim t`.
scoped grind_pattern GrowthScale.size_le_size_or_lt => σ.size s, σ.size t
scoped grind_pattern GrowthScale.dim_le_dim_or_lt => σ.dim s, σ.dim t

end Levels

/-- Closes a bound by linear arithmetic and the monotonicity of levels. -/
macro "small_linear" : tactic => `(tactic| open scoped Size.Levels in
  grind only [usr GrowthScale.size_le_size_or_lt, usr GrowthScale.dim_le_dim_or_lt,
    !GrowthScale.dim_le_size])

/-- Applies a lemma `h` that raises a bound from the level `s` to the level `t`: it finds a
hypothesis that gives the bound at some level `s`, and proves `s ≤ t` by `omega`. -/
macro "small_by " h:term : tactic => `(tactic|
  (with_reducible apply $h:term
   (apply_assumption (transparency := .reducible) -exfalso -symm) <;> assumption
   omega))

/-- Bounds an absolute value or a norm by the triangle inequality. -/
macro "small_norm" : tactic => `(tactic| solve | repeat' first
  | small_by GrowthScale.le_cast_size_of_level_le
  | (with_reducible first | rw [Real.norm_eq_abs] | rw [Int.norm_eq_abs]
     small_by GrowthScale.le_cast_size_of_level_le)
  | small_by norm_apply_le_size
  | (with_reducible apply natAbs_le_iff_norm_le.1
     first | small_by GrowthScale.le_size_of_level_le | small_by GrowthScale.le_size_of_le_dim)
  | with_reducible first
    | (apply le_trans
       first | apply norm_add_le | apply norm_sub_le | apply norm_mul_le | apply norm_pow_le
       first
         | apply GrowthScale.add_le_cast | apply GrowthScale.mul_le_cast
         | apply GrowthScale.pow_le_cast)
    | apply norm_nonneg | apply norm_sum_le_size | intro _
    | refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).2 ?_
  | simp only [norm_neg, norm_one, norm_zero, Int.norm_cast_real, Complex.norm_intCast,
      ← Real.norm_eq_abs, Complex.norm_real, Real.norm_natCast, Complex.norm_natCast,
      Int.norm_natCast, Real.norm_ofNat, Complex.norm_ofNat]
  | small_entries
  | (fail_if_success with_reducible show ‖_‖ ≤ _
     solve | small))

/-- One step of `small` on `e ≤ σ.dim t`. -/
macro "small_dim" : tactic => `(tactic| first
  | small_by GrowthScale.le_dim_of_level_le
  | with_reducible exact GrowthScale.le_dim_of_level_le le_rfl (by omega)
  | exact GrowthScale.le_dim_of_le_add_two (by omega)
  | with_reducible apply GrowthScale.add_le_dim
  | (with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›
     small_by GrowthScale.le_size_of_level_le)
  | small_card
  | with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size ‹_›
  | with_reducible apply GrowthScale.Absorbs.le_dim_succ_of_le_size (.id_of_ack ‹_›)
  | with_reducible apply GrowthScale.DimAbsorbs.mul_le_dim_add_two ‹_›
  | with_reducible apply GrowthScale.DimAbsorbs.pow_le_dim_add_three ‹_›
  | (with_reducible apply GrowthScale.le_dim_add_of_le_two_pow
     norm_num
     done))

/-- One step of `small` on `e ≤ σ t`. -/
macro "small_size" : tactic => `(tactic| first
  | small_by GrowthScale.le_size_of_level_le
  | small_by GrowthScale.le_size_of_le_dim
  | with_reducible exact GrowthScale.le_size_of_level_le le_rfl (by omega)
  | with_reducible exact GrowthScale.le_size_of_le_dim le_rfl (by omega)
  | exact GrowthScale.le_size_of_le_dim (GrowthScale.le_dim_of_le_add_two (by omega)) le_rfl
  | with_reducible first
    | apply GrowthScale.mul_le | apply GrowthScale.pow_le_size_succ_of_le_dim
    | apply GrowthScale.factorial_le
    | apply GrowthScale.sum_le | apply max_le
  | (refine GrowthScale.le_size_of_le_dim ?_ le_rfl
     with_reducible apply GrowthScale.le_dim_add_of_le_two_pow
     norm_num
     done)
  | with_reducible apply GrowthScale.add_le
  | small_card
  | (with_reducible apply natAbs_le_iff_norm_le.2
     small_norm))

/-- One step of `small` on `e ≤ 2 ^ σ t`. -/
macro "small_two_pow" : tactic => `(tactic| first
  | small_by GrowthScale.le_two_pow_of_le_two_pow
  | with_reducible exact GrowthScale.le_two_pow_of_le_two_pow le_rfl (by omega)
  | with_reducible first
    | apply GrowthScale.mul_le_two_pow | apply GrowthScale.pow_le_two_pow
    | apply GrowthScale.factorial_le_two_pow
  | ((with_reducible show OfNat.ofNat _ ≤ _); apply GrowthScale.le_two_pow_of_le)
  | with_reducible apply GrowthScale.add_le_two_pow
  | apply GrowthScale.le_two_pow_of_le)

/-- One step of `small` on `e ≤ (σ t : ℝ)`. -/
macro "small_real" : tactic => `(tactic| first
  | small_by GrowthScale.le_cast_size_of_level_le
  | with_reducible first
    | exact GrowthScale.one_le_cast _ _ | apply GrowthScale.cast_le | apply GrowthScale.ofNat_le
    | apply GrowthScale.add_le_cast | apply GrowthScale.mul_le_cast | apply GrowthScale.pow_le_cast
    | apply GrowthScale.log_natCast_le | apply max_le | exact Nat.cast_nonneg _
  | (with_reducible first | show ‖_‖ ≤ _ | show |_| ≤ _
     small_norm))

/-- One step of `small` on `e ∈ smallPolyValues (σ t) S`, the "ball" of `Lib.Elimination.Ball`. -/
macro "small_ball" : tactic => `(tactic| first
  | small_by mem_smallPolyValues_of_le
  | small_by PolySizeLE.mem_smallPolyValues_of_le
  | with_reducible first
    | exact zero_mem_smallPolyValues | exact one_mem_smallPolyValues
    | apply ofNat_mem_smallPolyValues | apply natCast_mem_smallPolyValues
    | apply add_mem_smallPolyValues | apply sub_mem_smallPolyValues
    | apply mul_mem_smallPolyValues | apply pow_mem_smallPolyValues
    | apply neg_mem_smallPolyValues | apply sum_mem_smallPolyValues
    | apply prod_mem_smallPolyValues | apply det_mem_smallPolyValues
    | apply polynomial_C_mem_smallPolyValues | apply C_mem_smallPolyValues
  | (refine mem_smallPolyValues_of_mem ?_; solve | assumption | simp [*])
  | (small_by mem_smallPolyValues_of_le_of_subset
     grind)
  | with_reducible apply intCast_mem_smallPolyValues
  | (small_entries
     solve | small))

/-- One step of `small` on `e ∈ smallPolyRoots (σ t) S`. -/
macro "small_roots" : tactic => `(tactic| first
  | small_by mem_smallPolyRoots_of_le
  | (with_reducible apply mem_smallPolyRoots_of_mem_smallPolyValues;
     small_by mem_smallPolyValues_of_le)
  | with_reducible first
    | apply add_mem_smallPolyRoots | apply sub_mem_smallPolyRoots
    | apply mul_mem_smallPolyRoots | apply div_mem_smallPolyRoots
    | apply pow_mem_smallPolyRoots | apply zpow_mem_smallPolyRoots
    | apply neg_mem_smallPolyRoots | apply inv_mem_smallPolyRoots
    | apply sum_mem_smallPolyRoots | apply prod_mem_smallPolyRoots | apply det_mem_smallPolyRoots
  | (refine mem_smallPolyRoots_of_mem ?_; solve | assumption | simp [*])
  | (small_by mem_smallPolyRoots_of_le_of_subset
     grind)
  | (small_entries
     solve | small)
  | with_reducible apply mem_smallPolyRoots_of_mem_smallPolyValues)

/-- Replaces `x + j` by a variable in a bound at the level `x + j + k`. Otherwise a proof checker
has to regroup the numerals `j` and `k`, which it may do by counting down from `j`. -/
macro "small_level" : tactic => `(tactic|
  (with_reducible first
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.size _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ < GrowthScale.size _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ GrowthScale.dim _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ _ ≤ 2 ^ GrowthScale.size _ t) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _) (P := fun t ↦ (_ : ℝ) ≤ (GrowthScale.size _ t : ℕ))
        fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _)
        (P := fun t ↦ _ ∈ smallPolyRoots (GrowthScale.size _ t) _) fun _ _ ↦ ?_
    | refine of_forall_level (x := _ + _)
        (P := fun t ↦ _ ∈ smallPolyValues (GrowthScale.size _ t) _) fun _ _ ↦ ?_
   beta_reduce))

-- The main loop. On every goal it repeats the first step that applies. Inclusions are split into
-- members. Then the shape of the goal selects the helper: `small_roots` for `smallPolyRoots`,
-- `small_ball` for `smallPolyValues`, `small_size` for `e ≤ σ t` in `ℕ`, `small_dim` for
-- `e ≤ σ.dim t`, `small_two_pow` for `e ≤ 2 ^ σ t`, and `small_real` for `e ≤ σ t` in `ℝ`. Other
-- inequalities in `ℕ` go to linear arithmetic (`small_linear`).
macro_rules | `(tactic| small) => `(tactic| focus
  try unfold smallPolysOver at *
  repeat' first
    | small_by subset_smallPolyRoots_of_le
    | (small_level
       solve | small)
    | with_reducible first
      | apply Set.union_subset | apply Set.insert_subset | refine Set.range_subset_iff.2 ?_
      | exact GrowthScale.cast_pos _ _ | apply GrowthScale.lt_size_succ_of_le_size
      | refine mem_smallPolyValues_range_X.1 ?_
    | with_reducible intro _
    | ((with_reducible show _ ∈ smallPolyRoots _ _); small_roots)
    | ((with_reducible show _ ∈ smallPolyValues _ _); small_ball)
    | ((with_reducible show _ ∈ smallFractions _ _)
       first | small_by mem_smallFractions_of_le | apply mem_smallFractions_of_mem_smallPolyValues)
    | ((with_reducible show (_ : ℕ) ≤ GrowthScale.size _ _); small_size)
    | ((with_reducible show (_ : ℕ) ≤ GrowthScale.dim _ _); small_dim)
    | ((with_reducible show (_ : ℕ) ≤ 2 ^ GrowthScale.size _ _); small_two_pow)
    | ((with_reducible show (_ : ℝ) ≤ (GrowthScale.size _ _ : ℕ)); small_real)
    | ((with_reducible show (0 : ℝ) ≤ _); first | assumption | positivity)
    | unfold smallPolysOver
    | simp only [Finset.card_univ, Fintype.card_fin, Fintype.card_sum, Fintype.card_option,
        Fintype.card_prod, Finset.card_range, Fintype.card_coe, Fintype.card_fun,
        Fintype.card_unit, Nat.card_eq_fintype_card]
    | ((with_reducible show (_ : ℕ) ≤ _)
       small_linear)
    | ((with_reducible show (_ : Set _) ⊆ _)
       intro _ _))

@[inherit_doc tacticSmall]
macro "small" "[" facts:term,* "]" : tactic => `(tactic| focus
  $[have := $facts]*
  small)

end Size
