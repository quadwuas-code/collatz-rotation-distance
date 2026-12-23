import Lib.Growth.Logarithm

/-!
# Growth scales

This file is the bookkeeping behind the effective bounds, used above all from step 9 of the overview
on: it lets a lemma be stated without its constants. A *scale* `σ` (`GrowthScale`) is a pair of
increasing sequences of integers. The *dimension* `σ.dim s` bounds exponents and numbers of
variables; the larger *size* `σ s` bounds degrees, logarithmic heights and cardinalities. A quantity
has *level* `s`, or is *small*, if it is at most `σ s`. A lemma that takes data of level `s` to a
result of level `s + c` has *cost* `c`. Where *level* has its usual sense (level structures, theta
functions), files say *index* for `s`, *term* for `σ s` and *step* for the passage to `s + 1`.

Each basic rule costs one level: `a + b` and `a * b` (`add_le`, `mul_le`), and `a ^ n` and `n !` for
`n ≤ σ.dim s`. Costs add: `a, b ≤ σ s` gives `a * b + a ≤ σ (s + 2)`. The scale is chosen last. On
`σ.polySameDim X`, data at most `X` have level `0` and each size is polynomial in `X`
(`polySameDim_le_pow_size`); for `σ = slowest` the example reads `a * b + a ≤ (X + 2) ^ 64`. On a
fast scale a given function may cost only one level; it is then *absorbed* (`Absorbs`). Read next
`Lib.Growth.Ackermann`, for the scales of the final theorems, and `Lib.Growth.Exponential`, for
multiplicative heights. The tactic `small` (`Lib.Elimination.Tactic`) applies the rules.
-/

/-- **Costs add under iteration.** If `f` takes the numbers up to `u s` to numbers up to
`u (s + c)`, for all `s`, then its `k`-th iterate takes them to numbers up to `u (s + c * k)`. -/
theorem Nat.iterate_le_apply_add_mul {f u : ℕ → ℕ} {c s a : ℕ}
    (hf : ∀ s, ∀ x ≤ u s, f x ≤ u (s + c)) (ha : a ≤ u s) (k : ℕ) :
    f^[k] a ≤ u (s + c * k) := by
  induction k with
  | zero => exact ha
  | succ k ih =>
    rw [Function.iterate_succ_apply', mul_add_one, ← add_assoc]
    exact hf _ _ ih

/-! ### Scales and levels -/

/-- A growth scale: two increasing sequences of integers `dim s ≤ size s`, indexed by the level `s`,
in terms of which effective bounds are stated. The size `σ.size s` is written `σ s`. Both are only
bounds; `dim s` is not the dimension of a space. Going up one level allows doubling a dimension and
raising a size to the power of a dimension. This is what elimination needs: two copies of a system
have twice as many variables, and `n` equations of degree `d` define a variety of degree up to
`d ^ n`. An example is `dim s = 2 ^ (s + 1)` with `size s = 2 ^ (2 ^ ((s + 1) ^ 2))`. -/
structure GrowthScale where
  /-- The bound for exponents and numbers of variables at a level. -/
  dim : ℕ → ℕ
  /-- The bound for degrees, logarithmic heights and cardinalities at a level. -/
  size : ℕ → ℕ
  two_le_dim (s : ℕ) : 2 ≤ dim s
  dim_le_size (s : ℕ) : dim s ≤ size s
  /-- The dimension at least doubles from one level to the next. -/
  two_mul_dim_le (s : ℕ) : 2 * dim s ≤ dim (s + 1)
  /-- The size raised to the power of the dimension is at most the next size. -/
  size_pow_dim_le (s : ℕ) : size s ^ dim s ≤ size (s + 1)

namespace GrowthScale

instance : CoeFun GrowthScale fun _ => ℕ → ℕ := ⟨size⟩

/-- The scale `σ` absorbs `f` if `x ≤ σ s` implies `f x ≤ σ.dim (s + 1)`. So applying `f` costs one
level, and the result may serve as an exponent. -/
def Absorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ s → f x ≤ σ.dim (s + 1)

/-- The scale `σ` absorbs `f` on dimensions if `x ≤ σ.dim s` implies `f x ≤ σ.dim (s + 1)`. Unlike
`Absorbs`, this puts no upper bound on the sizes. -/
def DimAbsorbs (σ : GrowthScale) (f : ℕ → ℕ) : Prop := ∀ s x, x ≤ σ.dim s → f x ≤ σ.dim (s + 1)

variable {σ : GrowthScale} {s t a b : ℕ} {f g : ℕ → ℕ}

theorem dim_mono (σ : GrowthScale) : Monotone σ.dim :=
  monotone_nat_of_le_succ fun s => by linarith [σ.two_mul_dim_le s]

theorem two_le (σ : GrowthScale) (s : ℕ) : 2 ≤ σ s := (σ.two_le_dim s).trans (σ.dim_le_size s)

theorem one_le (σ : GrowthScale) (s : ℕ) : 1 ≤ σ s := one_le_two.trans (σ.two_le s)

instance (σ : GrowthScale) (s : ℕ) : NeZero (σ s) := ⟨ne_of_gt (σ.one_le s)⟩

/-- A number of level `s`, raised to an exponent at most `σ.dim s`, has level `s + 1`. -/
theorem pow_le_size_succ_of_le_dim (ha : a ≤ σ s) (hb : b ≤ σ.dim s) : a ^ b ≤ σ (s + 1) :=
  (pow_le_pow ha (σ.one_le s) hb).trans (σ.size_pow_dim_le s)

/-- The square of a size is at most the next size. -/
theorem mul_self_le (σ : GrowthScale) (s : ℕ) : σ s * σ s ≤ σ (s + 1) :=
  sq (σ s) ▸ pow_le_size_succ_of_le_dim le_rfl (σ.two_le_dim s)

theorem strictMono (σ : GrowthScale) : StrictMono σ :=
  strictMono_nat_of_lt_succ fun s => (Nat.lt_mul_self_iff.2 (σ.two_le s)).trans_le (σ.mul_self_le s)

theorem mono (σ : GrowthScale) : Monotone σ := σ.strictMono.monotone

/-- Multiplying a dimension by `2 ^ k` costs `k` levels. -/
theorem two_pow_mul_le_dim (ha : a ≤ σ.dim s) (k : ℕ) : 2 ^ k * a ≤ σ.dim (s + k) := by
  simpa using Nat.iterate_le_apply_add_mul (f := (2 * ·))
    (fun s _ hx => (Nat.mul_le_mul_left 2 hx).trans (σ.two_mul_dim_le s)) ha k

/-- The dimension at level `s` is at least `2 ^ (s + 1)`. -/
theorem two_pow_le_dim (σ : GrowthScale) (s : ℕ) : 2 ^ (s + 1) ≤ σ.dim s := by
  simpa [pow_succ] using two_pow_mul_le_dim (σ.two_le_dim 0) s

/-- A number at most `s + 2` is at most the dimension at level `s`, in every scale. -/
theorem le_dim_of_le_add_two (ha : a ≤ s + 2) : a ≤ σ.dim s :=
  ha.trans (Nat.lt_two_pow_self.trans_le (σ.two_pow_le_dim s))

/-- A number at most `2 ^ k` is at most the dimension at every level `s` with `k ≤ s + 1`. -/
theorem le_dim_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) (hk : k ≤ s + 1) : a ≤ σ.dim s :=
  ha.trans ((Nat.pow_le_pow_right two_pos hk).trans (σ.two_pow_le_dim s))

/-- A number at most `2 ^ k` is at most the dimension at level `s + k`. -/
theorem le_dim_add_of_le_two_pow {k : ℕ} (ha : a ≤ 2 ^ k) : a ≤ σ.dim (s + k) :=
  le_dim_of_le_two_pow ha (by omega)

/-! ### The cost of arithmetic operations -/

/-- A number of level `s` is at most `2 ^ σ s`. -/
theorem le_two_pow_of_le (ha : a ≤ σ s) : a ≤ 2 ^ σ s := ha.trans Nat.lt_two_pow_self.le

/-- A number of level `s` has every level `t ≥ s`. -/
theorem le_size_of_level_le (ha : a ≤ σ s) (hst : s ≤ t) : a ≤ σ t := ha.trans (σ.mono hst)

/-- A bound by a dimension persists at higher levels. -/
theorem le_dim_of_level_le (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ.dim t :=
  ha.trans (σ.dim_mono hst)

/-- A number at most the dimension at level `s` has every level `t ≥ s`. -/
theorem le_size_of_le_dim (ha : a ≤ σ.dim s) (hst : s ≤ t) : a ≤ σ t :=
  le_size_of_level_le (ha.trans (σ.dim_le_size s)) hst

/-- The sum of two numbers of level `s` has level `s + 1`. -/
theorem add_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a + b ≤ σ (s + 1) := by
  nlinarith [σ.mul_self_le s, σ.two_le s]

/-- The product of two numbers of level `s` has level `s + 1`. -/
theorem mul_le (ha : a ≤ σ s) (hb : b ≤ σ s) : a * b ≤ σ (s + 1) :=
  (Nat.mul_le_mul ha hb).trans (σ.mul_self_le s)

/-- There is a power of two between two consecutive sizes. -/
theorem exists_lt_two_pow_le (σ : GrowthScale) (s : ℕ) :
    ∃ m : ℕ, σ s < 2 ^ m ∧ 2 ^ m ≤ σ (s + 1) :=
  have ⟨m, le, lt⟩ := exists_nat_pow_near (σ.one_le s) one_lt_two
  ⟨m + 1, lt, mul_le le (σ.two_le s)⟩

/-- The factorial of a number at most `σ.dim s` has level `s + 1`. -/
theorem factorial_le (ha : a ≤ σ.dim s) : a.factorial ≤ σ (s + 1) :=
  a.factorial_le_pow.trans (pow_le_size_succ_of_le_dim (le_size_of_le_dim ha le_rfl) ha)

/-- A sum of at most `σ s` numbers of level `s` has level `s + 1`. -/
theorem sum_le {ι : Type*} {I : Finset ι} {u : ι → ℕ} (hI : I.card ≤ σ s)
    (hu : ∀ i ∈ I, u i ≤ σ s) : ∑ i ∈ I, u i ≤ σ (s + 1) :=
  (Finset.sum_le_card_nsmul I u _ hu).trans (mul_le hI le_rfl)

/-- For `s ≤ t`, a union of at most `σ s` sets with at most `σ t` elements each has at most
`σ (t + 1)` elements. -/
theorem encard_biUnion_le {ι α : Type*} {I : Set ι} {A : ι → Set α} (hI : I.encard ≤ σ s)
    (hA : ∀ i ∈ I, (A i).encard ≤ σ t) (hst : s ≤ t) : (⋃ i ∈ I, A i).encard ≤ σ (t + 1) := by
  lift I to Finset ι using Set.finite_of_encard_le_coe hI
  have card_le : I.card ≤ σ t := le_size_of_level_le (by simpa using hI) hst
  calc (⋃ i ∈ I, A i).encard ≤ ∑ i ∈ I, (A i).encard := I.set_encard_biUnion_le A
    _ ≤ I.card * σ t := by simpa using Finset.sum_le_card_nsmul I _ _ hA
    _ ≤ σ (t + 1) := mod_cast mul_le card_le le_rfl

/-- The sum of two numbers at most `σ.dim s` is at most the next dimension. -/
theorem add_le_dim (ha : a ≤ σ.dim s) (hb : b ≤ σ.dim s) : a + b ≤ σ.dim (s + 1) := by
  linarith [σ.two_mul_dim_le s]

/-!
### Real numbers

Here the sizes are read as real numbers. The lemmas `add_le_cast`, `mul_le_cast` and `pow_le_cast`
are the real forms of the rules for sums, products and powers.
-/

section Real

variable {x y : ℝ}

theorem cast_le (ha : a ≤ σ s) : (a : ℝ) ≤ σ s := Nat.cast_le.2 ha

theorem ofNat_le [a.AtLeastTwo] (ha : a ≤ σ s) : (ofNat(a) : ℝ) ≤ σ s := cast_le ha

theorem one_le_cast (σ : GrowthScale) (s : ℕ) : (1 : ℝ) ≤ σ s :=
  Nat.one_le_cast.2 (σ.one_le s)

theorem cast_pos (σ : GrowthScale) (s : ℕ) : (0 : ℝ) < σ s := one_pos.trans_le (σ.one_le_cast s)

/-- Every real number has level `s` for all large `s`. -/
theorem eventually_le (σ : GrowthScale) (x : ℝ) : ∀ᶠ s in Filter.atTop, x ≤ σ s :=
  (tendsto_natCast_atTop_atTop.comp σ.strictMono.tendsto_atTop).eventually_ge_atTop x

/-- A real number of level `s` has every level `t ≥ s`. -/
theorem le_cast_size_of_level_le (hx : x ≤ σ s) (hst : s ≤ t) : x ≤ σ t :=
  hx.trans (cast_le (σ.mono hst))

/-- The sum of two real numbers of level `s` has level `s + 1`. -/
theorem add_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) : x + y ≤ σ (s + 1) :=
  (add_le_add hx hy).trans (mod_cast add_le le_rfl le_rfl)

/-- The product of two real numbers of level `s`, the second nonnegative, has level `s + 1`. -/
theorem mul_le_cast (hx : x ≤ σ s) (hy : y ≤ σ s) (nonneg : 0 ≤ y) : x * y ≤ σ (s + 1) :=
  (mul_le_mul hx hy nonneg (Nat.cast_nonneg _)).trans (mod_cast σ.mul_self_le s)

/-- A nonnegative real of level `s`, raised to an exponent at most `σ.dim s`, has level `s + 1`. -/
theorem pow_le_cast (hx : x ≤ σ s) (hb : b ≤ σ.dim s) (nonneg : 0 ≤ x) : x ^ b ≤ σ (s + 1) :=
  (pow_le_pow_left₀ nonneg hx b).trans (mod_cast pow_le_size_succ_of_le_dim le_rfl hb)

/-- Two factors `σ s` and `σ t` in front of `y ≥ 0` may be replaced by one factor `σ r`, for any
level `r` above both `s` and `t`. -/
theorem mul_mul_le (σ : GrowthScale) {r : ℕ} (nonneg : 0 ≤ y) (lt : max s t < r) :
    σ s * (σ t * y) ≤ σ r * y := by
  have level : σ s * σ t ≤ σ r :=
    le_size_of_level_le (mul_le (σ.mono (le_max_left s t)) (σ.mono (le_max_right s t))) lt
  rw [← mul_assoc]
  gcongr
  exact mod_cast level

/-- A sum of at most `σ s` terms, each at most `y ≥ 0`, is at most `σ s * y`. -/
theorem sum_le_size_mul_of_card_le {ι : Type*} [Fintype ι] {f : ι → ℝ} (card : Fintype.card ι ≤ σ s)
    (nonneg : 0 ≤ y) (hf : ∀ i, f i ≤ y) : ∑ i, f i ≤ σ s * y :=
  calc ∑ i, f i ≤ Fintype.card ι * y := by
        simpa using Finset.univ.sum_le_card_nsmul f y fun i _ => hf i
    _ ≤ σ s * y := by gcongr

/-- If `x * σ s ≤ σ t`, then `x` times the error `1 / σ t` is at most the error `1 / σ s`. -/
theorem mul_inv_le_inv (le : x * σ s ≤ σ t) : x * (σ t : ℝ)⁻¹ ≤ (σ s : ℝ)⁻¹ := by
  rwa [mul_inv_le_iff₀ (σ.cast_pos t), le_inv_mul_iff₀' (σ.cast_pos s)]

/-- If `x ≤ σ a` and `a < b`, then `x H / σ b ≤ H / σ a` for `H ≥ 0`: dividing by a later term of a
scale makes up for a factor bounded by an earlier one. -/
theorem mul_div_le (σ : GrowthScale) {a b : ℕ} {x H : ℝ} (nonneg : 0 ≤ H) (hx : x ≤ σ a)
    (lt : a < b) : x * (H / σ b) ≤ H / σ a := by
  have le :=
    σ.mul_inv_le_inv (σ.le_cast_size_of_level_le (σ.mul_le_cast hx le_rfl (Nat.cast_nonneg _)) lt)
  grw [div_eq_mul_inv, mul_left_comm, le, div_eq_mul_inv]

theorem inv_le_one (σ : GrowthScale) (s : ℕ) : (σ s : ℝ)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (σ.one_le_cast s)

/-- The logarithm of a natural number at most `2 ^ σ s` has level `s`. -/
theorem log_natCast_le (ha : a ≤ 2 ^ σ s) : Real.log a ≤ σ s := by
  calc Real.log a ≤ Real.log (2 ^ σ s) := mod_cast Real.log_natCast_le_log_natCast ha
    _ = σ s * Real.log 2 := Real.log_pow _ _
    _ ≤ σ s := mul_le_of_le_one_right (Nat.cast_nonneg _) Real.log_two_le_one

end Real

/-! ### Scales that absorb a function -/

/-- A scale that absorbs a function absorbs every smaller function. -/
theorem Absorbs.mono (hσ : σ.Absorbs g) (hfg : f ≤ g) : σ.Absorbs f :=
  fun s x hx => (hfg x).trans (hσ s x hx)

theorem Absorbs.dimAbsorbs (hσ : σ.Absorbs f) : σ.DimAbsorbs f :=
  fun s x hx => hσ s x (hx.trans (σ.dim_le_size s))

/-- If the scale absorbs `f`, applying `f` repeatedly, `k` times, costs `k` levels. -/
theorem Absorbs.iterate_le (hσ : σ.Absorbs f) (ha : a ≤ σ s) (k : ℕ) : f^[k] a ≤ σ (s + k) := by
  simpa using Nat.iterate_le_apply_add_mul (fun s x hx => le_size_of_le_dim (hσ s x hx) le_rfl) ha k

/-- In a scale that absorbs the identity, a number of level `s` is at most `σ.dim (s + 1)`. -/
theorem Absorbs.le_dim_succ_of_le_size (hσ : σ.Absorbs id) (ha : a ≤ σ s) : a ≤ σ.dim (s + 1) :=
  hσ s a ha

/-- In a scale that absorbs the identity, a number at most `2 ^ σ s` has level `s + 2`. -/
theorem Absorbs.le_of_le_two_pow (hσ : σ.Absorbs id) (ha : a ≤ 2 ^ σ s) : a ≤ σ (s + 2) :=
  ha.trans (pow_le_size_succ_of_le_dim (σ.two_le _) (hσ.le_dim_succ_of_le_size le_rfl))

/-- If the scale absorbs `2 ^ x` on dimensions, a product of two dimensions costs two levels. -/
theorem DimAbsorbs.mul_le_dim_add_two (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a * b ≤ σ.dim (s + 2) :=
  calc a * b ≤ 2 ^ a * 2 ^ b := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2 ^ (a + b) := (pow_add 2 a b).symm
    _ ≤ σ.dim (s + 2) := hσ (s + 1) _ (add_le_dim ha hb)

/-- If the scale absorbs `2 ^ x` on dimensions and `a, b ≤ σ.dim s`, then
`a ^ b ≤ σ.dim (s + 3)`. -/
theorem DimAbsorbs.pow_le_dim_add_three (hσ : σ.DimAbsorbs (2 ^ ·)) (ha : a ≤ σ.dim s)
    (hb : b ≤ σ.dim s) : a ^ b ≤ σ.dim (s + 3) :=
  (a.pow_le_two_pow_mul b).trans (hσ _ _ (hσ.mul_le_dim_add_two ha hb))

/-! ### Scales whose sizes are polynomial in a parameter -/

/-- The *polynomial scale with the dimensions of* `σ`: its sizes are
`(X + σ.dim 0) ^ ((σ.dim s) ^ s)`. They are all at least `X`, and for fixed `s` the size is a
polynomial in `X`. It serves for bounds that are polynomial in a parameter `X`. -/
def polySameDim (σ : GrowthScale) (X : ℕ) : GrowthScale where
  dim := σ.dim
  size s := (X + σ.dim 0) ^ σ.dim s ^ s
  two_le_dim := σ.two_le_dim
  dim_le_size
    | 0 => by simp
    | s + 1 => (Nat.le_self_pow s.succ_ne_zero _).trans
      (Nat.lt_pow_self (le_add_left (σ.two_le_dim 0))).le
  two_mul_dim_le := σ.two_mul_dim_le
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_succ]
    gcongr <;> linarith [σ.two_le_dim 0, σ.two_mul_dim_le s]

/-- The number `X` has every level in the scale `σ.polySameDim X`. -/
theorem le_polySameDim (σ : GrowthScale) (X s : ℕ) : X ≤ σ.polySameDim X s :=
  le_size_of_level_le (s := 0) (by simp [polySameDim]) s.zero_le

/-- The scale `σ.polySameDim X` absorbs on dimensions what `σ` does, as it has the same
dimensions. -/
theorem DimAbsorbs.polySameDim (hσ : σ.DimAbsorbs f) (X : ℕ) : (σ.polySameDim X).DimAbsorbs f := hσ

/-- For `X ≥ 2`, the size of `σ.polySameDim X` at level `s` is at most a pure power of `X`, with the
exponent `σ.dim s ^ (s + 1)`. -/
theorem polySameDim_le_pow (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.polySameDim X s ≤ X ^ σ.dim s ^ (s + 1) := by
  have base_le : X + σ.dim 0 ≤ X ^ σ.dim s := by
    grw [σ.dim_mono s.zero_le, Nat.add_le_mul hX (σ.two_le_dim s), Nat.mul_le_pow (by omega)]
  rw [pow_succ', pow_mul]
  exact Nat.pow_le_pow_left base_le _

/-- For `X ≥ 2`, the size of `σ.polySameDim X` at level `s` is at most `X ^ σ (s + 2)`. -/
theorem polySameDim_le_pow_size (σ : GrowthScale) {X : ℕ} (hX : 2 ≤ X) (s : ℕ) :
    σ.polySameDim X s ≤ X ^ σ (s + 2) :=
  have exponent_le : σ.dim s ^ (s + 1) ≤ σ (s + 2) :=
    pow_le_size_succ_of_le_dim (le_size_of_le_dim le_rfl s.le_succ)
      (le_dim_of_le_add_two (by omega))
  (σ.polySameDim_le_pow hX s).trans (Nat.pow_le_pow_right (by omega) exponent_le)

/-- The scale with the least possible dimensions, `dim s = 2 ^ (s + 1)`. Applying an effective lemma
with the scale `slowest.polySameDim X`, the *slowest scale that starts above* `X`, gives an explicit
bound, polynomial in `X`. Data in `n` variables have level `n` (`le_dim_of_le_add_two`). Only the
dimensions are the least possible, not the sizes. -/
def slowest : GrowthScale where
  dim s := 2 ^ (s + 1)
  size s := 2 ^ 2 ^ ((s + 1) * s)
  two_le_dim s := Nat.le_self_pow s.succ_ne_zero 2
  dim_le_size s := Nat.pow_le_pow_right two_pos (by nlinarith [((s + 1) * s).lt_two_pow_self])
  two_mul_dim_le s := (pow_succ' ..).ge
  size_pow_dim_le s := by
    rw [← pow_mul, ← pow_add]
    gcongr
    nlinarith

theorem slowest_apply (s : ℕ) : slowest s = 2 ^ 2 ^ ((s + 1) * s) := rfl

/-- The size of `slowest.polySameDim X` at level `s < m` is at most `(X + 2) ^ (2 ^ (m ^ 2))`. -/
theorem slowest_polySameDim_le_pow {X m : ℕ} (hm : s + 1 ≤ m) :
    slowest.polySameDim X s ≤ (X + 2) ^ 2 ^ m ^ 2 := by
  dsimp [polySameDim, slowest]
  rw [← pow_mul]
  gcongr
  nlinarith

/-- The size of `slowest` at level `s < m` is at most `2 ^ (2 ^ (m ^ 2))`. -/
theorem slowest_le_pow {m : ℕ} (hm : s + 1 ≤ m) : slowest s ≤ 2 ^ 2 ^ m ^ 2 := by
  simpa [polySameDim, slowest, pow_mul] using slowest_polySameDim_le_pow (X := 0) hm

-- The towers are never unfolded again: unification would try to evaluate them.
attribute [irreducible] slowest

/-- **A slow scale fits between two levels of a fast one.** If `s < r` and
`2 ^ ((t + 1) ^ 2) ≤ σ.dim r`, then some scale `τ` starts above `σ s` and stays below `σ (r + 1)` up
to its term `t`. So an induction with `t ≤ σ.dim s` steps, whose bounds are taken from `τ`, costs
only a fixed number of levels of a scale `σ` that absorbs exponentials. -/
theorem exists_growthScale_le_size {r : ℕ} (ht : 2 ^ (t + 1) ^ 2 ≤ σ.dim r)
    (hs : s < r := by omega) :
    ∃ τ : GrowthScale, (∀ k, σ s ≤ τ k) ∧ ∀ k ≤ t, τ k ≤ σ (r + 1) := by
  -- Take the slowest scale that starts above `σ s`.
  refine ⟨slowest.polySameDim (σ s), le_polySameDim _ _, fun k hk => ?_⟩
  have base_le : σ s + 2 ≤ σ r := le_size_of_level_le (add_le le_rfl (σ.two_le s)) hs
  calc slowest.polySameDim (σ s) k ≤ (σ s + 2) ^ 2 ^ (t + 1) ^ 2 :=
        slowest_polySameDim_le_pow (by omega)
    _ ≤ σ (r + 1) := pow_le_size_succ_of_le_dim base_le ht

/-- Suppose that `2 ^ σ.dim r ≤ σ.dim (r + 1)` for all `r`. Then between `σ s` and `σ (s + 10)`
there is room for `σ.dim s` terms of another scale `τ`. The number ten is not sharp. -/
theorem DimAbsorbs.exists_growthScale_between_levels (hσ : σ.DimAbsorbs (2 ^ ·)) (s : ℕ) :
    ∃ τ : GrowthScale, (∀ t, σ s ≤ τ t) ∧ ∀ t ≤ σ.dim s, τ t ≤ σ (s + 10) := by
  have length_le : σ.dim s + 1 ≤ σ.dim (s + 1) := by linarith [σ.two_mul_dim_le s, σ.two_le_dim s]
  have square_le : (σ.dim s + 1) ^ 2 ≤ σ.dim (s + 4) :=
    hσ.pow_le_dim_add_three length_le (σ.two_le_dim _)
  exact exists_growthScale_le_size (le_dim_of_level_le (hσ _ _ square_le) (by omega))

end GrowthScale
