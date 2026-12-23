import Definitions.Size.Tower
import Lib.Growth.Scale

/-!
# Towers of twos and the Ackermann scales

This file provides the fast-growing bounds in which the final theorems state their effective
constants, such as `ack 8 (g + 5)`. The *row* `ack m` of the Ackermann function iterates the row
before: `ack 0 x = x + 1`, `ack (m + 1) 0 = ack m 1` and
`ack (m + 1) (x + 1) = ack m (ack (m + 1) x)`. So `ack 3 x = 2 ^ (x + 3) - 3`, and `ack 4 x + 3` is
a tower of `x + 3` twos. A proof goes up one row when it repeats a bound of row `m` a number of
times that depends on the data: each time costs one step there (`ack_le_ack_succ_succ`).

A scale `σ` (`GrowthScale`) has dimensions `σ.dim s` and sizes `σ s`; a number has level `s` if it
is at most `σ s`. It *absorbs* `f` if `x ≤ σ s` implies `f x ≤ σ.dim (s + 1)`. Two kinds are
defined:
* `fixedTower h` has as size a tower of `h + 3` twos with `s` on top, the number `tower (h + 3) s`;
* `ackermann m`, for `m ≥ 4`, has size and dimension `ack (m + 1) s`, and absorbs `ack m`.

The theorems on curves and the descent on subvarieties use the fixed scale `Size.𝒮 = ackermann 4`.

From row `5` on, an argument up to `2 ^ 64 (g + 2) ^ 2` costs one row
(`Growth.ack_le_ack_succ_of_le_mul_sq`), so levels linear in `x` give bounds `ack m x`
(`exists_absorbs_le_ack`), and levels that are sizes cost one more step
(`Growth.ack_ack_add_le_ack_succ`). Many levels of a slower scale fit into one or two of `σ`
(`Absorbs.exists_between`, `Absorbs.exists_absorbed_growthScale_of_ack_succ`,
`Absorbs.exists_absorbs_id`).
-/

namespace Growth

/-! ### Towers of twos -/

/-- The recursion of `tower` determines it. -/
theorem eq_tower {f : ℕ → ℕ → ℕ} (zero : ∀ x, f 0 x = x)
    (succ : ∀ k x, f (k + 1) x = 2 ^ f k x) : f = tower := by
  ext k x
  induction k with
  | zero => exact zero x
  | succ k ih => rw [succ, ih, tower]

theorem tower_eq_iterate (k x : ℕ) : tower k x = (2 ^ ·)^[k] x := by
  rw [← eq_tower (fun _ => rfl) (Function.iterate_succ_apply' _)]

theorem tower_tower (k l x : ℕ) : tower k (tower l x) = tower (k + l) x := by
  simp only [tower_eq_iterate, Function.iterate_add_apply]

theorem tower_strictMono (k : ℕ) : StrictMono (tower k) :=
  funext (tower_eq_iterate k) ▸ (pow_right_strictMono₀ one_lt_two).iterate k

@[gcongr]
theorem tower_mono {k l x y : ℕ} (hkl : k ≤ l) (hxy : x ≤ y) : tower k x ≤ tower l y :=
  calc tower k x ≤ tower k y := (tower_strictMono k).monotone hxy
    _ ≤ tower l y :=
      monotone_nat_of_le_succ (f := (tower · y)) (fun _ => Nat.lt_two_pow_self.le) hkl

/-- In a tower with at least one two, adding `n` to the top entry multiplies the value by at least
`2 ^ n`. -/
theorem two_pow_mul_tower_le (k n x : ℕ) : 2 ^ n * tower (k + 1) x ≤ tower (k + 1) (x + n) := by
  rw [tower, tower, ← pow_add, add_comm x]
  exact Nat.pow_le_pow_right two_pos ((tower_strictMono k).add_le_nat n x)

theorem le_tower (k x : ℕ) : x ≤ tower k x := tower_mono k.zero_le le_rfl

/-! ### Comparison with the rows of the Ackermann function -/

theorem two_pow_le_ack_three (x : ℕ) : 2 ^ x ≤ ack 3 x := by
  rw [ack_three, pow_add]
  omega

/-- Applying `ack m` costs one step in the row `m + 1`. -/
theorem ack_le_ack_succ_succ {m s x : ℕ} (hx : x ≤ ack (m + 1) s) : ack m x ≤ ack (m + 1) (s + 1) :=
  (ack_mono_right m hx).trans_eq (ack_succ_succ m s).symm

/-- The power `x ^ x` is at most the second iterate of `ack 3` at `x`. -/
theorem pow_self_le_ack_three (x : ℕ) : x ^ x ≤ ack 3 (ack 3 x) :=
  have square_le : x * x ≤ ack 3 x := by
    grind [ack_three, x.sq_le_two_pow_succ]
  calc x ^ x ≤ 2 ^ (x * x) := x.pow_le_two_pow_mul x
    _ ≤ 2 ^ ack 3 x := Nat.pow_le_pow_right two_pos square_le
    _ ≤ ack 3 (ack 3 x) := two_pow_le_ack_three _

/-- From the row `m = 4` on, `ack m x` is at least `x ^ x`. -/
theorem pow_self_le_ack {m : ℕ} (hm : 4 ≤ m) (x : ℕ) : x ^ x ≤ ack m x := by
  refine le_trans ?_ (ack_mono_left x hm)
  rcases x with _ | x
  · exact ack_pos 4 0
  calc (x + 1) ^ (x + 1) ≤ ack 3 (ack 3 (x + 1)) := pow_self_le_ack_three _
    _ ≤ ack 4 (x + 1) := ack_le_ack_succ_succ (ack_succ_right_le_ack_succ_left 3 x)

/-- The value `ack 5 x` is at least `x + 65533`. The number `65533` is `ack 5 0`. -/
theorem add_le_ack_five (x : ℕ) : x + 65533 ≤ ack 5 x := by
  have zero : ack 5 0 = 65533 := by
    rw [ack_succ_zero, ack_succ_succ, ack_succ_zero, ack_three, ack_three]
    norm_num
  simpa [zero, add_comm] using (ack_strictMono_right 5).add_le_nat x 0

/-- **A quadratic argument costs one row.** If `t ≤ 2 ^ 64 * (g + 2) ^ 2` and `m ≥ 5`, then
`ack m t ≤ ack (m + 1) (g + 1)`. The constant `2 ^ 64` is not sharp; it is a round number that
covers the polynomials to which the lemma is applied. -/
theorem ack_le_ack_succ_of_le_mul_sq {m t g : ℕ} (ht : t ≤ 2 ^ 64 * (g + 2) ^ 2)
    (hm : 5 ≤ m := by omega) : ack m t ≤ ack (m + 1) (g + 1) := by
  have large := add_le_ack_five g
  set x := ack 5 g
  apply ack_le_ack_succ_succ
  calc t ≤ x ^ 64 * x ^ 2 := ht.trans (by gcongr <;> omega)
    _ ≤ x ^ x := (pow_add ..).ge.trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ ack 5 (g + 1) := (pow_self_le_ack le_rfl x).trans_eq (ack_succ_succ 4 g).symm
    _ ≤ ack (m + 1) g := (ack_mono_left _ hm).trans (ack_succ_right_le_ack_succ_left m g)

/-- **Two applications of a row cost two steps in the next row.** If `t + b ≤ 2 ^ 64 * (g + 2)` and
`m ≥ 5`, then `ack m (ack m t + b) ≤ ack (m + 1) (g + 2)`. -/
theorem ack_ack_add_le_ack_succ {m t b g : ℕ} (le : t + b ≤ 2 ^ 64 * (g + 2))
    (hm : 5 ≤ m := by omega) : ack m (ack m t + b) ≤ ack (m + 1) (g + 2) := by
  apply ack_le_ack_succ_succ
  calc ack m t + b
    _ ≤ ack m (b + t) := (add_comm ..).trans_le ((ack_strictMono_right m).add_le_nat ..)
    _ ≤ ack (m + 1) (g + 1) := ack_le_ack_succ_of_le_mul_sq (by lia)

end Growth

namespace GrowthScale

open Growth

/-! ### The scale of towers of a fixed height -/

/-- In any scale `σ`, multiplying `tower (h + 1) (σ s)` by a number up to `2 ^ σ s` costs one
level. -/
theorem mul_tower_le (σ : GrowthScale) {s h x : ℕ} (hx : x ≤ 2 ^ σ s) :
    x * tower (h + 1) (σ s) ≤ tower (h + 1) (σ (s + 1)) := by
  grw [hx, two_pow_mul_tower_le, σ.add_le le_rfl le_rfl]

/-- The scale of towers of a fixed height: its size at level `s` is `tower (h + 3) s` and its
dimension is `tower (h + 2) s`. It is used for bounds that are towers of a given height, since going
up one level only adds one to the top entry. -/
def fixedTower (h : ℕ) : GrowthScale where
  dim := tower (h + 2)
  size := tower (h + 3)
  two_le_dim _ := Nat.le_self_pow (Nat.two_pow_pos _).ne' 2
  dim_le_size _ := tower_mono (by omega) le_rfl
  two_mul_dim_le := two_pow_mul_tower_le (h + 1) 1
  size_pow_dim_le s :=
    calc tower (h + 3) s ^ tower (h + 2) s = 2 ^ 2 ^ (2 ^ 1 * tower (h + 1) s) := by
          simp only [tower, pow_one, two_mul, pow_add, pow_mul]
      _ ≤ 2 ^ 2 ^ tower (h + 1) (s + 1) := by grw [two_pow_mul_tower_le]

/-! ### Scales made of a row -/

/-- The scale whose sizes and dimensions both equal a given sequence `u` with `2 ≤ u s` and
`u s ^ u s ≤ u (s + 1)`. -/
def ofPowSelfLE (u : ℕ → ℕ) (two_le : ∀ s : ℕ, 2 ≤ u s)
    (step : ∀ s : ℕ, u s ^ u s ≤ u (s + 1)) : GrowthScale where
  dim := u
  size := u
  two_le_dim := two_le
  dim_le_size _ := le_rfl
  two_mul_dim_le s := by grw [two_le s, Nat.mul_le_pow (Nat.ne_of_gt (two_le s)), step]
  size_pow_dim_le := step

/-- The Ackermann scale: its size and its dimension at level `s` are both `ack (m + 1) s`. The
condition `4 ≤ m` ensures `x ^ x ≤ ack m x`. -/
def ackermann (m : ℕ) (hm : 4 ≤ m) : GrowthScale :=
  ofPowSelfLE (ack (m + 1)) (one_lt_ack_succ_left m)
    fun s => (pow_self_le_ack hm _).trans_eq (ack_succ_succ m s).symm

/-- On the scale `s ↦ ack (m + 1) s`, applying `ack m` costs one level. -/
theorem absorbs_ackermann {m : ℕ} (hm : 4 ≤ m) : (ackermann m hm).Absorbs (ack m) :=
  fun _ _ => ack_le_ack_succ_succ

/-! ### Scales that absorb a row -/

variable {σ : GrowthScale} {m n s a : ℕ}

theorem Absorbs.of_ack_le (hσ : σ.Absorbs (ack n)) (hmn : m ≤ n) : σ.Absorbs (ack m) :=
  hσ.mono fun x => ack_mono_left x hmn

theorem Absorbs.id_of_ack (hσ : σ.Absorbs (ack m)) : σ.Absorbs id :=
  hσ.mono fun x => (lt_ack_right m x).le

/-- If applying a row `ack (m + 3)` to a dimension costs one level, then so does `x ↦ 2 ^ x`. -/
theorem DimAbsorbs.two_pow_of_ack (hσ : σ.DimAbsorbs (ack (m + 3))) : σ.DimAbsorbs (2 ^ ·) :=
  fun s x hx => ((two_pow_le_ack_three x).trans (ack_mono_left x le_add_self)).trans (hσ s x hx)

/-- If each size of `σ` is at most the next dimension, and `a` has level `s`, then the tower of `k`
twos with `a` on top has level `s + 2 k`. -/
theorem Absorbs.tower_le (hσ : σ.Absorbs id) (ha : a ≤ σ s) (k : ℕ) :
    tower k a ≤ σ (s + 2 * k) := by
  rw [tower_eq_iterate]
  exact Nat.iterate_le_apply_add_mul
    (fun _ _ hx => hσ.le_of_le_two_pow (Nat.pow_le_pow_right two_pos hx)) ha k

/-- If `σ` absorbs `ack (m + 1)` with `m ≥ 4`, then there is a scale `τ` that absorbs `ack m` and
such that `x ≤ σ s` implies `τ x ≤ σ.dim (s + 1)`. So an argument that costs as many as `σ s` levels
of `τ` costs only a fixed number of levels of `σ`. -/
theorem Absorbs.exists_absorbed_growthScale_of_ack_succ (hσ : σ.Absorbs (ack (m + 1)))
    (hm : 4 ≤ m) :
    ∃ τ : GrowthScale, τ.Absorbs (ack m) ∧ σ.Absorbs τ :=
  ⟨ackermann m hm, absorbs_ackermann hm, hσ⟩

/-- **A scale between two rows.** If `4 ≤ k` and `k + 2 ≤ m`, then there is a scale `σ` that absorbs
`ack k` and has `σ t ≤ ack m x` at all levels `t < 10 ^ 19 x`. So a bound `σ t`, proved for
every scale that absorbs `ack k`, gives a bound in row `m`. The factor `10 ^ 19` exceeds the
levels that the proofs add, and is below the `2 ^ 64` of `Growth.ack_le_ack_succ_of_le_mul_sq`. -/
theorem exists_absorbs_le_ack (k m : ℕ) (hk : 4 ≤ k := by norm_num)
    (hm : k + 2 ≤ m := by norm_num) : ∃ σ : GrowthScale, σ.Absorbs (ack k) ∧
      ∀ {t x : ℕ}, t < 10 ^ 19 * x → σ t ≤ ack m x := by
  refine ⟨ackermann k hk, absorbs_ackermann hk, fun {t x} lt => ?_⟩
  obtain _ | x := x
  · omega
  exact (Growth.ack_le_ack_succ_of_le_mul_sq (by lia)).trans (ack_mono_left _ hm)

/-- **Many levels of a slower scale fit into one level.** If `σ` absorbs `ack (m + 2)` with `m ≥ 4`,
then there are a scale `τ` that absorbs `ack m` and a level `t` with `σ s ≤ τ t` and
`τ (t + 10 ^ 19) ≤ σ (s + 1)`. So an argument of cost up to `10 ^ 19` in `τ` costs one level of `σ`.
The number `10 ^ 19` exceeds the cost of the arguments on Shimura varieties that use this. -/
theorem Absorbs.exists_between (hσ : σ.Absorbs (ack (m + 2))) (s : ℕ) (hm : 4 ≤ m := by norm_num) :
    ∃ (τ : GrowthScale) (t : ℕ), τ.Absorbs (ack m) ∧ σ s ≤ τ t ∧ τ (t + 10 ^ 19) ≤ σ (s + 1) := by
  obtain ⟨τ, hτ, le⟩ := exists_absorbs_le_ack m (m + 2) hm le_rfl
  refine ⟨τ, σ s, hτ, τ.strictMono.le_apply, ?_⟩
  calc τ (σ s + 10 ^ 19) ≤ ack (m + 2) (σ s) := le (by linarith [σ.two_le s])
    _ ≤ σ (s + 1) := hσ.iterate_le le_rfl 1

/-- **A slower scale that still grows exponentially.** Let `σ` absorb `ack 4`, that is, let
`x ≤ σ s` imply `ack 4 x ≤ σ.dim (s + 1)`. Then there is a sequence of bounds (`GrowthScale`)
`τ` with `τ t ≤ τ.dim (t + 1)`, so that `2 ^ τ t ≤ τ (t + 2)`, and such that `a ≤ σ s` implies
`τ a ≤ σ (s + 2)`. So an induction that costs as many as `σ s` levels of `τ`, two for each
exponential, ends below `σ (s + 2)`. -/
theorem Absorbs.exists_absorbs_id (hσ : σ.Absorbs (ack 4)) :
    ∃ τ : GrowthScale, τ.Absorbs id ∧ ∀ {s a : ℕ}, a ≤ σ s → τ a ≤ σ (s + 2) := by
  -- Take the towers `u t = ack 4 (2 t)`. Each level adds two twos, which is enough for `x ↦ x ^ x`.
  let u (t : ℕ) := ack 4 (2 * t)
  have step (t) : u t ^ u t ≤ u (t + 1) :=
    calc u t ^ u t ≤ ack 3 (ack 3 (u t)) := pow_self_le_ack_three _
      _ = u (t + 1) := by simp only [u, mul_add_one, ack_succ_succ]
  let τ := ofPowSelfLE u (fun _ => one_lt_ack_succ_left 3 _) step
  refine ⟨τ, fun t _ hx => hx.trans (τ.mono t.le_succ), fun {s a} ha => ?_⟩
  have double : 2 * a ≤ σ (s + 1) := (two_mul a).trans_le (σ.add_le ha ha)
  exact hσ.iterate_le double 1

/-- A polynomial bound in a large number `X` is at most a pure power of `X`, with a dimension as
exponent: if `σ` absorbs `ack 4` on dimensions and `X ≥ σ s`, then the size of `σ.polySameDim X` at
any level `r` is at most `X ^ σ.dim (r + 5)`. -/
theorem DimAbsorbs.polySameDim_le_pow_dim {X r : ℕ} (hσ : σ.DimAbsorbs (ack 4)) (le : σ s ≤ X) :
    σ.polySameDim X r ≤ X ^ σ.dim (r + 5) := by
  have two_le : 2 ≤ X := (σ.two_le s).trans le
  have exponent_le : σ.dim r ^ (r + 1) ≤ σ.dim (r + 5) :=
    hσ.two_pow_of_ack.pow_le_dim_add_three (σ.dim_mono le_self_add)
      (le_dim_of_le_add_two (by omega))
  exact (σ.polySameDim_le_pow two_le _).trans (Nat.pow_le_pow_right (by omega) exponent_le)

end GrowthScale

/-! ### A fixed scale -/

namespace Size

/-- The bounds `𝒮 s = ack 5 s` for sizes and cardinalities, for arguments that need no particular
scale. They grow fast enough to pay for each step of elimination by a fixed number of levels. -/
def 𝒮 : GrowthScale := .ackermann 4 le_rfl

/-- One level of `𝒮` pays for `ack 4`. So local uniformisation and the constant
`inequalityConstant` in Vojta's inequality cost a fixed number of levels. -/
theorem absorbs_ack : 𝒮.Absorbs (ack 4) := GrowthScale.absorbs_ackermann le_rfl

/-- Each size of `𝒮` is at most the next dimension, so two levels pay for an exponential. -/
theorem absorbs_id : 𝒮.Absorbs id := absorbs_ack.id_of_ack

end Size
