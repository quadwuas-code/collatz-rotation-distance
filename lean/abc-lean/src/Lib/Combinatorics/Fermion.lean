import Lib.Analysis.SumBounds

/-!
# Fermionic operators on a ladder of levels

This file constructs fermionic creation and annihilation operators as matrices, for a tensor
decomposition (`Lib.Combinatorics.FermionSplit`) and for operators on differential forms. A state
marks each of finitely many modes as filled or empty. The operators that fill or empty a mode
satisfy the canonical anticommutation relations (`ladderOperator_anticomm`).

Then each of two letters `x` gets a mode at each level `0, …, 2 M`. A filled level above `M`, or an
empty one below `M`, has its distance from `M` as energy. Let `A x` be the sum of the annihilation
operators of `x`, and `D j y` the difference of the creation operators of `y` at the levels `j + 1`
and `j`. They anticommute (`annihilateLetter_mul_createDifference`), yet on the rows and columns of
states of energy less than `M` the telescoping sum `∑ j, A x * D j y` is `δ x y` times the identity
(`sum_annihilateLetter_mul_createDifference`). Chernoff's method bounds the number of states of low
energy independently of `M` (`log_card_lowEnergyStates_le`).

Reference: Jordan, Wigner 1928 (modes); Chernoff 1952; for the levels compare Claude, A 2^{o(n)}
time algorithm for 3-SAT, 2026, Thm B, App. B (on partitions), as in Majdoddin, arXiv 2610.41622,
§§3.5, 4.7.
-/

open Finset Real Function
open Fintype (equivFin)
open scoped Matrix

noncomputable section

namespace Fermion

/-! ### Modes -/

section Modes

variable {I : Type} [Fintype I] [DecidableEq I] {h : I → Bool} {μ ν : I} {b : Bool}
  {R : Type*} [CommRing R]

/-- The Jordan–Wigner sign of the mode `μ` in the state `h`: `-1` to the number of filled modes
before `μ`, in a fixed order of the modes (the unspecified one of `Fintype.equivFin`). -/
def sign (h : I → Bool) (μ : I) : ℤ := ∏ ν with equivFin I ν < equivFin I μ, if h ν then -1 else 1

variable (R) in
/-- The creation operator (`b = true`) or annihilation operator (`b = false`) of the mode `μ`, as a
matrix over `R` in the basis of states. It fills or empties the mode, with the Jordan–Wigner sign,
and is zero on the states where the mode is already filled or empty. -/
def ladderOperator (μ : I) (b : Bool) : Matrix (I → Bool) (I → Bool) R :=
  .of fun g h => if h μ ≠ b ∧ g = update h μ b then sign h μ else 0

/-- Switching the mode `ν` changes the sign of exactly the modes after `ν`. -/
theorem sign_update (ne : h ν ≠ b) (μ : I) :
    sign (update h ν b) μ = (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ := by
  have factor (i) : (if update h ν b i then -1 else 1 : ℤ) =
      (if i = ν then -1 else 1) * if h i then -1 else 1 := by grind
  simp only [sign, factor, prod_mul_distrib, prod_ite_eq', mem_filter_univ]

/-- A product of two operators switches first the mode `ν` and then the mode `μ`, and is zero if one
of them is found already switched. Its sign is the product of the signs of the two modes in the
first state, negated if `ν` comes before `μ`. -/
theorem ladderOperator_mul_apply (μ ν : I) (b b' : Bool) (g h : I → Bool) :
    (ladderOperator R μ b * ladderOperator R ν b') g h =
      if h ν ≠ b' ∧ update h ν b' μ ≠ b ∧ g = update (update h ν b') μ b then
        (if equivFin I ν < equivFin I μ then -1 else 1) * sign h μ * sign h ν else 0 := by
  -- The only intermediate state is `update h ν b'`, where `sign_update` gives the sign of `μ`.
  by_cases state : h ν = b' <;>
    simp [Matrix.mul_apply, ladderOperator, ite_and, sign_update, state]

/-- **The canonical anticommutation relations.** The creation and the annihilation operator of one
mode have anticommutator one, and all other pairs of these operators anticommute. -/
theorem ladderOperator_anticomm (μ ν : I) (b b' : Bool) :
    ladderOperator R μ b * ladderOperator R ν b' + ladderOperator R ν b' * ladderOperator R μ b =
      if μ = ν ∧ b ≠ b' then 1 else 0 := by
  ext g h
  rw [Matrix.add_apply]
  obtain rfl | ne := eq_or_ne μ ν
  · rw [ladderOperator_mul_apply, ladderOperator_mul_apply]
    obtain rfl | differ := eq_or_ne b b'
    · -- The second operator finds the mode already switched, so both products vanish.
      simp
    -- Exactly one product switches the mode and switches it back, with the same sign twice.
    have square : sign h μ * sign h μ = 1 := prod_mul_distrib.symm.trans (prod_eq_one (by grind))
    have state : h μ = b ∨ h μ = b' := by grind [cases Bool]
    obtain rfl | rfl := state <;> simp [differ, differ.symm, square, Matrix.one_apply]
  · -- Both products make the same two switches, and the order of the two modes gives a minus sign
    -- to exactly one of them.
    have cancel : (ladderOperator R μ b * ladderOperator R ν b') g h =
        -(ladderOperator R ν b' * ladderOperator R μ b) g h := by
      simp only [ladderOperator_mul_apply, update_of_ne ne, update_of_ne ne.symm, update_comm ne]
      obtain lt | lt := ((equivFin I).injective.ne ne).lt_or_gt <;>
        simp [lt, lt.not_gt, neg_ite, and_left_comm, mul_comm]
    simp [cancel, ne]

/-- The adjoint of a creation operator is the annihilation operator of the same mode. -/
theorem star_ladderOperator [StarRing R] (μ : I) :
    star (ladderOperator R μ true) = ladderOperator R μ false := by
  ext g h
  by_cases filled : g μ = false ∧ h = update g μ true
  · simp [ladderOperator, filled, sign_update, update_eq_self_iff.2]
  · have : ¬ (h μ = true ∧ g = update h μ false) := fun emptied =>
      filled (by simp [emptied, update_eq_self_iff.2])
    simp [ladderOperator, *]

end Modes

/-! ### Levels -/

variable {M N : ℕ}

/-- A basis state of a system of fermions, given by its occupation numbers. A particle has one of
two species (its *letter*) and a position `0, …, 2 M` on a ladder (its *level*). Each pair of a
level and a letter is a *mode*, which holds at most one particle; the state marks it as filled
(`true`) or empty (`false`). The ladder has `M` levels on each side of the middle level `M`. As in
the Dirac sea, the energy is zero when those below are filled and those above are empty
(`energy`). -/
abbrev State (M : ℕ) : Type := Fin (2 * M + 1) × Fin 2 → Bool

/-- The energy of a state: the sum of the distances from `M` of the levels of its empty modes below
`M` and of its filled modes above `M`. So `M` plays the part of the Fermi level. -/
def energy (h : State M) : ℕ :=
  ∑ μ with h μ ≠ decide (μ.1 < M), (μ.1 - M : ℤ).natAbs

variable (M) in
/-- The operator that takes out the letter `x`: the sum of its annihilation operators over all
levels. -/
def annihilateLetter (x : Fin 2) : Matrix (State M) (State M) ℤ :=
  ∑ k, ladderOperator ℤ (k, x) false

/-- The creation operator of the letter `y` at level `j + 1` minus that at level `j`. -/
def createDifference (j : Fin (2 * M)) (y : Fin 2) : Matrix (State M) (State M) ℤ :=
  ladderOperator ℤ (j.succ, y) true - ladderOperator ℤ (j.castSucc, y) true

/-- The anticommutator of `annihilateLetter M x` and a creation operator of the letter `y` is one if
`x = y` and zero otherwise, whatever the level. -/
theorem annihilateLetter_mul_ladderOperator (x y : Fin 2) (k : Fin (2 * M + 1)) :
    annihilateLetter M x * ladderOperator ℤ (k, y) true =
      (if x = y then 1 else 0) - ladderOperator ℤ (k, y) true * annihilateLetter M x := by
  simp [annihilateLetter, eq_sub_iff_add_eq, sum_mul, mul_sum, ← sum_add_distrib,
    ladderOperator_anticomm, ite_and]

/-- The operators `annihilateLetter M x` and `createDifference j y` anticommute, also for
`x = y`. -/
theorem annihilateLetter_mul_createDifference (x y : Fin 2) (j : Fin (2 * M)) :
    annihilateLetter M x * createDifference j y = createDifference j y * -annihilateLetter M x := by
  simp only [createDifference, mul_sub, annihilateLetter_mul_ladderOperator]
  noncomm_ring

/-- Filling an empty mode at the level `k` raises the energy by `k - M`. -/
theorem energy_add_eq_of_ladderOperator_ne_zero {μ} {g h : State M}
    (ne : ladderOperator ℤ μ true g h ≠ 0) : energy g + M = energy h + μ.1 := by
  obtain ⟨was_empty, rfl⟩ : h μ = false ∧ g = update h μ true := by
    simpa using (ite_ne_right_iff.1 ne).1
  -- Only the contribution of `μ` changes: it falls by `M - k` or rises by `k - M`.
  simp only [energy, sum_filter, ← add_sum_erase _ _ (mem_univ μ)]
  rw [sum_congr rfl fun ν hν => by rw [update_of_ne (ne_of_mem_erase hν)]]
  grind

/-- Between states of energy less than `M`, putting in the letter `y` by a difference of creation
operators and then taking out the letter `x`, summed over all levels `j`, is the identity if `x = y`
and zero otherwise. So a letter passes through a state without changing it. -/
theorem sum_annihilateLetter_mul_createDifference {g h : State M}
    (hg : energy g < M) (hh : energy h < M) (x y : Fin 2) :
    ∑ j : Fin (2 * M), (annihilateLetter M x * createDifference j y) g h =
      if h = g ∧ x = y then 1 else 0 := by
  -- The sum telescopes to the highest and the lowest level. Filling the highest level raises the
  -- energy by `M`, which `g` does not have, and filling the lowest level lowers it by `M`, which
  -- `h` does not have.
  let create (k : Fin (2 * M + 1)) := ladderOperator ℤ (k, y) true
  have telescope : ∑ j, createDifference j y = create (.last _) - create 0 := by
    simp only [createDifference, sum_sub_distrib, sub_eq_sub_iff_add_eq_add]
    rw [add_comm, ← Fin.sum_univ_succ create, Fin.sum_univ_castSucc, add_comm]
  have highest (k) : create (.last _) g k = 0 := of_not_not fun ne => by
    have : energy g + M = energy k + 2 * M := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  have lowest (k) : create 0 k h = 0 := of_not_not fun ne => by
    have : energy k + M = energy h := energy_add_eq_of_ladderOperator_ne_zero ne
    omega
  calc _ = ((if x = y then 1 else 0) - create (.last _) * annihilateLetter M x -
          annihilateLetter M x * create 0) g h := by
        rw [← Matrix.sum_apply, ← mul_sum, telescope, mul_sub, annihilateLetter_mul_ladderOperator]
    _ = (if x = y then 1 else 0 : Matrix _ _ ℤ) g h := by simp [Matrix.mul_apply, highest, lowest]
    _ = _ := by by_cases same : x = y <;> simp [same, Matrix.one_apply, eq_comm]

/-- If the operator `createDifference j y` has a nonzero entry from the state `h` to the state `g`,
then `energy g - energy h` is `j - M` or `j + 1 - M`. -/
theorem energy_mem_Icc_of_createDifference_ne_zero {j : Fin (2 * M)} {y : Fin 2} {g h : State M}
    (ne : createDifference j y g h ≠ 0) :
    energy g + M ∈ Set.Icc (energy h + j) (energy h + j + 1) := by
  -- The difference of creation operators fills the level `j + 1` or `j`.
  obtain upper | lower : ladderOperator ℤ (j.succ, y) true g h ≠ 0 ∨
      ladderOperator ℤ (j.castSucc, y) true g h ≠ 0 :=
    not_and_or.1 fun zero => ne (by simp [createDifference, zero])
  · simp [energy_add_eq_of_ladderOperator_ne_zero upper, add_assoc]
  · simp [energy_add_eq_of_ladderOperator_ne_zero lower]

/-! ### Counting states -/

variable {β : ℝ}

variable (M N) in
/-- The lists of `N` states whose total energy is at most `m`. -/
abbrev lowEnergyStates (m : ℕ) : Finset (Fin N → State M) := {h | ∑ i, energy (h i) ≤ m}

/-- There is a list of states of energy at most `m`: the state filled exactly below level `M` has
energy zero. -/
theorem lowEnergyStates_nonempty (m : ℕ) : (lowEnergyStates M N m).Nonempty :=
  ⟨fun _ μ => μ.1 < M, by simp [energy]⟩

/-- **Chernoff's method**, for one count. For every `β > 0`, the logarithm of the number of lists of
`N` states with energy at most `m` is at most `β m + 2 N (1 + 2 / β)`, where `2` is the number of
letters. -/
theorem log_card_lowEnergyStates_le (hβ : 0 < β) (m : ℕ) :
    log #(lowEnergyStates M N m) ≤ β * m + N * (2 * (1 + 2 / β)) := by
  -- Give a list the weight `x ^ energy`. The modes are independent. A mode at the level `k` has the
  -- energy `0` for one occupation `c` and `d = |k - M|` for the other: weights `1` and `x ^ d`.
  let x := exp (-β)
  have level (c : Bool) (d : ℕ) : ∑ b, x ^ (if b ≠ c then d else 0) ≤ exp (x ^ d) := by
    cases c <;> simp [add_comm (1 : ℝ), add_one_le_exp]
  have weights : ∑ k : Fin (2 * M + 1), x ^ (k - M : ℤ).natAbs ≤ 1 + 2 / β := by
    grw [← sum_exp_neg_pow_natAbs_le hβ (univ.image fun k : Fin (2 * M + 1) => k - M),
      sum_image (by grind [Set.InjOn])]
  rw [log_le_iff_le_exp (mod_cast (lowEnergyStates_nonempty m).card_pos), exp_add,
    ← inv_mul_le_iff₀ (exp_pos _)]
  calc _ = #(lowEnergyStates M N m) • x ^ m := by simp [x, ← exp_nat_mul, exp_neg, mul_comm]
    _ ≤ ∑ h : Fin N → State M, x ^ ∑ i, energy (h i) :=
        (card_nsmul_le_sum _ _ _ fun h hh =>
          pow_le_pow_of_le_one (exp_nonneg _) (by simpa [x] using hβ.le) (mem_filter.1 hh).2).trans
          (sum_le_univ_sum_of_nonneg fun _ => by positivity)
    _ = (∏ μ : Fin (2 * M + 1) × Fin 2,
          ∑ b, x ^ if b ≠ decide (μ.1 < M) then (μ.1 - M : ℤ).natAbs else 0) ^ N := by
        -- Expand the product over the modes and the power.
        simp only [energy, sum_filter, ← prod_pow_eq_pow_sum, Fintype.prod_sum, Fintype.sum_pow]
    _ ≤ exp (N * (2 * (1 + 2 / β))) := by
        -- Bound each factor by `level`, and add up the exponents of each letter by `weights`.
        grw [level, ← exp_sum, ← exp_nat_mul, Fintype.sum_prod_type_right, weights, sum_const]
        simp [mul_add]

variable (M N) in
/-- Let `S m` be the logarithm of the number of lists of `N` states with energy at most `m`, and let
`0 < β ≤ 1`. There is an `m` at which `S m - β m` is at least as large as at all `k ≤ D`, and
`β m ≤ S m ≤ 24 N / β` there. The constant `24` is twice `12`, as the last term of Chernoff's bound
at `β / 2` is at most `12 N / β`. -/
theorem exists_log_card_lowEnergyStates_le (hβ : β ∈ Set.Ioc 0 1) (D : ℕ) : ∃ m : ℕ,
    log #(lowEnergyStates M N m) ∈ Set.Icc (β * m) (N * (24 / β)) ∧
      ∀ k ≤ D, log #(lowEnergyStates M N k) - β * k ≤ log #(lowEnergyStates M N m) - β * m := by
  -- Take the maximum of the difference `e`. It is at least `e 0 ≥ 0`.
  let e (m : ℕ) := log #(lowEnergyStates M N m) - β * m
  obtain ⟨m, -, largest⟩ := Set.exists_max_image _ e (Set.finite_Iic D) Set.nonempty_Iic
  have nonneg : 0 ≤ e m := .trans (by simpa [e] using log_natCast_nonneg _) (largest 0 D.zero_le)
  have chernoff := calc log #(lowEnergyStates M N m)
    _ ≤ β / 2 * m + N * (2 * (2 / β + 2 / (β / 2))) := by
        grw [log_card_lowEnergyStates_le (half_pos hβ.1),
          ← (one_le_div hβ.1).2 (hβ.2.trans one_le_two)]
    _ = β / 2 * m + 12 * N / β := by field
  exact ⟨m, ⟨sub_nonneg.1 nonneg, by linear_combination 2 * chernoff + nonneg⟩, largest⟩

end Fermion
