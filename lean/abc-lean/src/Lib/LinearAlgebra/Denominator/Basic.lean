import Lib.LinearAlgebra.Integral.IntegerMatrix

/-!
# Denominators of rational numbers, vectors and matrices

This file has the elementary facts on clearing denominators over `ℚ`. The denominator `α.den` of a
rational matrix is the least common denominator of its entries. It divides `N` if and only if `N α`
is an integer matrix (`Matrix.den_dvd_iff_exists_map_intCast_eq_smul`). Clearing denominators also
shows that a vector outside a rational subspace is separated from it by a linear form with integer
coefficients (`Submodule.exists_int_dotProduct_ne_zero`), and that the real vectors `a / d` are
dense (`IsClosed.mem_of_forall_div_mem`).

Users include `Lib.LinearAlgebra.Denominator.Local` and `Lib.LinearAlgebra.Denominator.Projector`.
-/

/-! ### Numbers and vectors -/

namespace Rat

variable {x : ℚ} {N : ℕ}

/-- The denominator of a rational number `x` divides `N` if and only if `N x` is an integer. -/
theorem den_dvd_iff_exists_intCast_eq : x.den ∣ N ↔ ∃ z : ℤ, z = N * x := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c * x.num, by simp [mul_comm _ (c : ℚ), mul_assoc]⟩
  · rintro ⟨z, hz⟩
    have eq : N * x.num = x.den * z := by
      qify
      grind [x.mul_den_eq_num]
    exact_mod_cast x.isCoprime_num_den.symm.dvd_of_dvd_mul_right ⟨z, eq⟩

end Rat

variable {ι κ μ : Type*}

/-- Some positive integer multiple of a rational vector is an integer vector. -/
theorem Submodule.exists_intCast_eq_nsmul [Finite ι] (x : ι → ℚ) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : ι → ℤ, (↑) ∘ a = m • x := by
  obtain ⟨⟨d, hd⟩, integral⟩ :=
    IsLocalization.exist_integer_multiples_of_finite (Submonoid.pos ℤ) x
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_lt hd)
  choose a ha using integral
  exact ⟨m, Int.natCast_pos.mp hd, a, funext fun i ↦ by simpa using ha i⟩

/-- A closed set that contains all rational vectors `a / d` contains all vectors. -/
theorem IsClosed.mem_of_forall_div_mem [Finite κ] {S : Set (κ → ℝ)} (closed : IsClosed S)
    (mem : ∀ (d : ℕ) [NeZero d] (a : κ → ℤ), (a · / (d : ℝ)) ∈ S) (x) : x ∈ S := by
  refine closure_minimal ?_ closed (DenseRange.piMap (fun _ => Rat.denseRange_cast) x)
  rintro _ ⟨q, rfl⟩
  obtain ⟨d, pos, a, eq⟩ := Submodule.exists_intCast_eq_nsmul q
  have point (s) : (a s / d : ℝ) = q s := by
    simpa [div_eq_iff, pos.ne', mul_comm] using congr((($eq s : ℚ) : ℝ))
  simpa only [point] using! @mem d ⟨pos.ne'⟩ a

open Matrix in
/-- If a rational vector `x` lies outside a subspace `W`, some linear form with integer coefficients
vanishes on `W` but not at `x`. -/
theorem Submodule.exists_int_dotProduct_ne_zero [Fintype ι] {W : Submodule ℚ (ι → ℚ)} {x : ι → ℚ}
    (hx : x ∉ W) : ∃ c : ι → ℤ, (↑) ∘ c ⬝ᵥ x ≠ 0 ∧ ∀ z ∈ W, (↑) ∘ c ⬝ᵥ z = 0 := by
  classical
  obtain ⟨f, ne_zero, le⟩ := exists_le_ker_of_notMem hx
  obtain ⟨a, rfl⟩ := (dotProductEquiv ℚ ι).surjective f
  obtain ⟨m, pos, c, hc⟩ := exists_intCast_eq_nsmul a
  have multiple (z : ι → ℚ) : (↑) ∘ c ⬝ᵥ z = 0 ↔ a ⬝ᵥ z = 0 := by
    rw [hc, smul_dotProduct, smul_eq_zero_iff_right pos.ne']
  exact ⟨c, (multiple x).not.2 ne_zero, fun z hz ↦ (multiple z).2 (le hz)⟩

/-! ### Matrices -/

namespace Matrix

variable {α : Matrix ι κ ℚ} {β : Matrix κ μ ℚ} {N : ℕ}

/-- A relation `A = N α` between an integer and a rational matrix remains true in every division
ring of characteristic zero. -/
theorem map_intCast_eq_smul_map {A : Matrix ι κ ℤ} (eq : A.map (↑) = (N : ℚ) • α) {K : Type*}
    [DivisionRing K] [CharZero K] : A.map ((↑) : ℤ → K) = (N : K) • α.map (↑) :=
  ext fun i j => by simpa using congr(($eq i j : K))

/-- The image of `1 + N A` in a ring `R` is `1 + N A`. -/
theorem map_one_add_nsmul {R : Type*} [DecidableEq ι] [Ring R] (N : ℕ) (A : Matrix ι ι ℤ) :
    (1 + N • A).map ((↑) : ℤ → R) = 1 + (N : R) • A.map (↑) := by
  ext i j
  simp [Matrix.one_apply]

/-- The inclusion of `GL ι ℤ` into `GL ι ℚ`, as a group homomorphism. -/
abbrev GeneralLinearGroup.toRat {ι : Type} [Fintype ι] [DecidableEq ι] : GL ι ℤ →* GL ι ℚ :=
  map (Int.castRingHom ℚ)

variable [Fintype ι] [Fintype κ] [Fintype μ]

/-- The denominator of a rational matrix is positive. -/
theorem den_pos (α : Matrix ι κ ℚ) : 0 < α.den := α.den_ne_zero.bot_lt

/-- The denominator of a rational matrix `α` divides `N` if and only if `N α` is an integer
matrix. -/
theorem den_dvd_iff_exists_map_intCast_eq_smul : α.den ∣ N ↔ ∃ A :
    Matrix ι κ ℤ, A.map (↑) = (N : ℚ) • α := by
  simp only [den_dvd_iff, Rat.den_dvd_iff_exists_intCast_eq, Classical.skolem]
  exact exists_congr fun _ ↦ ext_iff

/-- Let `N` be a common denominator of the rational matrices `α` and `β`, and let the integer matrix
`u` be congruent to `1` modulo `L N²`. Then `α u β = α β + L B` for an integer matrix `B`, in every
field of characteristic zero. -/
theorem exists_mul_mul_eq_add_smul [DecidableEq κ] {L : ℕ} (hα : α.den ∣ N) (hβ : β.den ∣ N)
    {u : Matrix κ κ ℤ} (congr : u.map ((↑) : ℤ → ZMod (L * N ^ 2)) = 1) :
    ∃ B : Matrix ι μ ℤ, ∀ (K : Type) [Field K] [CharZero K],
      α.map ((↑) : ℚ → K) * u.map ((↑) : ℤ → K) * β.map ((↑) : ℚ → K) =
        (α * β).map (↑) + (L : K) • B.map (↑) := by
  -- With `u = 1 + L N² A`, we have `α u β = α β + L (N α) A (N β)`.
  obtain ⟨α', hα'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hα
  obtain ⟨β', hβ'⟩ := den_dvd_iff_exists_map_intCast_eq_smul.1 hβ
  obtain ⟨A, rfl⟩ := map_zmod_eq_one_iff.1 congr
  refine ⟨α' * A * β', fun K _ _ ↦ ?_⟩
  simp only [map_one_add_nsmul, map_mul_intCast, map_mul_ratCast, map_intCast_eq_smul_map hα',
    map_intCast_eq_smul_map hβ', Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_smul,
    Matrix.smul_mul]
  module

end Matrix
