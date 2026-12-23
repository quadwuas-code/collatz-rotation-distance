import Lib.Elimination.Arithmetic.HeightBound
import Lib.Elimination.Polynomial.Ball
import Lib.NumberField.Approximation.Strong
import Lib.NumberField.House.Ball

/-!
# Values of bounded polynomials at integers of bounded house

This file relates the house in a number field `F` (the largest absolute value of a conjugate) to
polynomials of bounded size. An integer polynomial has *size* `g` if its degree is at most `g` and
its `ℓ¹`-norm at most `2 ^ g`. The values of such polynomials at elements of a set `S` form
`Size.smallPolyValues g S`; substituting variables and constants from `S` gives the polynomials
`smallPolysOver g S σ`.

For `B ≥ 0`, a value at integers of house at most `exp B` has house at most `exp (g (B + 1))`
(`Subring.eval_mem_logHouseBall`), and values at points of bounded height have bounded height
(`Size.absLogHeight₁_aeval_le_of_mem_smallPolysOver`). A polynomial over `F` of bounded degree,
with coefficients of bounded height, has a nonzero multiple of bounded size over the integers of
bounded house (`Size.exists_C_mul_mem_smallPolysOver`): one chooses small integral coordinates for
the projective point of its coefficients (`Size.exists_mul_mem_logHouseBall`). This is used in
`New.WittVanishing`, `New.Vojta.TangentVectors`, `Lib.Approximation.AdelicBox` and for the height
bounds on curves.
-/

open MvPolynomial NumberField Real Size IsDedekindDomain

variable {F : Type} [Field F] [NumberField F] {g : ℕ} {B : ℝ}

namespace Subring

variable {R : Subring (𝓞 F)}

open scoped NumberField.House in
/-- Let `B ≥ 0` and `Λ ≤ B`, and let `P` have size `g` over the elements of the subring `R` of house
at most `exp Λ`. At a point with coordinates in `R` of house at most `exp B`, the value of `P` lies
in `R` and has house at most `exp (g (B + 1))`. -/
theorem eval_mem_logHouseBall {σ : Type*} {Λ : ℝ} {P : MvPolynomial σ (𝓞 F)} {z : σ → 𝓞 F}
    (hP : P ∈ smallPolysOver g (R.logHouseBall Λ) σ) (hB : 0 ≤ B) (hΛ : Λ ≤ B)
    (hz : ∀ i, z i ∈ R.logHouseBall B) : eval z P ∈ R.logHouseBall (g * (B + 1)) := by
  -- The value is a polynomial of size `g` in elements of house at most `exp B`.
  have mem : eval z P ∈ smallPolyValues g (R.logHouseBall B) := smallPolyValues_mono le_rfl
    (Set.union_subset (R.logHouseBall_mono hΛ) (Set.range_subset_iff.2 hz))
    (eval_mem_smallPolyValues hP z)
  -- The house is a norm on the ring of integers.
  refine ⟨smallPolyValues_subset_subring (Set.sep_subset _ _) mem, ?_⟩
  calc ‖eval z P‖ ≤ (2 ^ g : ℕ) * exp B ^ g :=
        mem.seminorm_le_mul_pow (normRingSeminorm (𝓞 F)) (norm_one (α := 𝓞 F)).le
          (one_le_exp hB) fun _ ↦ And.right
    _ = (exp B * 2) ^ g := by simp [mul_pow, mul_comm]
    _ ≤ exp (g * (B + 1)) := by grw [exp_nat_mul, exp_add, exp_one_gt_two]

end Subring

namespace Size

variable {σ α : Type*} {Λ : ℝ}

/-- An integer of house at most `exp Λ` has absolute value at most `exp Λ` at the infinite places
and at most `1` at the finite places. -/
theorem abs_le_of_mem_logHouseBall {R : Subring (𝓞 F)} {y : 𝓞 F} (hy : y ∈ R.logHouseBall Λ)
    (w : Place F) : w.abs (y : F) ≤ exp (w.arch * Λ) :=
  isIntegral_and_house_le_iff.1 ⟨y.isIntegral_coe, hy.2⟩ w

/-- Let `Λ ≥ 0`. Let `P` come from an integer polynomial of degree at most `g` and `ℓ¹`-norm at
most `2 ^ g` by substituting variables and elements of a subring `R` of `𝓞 F` of house at most
`exp Λ`. The value at `x` has height at most `g (h(x) + Λ + 1)`, for the affine height `h(x)`. -/
theorem absLogHeight₁_aeval_le_of_mem_smallPolysOver [Finite σ] {R : Subring (𝓞 F)} (hΛ : 0 ≤ Λ)
    {P : MvPolynomial σ (𝓞 F)} (hP : P ∈ smallPolysOver g (R.logHouseBall Λ) σ) (x : σ → F) :
    absLogHeight₁ (aeval x P) ≤ g * (affineAbsLogHeight x + (Λ + 1)) := by
  -- At each place the coordinates are at most `exp (m w)` and the constants `exp (Λ w.arch)`.
  obtain ⟨m, cost, abs_le⟩ := exists_isEffectiveOfDegreeLE_abs_le x
  let S := {a : F | ∀ w : Place F, w.abs a ≤ exp (m w + Λ * w.arch)}
  have mem : aeval x P ∈ smallPolyValues g S := by
    refine map_mem_smallPolyValues (aeval x) ?_ hP
    rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩) w
    · grw [← cost.nonneg w]
      simpa [mul_comm] using abs_le_of_mem_logHouseBall hc w
    · grw [← hΛ]
      simpa using abs_le w i
  -- The common bound has degree at most `h(x) + Λ`.
  have degree : IsEffectiveOfDegreeLE (affineAbsLogHeight x + Λ) fun w ↦ m w + Λ * w.arch := by
    simpa using! cost.add (isEffectiveOfDegreeLE_arch.const_mul hΛ)
  rw [← add_assoc, absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_le_of_abs_le_exp (fun _ ↦ mem) degree fun w a ha ↦ ha w

/-- **Integral coordinates of small house.** Let `B` exceed the height of the projective point `x`
by `logDegreeRootDiscr F`. Then `x` has a multiple `c • x` with `c ≠ 0` whose coordinates are
integers of house at most `exp B`. -/
theorem exists_mul_mem_logHouseBall {x : α → F} [Finite α]
    (hB : absLogHeight x + logDegreeRootDiscr F ≤ B) :
    ∃ c ≠ (0 : F), ∀ i, c * x i ∈ algebraMap (𝓞 F) F '' Subring.logHouseBall ⊤ B := by
  -- This is `exists_abs_pow_mul_le` for `N = 1`, where no prime is excluded.
  obtain ⟨c, hc, abs_le⟩ :
      ∃ c ≠ (0 : F), ∀ i (w : Place F), w.abs (c * x i) ≤ exp (w.arch * B) := by
    simpa using exists_abs_pow_mul_le one_ne_zero Set.finite_empty (x := x) (by simp)
      (by simpa using hB)
  choose integral house_le using fun i ↦ isIntegral_and_house_le_iff.2 (abs_le i)
  exact ⟨c, hc, fun i ↦ ⟨⟨c * x i, integral i⟩, ⟨trivial, house_le i⟩, rfl⟩⟩

/-- **Clearing denominators with small integers.** Let `P` have total degree at most `d` in `n`
variables and coefficients of absolute logarithmic height at most `H`. Some nonzero constant
multiple of `P` arises from a polynomial over `ℤ` of degree at most `g` and `ℓ¹`-norm at most
`2 ^ g` by substituting variables and integers of `F` with all conjugates at most `exp B`, for all
`g ≥ d n + 1 + d` and `B ≥ (d + 1) ^ n H + μ`. Here `(d + 1) ^ n` bounds the number of coefficients,
and `μ = 8 (1 + log [F : ℚ]) + log |D_F| / [F : ℚ]` comes from Minkowski's theorem. -/
theorem exists_C_mul_mem_smallPolysOver [Fintype σ] {P : MvPolynomial σ F} {d : ℕ} {H : ℝ}
    (degree : P.totalDegree ≤ d) (coeff : ∀ a, absLogHeight₁ (P.coeff a) ≤ H)
    (hg : d * Fintype.card σ + (1 + d) ≤ g)
    (hB : (d + 1) ^ Fintype.card σ * H + logDegreeRootDiscr F ≤ B) :
    ∃ c ≠ (0 : F), C c * P ∈ smallPolysOver g
      (algebraMap (𝓞 F) F '' Subring.logHouseBall ⊤ B) σ := by
  -- The coefficients form a point of small height; take integral coordinates of small house for it.
  have hH : 0 ≤ H := (absLogHeight₁_nonneg _).trans (coeff 0)
  have height_le : absLogHeight (fun a : P.support ↦ P.coeff a) ≤ (d + 1) ^ Fintype.card σ * H := by
    grw [absLogHeight_le_affineAbsLogHeight]
    exact mod_cast affineAbsLogHeight_le_mul
      (by simpa using card_support_le_pow_of_totalDegree_le degree) (coeff ·)
  obtain ⟨c, hc, coeff_mem⟩ := exists_mul_mem_logHouseBall (hB.trans' (by grw [height_le]))
  refine ⟨c, hc, ?_⟩
  rw [← smul_eq_C_mul]
  exact mem_smallPolysOver_of_totalDegree_le ((totalDegree_smul_le c P).trans degree)
    (fun a ha ↦ mem_smallPolyValues_self le_rfl (coeff_mem ⟨a, support_smul ha⟩)) hg

end Size
