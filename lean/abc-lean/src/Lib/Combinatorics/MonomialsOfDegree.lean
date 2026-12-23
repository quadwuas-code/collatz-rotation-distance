import Lib.Polynomial.Homogeneous.Homogenize

/-!
# Counting monomials, and polynomial relations from slow growth

This file counts monomials in finitely many variables and deduces that functions whose products span
few dimensions satisfy a polynomial relation. Let `K` be a field and `L` a linear map on the
polynomials over `K` in at least `d + 2` variables, such as evaluation at a family of functions. If
`k ≥ (d + 1)! δ` and the images of the forms of degree `k` span at most `δ (k + 1) ^ d` dimensions,
then `L` vanishes at a nonzero form of degree `k`
(`MvPolynomial.exists_isHomogeneous_map_eq_zero_of_rank_le`). The reason is that there are at
least `(k + 1) ^ (d + 1) / (d + 1)!` monomials of degree `k` in `d + 2` or more variables.

This gives a weak form of Perron's theorem, without his sharp bound: in a filtered algebra whose
dimensions grow like `D ^ n`, any `n + 1` elements have a nonzero relation of bounded degree
(`exists_totalDegree_le_map_eq_zero_of_rank_le`).
For polynomials of degree at most `g` in `n` variables a crude bound is `((n + 1) (g + 1)) ^ n`
(`perron_exists_relation_totalDegree_le`). The file is used for bounds on components of varieties,
and for degrees and volumes of divisors.

Reference: Perron 1927, Satz 57, as cited in D'Andrea, Krick, Sombra, arXiv 1103.4561, after Thm
0.4.
-/

open Finset

/-! ### Upper bounds -/

/-- There are at most `(D + 1) ^ card σ` nonconstant monomials of degree at most `D`. -/
theorem Finsupp.exists_finset_degree_le_card_le_pow (σ : Type*) [Fintype σ] (D : ℕ) :
    ∃ M : Finset (σ →₀ ℕ), M.card ≤ (D + 1) ^ Fintype.card σ ∧
      ∀ a, a ∈ M ↔ a ≠ 0 ∧ a.degree ≤ D := by
  classical
  refine ⟨{a ∈ univ.finsupp fun _ : σ ↦ Iic D | a ≠ 0 ∧ a.degree ≤ D},
    (card_filter_le ..).trans (by simp), fun a ↦ ?_⟩
  simpa [mem_finsupp_iff] using fun _ le i ↦ (le_degree i a).trans le

/-! ### Polynomial growth gives relations -/

/-- There are at least `(k + 1)ⁿ / n!` monomials of degree `k` in `n + 1` variables. -/
theorem Nat.succ_pow_le_factorial_mul_choose (k n : ℕ) :
    (k + 1) ^ n ≤ n.factorial * (k + n).choose n :=
  (Nat.pow_succ_le_ascFactorial _ _).trans_eq (Nat.ascFactorial_eq_factorial_mul_choose _ _)

/-- Replacing `k` by `w * k` multiplies the bound `(k + 1) ^ d` by at most `(w + 1) ^ d`. -/
theorem Nat.mul_add_one_pow_le (w k d : ℕ) : (w * k + 1) ^ d ≤ (w + 1) ^ d * (k + 1) ^ d := by
  rw [← mul_pow]
  gcongr
  linarith [w.zero_le, k.zero_le]

namespace MvPolynomial

variable {ι K M : Type*} [Field K] [AddCommGroup M] [Module K M] {k d δ : ℕ}

/-- **Polynomial growth gives relations.** Let `L` be a linear map on the polynomials in at least
`d + 2` variables, and let `k ≥ (d + 1)! δ`. If `L` maps all forms of degree `k` into a subspace of
dimension at most `δ (k + 1) ^ d`, then it maps some nonzero form of degree `k` to zero. -/
theorem exists_isHomogeneous_map_eq_zero_of_rank_le [Fintype ι] (L : MvPolynomial ι K →ₗ[K] M)
    (W : Submodule K M) (many : d + 1 < Fintype.card ι) (large : (d + 1).factorial * δ ≤ k)
    (rank_le : Module.rank K W ≤ (δ * (k + 1) ^ d : ℕ))
    (mem : ∀ Q, Q.IsHomogeneous k → L Q ∈ W) : ∃ Q, Q ≠ 0 ∧ Q.IsHomogeneous k ∧ L Q = 0 := by
  -- The forms of degree `k` in `n + 1 ≥ d + 2` variables have a larger dimension than `W`.
  obtain ⟨n, card⟩ := Nat.exists_eq_add_one_of_ne_zero many.ne_bot
  let H := homogeneousSubmodule ι K k
  have : Module.Finite K H := .of_fg (homogeneousSubmodule_fg _ _ _)
  have := Module.rank_lt_aleph0_iff.1 (rank_le.trans_lt Cardinal.natCast_lt_aleph0)
  have finrank_lt : Module.finrank K W < Module.finrank K H := by
    refine Nat.lt_of_mul_lt_mul_left (a := (d + 1).factorial) ?_
    calc _ ≤ k * (k + 1) ^ d := by grw [Module.finrank_le_of_rank_le rank_le, ← mul_assoc, large]
      _ < (k + 1) ^ (d + 1) := by simp [pow_succ']
      _ ≤ (d + 1).factorial * (k + (d + 1)).choose k := by
          grw [Nat.succ_pow_le_factorial_mul_choose, Nat.choose_symm_add]
      _ ≤ (d + 1).factorial * (k + n).choose k := by
          gcongr
          omega
      _ = _ := by rw [finrank_homogeneousSubmodule card, Nat.choose_symm_add]
  obtain ⟨Q, zero, ne⟩ :=
    (Submodule.ne_bot_iff _).1 ((L.restrict mem).ker_ne_bot_of_finrank_lt finrank_lt)
  exact ⟨Q, by simpa using ne, Q.2, congrArg Subtype.val zero⟩

/-- Let a linear map `L` take the forms of each degree `D` in at least `n + 2` variables into a
subspace `V D` of dimension at most `a (g D + 1) ^ n`. Then it maps some nonzero form of degree
`(n + 1)! a (g + 1) ^ n` to zero. -/
theorem exists_isHomogeneous_map_eq_zero_of_forall_rank_le [Fintype ι]
    (L : MvPolynomial ι K →ₗ[K] M) {V : ℕ → Submodule K M} {a n g : ℕ}
    (rank_le : ∀ D, Module.rank K (V D) ≤ (a * (g * D + 1) ^ n : ℕ)) (many : n + 1 < Fintype.card ι)
    (maps : ∀ D Q, Q.IsHomogeneous D → L Q ∈ V D) :
    ∃ Q ≠ 0, Q.IsHomogeneous ((n + 1).factorial * (a * (g + 1) ^ n)) ∧ L Q = 0 :=
  exists_isHomogeneous_map_eq_zero_of_rank_le L _ many le_rfl
    (by grw [rank_le, Nat.mul_add_one_pow_le, mul_assoc]) (maps _)

/-! ### Perron's theorem -/

/-- The polynomials of degree at most `d` in `n` variables form a module of rank
`(d + n).choose n`. -/
theorem finrank_restrictTotalDegree (K τ : Type*) [CommRing K] [Nontrivial K] [Fintype τ] (d : ℕ) :
    Module.finrank K (restrictTotalDegree τ K d) =
      (d + Fintype.card τ).choose (Fintype.card τ) := by
  -- They correspond to the forms of degree `d` in one more variable, by setting it to `1`.
  let f := dehomogenize.toLinearMap.domRestrict (homogeneousSubmodule (Option τ) K d)
  have injective : Function.Injective f := (injective_iff_map_eq_zero f).2 fun Q zero ↦
    Subtype.ext (Q.2.dehomogenize_eq_zero_iff.1 zero)
  rw [← map_dehomogenize_homogeneousSubmodule, ← LinearMap.range_domRestrict,
    LinearMap.finrank_range_of_inj injective, finrank_homogeneousSubmodule Fintype.card_option]

/-- The polynomials of degree at most `d` in `n` variables form a module of rank at most
`(d + 1) ^ n`. -/
theorem finrank_restrictTotalDegree_le (K τ : Type*) [CommRing K] [Nontrivial K] [Fintype τ]
    (d : ℕ) :
    Module.finrank K (restrictTotalDegree τ K d) ≤ (d + 1) ^ Fintype.card τ := by
  grw [finrank_restrictTotalDegree, Nat.choose_add_le_add_one_pow]

/-- **A weak form of Perron's theorem**, by counting dimensions. Let the subspaces `V D` have
dimension at most `a (D + 1) ^ n`. Let a linear map `L`, such as evaluation at members of `V g` in a
filtered algebra, take the polynomials of degree at most `D` in more than `n` variables into
`V (D g)`, for each `D`. Then `L` vanishes at a nonzero polynomial of degree at most
`(n + 1)! a (g + 1) ^ n`. -/
theorem exists_totalDegree_le_map_eq_zero_of_rank_le [Fintype ι]
    (L : MvPolynomial ι K →ₗ[K] M) {V : ℕ → Submodule K M} {a n g : ℕ}
    (rank_le : ∀ D, Module.rank K (V D) ≤ (a * (D + 1) ^ n : ℕ)) (many : n < Fintype.card ι)
    (maps : ∀ D W, W.totalDegree ≤ D → L W ∈ V (D * g)) :
    ∃ W ≠ 0, W.totalDegree ≤ (n + 1).factorial * (a * (g + 1) ^ n) ∧ L W = 0 := by
  -- Dehomogenize a relation between forms in one more variable.
  obtain ⟨Q, ne, form, root⟩ := exists_isHomogeneous_map_eq_zero_of_forall_rank_le
    (L ∘ₗ dehomogenize.toLinearMap) (fun D ↦ rank_le (g * D)) (by simpa)
    fun D _ form ↦ mul_comm D g ▸ maps D _ form.totalDegree_dehomogenize_le
  exact ⟨_, form.dehomogenize_eq_zero_iff.ne.2 ne, form.totalDegree_dehomogenize_le, root⟩

/-- **Perron's theorem**, in a crude form: more than `n` polynomials of degree at most `g` in `n`
variables satisfy a nonzero relation of total degree at most `((n + 1) (g + 1)) ^ n`. -/
theorem perron_exists_relation_totalDegree_le {τ : Type*} [Fintype ι] [Fintype τ] {g : ℕ}
    {f : ι → MvPolynomial τ K} (deg : ∀ i, (f i).totalDegree ≤ g)
    (card : Fintype.card τ < Fintype.card ι) : ∃ W : MvPolynomial ι K, W ≠ 0 ∧
      W.totalDegree ≤ ((Fintype.card τ + 1) * (g + 1)) ^ Fintype.card τ ∧ aeval f W = 0 := by
  set n := Fintype.card τ
  have growth (D) : Module.rank K (restrictTotalDegree τ K D) ≤ (1 * (D + 1) ^ n : ℕ) := by
    grw [← Module.finrank_eq_rank, finrank_restrictTotalDegree_le, one_mul]
  obtain ⟨W, ne, degree, root⟩ := exists_totalDegree_le_map_eq_zero_of_rank_le (g := g)
    (aeval f).toLinearMap growth card fun D W hW ↦
      (mem_restrictTotalDegree ..).2 ((totalDegree_aeval_le_mul deg W).trans (by grw [hW]))
  have factorial : (n + 1).factorial ≤ (n + 1) ^ n := by
    simpa [← Nat.factorial_mul_descFactorial n.le_succ] using (n + 1).descFactorial_le_pow n
  exact ⟨W, ne, by grw [degree, factorial, one_mul, mul_pow], root⟩

end MvPolynomial
