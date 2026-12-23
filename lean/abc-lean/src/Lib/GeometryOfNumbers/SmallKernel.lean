import Lib.Elimination.Tactic
import Lib.LinearAlgebra.Small.Span
import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.Field.Transcendence.Derivation

/-!
# Small integer solutions of linear conditions

This file finds integer solutions of bounded size to linear conditions over `ℚ`, by Dirichlet's
approximation theorem and Cramer's rule. The bounds are terms of two increasing sequences
`σ.dim s ≤ σ s` with `σ s ^ σ.dim s ≤ σ (s + 1)` (`GrowthScale`). Numbers of variables
are at most `σ.dim s`, and given integers at most `σ s` in absolute value. An integer is then called
*small* if its absolute value is at most `σ (s + c)`, for an absolute constant `c`. There are three
main results.

A set of `n` vectors over `ℚ` embeds in the integers of absolute value at most `8 ^ n`, preserving
the equations `a + b = c` (`Finset.freiman_rectification`). A subgroup of `ℤⁿ` is spanned over `ℚ`
by its small members if every integer vector `c` within `1 / σ s` of its span has a multiple `e c`
in it with `1 ≤ e ≤ σ s` (Masser's lemma, `AddSubgroup.sum_smul_eq_zero_of_small_relations`).

If integer linear forms within the bounds have integer values at a vector `x`, then `t x - b` lies
in their common kernel for a small integer `t ≥ 1` and an integer vector `b`
(`Submodule.isTorsionCosetThrough_ker`). These results are used for Jordan
decompositions in Lie algebras and for relations among points of small height
(`Lib.Height.MultiplicativeRelations`).

Reference: Masser, *Linear relations on algebraic groups*, 1988; Dirichlet, 1842; Konyagin, Lev,
*Combinatorics and linear algebra of Freiman's isomorphism*, 2000; Bilu, Lev, Ruzsa, *Rectification
principles in additive number theory*.
-/

open Matrix

/-- **Dirichlet's simultaneous approximation theorem.** For `n` real numbers `ξ i` and `N > 0`, some
integer `1 ≤ q ≤ N ^ n` brings every `q ξ i` to a distance at most `1 / N` from an integer. -/
theorem Real.exists_forall_abs_mul_sub_round_le {ι : Type*} [Fintype ι] (ξ : ι → ℝ) {N : ℕ}
    (hN : 0 < N) :
    ∃ q ∈ Set.Icc 1 (N ^ Fintype.card ι), ∀ i, |q * ξ i - round (q * ξ i)| ≤ 1 / N := by
  -- Number the `ξ i`. The nearest integers approximate at least as well as the `j i`.
  let e := (Fintype.equivFin ι).symm
  obtain ⟨j, q, pos, le, near⟩ := exists_pi_nat_abs_mul_sub_lt (ξ ∘ e) hN
  exact ⟨q, ⟨pos, le⟩, e.surjective.forall.2 fun i ↦ (round_le _ (j i)).trans (near i).le⟩

/-- Dirichlet's theorem for the `n` fractions `a i / N`, `i ∈ s`, with the denominator cleared: for
`K > 0`, some integer `1 ≤ q ≤ K ^ n` brings every `q a i` within `N / K` of a multiple of `N`. -/
theorem Finset.exists_forall_mul_natAbs_sub_le {ι : Type*} (s : Finset ι) (a : ι → ℤ) {N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) : ∃ q ∈ Set.Icc 1 (K ^ s.card), ∃ c : ι → ℤ,
      ∀ i ∈ s, K * (N * c i - q * a i).natAbs ≤ N := by
  obtain ⟨q, mem, close⟩ := Real.exists_forall_abs_mul_sub_round_le (fun i : s ↦ a i / N) hK
  let c (i) := round (q * (a i / N : ℝ))
  refine ⟨q, by simpa using mem, c, fun i hi ↦ ?_⟩
  have eq : (N * c i - q * a i : ℝ) = N * (c i - q * (a i / N)) := by field
  rify
  grw [eq, abs_mul, abs_sub_comm, close ⟨i, hi⟩]
  simp [field]

/-- **Freiman's rectification**, in a weak form: only the equations `a + b = c` are kept, and in one
direction. A finite set `R` in a rational vector space has an injective map `k` to the integers of
absolute value at most `8 ^ #R` with `k (a + b) = k a + k b` whenever `a`, `b` and `a + b` lie in
`R`. -/
theorem Finset.freiman_rectification {V : Type*} [AddCommGroup V] [Module ℚ V] (R : Finset V) :
    ∃ k : V → ℤ, (∀ a ∈ R, |k a| ≤ 8 ^ R.card) ∧ Set.InjOn k R ∧
      ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R → k (a + b) = k a + k b := by
  -- A linear form `f` gives such a function `k` with some bound `L`. Lower the bound step by step.
  obtain ⟨f, f_injOn, integer⟩ := R.finite_toSet.exists_dual_injOn_intCast
  choose! k k_eq using integer
  have injOn : Set.InjOn k R :=
    fun a ha b hb eq ↦ f_injOn ha hb (by rw [← k_eq a ha, eq, k_eq b hb])
  have additive : ∀ a ∈ R, ∀ b ∈ R, a + b ∈ R → k (a + b) = k a + k b :=
    fun a ha b hb mem ↦ Int.cast_injective (α := ℚ) (by simp [k_eq, ha, hb, mem])
  obtain ⟨L, le⟩ : ∃ L, ∀ a ∈ R, (k a).natAbs ≤ L :=
    ⟨_, fun a ↦ le_sup (f := fun a ↦ (k a).natAbs)⟩
  clear k_eq
  induction L using Nat.strong_induction_on generalizing k with | _ L lower =>
  obtain small | large := le_or_gt L (8 ^ R.card)
  · exact ⟨k, fun a ha ↦ by simpa using Int.ofNat_le.2 ((le a ha).trans small), injOn, additive⟩
  -- Take a prime `p` between `2 L` and `4 L`. By Dirichlet's theorem a small multiple of `k` has
  -- residues `r` modulo `p` of size at most `p / 8`. They serve as the next function.
  have L_pos : 0 < L := large.bot_lt
  obtain ⟨p, prime, lt, p_le⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * L) (by omega)
  obtain ⟨q, ⟨q_pos, q_le⟩, c, close⟩ :=
    R.exists_forall_mul_natAbs_sub_le k prime.pos (K := 8) (by simp)
  let r (a) := p * c a - q * k a
  have r_le : ∀ a ∈ R, 8 * (r a).natAbs ≤ p := close
  -- Modulo `p` the function `r` is a nonzero multiple of `k`, so it is injective and additive
  -- modulo `p`. A congruence between such small numbers is an equation.
  have eq_of_dvd {x y : ℤ} (dvd : ↑p ∣ x - y) (lt : x.natAbs + y.natAbs < p) : x = y :=
    sub_eq_zero.1 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dvd (by omega))
  refine lower (L / 2) (by omega) r (fun a ha b hb eq ↦ ?_) (fun a ha b hb mem ↦ ?_)
    fun a ha ↦ by grind
  · have dvd : ↑p ∣ q * (k a - k b) := ⟨c a - c b, by linear_combination -eq⟩
    obtain dvd | dvd := (Nat.prime_iff_prime_int.1 prime).dvd_or_dvd dvd
    · linarith [Nat.le_of_dvd q_pos (mod_cast dvd)]
    · exact injOn ha hb (eq_of_dvd dvd (by linarith [le a ha, le b hb]))
  · refine eq_of_dvd ⟨c (a + b) - c a - c b, by linear_combination -q * additive a ha b hb mem⟩ ?_
    linarith [Int.natAbs_add_le (r a) (r b), r_le a ha, r_le b hb, r_le _ mem]

variable {κ K : Type} [Fintype κ] [RCLike K] {U : Submodule ℚ (κ → ℚ)} {x : κ → K}
  {σ : GrowthScale} {s : ℕ}

/-- **Small relations span all relations** (Masser). Let `Λ` be a subgroup of `ℤⁿ`, the *relations*,
with `n ≤ σ.dim s`. Suppose that each integer vector `c` within `1 / σ s` of a rational multiple of
a relation (`N c - d ∈ Λ` with all `|d i| ≤ N / σ s`) has a multiple `e c` in `Λ` with
`1 ≤ e ≤ σ s`. Then the relations with entries at most `σ (s + 4)` span `Λ` over `ℚ`: if they hold
among elements `w i` of a torsion-free group, then all relations do. -/
theorem AddSubgroup.sum_smul_eq_zero_of_small_relations {X : Type} [AddCommGroup X]
    [IsAddTorsionFree X] (Λ : AddSubgroup (κ → ℤ)) {w : κ → X} (card_le : Fintype.card κ ≤ σ.dim s)
    (isolated : ∀ (c d : κ → ℤ) (N : ℕ), 0 < N → N • c - d ∈ Λ →
      (∀ i, (|d i| : ℝ) ≤ N / σ s) → ∃ e ∈ Set.Icc 1 (σ s), e • c ∈ Λ)
    (zero : ∀ c ∈ Λ, (∀ i, (c i).natAbs ≤ σ (s + 4)) → ∑ i, c i • w i = 0)
    {a : κ → ℤ} (ha : a ∈ Λ) : ∑ i, a i • w i = 0 := by
  -- Induct on a bound `N` for the entries of `a`.
  let f := Fintype.linearCombination ℤ w
  obtain ⟨N, le⟩ := Finite.exists_le fun i ↦ (a i).natAbs
  induction N using Nat.strong_induction_on generalizing a with | _ N lower =>
  obtain rfl | pos := N.eq_zero_or_pos
  · exact zero a ha fun i ↦ (le i).trans (Nat.zero_le _)
  -- By Dirichlet's theorem a small multiple `q a / N` is an integer vector `c`, up to a tiny
  -- `d / N`.
  obtain ⟨q, ⟨q_pos, q_le⟩, c, close⟩ :=
    Finset.univ.exists_forall_mul_natAbs_sub_le a pos (Nat.mul_pos two_pos (σ.one_le s))
  let d := N • c - q • a
  have d_le (i) : 2 * σ s * (d i).natAbs ≤ N := close i (Finset.mem_univ i)
  have c_le (i) : (c i).natAbs ≤ q + 1 := Nat.le_of_mul_le_mul_left (hc := pos) <|
    calc N * (c i).natAbs ≤ (d i).natAbs + q * (a i).natAbs := by
          simpa [d, Int.natAbs_mul] using Int.natAbs_add_le (d i) (q * a i)
      _ ≤ N * (q + 1) := by nlinarith only [d_le i, Nat.mul_le_mul_left q (le i), σ.one_le s]
  -- So for a small `e` the relation `e c` is small, and the relation `e d` has entries at most
  -- `N / 2`.
  have near (i) : (|d i| : ℝ) ≤ N / σ s := by
    rw [le_div_iff₀' (σ.cast_pos s), ← Int.cast_abs, ← Nat.cast_natAbs]
    exact mod_cast by grind [d_le i]
  obtain ⟨e, ⟨e_pos, e_le⟩, mem⟩ := isolated c d N pos (by simpa [d] using nsmul_mem ha q) near
  have small : f (e • c) = 0 := zero _ mem fun i ↦ by
    grw [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, c_le, q_le, Finset.card_univ]
    small
  have d_eq : e • d = N • e • c - (e * q) • a := by module
  have shorter : f (e • d) = 0 :=
    lower (N / 2) (by omega) (d_eq ▸ sub_mem (nsmul_mem mem N) (nsmul_mem ha _)) fun i ↦ by
      grw [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast, e_le]
      grind [d_le i]
  -- Both hold among the `w i`, and hence so does `e q a`.
  rwa [d_eq, map_sub, map_nsmul, small, smul_zero, zero_sub, neg_eq_zero, map_nsmul,
    nsmul_eq_zero_iff_right (by positivity)] at shorter

namespace Submodule

variable (U x) in
/-- The point of the torus `Kⁿ / ℤⁿ` given by the real or complex vector `x` lies on a torsion coset
of complexity at most `c` with the direction `U`: a translate of the subgroup with the Lie algebra
`U_K` by a torsion point. The number `c` bounds generators of `U` and the order of this point. For
`U = 0` the vector `x` is rational with denominator at most `c`. -/
structure IsTorsionCosetThrough (c : ℕ) : Prop where
  /-- The direction is spanned by integer vectors with entries at most `c`. -/
  spanSizeLE : U.SpanSizeLE c
  /-- A multiple `t x` with `1 ≤ t ≤ c` lies in `U_K + ℤⁿ`. -/
  exists_smul_sub_mem : ∃ t ∈ Set.Icc 1 c, ∃ b : κ → ℤ, (t : K) • x - (↑) ∘ b ∈ U.piBaseChange K

/-- If integer linear forms have integer values at a real or complex vector `x`, then `x` is a
rational vector of bounded denominator plus a vector of their common kernel. The bounds are terms of
a fast growing pair of sequences `σ.dim s ≤ σ s`. Let the forms be the rows of a matrix `A` with at
most `σ.dim s` columns and entries of absolute value at most `σ s`. Then the kernel of `A` is the
direction of a torsion coset through `x` of complexity at most `σ (s + 8)`. -/
theorem isTorsionCosetThrough_ker {ι : Type} {A : Matrix ι κ ℤ} (card_le : Fintype.card κ ≤ σ.dim s)
    (small : ∀ a i, (A a i).natAbs ≤ σ s) (integral : ∀ a, ∃ l : ℤ, l = (↑) ∘ A a ⬝ᵥ x) :
    (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker.IsTorsionCosetThrough x (σ (s + 8)) := by
  -- The kernel `U` is small, by Cramer's rule.
  set U := (A.map ((↑) : ℤ → ℚ)).mulVecLin.ker
  have U_small : U.SpanSizeLE (σ (s + 3)) :=
    spanSizeLE_of_mem_iff_mulVec_eq_zero card_le small fun _ ↦ .rfl
  have mem_iff (v) : v ∈ U.piBaseChange K ↔ ∀ a, (↑) ∘ A a ⬝ᵥ v = 0 := by
    simp [U, piBaseChange_ker, Function.comp_def, funext_iff, mulVec]
  -- By Dirichlet's theorem a small multiple `q x` has its real part close to an integer vector `b`.
  obtain ⟨q, ⟨pos, q_le⟩, close⟩ :=
    Real.exists_forall_abs_mul_sub_round_le (fun i ↦ RCLike.re (x i)) (σ.one_le (s + 2))
  let b (i) : ℤ := round (q * RCLike.re (x i))
  refine ⟨U_small.mono (by small), q, ⟨pos, q_le.trans (by small)⟩, b, (mem_iff _).2 fun a ↦ ?_⟩
  -- The value of a form at `q x - b` is an integer of absolute value less than `1`.
  obtain ⟨l, l_eq⟩ := integral a
  obtain ⟨n, value⟩ : ∃ n : ℤ, (↑) ∘ A a ⬝ᵥ ((q : K) • x - (↑) ∘ b : κ → K) = n :=
    ⟨q * l - A a ⬝ᵥ b, by simp [l_eq, dotProduct, mul_sub, Finset.mul_sum, mul_left_comm]⟩
  have tiny := calc |(n : ℝ)|
    _ = |(↑) ∘ A a ⬝ᵥ fun i ↦ q * RCLike.re (x i) - b i| := by
      simpa [dotProduct] using congr(|RCLike.re $value|).symm
    _ ≤ Fintype.card κ * (σ s * (1 / σ (s + 2))) :=
      abs_dotProduct_le_card_mul (fun i ↦ Int.natAbs_le_iff_abs_cast_le.1 (small a i)) close
    _ < 1 := by
      rw [← mul_assoc, mul_one_div, div_lt_one (σ.cast_pos _)]
      exact mod_cast by small
  rw [value, Int.cast_eq_zero]
  exact Int.abs_lt_one_iff.1 (mod_cast tiny)

/-- In dimension at most `σ.dim s`, let `U` be spanned by integer vectors with entries at most
`σ s`. For every `x` in the real span of `U` there is an integer vector `b ∈ U` such that the
entries of `b + x` are at most `σ (s + 2)` in absolute value. -/
theorem SpanSizeLE.exists_abs_add_le (hU : U.SpanSizeLE (σ s))
    (card_le : Fintype.card κ ≤ σ.dim s) {x : κ → ℝ} (mem : x ∈ U.realSpan) :
    ∃ b : κ → ℤ, (↑) ∘ b ∈ U ∧ ∀ j, |b j + x j| ≤ σ (s + 2) := by
  -- Write `x` as a combination of the columns of a small matrix with range `U`, and round the
  -- coefficients.
  obtain ⟨B, small, rfl⟩ := hU.exists_range_eq
  obtain ⟨t, rfl⟩ := (piBaseChange_range ..).le mem
  refine ⟨B *ᵥ fun k ↦ -⌊t k⌋, ⟨_, (B.intCast_comp_mulVec _).symm⟩, fun j ↦ ?_⟩
  calc _ = |∑ k, B j k * Int.fract (t k)| := by
        simp [mulVec, dotProduct, ← Int.self_sub_floor, mul_sub, neg_add_eq_sub]
    _ ≤ σ (s + 2) := by
      have fract_le (k) : |Int.fract (t k)| ≤ σ s := by
        grw [Int.abs_fract, Int.fract_lt_one, ← σ.one_le_cast]
      small

end Submodule


