import Lib.WittJet.Ball

/-!
# Gauss norms on discs of Witt vectors

This file proves Schwarz's lemma and Cauchy's inequality for polynomials `F` in the coordinates of
`p`-typical Witt vectors (*jet polynomials*). The coefficients lie in a ring `K`, and the points in
Witt vectors over a `K`-algebra with a real valuation `|·|` that is trivial on `K`. The two results
serve jet elimination, in the proof of the Witt vanishing theorem; the first also serves
extrapolation, in that of the short tangent theorem. The `j`-th coordinate has weight `p ^ j`, and
`|I|` is the weight of `Y ^ I`.
The disc of radius `r` about `x` consists of the Witt sums `x + y` with `|yⱼ| ≤ r ^ (p ^ j)` for all
`j`. The Gauss norm `‖F‖_r` (`wittDiscNorm`) is the largest bound on this disc of a term of
`F(x + Y)`.

* Schwarz's lemma (`HasOrderAt.mem_ball`): let `‖F‖_1 ≤ M` and `0 < r ≤ 1`. If the Taylor
  coefficients of weight below `t` are at most `r ^ t M` (`HasOrderAt`), then `‖F‖_r ≤ r ^ t M`.
* Cauchy's inequality (`hasseDeriv_mem_ball_wittDiscNorm`): `‖D_I F‖_r ≤ ‖F‖_r / r ^ |I|` for the
  Hasse derivative `D_I`. For the trivial valuation on a field `K` this bounds degrees
  (`weightValuation`).

The statements are logarithmic: the disc `ρ` has the radius `exp ρ`, and `F ∈ N.ball K c` means
`N F ≤ exp c` for a norm `N`. So discs consist of points, and balls of values.
-/

open MvPolynomial WittJet
open scoped NNReal

noncomputable section

namespace Valuation

variable {ι K S : Type*} {p : ℕ} [Fact p.Prime] [CommRing K] [CommRing S]
    [Algebra K S] {n : ℕ}
  {v : Valuation S ℝ≥0} {x : ι → WittVector p S} {c s t ρ : ℝ} {F : JetRing K ι n}

variable (v x ρ) in
/-- The norm of jet polynomials on the disc of radius `exp ρ` about `x`: the Gauss norm of
`F(x + Y)`, where `+` is Witt addition and the coordinate `(l, j)` of `Y` has the radius
`exp (p ^ j ρ)`. -/
def wittDiscNorm : Valuation (JetRing K ι n) ℝ≥0 :=
  (v.polydiscNorm p n fun _ ↦ ρ).comap (translate (K := K) n x : JetRing K ι n →+* JetRing S ι n)

variable [v.IsTrivialOn K]

instance : (v.wittDiscNorm x ρ : Valuation (JetRing K ι n) _).IsTrivialOn K where
  eq_one a ha := by
    rw [wittDiscNorm, comap_apply, RingHom.coe_coe, AlgHom.commutes, IsTrivialOn.eq_one a ha]

theorem mem_ball_wittDiscNorm_iff_translate : F ∈ (v.wittDiscNorm x ρ).ball K c ↔
    translate n x F ∈ (v.polydiscNorm p n fun _ ↦ ρ).ball K c := Iff.rfl

/-- `F` has norm at most `exp c` on the disc of radius `exp ρ` about `x` if and only if its
Taylor coefficient at each `I` has value at most `exp (c - |I| ρ)`. -/
theorem mem_ball_wittDiscNorm : F ∈ (v.wittDiscNorm x ρ).ball K c ↔
    ∀ I, (translate n x F).coeff I ∈ v.ball K (c - monomialWeight p I * ρ) := by
  simp only [mem_ball_wittDiscNorm_iff_translate, mem_ball_polydiscNorm, weight_coordWeight_const,
    nsmul_eq_mul]

/-- **Cauchy's inequality.** Let `v` be trivial on the ring `K` of coefficients. If `F` has norm at
most `exp c` on the disc of radius `exp ρ` about `x`, then `D_I F` has norm at most
`exp (c - |I| ρ)` on the same disc. -/
theorem hasseDeriv_mem_ball_wittDiscNorm (hF : F ∈ (v.wittDiscNorm x ρ).ball K c) (I) :
    hasseDeriv p K I F ∈ (v.wittDiscNorm x ρ).ball K (c - monomialWeight p I * ρ) := by
  -- The disc about the origin is a subgroup for Witt addition, so `F(x + X + Y)` has norm at most
  -- `exp c` for `X` and `Y` in it. Take the coefficient of `Y ^ I`.
  let gauss := v.polydiscNorm p n fun _ : ι ↦ ρ
  have taylor : translate n (genericWittPoint p S n) (translate n x F) ∈
      (gauss.polydiscNorm p n fun _ ↦ ρ).ball K c := by
    rw [translate_eq_eval (genericWittPoint p S n)]
    exact eval_mem_ball_of_mem_ball_polydiscNorm (by simp [gauss]) (fun l ↦
      ((wittSizeLE_genericWittPoint l).map polydiscNorm_C).add (wittSizeLE_genericWittPoint l)) hF
  have cauchy := mem_ball_polydiscNorm.1 taylor I
  rwa [← hasseDeriv_eq_coeff_taylor, ← translate_hasseDeriv, weight_coordWeight_const, nsmul_eq_mul]
    at cauchy

/-- Let `s ≥ 0`. On a disc whose centre has size at most `s` and whose radius is at most `exp s`, a
polynomial of total weight at most `k` has norm at most `exp (k s)`. -/
theorem mem_ball_wittDiscNorm_of_mem_totalWeightLE {k : ℕ} (hs : 0 ≤ s)
    (hx : ∀ l, v.WittSizeLE K n s (x l)) (hρ : ρ ≤ s) (hF : F ∈ totalWeightLE p K n k) :
    F ∈ (v.wittDiscNorm x ρ).ball K (k * s) := by
  rw [mem_ball_wittDiscNorm_iff_translate, translate_eq_eval, ← nsmul_eq_mul]
  exact eval_mem_nsmul_of_mem_totalWeightLE ball_mono hs
    (fun l ↦ ((hx l).map polydiscNorm_C).add ((wittSizeLE_genericWittPoint l).mono hρ)) hF

variable (v x) in
/-- `F` vanishes at `x` approximately to the order `t`: its Taylor coefficients at `x` of total
weight below `t` have value at most `exp c`. If these coefficients are zero, as in the exact notion
of `Lib.WittJet.Order`, then this holds for every `c`. -/
abbrev HasOrderAt (t : ℕ) (c : ℝ) (F : JetRing K ι n) : Prop :=
  v.HasSmallTerms K p (1 : ι → ℕ) (.Iio t) c (translate n x F)

/-- **Schwarz's lemma**: a zero of order `t` makes `F` small on discs. Let `v` be trivial on the
ring `K` of coefficients. Let `F` have norm at most `exp c` on the unit disc about `x`, and let
`ρ ≥ 0`. If the Taylor coefficients of `F` at `x` of total weight below `t` have value at most
`exp (c - t ρ)`, then `F` has norm at most `exp (c - t ρ)` on the disc of radius `exp (-ρ)` about
`x`. -/
theorem HasOrderAt.mem_ball {t : ℕ} (order : v.HasOrderAt x t (c - t * ρ) F) (hρ : 0 ≤ ρ)
    (on_unit_disc : F ∈ (v.wittDiscNorm x 0).ball K c) :
    F ∈ (v.wittDiscNorm x (-ρ)).ball K (c - t * ρ) := by
  -- The norm bounds all Taylor coefficients, which is enough for those of weight at least `t`.
  rw [mem_ball_wittDiscNorm] at on_unit_disc ⊢
  intro I
  obtain low | high := lt_or_ge (monomialWeight p I : ℝ) t
  · exact ball_mono (by simpa using by positivity) (order I (Nat.cast_lt.1 low))
  · exact ball_mono (by nlinarith) (on_unit_disc I)

/-- **The three circles theorem.** Let `F` have norm at most `M` on the unit disc about `x`, and at
most `r ^ t M` on the disc of radius `r = exp (-s)`. Then the same bound holds for all radii
`r = exp (-ρ)` in between. -/
theorem three_circles (on_unit_disc : F ∈ (v.wittDiscNorm x 0).ball K c)
    (on_small_disc : F ∈ (v.wittDiscNorm x (-s)).ball K (c - t * s)) (hρ : 0 ≤ ρ) (le : ρ ≤ s) :
    F ∈ (v.wittDiscNorm x (-ρ)).ball K (c - t * ρ) := by
  -- The small disc bounds the Taylor coefficients of weight below `t`, the unit disc the others.
  rw [mem_ball_wittDiscNorm] at on_unit_disc on_small_disc ⊢
  intro I
  obtain low | high := le_total (monomialWeight p I : ℝ) t
  · exact ball_mono (by nlinarith) (on_small_disc I)
  · exact ball_mono (by nlinarith) (on_unit_disc I)

end Valuation

/-! ### The total weight as a valuation -/

namespace WittJet

open Valuation

variable {p : ℕ} [Fact p.Prime] {K ι : Type*} [Field K] {n d : ℕ} {F : JetRing K ι n} {y : ℝ}

open Classical in
variable (p K ι n) in
/-- The valuation that sends a nonzero jet polynomial to `exp d`, where `d` is its weighted degree
for the weight `p ^ j` of the coordinate `(l, j)`; it is like the degree valuation of polynomials.
It is the norm on the disc of radius `exp 1` about the origin for the trivial valuation, so
estimates on discs apply to degrees. -/
abbrev weightValuation : Valuation (JetRing K ι n) ℝ≥0 :=
  wittDiscNorm (1 : Valuation K ℝ≥0) (0 : ι → WittVector p K) 1

/-- The ball of radius `exp d` consists of the polynomials of total weight at most `d`. -/
theorem mem_ball_weightValuation_natCast :
    F ∈ (weightValuation p K ι n).ball K d ↔ F ∈ totalWeightLE p K n d := by
  -- Both sides say that `|I| ≤ d` whenever the coefficient of `F` at `I` is not zero.
  simp [mem_ball_wittDiscNorm, mem_ball_one, mem_weightLE]

theorem one_le_weightValuation (ne : F ≠ 0) : 1 ≤ weightValuation p K ι n F := by
  obtain ⟨a, ha⟩ := support_nonempty.2 ne
  refine le_trans ?_ (le_supTerms _ _ (translate n 0 F) a)
  simp [one_apply_def, mem_support_iff.1 ha, weight_coordWeight_const, Real.one_le_toNNReal]

/-- If `F` has total weight at most `y`, then `D_I F` has total weight at most `y - |I|`. This is
Cauchy's inequality for the trivial valuation. -/
theorem hasseDeriv_mem_ball_weightValuation (hF : F ∈ (weightValuation p K ι n).ball K y) (I) :
    hasseDeriv p K I F ∈ (weightValuation p K ι n).ball K (y - monomialWeight p I) := by
  simpa using hasseDeriv_mem_ball_wittDiscNorm hF I

/-- If `F` has total weight at most `d ≤ e + |I|`, then `D_I F` has total weight at most `e`. -/
theorem hasseDeriv_mem_totalWeightLE {I e} (hF : F ∈ totalWeightLE p K n d)
    (le : d ≤ e + monomialWeight p I) : hasseDeriv p K I F ∈ totalWeightLE p K n e := by
  rw [← mem_ball_weightValuation_natCast] at hF ⊢
  exact ball_mono (sub_le_iff_le_add.2 (mod_cast le)) (hasseDeriv_mem_ball_weightValuation hF I)

/-- If `F` has total weight at most `d ≤ |I|`, then `D_I F` is a constant, the coefficient of
`X ^ I` in `F`. -/
theorem hasseDeriv_eq_C_of_le_monomialWeight {I} (hF : F ∈ totalWeightLE p K n d)
    (hI : d ≤ monomialWeight p I) : hasseDeriv p K I F = C (F.coeff I) := by
  have weight_zero : hasseDeriv p K I F ∈ totalWeightLE p K n 0 :=
    hasseDeriv_mem_totalWeightLE hF (by simpa)
  conv_rhs => rw [← translate_zero (p := p) F, coeff_translate, eval_zero]
  exact totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 (totalDegree_le_of_mem_totalWeightLE weight_zero))

end WittJet
