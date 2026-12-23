import Mathlib

/-!
# Teichmüller representatives and the first Witt coordinate

This file collects the rules for computing with Witt coordinates, which take the place of
derivatives in the Witt vanishing theorem (see `Lib.WittJet.Basic` for the folder). Let `p` be a
prime, `A` a commutative ring, `x = (x₀, x₁, …)` a Witt vector over `A` and `[s] = (s, 0, 0, …)`. An
equation *in depth* `n` is one between the first `n` coordinates, that is, one that holds after
`truncate n`.

Multiplication by `[s]` multiplies `xⱼ` by `s ^ (p ^ j)` (`coeff_teichmuller_mul`), as one checks on
ghost components; the homogeneity of Witt arithmetic (`Lib.WittJet.Isobaric`) is deduced from this.
In characteristic `p` a product of `n` vectors with `x₀ = 0` vanishes in depth `n`
(`ker_constantCoeff_pow_le`). As `x` and `[x₀]` have the same first coordinate, it follows that
`x ^ (p ^ m) = [x₀ ^ (p ^ m)]` in depth `m + 1` (`truncate_pow_prime_pow_eq_teichmuller`).
Still in characteristic `p`, the ghost component of index `m` is `x₀ ^ (p ^ m)`
(`ghostComponent_eq_pow`), and `ℤ_p` maps to `W(A)` (`ofPadicInt`). If moreover `A` is perfect, then
`x ≡ y` modulo `p` if and only if `x₀ = y₀` (`natCast_dvd_sub_iff`).

Reference: Hazewinkel, Witt vectors. Part 1, arXiv 0804.3888, 2008, §5.22 (5.24), §6.1 (6.2)-(6.3);
Witt, Zyklische Körper und Algebren der Charakteristik p vom Grad p^n, 1937; Serre, Local Fields,
1979.
-/

open Finset MvPolynomial

noncomputable section

/-- The value at the point `z` over `W(S)` of a polynomial over `W(K)`. -/
abbrev WittJet.valueAt {ι : Type*} {p : ℕ} [Fact p.Prime] {K S : Type*} [CommRing K] [CommRing S]
    [Algebra K S] (z : ι → WittVector p S) : MvPolynomial ι (WittVector p K) → WittVector p S :=
  eval₂ (WittVector.map (algebraMap K S)) z

/-! ### Teichmüller representatives -/

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

variable (p) in
/-- The subring of Witt vectors whose first `n` coordinates lie in the subring `R`. -/
def coeffSubring (n : ℕ) (R : Subring A) : Subring (WittVector p A) :=
  ((truncate n).comp (map R.subtype)).range.comap (truncate n)

theorem mem_coeffSubring {n : ℕ} {R : Subring A} {x : WittVector p A} :
    x ∈ coeffSubring p n R ↔ ∀ j < n, x.coeff j ∈ R := by
  suffices (∃ y : WittVector p R, ∀ j < n, y.coeff j = x.coeff j) ↔ ∀ j < n, x.coeff j ∈ R by
    simpa [coeffSubring, TruncatedWittVector.ext_iff, Fin.forall_iff]
  refine ⟨fun ⟨y, hy⟩ j hj => hy j hj ▸ (y.coeff j).2, fun h => ?_⟩
  exact ⟨mk p fun j => if hj : j < n then ⟨_, h j hj⟩ else 0, fun j hj => by simp [hj]⟩

theorem pow_coeff_zero (x : WittVector p A) (k : ℕ) : (x ^ k).coeff 0 = x.coeff 0 ^ k :=
  map_pow constantCoeff x k

/-- Multiplication by the Teichmüller representative `[s]` multiplies the `j`-th Witt coordinate by
`s ^ (p ^ j)`. -/
theorem coeff_teichmuller_mul (s : A) (x : WittVector p A) (j : ℕ) :
    (teichmuller p s * x).coeff j = s ^ p ^ j * x.coeff j := by
  -- As functions of `[s]` and `x` both sides are polynomial, so we may compare ghost components.
  have first : IsPoly p fun _ _ a ↦ teichmuller p (a.coeff 0) :=
    ⟨fun (i : ℕ) ↦ if i = 0 then X 0 else 0, fun _ _ a ↦ funext fun (i : ℕ) ↦ by
      cases i <;> simp [teichmuller_coeff_pos]⟩
  have left : IsPoly₂ p fun _ _ a x ↦ teichmuller p (a.coeff 0) * x := mulIsPoly₂.comp
  have right : IsPoly₂ p fun _ _ a x ↦ mk p fun (i : ℕ) ↦ a.coeff 0 ^ p ^ i * x.coeff i :=
    ⟨fun (i : ℕ) ↦ X (0, 0) ^ p ^ i * X (1, i), by simp [peval]⟩
  suffices teichmuller p s * x = mk p fun (i : ℕ) ↦ s ^ p ^ i * x.coeff i from congr(coeff $this j)
  refine left.ext right (fun R _ a x n ↦ ?_) A (teichmuller p s) x
  rw [map_mul, ghostComponent_teichmuller]
  simp only [ghostComponent_apply, aeval_wittPolynomial, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' (mem_range_succ_iff.mp hi)]
  ring

variable [CharP A p]

/-- In characteristic `p`, let `I` be the ideal of the Witt vectors with `x₀ = 0`. The members of
`I ^ n` vanish in depth `n`: their first `n` coordinates are zero. -/
theorem ker_constantCoeff_pow_le (n : ℕ) :
    RingHom.ker constantCoeff ^ n ≤ RingHom.ker (truncate (p := p) (R := A) n) := by
  -- Use `Vⁿx * Vy = Vⁿ⁺¹(Fx * Fⁿy)` for Verschiebung `V` and Frobenius `F`.
  induction n with
  | zero => exact fun _ _ ↦ (mem_ker_truncate ..).2 (by simp)
  | succ n ih =>
    refine Ideal.mul_le.2 fun x hx y hy ↦ (mem_ker_truncate ..).2 fun _ ↦ ?_
    have x_zero : ∀ i < n, x.coeff i = 0 := (mem_ker_truncate ..).1 (ih hx)
    have y_zero : ∀ i < 1, y.coeff i = 0 := by simpa using hy
    rw [eq_iterate_verschiebung x_zero, eq_iterate_verschiebung y_zero, iterate_verschiebung_mul]
    exact iterate_verschiebung_coeff_eq_zero _

/-- In characteristic `p` the ghost component `∑ i ≤ m, p ^ i * xᵢ ^ (p ^ (m - i))` of a Witt
vector is the power `x₀ ^ (p ^ m)` of its first coordinate. When `xⱼ` has the weight `p ^ j`, it
has the same weight as `xₘ`. If `x` is a denominator of some Witt vectors, powers of this element
are denominators of the polynomials in their coordinates
(`Valuation.WittSizeLE.mem_ball_of_clear_denominator`). -/
theorem ghostComponent_eq_pow (m : ℕ) (x : WittVector p A) :
    ghostComponent m x = x.coeff 0 ^ p ^ m := by
  simp [ghostComponent_apply, aeval_wittPolynomial, sum_range_succ']

/-- In characteristic `p`, the power `x ^ (p ^ m)` has the same first `m + 1` coordinates as the
Teichmüller representative of its ghost component `x₀ ^ (p ^ m)`. -/
theorem truncate_pow_prime_pow_eq_teichmuller (x : WittVector p A) (m : ℕ) :
    truncate (m + 1) (x ^ p ^ m) = truncate (m + 1) (teichmuller p (ghostComponent m x)) := by
  -- As `p ∈ I`, each `p`-th power improves the congruence `x ≡ [x₀]` by one power of `I`.
  let I : Ideal (WittVector p A) := RingHom.ker constantCoeff
  have head : x - teichmuller p (x.coeff 0) ∈ I := (RingHom.sub_mem_ker_iff _).2 rfl
  have congruent : x ^ p ^ m ≡ teichmuller p (x.coeff 0) ^ p ^ m [SMOD I ^ (m + 1)] :=
    (SModEq.sub_mem.2 head).pow_pow_add_one (by simp [I]) m
  simpa [sub_eq_zero, ghostComponent_eq_pow] using
    ker_constantCoeff_pow_le _ (SModEq.sub_mem.1 congruent)

/-- Over a perfect ring of characteristic `p`, a Witt vector is divisible by `p` if and only if its
component of index `0` vanishes. -/
theorem natCast_dvd_iff_coeff_zero_eq_zero [PerfectRing A p] {x : WittVector p A} :
    (p : WittVector p A) ∣ x ↔ x.coeff 0 = 0 := by
  rw [← Ideal.mem_span_singleton, mem_span_p_iff_coeff_zero_eq_zero]

/-- Over a perfect ring of characteristic `p`, two Witt vectors are congruent modulo `p` if and only
if they have the same component of index `0`. -/
theorem natCast_dvd_sub_iff [PerfectRing A p] {x y : WittVector p A} :
    (p : WittVector p A) ∣ x - y ↔ x.coeff 0 = y.coeff 0 := by
  rw [natCast_dvd_iff_coeff_zero_eq_zero, ← constantCoeff_apply, map_sub, sub_eq_zero]
  rfl

/-- Over a perfect ring of characteristic `p` the vectors with `x₀ = 0` are the multiples of `p`,
and `W(A)` is `p`-adically complete. -/
instance [PerfectRing A p] :
    IsAdicComplete (RingHom.ker (constantCoeff (p := p) (R := A))) (WittVector p A) := by
  rw [ker_constantCoeff]
  infer_instance

/-! ### The `p`-adic integers -/

variable (p A) in
/-- The canonical ring map `ℤ_p = W(𝔽_p) → W(A)`, for a ring `A` of characteristic `p`. -/
def ofPadicInt : ℤ_[p] →+* WittVector p A :=
  (map (ZMod.castHom dvd_rfl A)).comp (equiv p).symm.toRingHom

end WittVector
