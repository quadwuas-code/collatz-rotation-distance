import Lib.WittJet.Teichmuller
import Lib.WittJet.Weight

/-!
# Witt arithmetic respects weights

This file shows that sums and products of `p`-typical Witt vectors are homogeneous when the `j`-th
coordinate has the weight `p ^ j`; for example `(x + y)₁ = x₁ + y₁ - x₀ y₀` for `p = 2`. So bounds
for degrees and for logarithms of absolute values of `j`-th coordinates scale like `p ^ j`, which
all later estimates use (see `Lib.WittJet.Basic` for the folder).

Let `𝒜` be a multiplicative family of submodules of a `K`-algebra `A` (`1 ∈ 𝒜 0` and
`𝒜 c * 𝒜 c' ⊆ 𝒜 (c + c')`). A Witt vector is *isobaric* of weight `c` in depth `n` if its `j`-th
coordinate lies in `𝒜 (p ^ j • c)` for all `j < n` (`IsIsobaricBelow`; "below" refers to `n`). The
weight is exact if `𝒜` is a grading, and an upper bound if `𝒜` is an increasing filtration.

The main result is that the isobaric vectors form a multiplicative family again
(`gradedMonoid_isobaricBelow`). For `x` is isobaric of weight `c` exactly when `[t ^ c] x`, with `t`
a formal variable and `[·]` the Teichmüller vector, has its first `n` coordinates in the Rees ring
`∑ 𝒜 c * t ^ c`. In characteristic `p` a denominator `u ^ e` can be traded for a Teichmüller vector,
by which one divides coordinate by coordinate (`IsIsobaricBelow.teichmuller_pow_mul`).

Reference: Witt, *Zyklische Körper und Algebren der Charakteristik p vom Grad p^n*, 1937; Davis,
Langer, Zink, *Overconvergent Witt vectors*, 2012 (arXiv 1008.0305), Prop. 2.3.
-/

open MvPolynomial

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {K A M : Type*} [CommRing K] [CommRing A] [Algebra K A]
  [AddCommMonoid M]

/-- The Witt vector `x` is isobaric of weight `c` in depth `n` for the family `𝒜`: its `j`-th
coordinate lies in `𝒜 (p ^ j • c)` for all `j < n`. An example is the Teichmüller vector of an
element of `𝒜 c`. If `𝒜 c` is the ball of radius `R = exp c` for a nonarchimedean absolute value,
the condition is `|xⱼ| ≤ R ^ (p ^ j)`. -/
def IsIsobaricBelow (𝒜 : M → Submodule K A) (n : ℕ) (c : M) (x : WittVector p A) : Prop :=
  ∀ j < n, x.coeff j ∈ 𝒜 (p ^ j • c)

variable {n : ℕ} {𝒜 : M → Submodule K A} {c c' : M} {x y : WittVector p A}

theorem IsIsobaricBelow.zero : IsIsobaricBelow 𝒜 n c (0 : WittVector p A) := fun j _ => by simp

/-- Being isobaric in depth `n` depends only on the first `n` coordinates. -/
theorem IsIsobaricBelow.of_truncate_eq (hx : IsIsobaricBelow 𝒜 n c x)
    (eq : truncate n y = truncate n x) : IsIsobaricBelow 𝒜 n c y := fun j hj ↦ by
  simpa only [← coeff_truncate _ ⟨j, hj⟩, eq] using hx j hj

theorem IsIsobaricBelow.teichmuller {a : A} (ha : a ∈ 𝒜 c) :
    IsIsobaricBelow 𝒜 n c (teichmuller p a) := by
  rintro (_ | j) _
  · simpa using ha
  · simp [teichmuller_coeff_pos]

omit [Fact p.Prime] in
theorem IsIsobaricBelow.coeff_zero_mem (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x) :
    x.coeff 0 ∈ 𝒜 c := by
  simpa using hx 0 hn

omit [Fact p.Prime] in
theorem IsIsobaricBelow.mono [PartialOrder M] [IsOrderedAddMonoid M] (mono : Monotone 𝒜)
    (hx : IsIsobaricBelow 𝒜 n c x) (hc : c ≤ c') : IsIsobaricBelow 𝒜 n c' x :=
  fun j hj => mono (nsmul_le_nsmul_right hc _) (hx j hj)

variable [SetLike.GradedMonoid 𝒜]

/-- A vector `x` is isobaric of weight `c` in depth `n` if and only if its product with the
Teichmüller vector `[t ^ c]` has its first `n` coordinates in the Rees ring. -/
theorem isIsobaricBelow_iff_mem_reesRing :
    IsIsobaricBelow 𝒜 n c x ↔
      teichmuller p (.single c 1) * map AddMonoidAlgebra.singleZeroRingHom x ∈
        coeffSubring p n (SetLike.reesRing 𝒜).toSubring := by
  simp [IsIsobaricBelow, mem_coeffSubring, coeff_teichmuller_mul, SetLike.single_mem_reesRing]

/-- In characteristic `p` and positive depth, the ghost component `x₀ ^ p ^ m` of an isobaric vector
of weight `c` lies in `𝒜 (p ^ m • c)`. -/
theorem IsIsobaricBelow.ghostComponent_mem [CharP A p] (hn : 0 < n) (hx : IsIsobaricBelow 𝒜 n c x)
    (m : ℕ) : ghostComponent m x ∈ 𝒜 (p ^ m • c) :=
  ghostComponent_eq_pow m x ▸ SetLike.pow_mem_graded (p ^ m) (hx.coeff_zero_mem hn)

variable (p n 𝒜) in
/-- The additive group of Witt vectors that are isobaric of weight `c` in depth `n`: the `j`-th
coordinate lies in `𝒜 (p ^ j • c)` for all `j < n`. -/
noncomputable def isobaricBelow (c : M) : AddSubgroup (WittVector p A) :=
  .ofSub {x | IsIsobaricBelow 𝒜 n c x} ⟨0, .zero⟩ fun x hx y hy => by
    rw [Set.mem_ofPred_eq, isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
    simpa only [← sub_eq_add_neg, map_sub, mul_sub] using sub_mem hx hy

namespace IsIsobaricBelow

theorem add (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x + y) :=
  (isobaricBelow p n 𝒜 c).add_mem hx hy

theorem sub (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c y) :
    IsIsobaricBelow 𝒜 n c (x - y) :=
  (isobaricBelow p n 𝒜 c).sub_mem hx hy

theorem sum {α : Type*} {s : Finset α} {f : α → WittVector p A}
    (hf : ∀ a ∈ s, IsIsobaricBelow 𝒜 n c (f a)) : IsIsobaricBelow 𝒜 n c (∑ a ∈ s, f a) :=
  (isobaricBelow p n 𝒜 c).sum_mem hf

/-- Witt vectors over the base ring `K` are isobaric of weight zero. -/
theorem const (a : WittVector p K) : IsIsobaricBelow 𝒜 n 0 (map (algebraMap K A) a) :=
  fun j _ => by simpa using SetLike.algebraMap_mem_graded 𝒜 (a.coeff j)

theorem one : IsIsobaricBelow 𝒜 n 0 (1 : WittVector p A) := by
  simpa using const (𝒜 := 𝒜) (1 : WittVector p K)

/-- The product of isobaric vectors of weights `c` and `c'` is isobaric of weight `c + c'`. -/
theorem mul (hx : IsIsobaricBelow 𝒜 n c x) (hy : IsIsobaricBelow 𝒜 n c' y) :
    IsIsobaricBelow 𝒜 n (c + c') (x * y) := by
  -- `[t ^ (c + c')] x y` is the product of `[t ^ c] x` and `[t ^ c'] y`.
  rw [isIsobaricBelow_iff_mem_reesRing] at hx hy ⊢
  rw [← mul_one (1 : A), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul, mul_mul_mul_comm]
  exact mul_mem hx hy

/-- **Witt arithmetic respects weights**: the isobaric vectors form a multiplicative family. -/
instance _root_.WittVector.gradedMonoid_isobaricBelow :
    SetLike.GradedMonoid (isobaricBelow p n 𝒜) where
  one_mem := one
  mul_mem _ _ _ _ := mul

theorem pow (hx : IsIsobaricBelow 𝒜 n c x) (e : ℕ) : IsIsobaricBelow 𝒜 n (e • c) (x ^ e) :=
  SetLike.pow_mem_graded (A := isobaricBelow p n 𝒜) e hx

/-- **Trading a denominator for a Teichmüller vector.** In characteristic `p` and depth `n ≤ m + 1`,
let `u` be isobaric of weight `c` and `u ^ e x` of weight `c'`. Then `[u₀ ^ (e + m)] x` is isobaric
of weight `m c + c'`, where `[·]` is the Teichmüller representative. The loss `m c` does not depend
on `e`. This gives the bound for quotients `Valuation.WittSizeLE.of_pow_mul`. -/
theorem teichmuller_pow_mul [CharP A p] {m e : ℕ} {u : WittVector p A} (hn : n ≤ m + 1)
    (hu : IsIsobaricBelow 𝒜 n c u) (hx : IsIsobaricBelow 𝒜 n c' (u ^ e * x)) :
    IsIsobaricBelow 𝒜 n (m • c + c') (WittVector.teichmuller p (u.coeff 0 ^ (e + m)) * x) := by
  -- Write `[u₀] = y + u` and bound each term `y ^ i u ^ k x` of the binomial expansion. For `m = 1`
  -- we have `y ^ 2 = 0` in depth two, so that `[u₀] ^ (e + 1) x = (u + (e + 1) y) (u ^ e x)`.
  let y := WittVector.teichmuller p (u.coeff 0) - u
  have hy : IsIsobaricBelow 𝒜 n c y :=
    .sub (fun j hj ↦ teichmuller (hu.coeff_zero_mem hj.pos) j hj) hu
  have term {i k} (sum_eq : i + k = e + m) :
      IsIsobaricBelow 𝒜 n (m • c + c') (y ^ i * (u ^ k * x)) := by
    obtain lt | ⟨l, rfl⟩ := (lt_or_ge m i).imp_right exists_add_of_le
    · -- As `y₀ = 0`, the power `y ^ n` vanishes in depth `n`. So does the term, as `i ≥ n`.
      have y_mem : y ∈ RingHom.ker constantCoeff := (RingHom.sub_mem_ker_iff _).2 rfl
      have power_eq : truncate n y ^ n = 0 := by
        simpa using ker_constantCoeff_pow_le n (Ideal.pow_mem_pow y_mem n)
      exact zero.of_truncate_eq (by simp [pow_eq_zero_of_le (hn.trans lt) power_eq])
    · -- The term is `u ^ e x` times a monomial of degree `m` in `y` and `u`.
      obtain rfl : k = l + e := by omega
      simpa only [pow_add, add_nsmul, mul_assoc] using ((hy.pow i).mul (hu.pow l)).mul hx
  rw [map_pow, ← sub_add_cancel (WittVector.teichmuller p _) u, (Commute.all y u).add_pow',
    Finset.sum_mul]
  refine sum fun ⟨i, k⟩ mem ↦ ?_
  rw [smul_mul_assoc, mul_assoc]
  exact (isobaricBelow p n 𝒜 _).nsmul_mem (term (by simpa using mem)) _

end IsIsobaricBelow

/-- Let `𝒜` be increasing and each `z i` isobaric of weight `ω i`. If a polynomial `f` over `W(K)`
has weighted degree at most `c` for the weights `ω`, then `f(z)` is isobaric of weight `c`. -/
theorem _root_.WittJet.isIsobaricBelow_eval₂ [PartialOrder M] [IsOrderedAddMonoid M]
    (mono : Monotone 𝒜) {ι : Type*} {ω : ι → M} {z : ι → WittVector p A}
    (hz : ∀ i, IsIsobaricBelow 𝒜 n (ω i) (z i)) {f} (hf : f ∈ weightLE (WittVector p K) ω c) :
    IsIsobaricBelow 𝒜 n c (WittJet.valueAt z f) :=
  eval₂_mem_of_mem_weightLE (isobaricBelow p n 𝒜)
    (fun _ _ le _ => (IsIsobaricBelow.mono mono · le)) IsIsobaricBelow.const hz hf

end WittVector
