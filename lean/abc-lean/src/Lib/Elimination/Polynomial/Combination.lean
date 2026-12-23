import Lib.CommAlg.WeightedNorm
import Lib.Polynomial.Multivariate.TotalDegree

/-!
# Sums of signed monomials

This file describes the values of integer polynomials of bounded degree and height by an inductive
predicate. For a subset `S` of a commutative ring, `IsSignedMonomialSum S N d a` says that `a` is a
sum of at most `N` terms, each of them `±1` times a product of at most `d` elements of `S`. We call
`N` the *length* and `d` the *degree* of the sum. An estimate for such sums is an induction with the
three cases of Horner's scheme: an integer, a sum, and a multiple by an element of `S`.

Over the variables, the sums of length `N` and degree `d` are exactly the integer polynomials of
degree at most `d` and `ℓ¹`-norm at most `N` (`isSignedMonomialSum_range_X`). Length and degree are
followed through products, substitution with a common denominator, derivations and additive maps on
polynomials.
`Lib.Elimination.Ball` defines the elements of size `g` as the sums of length `2 ^ g` and degree
`g`, and derives its estimates from these rules.
-/

open MvPolynomial Set

namespace Size

variable {R R' ι τ : Type*} [CommRing R] [CommRing R'] {S : Set R} {a b : R}

/-- `IsSignedMonomialSum S N d a` says that `a` is a sum of at most `N` terms (the length), each of
them `±1` times a product of at most `d` elements of `S` (the degree). For example `x y - 2` has
length `3` and degree `2` over `{x, y}`. As in Horner's scheme, such sums are built from integers by
adding and by multiplying with elements of `S`. -/
inductive IsSignedMonomialSum (S : Set R) : ℕ → ℕ → R → Prop
  | intCast {N d} (n : ℤ) : n.natAbs ≤ N → IsSignedMonomialSum S N d n
  | add {N N' d a b} : IsSignedMonomialSum S N d a → IsSignedMonomialSum S N' d b →
    IsSignedMonomialSum S (N + N') d (a + b)
  | mul_left {N d x a} : x ∈ S → IsSignedMonomialSum S N d a →
    IsSignedMonomialSum S N (d + 1) (x * a)

namespace IsSignedMonomialSum

variable {N N' d d' : ℕ}

theorem zero : IsSignedMonomialSum S N d 0 := by simpa using intCast 0 N.zero_le

theorem one : IsSignedMonomialSum S 1 d 1 := by simpa using intCast 1 le_rfl

theorem of_mem (ha : a ∈ S) : IsSignedMonomialSum S 1 1 a := by simpa using mul_left ha one

/-- A sum of length zero is zero. -/
theorem eq_zero (ha : IsSignedMonomialSum S N d a) (hN : N = 0) : a = 0 := by
  induction ha <;> simp_all

/-- In a product of two sums of signed monomials the lengths multiply and the degrees add. -/
theorem mul (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d' b) :
    IsSignedMonomialSum S (N * N') (d + d') (a * b) := by
  -- Take `a` apart, and then `b`, down to a product of two integers.
  induction ha with
  | intCast n hn =>
    induction hb with
    | intCast m hm => simpa using intCast (S := S) (n * m) (by grw [Int.natAbs_mul, hn, hm])
    | add _ _ ih ih' => simpa [mul_add] using ih.add ih'
    | mul_left hx _ ih => simpa [mul_left_comm, add_assoc] using mul_left hx ih
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx _ ih => simpa [mul_assoc, add_right_comm] using mul_left hx ih

theorem mono (ha : IsSignedMonomialSum S N d a) (hN : N ≤ N') (hd : d ≤ d') :
    IsSignedMonomialSum S N' d' a := by
  -- Multiplying by `1` raises the degree, and adding `0` the length.
  obtain ⟨k, rfl⟩ := exists_add_of_le hN
  obtain ⟨e, rfl⟩ := exists_add_of_le hd
  simpa using (ha.mul one).add zero

theorem neg (ha : IsSignedMonomialSum S N d a) : IsSignedMonomialSum S N d (-a) := by
  simpa using ha.mul (intCast (d := 0) (-1) le_rfl)

theorem sub (ha : IsSignedMonomialSum S N d a) (hb : IsSignedMonomialSum S N' d b) :
    IsSignedMonomialSum S (N + N') d (a - b) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg

/-- In a finite sum of sums of signed monomials of degree `d` the lengths add. -/
theorem sum {I : Finset ι} {n : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) d (u i)) :
    IsSignedMonomialSum S (∑ i ∈ I, n i) d (∑ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact zero
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa only [Finset.sum_cons] using hu.1.add (ih hu.2)

/-- In a finite product of sums of signed monomials the lengths multiply and the degrees add. -/
theorem prod {I : Finset ι} {n e : ι → ℕ} {u : ι → R}
    (hu : ∀ i ∈ I, IsSignedMonomialSum S (n i) (e i) (u i)) :
    IsSignedMonomialSum S (∏ i ∈ I, n i) (∑ i ∈ I, e i) (∏ i ∈ I, u i) := by
  induction I using Finset.cons_induction with
  | empty => exact one
  | cons i I hi ih =>
    rw [Finset.forall_mem_cons] at hu
    simpa using hu.1.mul (ih hu.2)

theorem pow (ha : IsSignedMonomialSum S N d a) (n : ℕ) :
    IsSignedMonomialSum S (N ^ n) (n * d) (a ^ n) := by
  simpa using prod (I := .range n) fun _ _ ↦ ha

theorem pow_of_mem (ha : a ∈ S) (n : ℕ) : IsSignedMonomialSum S 1 n (a ^ n) := by
  simpa using (of_mem ha).pow n

/-- Substitution with a common denominator. Let `φ` be a ring homomorphism, and let `q` and the
`q φ(x)` for `x ∈ S` be sums of length `N'` and degree `d'` over `S'`. If `a` is a sum of length `N`
and degree `d` over `S`, then `q ^ d φ(a)` is a sum of length `N N' ^ d` and degree `d d'` over
`S'`. -/
theorem pow_mul_map (ha : IsSignedMonomialSum S N d a) {F : Type*} [FunLike F R R']
    [RingHomClass F R R'] (φ : F) {S' : Set R'} {q : R'} (hq : IsSignedMonomialSum S' N' d' q)
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' N' d' (q * φ x)) :
    IsSignedMonomialSum S' (N * N' ^ d) (d * d') (q ^ d * φ a) := by
  induction ha with
  | intCast n hn => simpa [mul_comm] using (hq.pow _).mul (intCast (d := 0) n hn)
  | add _ _ ih ih' => simpa [add_mul, mul_add] using ih.add ih'
  | mul_left hx _ ih =>
    -- `q ^ (d + 1) φ(x a) = (q φ(x)) (q ^ d φ(a))`
    rw [map_mul]
    convert (hS _ hx).mul ih using 1 <;> ring

/-- If a ring homomorphism maps each element of `S` to zero or, up to sign, to one or an element of
`S'`, then it increases neither length nor degree. -/
theorem map_of_degree_one {F : Type*} [FunLike F R R'] [RingHomClass F R R'] (φ : F) {S' : Set R'}
    (hS : ∀ x ∈ S, IsSignedMonomialSum S' 1 1 (φ x)) (ha : IsSignedMonomialSum S N d a) :
    IsSignedMonomialSum S' N d (φ a) := by
  simpa using ha.pow_mul_map φ (one (d := 1)) (by simpa)

/-- A sum of signed monomials over `S` is one over every larger set. -/
theorem mono_left {S' : Set R} (ha : IsSignedMonomialSum S N d a) (le : S ⊆ S') :
    IsSignedMonomialSum S' N d a :=
  ha.map_of_degree_one (RingHom.id R) fun _ hx ↦ of_mem (le hx)

/-- The sums of signed monomials over the image of `S` under a ring homomorphism are the images of
the sums over `S` of the same length and degree. -/
theorem image_iff (φ : R →+* R') {a' : R'} : IsSignedMonomialSum (φ '' S) N d a' ↔
    ∃ a, IsSignedMonomialSum S N d a ∧ φ a = a' := by
  refine ⟨fun ha ↦ ?_, fun ⟨_, ha, eq⟩ ↦
    eq ▸ ha.map_of_degree_one φ fun _ hx ↦ of_mem (mem_image_of_mem φ hx)⟩
  induction ha with
  | intCast n hn => exact ⟨n, intCast n hn, map_intCast φ n⟩
  | add _ _ ih ih' =>
    obtain ⟨⟨a, ha, rfl⟩, b, hb, rfl⟩ := And.intro ih ih'
    exact ⟨a + b, ha.add hb, map_add φ a b⟩
  | mul_left hx _ ih =>
    obtain ⟨⟨x, mem, rfl⟩, a, ha, rfl⟩ := And.intro hx ih
    exact ⟨x * a, mul_left mem ha, map_mul φ x a⟩

/-- **Leibniz's rule.** Let the derivation `D` map a subset `G` of `S` to sums of length `N'` and
degree `d'` over `S`. It maps a sum of length `N` and degree `d` over `G` to a sum of length
`N N' d` and degree `d + d'` over `S`: a product of `d` elements becomes a sum of `d` terms, in each
of which one factor is replaced by its derivative. -/
theorem derivation {k : Type*} [CommRing k] [Algebra k R] {G : Set R}
    (ha : IsSignedMonomialSum G N d a) (D : Derivation k R R) (hG : G ⊆ S)
    (hD : ∀ x ∈ G, IsSignedMonomialSum S N' d' (D x)) :
    IsSignedMonomialSum S (N * N' * d) (d + d') (D a) := by
  induction ha with
  | intCast n => simpa using zero
  | add _ _ ih ih' => simpa [add_mul] using ih.add ih'
  | mul_left hx hq ih =>
    rw [D.leibniz, mul_add_one]
    exact ((ih.mul_left (hG hx)).mono le_rfl (by omega)).add
      (((hq.mono_left hG).mul (hD _ hx)).mono le_rfl (by omega))

/-- A sum of signed monomials over `S` lies in every subring that contains `S`. -/
theorem mem_of_subset {A : Type*} [SetLike A R] [SubringClass A R] {B : A}
    (ha : IsSignedMonomialSum S N d a) (h : S ⊆ B) : a ∈ B := by
  induction ha with
  | intCast n => exact intCast_mem B n
  | add _ _ ih ih' => exact add_mem ih ih'
  | mul_left hx _ ih => exact mul_mem (h hx) ih

/-- A sum of degree `d` in the variables and constants from `S` has total degree at most `d`. -/
theorem totalDegree_le {P : MvPolynomial τ R}
    (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P) : P.totalDegree ≤ d := by
  induction hP with
  | intCast n => exact (totalDegree_C (n : R)).trans_le (Nat.zero_le _)
  | add _ _ ih ih' => exact (totalDegree_add _ _).trans (max_le ih ih')
  | mul_left hx _ ih =>
    obtain ⟨c, -, rfl⟩ | ⟨i, rfl⟩ := hx
    · grw [totalDegree_mul, totalDegree_C, zero_add, ih, ← le_self_add]
    · grw [totalDegree_mul, (isHomogeneous_X R i).totalDegree_le, ih, add_comm]

/-- Estimates for additive maps on polynomials may be tested on monomials. Let `f` map each monomial
`c X ^ m`, with `c` a sum of length `n` and degree at most `d - |m|` over `S`, to a sum of length
`n` and degree `d'` over `S'`. Then `f` maps a sum of length `N` and degree `d` in the variables and
constants from `S` to a sum of length `N` and degree `d'` over `S'`. -/
theorem map_of_monomial {P : MvPolynomial τ R} (hP : IsSignedMonomialSum (C '' S ∪ range X) N d P)
    (f : MvPolynomial τ R →+ R') {S' : Set R'} (hf : ∀ m {c n k}, IsSignedMonomialSum S n k c →
      k + m.degree ≤ d → IsSignedMonomialSum S' n d' (f (monomial m c))) :
    IsSignedMonomialSum S' N d' (f P) := by
  induction hP generalizing f with
  | intCast n hn => exact hf 0 (intCast n hn) le_rfl
  | add _ _ ih ih' => simpa using (ih f hf).add (ih' f hf)
  | @mul_left _ _ x _ hx _ ih =>
    -- Apply the induction hypothesis to `Q ↦ f (x Q)`. A monomial times a constant or a variable
    -- `x` is a monomial.
    refine ih (f.comp (.mulLeft x)) fun m c n k hc le ↦ ?_
    show IsSignedMonomialSum S' n d' (f (x * monomial m c))
    obtain ⟨a, ha, rfl⟩ | ⟨i, rfl⟩ := hx
    · simpa [C_mul_monomial] using hf m (mul_left ha hc) (by omega)
    · simpa [X, monomial_mul_monomial, add_comm] using
        hf (m + .single i 1) hc (by simpa [← add_assoc])

/-- If `c` is a sum of length `N` and degree `d` over `S`, then the monomial `c X ^ m` is a sum of
length `N` and degree `d + |m|` in the variables and constants from `S`. -/
theorem monomial {c : R} (hc : IsSignedMonomialSum S N d c) (m : τ →₀ ℕ) :
    IsSignedMonomialSum (C '' S ∪ range X) N (d + m.degree) (monomial m c) := by
  -- It is the constant `c` times a product of powers of variables, which has length one.
  rw [monomial_eq, ← mul_one N]
  refine mul (hc.map_of_degree_one C fun x hx ↦ of_mem (.inl ⟨x, hx, rfl⟩)) ?_
  simpa using! prod (I := m.support) fun i _ ↦
    pow_of_mem (mem_union_right _ (mem_range_self i)) (m i)

/-- Let `ν` be a ring seminorm with `ν 1 ≤ 1` that is at most `M ≥ 1` on `S`. A sum of length `N`
and degree `d` over `S` has seminorm at most `N M ^ d`. -/
theorem seminorm_le_mul_pow {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] (ν : F)
    (one : ν 1 ≤ 1) {M : ℝ} (hM : 1 ≤ M)
    (hS : ∀ c ∈ S, ν c ≤ M) (ha : IsSignedMonomialSum S N d a) : ν a ≤ N * M ^ d := by
  induction ha with
  | intCast n hn =>
    -- The triangle inequality for `n = n • 1`.
    let _ := AddGroupSeminormClass.toSeminormedAddCommGroup ν
    have le : ν n ≤ n.natAbs * ν 1 := by
      simpa [Int.norm_eq_abs] using! norm_zsmul_le n (1 : R)
    grw [le, hn, one, ← one_le_pow₀ hM]
  | add _ _ ih ih' => grw [map_add_le_add, ih, ih', Nat.cast_add, add_mul]
  | mul_left hx _ ih => grw [map_mul_le_mul, hS _ hx, ih, pow_succ', mul_left_comm]

end IsSignedMonomialSum

/-- An integer polynomial is a sum of signed monomials of length `N` and degree `d` in its variables
if and only if it has total degree at most `d` and `ℓ¹`-norm at most `N`. -/
theorem isSignedMonomialSum_range_X {N d : ℕ} {P : MvPolynomial ι ℤ} :
    IsSignedMonomialSum (range X) N d P ↔
    P.totalDegree ≤ d ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ N := by
  refine ⟨fun h => ⟨IsSignedMonomialSum.totalDegree_le (S := ∅) (by simpa), ?_⟩,
    fun ⟨deg, norm⟩ => ?_⟩
  · -- The `ℓ¹`-norm is the ring seminorm `length`. It is `1` at the constant `1` and at the
    -- variables, which are monic monomials.
    have monic (m) : length ι (monomial m 1) ≤ 1 := by simp [length_monomial]
    have norm_le : length ι P ≤ N * 1 ^ d :=
      h.seminorm_le_mul_pow (length ι) (monic 0) le_rfl (forall_mem_range.2 fun _ ↦ monic _)
    simpa [← Nat.cast_le (α := ℝ), majorant_apply, Int.norm_eq_abs] using norm_le
  -- A term `n X ^ m` is a sum of length `|n|`.
  have term (m) (hm : m ∈ P.support) : IsSignedMonomialSum (C '' ∅ ∪ range X) (P.coeff m).natAbs d
      (monomial m (P.coeff m)) :=
    ((IsSignedMonomialSum.intCast (d := 0) _ le_rfl).monomial m).mono le_rfl
      (by simpa using! (le_totalDegree hm).trans deg)
  simpa using (IsSignedMonomialSum.sum term).mono norm le_rfl

end Size
