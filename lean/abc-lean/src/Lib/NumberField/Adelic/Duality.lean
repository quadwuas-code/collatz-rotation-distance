import Lib.GeometryOfNumbers.Transference
import Lib.NumberField.Adelic.Norm
import Lib.NumberField.Discriminant.Different

/-!
# Duality for adelic norms: the transference theorem

This file proves the transference theorem over a number field `K` of degree `d` and discriminant
`D`, the adelic form of `λᵢ(dual lattice) · λₙ₊₁₋ᵢ(lattice) ≤ C`. Strong approximation
(`Lib.NumberField.Approximation.Strong`) and Minkowski's second theorem rest on it. Let `N` be an
adelic norm on a space `V` over `K`: a norm at each place whose unit ball is a box, cut out by `m`
*defining forms*. Its lattice consists of the vectors of norm at most `1` at all primes. The
*height* of a linear form on `V` is the average over the places of its log operator norms
(`IsFormOfHeightLE`).

If all forms of height at most `s` vanish at a vector, then it is a combination over `ℚ` of lattice
vectors of norm at most `exp t` at the infinite places, for
`s + t = log |D| / d + 2 + 4 (log d + m)` (`AdelicNorm.mem_span_isShort_of_le`; the form to cite
is `AdelicNorm.mem_span_isShort`). The proof embeds the lattice in a Euclidean space by the
conjugates of the defining forms. A vector `c` of the dual lattice gives a form `φ` with
`Tr φ = ⟪c, ·⟫`, which maps the lattice into the inverse different; this costs `log |D| / d`. The
last term covers the loss in the Euclidean theorem, that a member of a lattice orthogonal to all
short vectors of the dual is a sum of short members (`AddMonoidHom.mem_closure_of_dual`).

Reference: Thiel, Adelic geometry and polarity, arXiv 1111.4097, Thm 1.1; Burger, Homogeneous
Diophantine approximation in S-integers, 1992, §3.
-/

open Module Real Function Submodule Finset IsDedekindDomain Fintype NumberField.ComplexEmbedding
open scoped ComplexConjugate RealInnerProductSpace

namespace NumberField

variable {K V κ : Type*} [Field K] [NumberField K] [AddCommGroup V] [Module K V]

local notation "Tr" => Algebra.trace ℚ K
local notation "𝐙" => AddSubgroup.zmultiples (1 : ℝ)

/-- Let `b` be a basis of `K` over `ℚ`. A family `x` of complex numbers indexed by the embeddings
`σ` of `K` is a combination of the families `σ ↦ σ (b i)`; the dual basis for the trace gives the
coefficients. -/
theorem sum_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ) * σ (b i) = x σ := by
  classical
  simp_rw [sum_mul, ← mul_rotate (σ _)]
  simp [sum_comm (γ := ι), ← sum_mul, b.sum_apply_mul_apply_traceDual]

/-- The real parts of these coefficients give the part of `x` that commutes with complex
conjugation, its projection to `K ⊗ ℝ`. -/
theorem sum_re_mul_embedding_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ K)
    (x : (K →+* ℂ) → ℂ) (σ : K →+* ℂ) :
    ∑ i, (∑ τ, τ (b.traceDual i) * x τ).re * σ (b i) = (x σ + conj (x (conjugate σ))) / 2 := by
  -- Write `Re z = (z + conj z) / 2`, and expand `x` at `σ` and at its conjugate.
  rw [← sum_mul_embedding_eq b x σ, ← sum_mul_embedding_eq b x (conjugate σ)]
  simp [Complex.re_eq_add_conj, div_mul_eq_mul_div, ← sum_div, add_mul, sum_add_distrib,
    -Complex.re_sum]

namespace AdelicNorm

variable [Finite κ] (N : AdelicNorm K V κ) {x : V} {s t : ℝ}

/-! ### The lattice -/

/-- The lattice of an adelic norm: the additive group of the vectors of norm at most `1` at every
prime. For the maximum norm on `Kⁿ` it consists of the vectors of algebraic integers. -/
def lattice : AddSubgroup V where
  carrier := {y | ∀ v, N (.finite v) y ≤ 1}
  add_mem' ha hb v := by
    simp only [Set.mem_ofPred, N.le_iff zero_le_one, map_add] at ha hb ⊢
    exact fun i ↦ (Place.isNonarchimedean_abs_finite v).abs_add_le (ha v i) (hb v i)
  zero_mem' := by simp
  neg_mem' := by simp

variable {N} in
/-- A vector of some log length lies in the lattice. -/
theorem IsShort.mem_lattice (short : N.IsShort t x) : x ∈ N.lattice :=
  fun v ↦ by simpa using short (.finite v)

/-- The lattice is stable under multiplication by algebraic integers. -/
theorem smul_mem_lattice (hx : x ∈ N.lattice) {a : K} (ha : IsIntegral ℤ a) :
    a • x ∈ N.lattice := fun v ↦ by
  grw [N.smul_eq, hx v, mul_one, Place.abs_finite_le_one_of_isIntegral v ha]

/-- A nonzero vector has a multiple in the lattice that has norm one at a given prime `v`. -/
theorem exists_smul_mem_lattice (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 K)) :
    ∃ a ≠ (0 : K), a • x ∈ N.lattice ∧ N (.finite v) (a • x) = 1 := by
  -- At each prime `u` the log norm of `x` is `n u` times the step of the value group. Let `a` have
  -- order at least `n u` at each `u`, with equality at `v`.
  obtain ⟨n, finite, log_eq⟩ :=
    exists_forall_eq_mul_valueGroupStep (N.hasFiniteSupport_log x) (N.log_mem_valueGroup · hx)
  obtain ⟨a, ne, ord_eq, le_ord⟩ := v.exists_ord_eq_and_forall_le_ord K finite
  have norm_eq (u) :
      N (.finite u) (a • x) = exp ((n u - u.ord a) * (Place.finite u).valueGroupStep) := by
    rw [N.smul_eq, ← exp_log (map_pos_of_ne_zero (N _) hx), log_eq, Place.abs_finite_eq_exp u ne,
      ← exp_add, sub_mul, neg_add_eq_sub]
  refine ⟨a, ne, fun u ↦ ?_, by simp [norm_eq, ord_eq]⟩
  grw [norm_eq, ← le_ord, sub_self, zero_mul, exp_zero]
  exact Place.valueGroupStep_nonneg _

/-- Each vector has a nonzero integer multiple in the lattice. -/
theorem exists_zsmul_mem_lattice (x : V) : ∃ m ≠ (0 : ℤ), m • x ∈ N.lattice := by
  -- Let `a x` be in the lattice, and `m / a` an algebraic integer. Then `m x = (m / a) (a x)`.
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨1, by simp⟩
  obtain ⟨a, ne, mem, -⟩ := N.exists_smul_mem_lattice hx (Classical.arbitrary _)
  obtain ⟨m, hm, integral⟩ : ∃ m ≠ (0 : ℤ), IsIntegral ℤ (m • a⁻¹) := by
    simpa using exists_integral_multiples ℤ ℚ {a⁻¹}
  exact ⟨m, hm, by
    simpa [ne, smul_smul, Int.cast_smul_eq_zsmul] using N.smul_mem_lattice mem integral⟩

/-- If `Tr ∘ φ` has integer values on the lattice, then at each prime the operator norm of the form
`φ` is at most the inverse of the absolute value of the different of `K`. The logarithm of this
inverse is `differentSize`. -/
theorem abs_le_of_trace_eq_intCast {φ : Dual K V}
    (integer : ∀ x : N.lattice, ∃ k : ℤ, k = Tr (φ x)) (v x) :
    (Place.finite v).abs (φ x) ≤ exp (Place.finite v).differentSize * N (.finite v) x := by
  -- Scale `x` to a member of the lattice of norm one. Its value lies in the inverse different.
  obtain rfl | ne := eq_or_ne x 0
  · simp
  obtain ⟨a, ha, mem, norm_eq⟩ := N.exists_smul_mem_lattice ne v
  have dual : a * φ x ∈ inverseDifferent ℚ K := mem_inverseDifferent.2 fun b ↦ by
    simpa [mul_comm, eq_comm] using integer ⟨_, N.smul_mem_lattice mem b.isIntegral_coe⟩
  have value_le : v.valuation K (a * φ x) ≤ .exp (v.differentExponent ℚ : ℤ) :=
    mem_inverseDifferent_iff_valuation_le.1 dual v
  refine le_of_mul_le_mul_left ?_ ((Place.finite v).abs.pos ha)
  rw [← map_mul, mul_left_comm, ← N.smul_eq, norm_eq, mul_one]
  exact (Place.abs_finite_le_exp_mul_valueGroupStep_iff v).2 value_le

/-! ### The Minkowski embedding -/

local notation "E" => EuclideanSpace ℂ ((K →+* ℂ) × κ)

/-- The Minkowski embedding of `V` in a Euclidean space, scaled by the norm. The entry `(σ, i)` of
the image of `x` is `σ` of the value at `x` of the `i`-th defining form at the place of `σ`, divided
by the bound for that form on the unit ball. So the largest entry is the largest of the norms of `x`
at the infinite places. For the maximum norm on `K` it lists the conjugates of a number. -/
noncomputable def conjugates : V →+ E :=
  .mk' (fun x ↦ .toLp 2 fun (σ, i) ↦
      exp (-N.side (.infinite (.mk σ)) i) * σ (N.forms (.infinite (.mk σ)) x i))
    (by simp [PiLp.ext_iff, mul_add])

theorem le_iff_norm_conjugates_le {σ : K →+* ℂ} {r : ℝ} (hr : 0 ≤ r := by positivity) :
    N (.infinite (.mk σ)) x ≤ r ↔ ∀ i, ‖N.conjugates x (σ, i)‖ ≤ r := by
  simp [conjugates, N.le_iff hr, Complex.norm_exp, exp_neg, inv_mul_le_iff₀ (exp_pos _)]

variable [Fintype κ]

/-- A lattice vector whose Minkowski embedding has norm at most `exp t` has norm at most `1` at the
primes and at most `exp t` at the infinite places. -/
theorem isShort_of_norm_conjugates_le (hx : x ∈ N.lattice) (le : ‖N.conjugates x‖ ≤ exp t) :
    N.IsShort t x
  | .infinite w => by
    simpa using N.le_iff_norm_conjugates_le.2 fun i ↦
      (PiLp.norm_apply_le _ (w.embedding, i)).trans le
  | .finite v => by simpa using hx v

/-- Let the real inner products of `c` with the image of the Minkowski embedding be rational. They
are the traces of the values of a form over `K`, whose operator norm at each infinite place is at
most `‖c‖` times the number of defining forms. -/
theorem exists_trace_eq_inner {c : E} (rational : ∀ x, ∃ q : ℚ, q = ⟪c, N.conjugates x⟫) :
    ∃ φ : Dual K V, (∀ x, Tr (φ x) = ⟪c, N.conjugates x⟫) ∧
      ∀ (w : InfinitePlace K) x, w (φ x) ≤ card κ * ‖c‖ * N (.infinite w) x := by
  -- The product is the real part of a sum of terms `γ x σ` that are `σ`-linear in `x`.
  let γ (x σ) := ∑ i, inner ℂ (c (σ, i)) (N.conjugates x (σ, i))
  have inner_eq (x) : ⟪c, N.conjugates x⟫ = (∑ σ, γ x σ).re := by
    simp [γ, PiLp.inner_apply, sum_prod_type]
  have smul (z : K) (x σ) : γ (z • x) σ = σ z * γ x σ := by
    simp [γ, conjugates, mul_sum, mul_left_comm, mul_assoc]
  have γ_le (x σ) : ‖γ x σ‖ ≤ card κ * ‖c‖ * N (.infinite (.mk σ)) x := by
    grw [norm_sum_le, norm_inner_le_norm, PiLp.norm_apply_le c,
      N.le_iff_norm_conjugates_le.1 le_rfl]
    simp [mul_assoc]
  -- It is to be the trace of `φ x`, which gives the coordinates of `φ x` in a basis of `K`. The
  -- conjugates of `φ x` are means of two terms.
  choose q hq using rational
  let b := finBasis ℚ K
  let φ (x : V) := ∑ i, q (b.traceDual i • x) * b i
  have apply (σ x) : σ (φ x) = (γ x σ + conj (γ x (conjugate σ))) / 2 :=
    calc σ (φ x) = ∑ i, (∑ τ, τ (b.traceDual i) * γ x τ).re * σ (b i) := by
          simp [φ, ← smul, ← inner_eq, ← hq, -Complex.re_sum]
      _ = _ := sum_re_mul_embedding_eq ..
  obtain ⟨σ⟩ : Nonempty (K →+* ℂ) := inferInstance
  let linear : Dual K V :=
    { toFun := φ
      map_add' x y := σ.injective <| by
        simp [apply, γ, add_mul, sum_add_distrib]
        ring
      map_smul' z x := σ.injective (by simp [apply, smul, ← mul_add, mul_div_assoc]) }
  refine ⟨linear, fun x ↦ Complex.ofReal_injective ?_, fun w x ↦ ?_⟩
  · -- Conjugation permutes the embeddings.
    have swap : ∑ σ, conj (γ x (conjugate σ)) = ∑ σ, conj (γ x σ) :=
      (involutive_conjugate K).bijective.sum_comp fun σ ↦ conj (γ x σ)
    simp [linear, inner_eq, ratCast_trace_eq_sum, apply, Complex.re_eq_add_conj, ← sum_div,
      sum_add_distrib, swap]
  · change w (φ x) ≤ _
    grw [← w.norm_embedding_eq, apply, norm_div, norm_add_le, Complex.norm_conj, γ_le, γ_le]
    simp [InfinitePlace.mk_conjugate_eq]

/-- Let `c` have integer inner products with the image of the lattice, and let `‖c‖` times the
number of defining forms be at most `exp s` over the root discriminant. Then the inner products
with `c` are the traces of the values of a form of height at most `s`. -/
theorem exists_isFormOfHeightLE_trace_eq_inner {c : E}
    (integer : ∀ z : N.lattice, ⟪c, N.conjugates z⟫ ∈ 𝐙)
    (small : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K))) :
    ∃ φ, N.IsFormOfHeightLE ⊤ s φ ∧ ∀ x, Tr (φ x) = ⟪c, N.conjugates x⟫ := by
  -- All products are rational, so they are traces.
  have rational (x) : ∃ q : ℚ, q = ⟪c, N.conjugates x⟫ := by
    obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
    obtain ⟨k, hk⟩ := integer ⟨_, mem⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ m, inner_smul_right] at hk
    exact ⟨k / m, by simpa [div_eq_iff, ne, mul_comm] using hk⟩
  obtain ⟨φ, trace_eq, bounded⟩ := N.exists_trace_eq_inner rational
  -- The different bounds the form at the primes, and its size averages to the root discriminant.
  let β (w : Place K) := w.differentSize + w.arch * (s - log (rootDiscr K))
  have average : placeAverage β = s := by
    rw [placeAverage_add, placeAverage_differentSize, placeAverage_arch_mul]
    ring
  have traces : ∀ z : N.lattice, ∃ k : ℤ, k = Tr (φ z) := by
    simpa [AddSubgroup.mem_zmultiples_iff, ← trace_eq, ← Rat.cast_inj (α := ℝ)] using integer
  have le : ∀ (w : Place K) x, w.abs (φ x) ≤ exp (β w) * N w x
    | .finite v, x => by simpa [β] using N.abs_le_of_trace_eq_intCast traces v x
    | .infinite w, x => by
      grw [Place.abs_infinite, bounded, small]
      simp [β, Place.differentSize]
  exact ⟨φ, ⟨β, by fun_prop, average.le, fun w x _ ↦ le w x⟩, trace_eq⟩

/-! ### Transference -/

/-- **Transference theorem.** Let each form of height at most `s` vanish at `x`, and let
`s + t ≥ log (rootDiscr K) + 2 + 4 (log [K : ℚ] + m)`. Here `rootDiscr K = |D| ^ (1 / [K : ℚ])` for
the discriminant `D`, and `m` is the number of defining forms. Then `x` is a combination of vectors
of norm at most `1` at the primes and at most `exp t` at the infinite places. So these vectors span
`V` if no nonzero form has height at most `s`. The coefficients lie in `F`, in practice `ℚ` or `K`:
any field of characteristic zero that acts on `V` will do, as an integer multiple of `x` is a sum of
such vectors. The last two terms cover a factor `3 (2 [K : ℚ] m) ^ 4`. -/
theorem mem_span_isShort_of_le (F : Type*) [Field F] [CharZero F] [Module F V]
    (killed : ∀ φ, N.IsFormOfHeightLE ⊤ s φ → φ x = 0)
    (ht : log (rootDiscr K) + 2 + 4 * (log (finrank ℚ K) + card κ) ≤ s + t) :
    x ∈ span F {u | N.IsShort t u} := by
  -- A multiple `g` of `x` lies in the lattice.
  obtain ⟨m, ne, mem⟩ := N.exists_zsmul_mem_lattice x
  let g : N.lattice := ⟨m • x, mem⟩
  -- The real dimension `2 m d` of the Euclidean space is at most `D = d exp m`.
  let D := exp (log (finrank ℚ K) + card κ)
  have rank : finrank ℝ E = finrank ℚ K * (2 * card κ) := by
    simpa [Embeddings.card, mul_left_comm] using (finrank_mul_finrank ℝ ℂ E).symm
  have rank_le : finrank ℝ E ≤ D := by
    grw [rank, Nat.cast_mul, Nat.cast_mul, Nat.cast_two, two_mul_le_exp, le_exp_log (finrank ℚ K),
      ← exp_add]
  have card_le : card κ ≤ D :=
    rank_le.trans' (mod_cast by nlinarith [finrank_pos (R := ℚ) (M := K)])
  -- The products with a small vector `c`, if integers, are the traces of a form of height at most
  -- `s`, which vanishes at `g`.
  let f := N.conjugates.comp N.lattice.subtype
  let R := exp (s - log (rootDiscr K)) / D
  have dual (c) (small : ‖c‖ ≤ R) (integer : ∀ u, ⟪c, f u⟫ ∈ 𝐙) : ⟪c, f g⟫ = 0 := by
    have norm_le : card κ * ‖c‖ ≤ exp (s - log (rootDiscr K)) := by
      grw [card_le, small, mul_div_cancel₀ _ (by positivity)]
    obtain ⟨φ, short, trace_eq⟩ := N.exists_isFormOfHeightLE_trace_eq_inner integer norm_le
    calc ⟪c, f g⟫ = Tr (φ (m • x)) := (trace_eq _).symm
      _ = 0 := by simp [killed φ short]
  -- So `g` is a sum of members of small Euclidean norm.
  have sum : g ∈ AddSubgroup.closure {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} :=
    f.mem_closure_of_dual rank_le (by positivity) (by positivity) dual
  -- They are short, as `3 ≤ exp 2`.
  have loss_le : 3 * (D ^ 3 / R) ≤ exp t := calc
    _ = (2 + 1) * exp (log (rootDiscr K) - s) * D ^ 4 := by
      rw [← neg_sub, exp_neg]
      simp [R, D, field]
      ring
    _ ≤ exp t := by
      grw [add_one_le_exp, ← exp_nat_mul, ← exp_add, ← exp_add, exp_le_exp, Nat.cast_ofNat]
      linarith
  let S := (span F {u | N.IsShort t u}).toAddSubgroup.comap N.lattice.subtype
  have short : {u | ‖f u‖ ≤ 3 * (D ^ 3 / R)} ⊆ S := fun u le ↦
    subset_span (N.isShort_of_norm_conjugates_le u.2 (le.trans loss_le))
  have multiple : m • x ∈ span F {u | N.IsShort t u} := S.closure_le.2 short sum
  rwa [← Int.cast_smul_eq_zsmul F, smul_mem_iff _ (mod_cast ne)] at multiple

/-- The transference theorem for a subspace `T` of `W`, measured by `N` through a linear map `p` to
`V`. Let `s + t ≥ (m + 1) * (8 (1 + log d) + log |D| / d)`, for `m` defining forms and the degree
`d` and discriminant `D` of `K` (the second factor is `logDegreeRootDiscr K`). If each form of
height at most `s` on `p T` vanishes at `p y`, where `y ∈ T`, then `y` is a combination over `K` of
vectors `u ∈ T` such that `p u` has norm at most `1` at the primes and `exp t` at the infinite
places. -/
theorem mem_span_isShort {W : Type*} [AddCommGroup W] [Module K W] (p : W →ₗ[K] V)
    {T : Submodule K W} {y : W} (hy : y ∈ T)
    (killed : ∀ φ, N.IsFormOfHeightLE (T.map p) s φ → φ (p y) = 0)
    (ht : (card κ + 1) * logDegreeRootDiscr K ≤ s + t) :
    y ∈ span K {u ∈ T | N.IsShort t (p u)} := by
  -- Apply the theorem to the image of `T`, whose forms extend to `V`.
  let q := p.submoduleMap T
  have image : q ⟨y, hy⟩ ∈ span K {u | (N.restrict (T.map p)).IsShort t u} := by
    refine mem_span_isShort_of_le _ K (s := s) (fun φ short ↦ ?_) ?_
    · obtain ⟨φ, rfl⟩ := φ.exists_extend
      exact killed φ (by simpa [IsFormOfHeightLE] using short)
    · grw [← ht, logDegreeRootDiscr]
      nlinarith [log_natCast_nonneg (finrank ℚ K), log_rootDiscr_nonneg K,
        (card κ).cast_nonneg (α := ℝ)]
  -- The span of a preimage is the preimage of the span.
  rw [← mem_comap, ← span_preimage_eq ⟨0, by simp [IsShort, exp_nonneg]⟩
    fun u _ ↦ p.submoduleMap_surjective T u] at image
  refine span_mono ?_ (apply_mem_span_image_of_mem_span T.subtype image)
  exact Set.image_subset_iff.2 fun u short ↦ ⟨u.2, short⟩

end AdelicNorm

end NumberField

