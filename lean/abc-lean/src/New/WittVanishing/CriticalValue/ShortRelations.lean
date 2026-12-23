import New.WittVanishing.CriticalValue.SmallMultiples

/-!
# Short relations span all rational relations

This is the third step towards small interpolants of critical values (`CriticalValue.Main`): it lets
one lower the norm of a polynomial over `ℤ` without changing its Taylor expansion below order `n`.
Polynomials have a variable `T x` for each `x` in a finite set `S` of integers of a number field `F`
of degree `d`, and `g` is the point `T x = x`. The number `Y` is at least
`exp (8 (1 + log d) + log |disc F| / d)` (`BoundsDegreeDiscr`) and the houses in `S`. Here a
*relation* of order `n` is a polynomial that vanishes to order `n` at `g`, such as
`(T i ^ 2 + 1) ^ n` over `ℚ(i)`; *short of level* `k` means degree at most `k` and `houseNorm` at
most `Y ^ k` (`IsShort`); `Tr` (`trace`) acts on coefficients, and `taylor (↑)` is the expansion at
`g`.

Results: relations over `ℚ` are rational combinations of short relations over `ℤ`
(`mem_shortRelationSpan_of_one_mem_smallMultipleSpan`), and rounding the coefficients gives a nearby
relation over `ℤ` (`exists_near_of_mem_shortRelationSpan`), as in a lattice with a short system of
full rank. The first uses a short `Γ` over `𝓞 F` whose other conjugates vanish at `g`
(`SeparatesConjugates`; as for `T i + i`), and assumes `1 ∈ smallMultipleSpan S Y (Γ(g) ^ n) k`,
which `SmallMultiples` supplies for a suitable `S` if `Γ(g) ≠ 0`, `Y` is large against the house of
`Γ(g) ^ n`, and `k` against `log d`. Then `1 = ρ + Tr (q Γ ^ n)` with `q ∈ F`, where `ρ` is a
rational combination of short relations of order one. So a relation `Θ` of
order `n` over `ℚ` is `Θ ρ + Tr (q Θ Γ ^ n)`. The trace is a
combination of short relations of order `n`, and if `Θ` is one of order `i < n`, then `Θ ρ` is one
of order `i + 1`. Induct from `i = 0` (monomials).
-/

open NumberField Module Finset MvPolynomial SetLike

noncomputable section

namespace WittVanishing.IntegerVarPolynomial

variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {j k k' n n' : ℕ}
  {Θ Θ' Γ : IntegerVarPolynomial F}

/-- The *span of short relations*: the `ℚ`-span of the polynomials over `ℤ` in the variables `S`,
of degree at most `k` and house norm at most `Y ^ k`, that vanish to order `n` at the point
`T x = x`. Its members need be neither short nor integral; with a short relation `c` it contains
`c / 7`. They can be approximated by polynomials over `ℤ` that vanish to the same order
(`exists_near_of_mem_shortRelationSpan`). -/
def shortRelationSpan (S : Finset (𝓞 F)) (Y : ℝ) (n k : ℕ) : Submodule ℚ (IntegerVarPolynomial F) :=
  .span ℚ {c | IsShort ℤ S Y k c ∧ c ∈ vanishingIdealAt ^ n}

theorem shortRelationSpan_mono (hY : 1 ≤ Y) (hn : n' ≤ n) (hk : k ≤ k') :
    shortRelationSpan S Y n k ≤ shortRelationSpan S Y n' k' :=
  Submodule.span_mono fun _ ⟨short, vanishes⟩ =>
    ⟨short.mono hY hk, Ideal.pow_le_pow_right hn vanishes⟩

/-- In a product of combinations of short relations the orders add and the levels add. -/
theorem mul_mem_shortRelationSpan (h : Θ ∈ shortRelationSpan S Y n k)
    (h' : Θ' ∈ shortRelationSpan S Y n' k') :
    Θ * Θ' ∈ shortRelationSpan S Y (n + n') (k + k') := by
  refine ((Submodule.span_mul_span ..).trans_le (Submodule.span_mono ?_))
    (Submodule.mul_mem_mul h h')
  rintro _ ⟨c, ⟨short, vanishes⟩, c', ⟨short', vanishes'⟩, rfl⟩
  exact ⟨short.mul short',
    (pow_add vanishingIdealAt n n').ge (Ideal.mul_mem_mul vanishes vanishes')⟩

omit [NumberField F] in
/-- The Taylor expansion at `g` has the same variables and the same degree bound. -/
theorem taylor_mem_ofDegreeLE (hΘ : Θ ∈ ofDegreeLE F S j) : taylor (↑) Θ ∈ ofDegreeLE F S j :=
  -- Each variable goes to `T x + x`, of degree one.
  map_mem_of_mem_ofDegreeLE (taylor _).toAlgHom (fun _ _ le _ h => ofDegreeLE_mono h le)
    (fun x hx => by simpa using add_mem (X_mem_ofDegreeLE hx) (C_mem_ofDegreeLE (x : F))) hΘ

/-- **Rounding.** Let `Θ` be a rational combination of polynomials over `ℤ` in `S` of degree at most
`k` and norm at most `Y ^ k` that vanish to order `n` at `g`. Then `Θ` is within
`(#S + 1) ^ k Y ^ k`, in the house norm, of a polynomial over `ℤ` of degree at most `k` that
vanishes to order `n`. -/
theorem exists_near_of_mem_shortRelationSpan (hY : 0 ≤ Y) (hΘ : Θ ∈ shortRelationSpan S Y n k) :
    ∃ c ∈ ofDegreeLE ℤ S k,
      c ∈ vanishingIdealAt ^ n ∧ houseNorm (Θ - c) ≤ (#S + 1) ^ k * Y ^ k := by
  -- Write `Θ` with no more short relations than the dimension of their span, at most
  -- `(#S + 1) ^ k`, and round the coefficients `θ` down. Each term adds an error at most
  -- `Y ^ k`.
  have le : shortRelationSpan S Y n k ≤ ofDegreeLE ℚ S k :=
    Submodule.span_le.2 fun c hc => mem_ofDegreeLE_of_tower ℚ hc.1.mem
  unfold shortRelationSpan at le
  have := Submodule.finiteDimensional_of_le le
  obtain ⟨θ, card_le, hθ, rfl⟩ := Submodule.mem_span_set_iff_exists_finsupp_le_finrank.1 hΘ
  have error_le (v) (hv : v ∈ θ.support) : houseNorm (θ v • v - ⌊θ v⌋ • v) ≤ Y ^ k := by
    have fract_le : house (algebraMap ℚ F (Int.fract (θ v))) ≤ 1 := by
      simp [house_le_iff_forall_embedding, Int.abs_fract, (Int.fract_lt_one _).le]
    grw [← Int.cast_smul_eq_zsmul ℚ, ← sub_smul, houseNorm_smul_le, Int.self_sub_floor, fract_le,
      one_mul, (hθ hv).1.norm_le]
  refine ⟨∑ v ∈ θ.support, ⌊θ v⌋ • v, sum_mem fun v hv => zsmul_mem (hθ hv).1.mem _,
    sum_mem fun v hv => zsmul_mem (hθ hv).2 _, ?_⟩
  grw [Finsupp.sum, ← sum_sub_distrib, map_sum_le_sum, sum_le_card_nsmul _ _ _ error_le,
    nsmul_eq_mul, card_le, Submodule.finrank_mono le, finrank_ofDegreeLE_le]
  simp

variable (large : BoundsDegreeDiscr F Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y)
  (separates : SeparatesConjugates Γ) (Γ_short : IsShort (𝓞 F) S Y k (Γ ^ n))
include large hS separates Γ_short

/-- Let `Γ` separate, and let `Γ ^ n` be over `𝓞 F` and short of level `k`. If `Θ` over `F` has
degree at most `j` and vanishes to order `n` at `g`, then `Tr (Θ Γ ^ n)` is a rational combination
of relations of order `n` over `ℤ` that are short of level `2 j + k + 2`. -/
theorem trace_mul_mem_shortRelationSpan (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE F S j) : trace (Θ * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) := by
  -- The Taylor expansion `P` of `Θ` has terms of degrees between `n` and `j`.
  let P := taylor (↑) Θ
  have support : P.support ⊆ exponents S j := (mem_ofDegreeLE.1 (taylor_mem_ofDegreeLE hΘ)).1
  have order (m) (lt : m.degree < n) : m ∉ P.support :=
    notMem_support_iff.2 (mem_ker_eval_pow_iff.1 vanishes m lt)
  -- So `Θ` is a rational combination of the `b i (T - g) ^ m`, where `b` is a small basis of `F`.
  obtain ⟨b, hb⟩ := exists_basis_house_le F
  let M (m) := (taylor ((↑) : 𝓞 F → F)).symm.toAlgHom (monomial m 1)
  have expand : Θ = ∑ m ∈ P.support, ∑ i, b.repr (P.coeff m) i • b i • M m := by
    simp only [← smul_assoc, ← sum_smul, b.sum_repr]
    simp [← map_smul, ← map_sum, M, P]
  -- Each of these is a short relation over `𝓞 F`. Times `Γ ^ n`, its trace is one over `ℤ`.
  have factor_short (x) (hx : x ∈ S) : IsShort (𝓞 F) S Y 2 (X x - C (x : F)) :=
    (isShort_X hx (hS x hx)).sub large.two_le
      (isShort_C (k := 1) (z := x) (by simpa using hS x hx))
  have term_mem {m} (hm : m ∈ P.support) (i) :
      trace (b i • M m * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) := by
    have power : IsShort (𝓞 F) S Y (j * 2) (M m) :=
      isShort_map_monomial large.one_le (hm := support hm) (by simpa using factor_short)
    have short : IsShort (𝓞 F) S Y (1 + j * 2) (b i • M m) :=
      power.smul (z := ⟨b i, (hb i).1⟩) (by simpa using! (hb i).2.trans large.field_le)
    have high : b i • M m ∈ vanishingIdealAt ^ n := Submodule.smul_of_tower_mem _ _ <|
      mem_ker_eval_pow_iff.2 fun α lt ↦ by
        classical simp [M, coeff_monomial, ne_of_mem_of_not_mem hm (order α lt)]
    have near : trace (b i • M m * Γ ^ n) - b i • M m * Γ ^ n ∈ vanishingIdealAt ^ n :=
      separates.trace_sub_mem_of_pow_dvd (dvd_mul_left ..)
    exact Submodule.subset_span ⟨((short.mul Γ_short).trace large).mono large.one_le,
      (Submodule.sub_mem_iff_left _ (Ideal.mul_mem_right _ _ high)).1 near⟩
  rw [expand]
  simp only [sum_mul, map_sum, smul_mul_assoc (_ : ℚ), map_smul]
  exact sum_mem fun m hm => sum_mem fun i _ => Submodule.smul_mem _ _ (term_mem hm i)

/-- **Short relations span.** Every polynomial over `ℚ` in `S` of degree at most `j` that vanishes
to order `n > 0` at `g` is a rational combination of polynomials over `ℤ` that vanish to order `n`,
of degree at most `k' = 2 j + n (2 k + 2)` and house norm at most `Y ^ k'`. The standing assumptions
are that `Y` bounds the degree and discriminant of `F` and the houses in `S`, that
all conjugates of `Γ` but `Γ` vanish at `g`, and that `Γ ^ n` is over `𝓞 F` with degree at most `k`
and norm at most `Y ^ k`. The hypothesis `small` says that `1` is a rational combination of such
polynomials over `ℤ` whose values are `Γ(g) ^ n` times integers of house at most `Y ^ k`
(`smallMultipleSpan`); it removes the factor `Γ ^ n`. Each order adds the level `2 k + 2`; only the
linear growth of `k'` matters. -/
theorem mem_shortRelationSpan_of_one_mem_smallMultipleSpan (hn : 0 < n)
    (small : 1 ∈ smallMultipleSpan S Y (value (Γ ^ n)) k) (vanishes : Θ ∈ vanishingIdealAt ^ n)
    (hΘ : Θ ∈ ofDegreeLE ℚ S j) : Θ ∈ shortRelationSpan S Y n (2 * j + n * (2 * k + 2)) := by
  -- A small multiple `p` has the value of some `Tr (q Γ ^ n)`, so the difference is a short
  -- relation.
  let traces := trace ∘ₗ (LinearMap.toSpanSingleton F _ (Γ ^ n)).restrictScalars ℚ
  have le : smallMultipleSpan S Y (value (Γ ^ n)) k ≤
      shortRelationSpan S Y 1 (2 * k + 2) ⊔ traces.range := by
    refine Submodule.span_le.2 fun p ⟨hp, q, value_p, q_le⟩ => ?_
    have short : IsShort ℤ S Y (2 * k + 2) (p - trace (q • Γ ^ n)) :=
      hp.sub large.two_le ((Γ_short.smul q_le).trace large)
    exact Submodule.mem_sup.2 ⟨_, Submodule.subset_span
      ⟨short, by simp [value_p, separates.value_trace_smul_pow hn]⟩, _, ⟨q, rfl⟩, sub_add_cancel ..⟩
  -- So `1 = ρ + Tr (q Γ ^ n)` with `q ∈ F`. Multiply by `Θ`; the second term has order `n`.
  obtain ⟨ρ, hρ, _, ⟨q, rfl⟩, one_eq : ρ + trace (q • Γ ^ n) = 1⟩ := Submodule.mem_sup.1 (le small)
  have split : Θ * ρ + trace (q • Θ * Γ ^ n) = Θ := by
    rw [smul_mul_assoc, ← mul_smul_comm, trace_mul hΘ, ← mul_add, one_eq, mul_one]
  have trace_mem : trace (q • Θ * Γ ^ n) ∈ shortRelationSpan S Y n (2 * j + k + 2) :=
    trace_mul_mem_shortRelationSpan large hS separates Γ_short
      (Submodule.smul_of_tower_mem _ q vanishes)
      (Submodule.smul_mem _ q (mem_ofDegreeLE_of_tower F hΘ))
  -- Raise the order step by step, from that of the monomials, which is zero.
  suffices ∀ i ≤ n, Θ ∈ shortRelationSpan S Y i (2 * j + i * (2 * k + 2)) from this n le_rfl
  intro i hi
  induction i with
  | zero =>
    refine Submodule.span_mono (Set.image_subset_iff.2 fun m hm => ?_) hΘ
    exact ⟨(isShort_monomial large.one_le hS hm).mono large.one_le, by simp⟩
  | succ i ih =>
    -- The product `Θ ρ` gains an order.
    simpa only [split, add_one_mul i, ← add_assoc] using
      add_mem (mul_mem_shortRelationSpan (ih (by omega)) hρ)
        (shortRelationSpan_mono large.one_le hi (by omega) trace_mem)

end WittVanishing.IntegerVarPolynomial
