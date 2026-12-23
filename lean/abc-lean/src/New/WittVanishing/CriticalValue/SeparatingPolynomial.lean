import New.WittVanishing.CriticalValue.Defs

/-!
# Rational approximation by a separating polynomial of small norm

This is the first step towards small interpolants of critical values (`CriticalValue.Main`): it
approximates linear polynomials over a number field `F` of degree `d` by polynomials over `ℚ`, to
order `n` at a point. The norm grows by a factor free of the discriminant, so the interpolant of an
integer `x` is hardly larger than `x`; the discriminant enters only the houses of the variables.
Polynomials have a variable `T x` for each `x ∈ 𝓞 F`, the point `g` is `T x = x`, and the norm is
`∑ house (c m) ∏ house x ^ m(x)` over the terms `c m T ^ m` (`houseNorm`). A polynomial
`E = ∑ c m T ^ m` *separates* if `conjValue τ σ E = ∑ σ (c m) τ (g) ^ m` is zero for all embeddings
`σ ≠ τ`, as for `T i + i` over `ℚ(i)`. Then the other conjugates of `P E ^ n` vanish to order `n` at
`g`, so the trace on coefficients has `Tr (P E ^ n) ≡ P E ^ n` to order `n`.

Main result (`BoundsDegreeDiscr.exists_finset_rat_approx_houseNorm_le`): there are `O(log d)`
integers of bounded house such that every linear polynomial over `F` in them agrees to order `n` at
`g` with one over `ℚ` of degree `O(n² log d)`; the norm grows by a factor `d ^ O(n²)`. Idea:
take integers `a` with conjugates near large multiples of fourth roots of unity, any two embeddings
being nearly opposite at some `a`. The factor `(T a + a) / (2 a)` is `1` at `g`, and its
`conjValue τ σ` is `(τ a + σ a) / (2 σ a)`, small for an opposite pair. So the product of these
factors nearly separates, and a linear map of its coefficients close to the identity gives a
separating `E` with `E(g) = 1` (`BoundsDegreeDiscr.exists_isShort_separatesConjugates`).
-/

open NumberField Module Real Finset MvPolynomial WittVanishing.IntegerVarPolynomial

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {k : ℕ}

/-! ### Correcting a polynomial that nearly separates -/

/-- Let `E` have degree at most `k` and norm at most `3 ^ k` (`IsShort`, level `k`), and the value
`1` at `g`. Let it nearly separate: `|conjValue τ σ E| ≤ 1 / (2 d)` for `σ ≠ τ`, `d = [F : ℚ]`. Then
some polynomial of level `k + 1` in the same variables separates and has the value `1`. -/
theorem IntegerVarPolynomial.IsShort.exists_separatesConjugates {E : IntegerVarPolynomial F}
    (hE : IsShort F S 3 k E) (value_eq : value E = 1)
    (small : Pairwise fun τ σ => ‖conjValue τ σ E‖ ≤ 1 / (2 * finrank ℚ F)) :
    ∃ E', IsShort F S 3 (k + 1) E' ∧ SeparatesConjugates E' ∧ value E' = 1 := by
  -- Let `Q m` be the coefficients of `Q`. At the embeddings, the matrix of the map
  -- `Ψ Q x = ∑ Tr (g ^ m x) Q m` consists of the values of the conjugates of `Q`.
  classical
  let Ψ (Q : IntegerVarPolynomial F) : F →ₗ[ℚ] F :=
    Q.coeff.sum fun m c => (Algebra.traceForm ℚ F (value (monomial m 1))).smulRight c
  have matrix (Q) (σ : F →+* ℂ) (x) : ∑ τ, conjValue τ σ Q * τ x = σ (Ψ Q x) := by
    have expand (τ) : conjValue τ σ Q = Q.coeff.sum fun m c => σ c * m.prod (τ · ^ ·) := rfl
    simp [expand, Ψ, Rat.smul_def, ratCast_trace_eq_sum, value, aeval_monomial, Finsupp.prod,
      Finsupp.sum, sum_mul, sum_comm (γ := F →+* ℂ), mul_rotate (σ _)]
  -- So `Ψ E` is within `1 / 2` of the identity, and its inverse `L` has norm at most `2`.
  have error (x : F) : house (Ψ E x - x) ≤ house x / 2 := house_le_iff_forall_embedding.2 fun σ =>
    calc ‖σ (Ψ E x - x)‖ = ‖∑ τ ∈ univ.erase σ, conjValue τ σ E * τ x‖ := by
          simp [← matrix, conjValue_self, value_eq]
      _ ≤ ∑ _τ ∈ univ.erase σ, 1 / (2 * finrank ℚ F) * house x := norm_sum_le_of_le _ fun τ hτ =>
          norm_mul_le_of_le (small (ne_of_mem_erase hτ)) (norm_embedding_le_house x τ)
      _ ≤ house x / 2 := by
          have nonneg := house_nonneg x
          have degree_pos : 0 < finrank ℚ F := finrank_pos
          grw [erase_subset]
          simp [Embeddings.card, field]
  have house_le (x : F) : house x ≤ 2 * house (Ψ E x) := by
    have triangle : house x ≤ house (Ψ E x) + house (Ψ E x - x) := by
      simpa using house_sub_le (Ψ E x) (Ψ E x - x)
    linarith [error x]
  have injective : Function.Injective (Ψ E) :=
    (injective_iff_map_eq_zero _).2 fun x hx => by simpa [hx, house] using house_le x
  let L := LinearEquiv.ofInjectiveEndo (Ψ E) injective |>.symm
  have right (y) : Ψ E (L y) = y := L.symm_apply_apply y
  -- Apply `L` to the coefficients.
  let E' : IntegerVarPolynomial F := AddMonoidAlgebra.map (L : F →+ F) E
  have inverse (x : F) : Ψ E' x = x := calc
    Ψ E' x = L (Ψ E x) := by simp [Ψ, E', Finsupp.sum_mapRange_index, map_finsuppSum]
    _ = x := L.apply_symm_apply x
  -- By the independence of characters, the matrix of `Ψ E'` is the identity matrix.
  have independent : LinearIndependent ℂ fun τ : F →+* ℂ => ⇑τ :=
    (linearIndependent_monoidHom F ℂ).comp _ RingHom.toMonoidHom_injective
  have unit (σ) : ∀ τ, conjValue τ σ E' = if τ = σ then 1 else 0 :=
    Fintype.linearIndependent_iffₛ.1 independent _ _ (by simp [funext_iff, matrix, inverse])
  exact ⟨E',
    { mem := ofDegreeLE_mono (map_mem_ofDegreeLE _ hE.mem fun _ => ⟨_, rfl⟩)
      norm_le := by
        grw [houseNorm_map_le _ fun y => by simpa [right] using house_le (L y), hE.norm_le,
          show (2 : ℝ) ≤ 3 by norm_num, pow_succ'] },
    separatesConjugates_of_eq_ite fun τ σ => unit σ τ⟩

/-! ### Integers close to a pattern of fourth roots of unity -/

open ComplexEmbedding Complex in
/-- Let `d ≤ 2 ^ l` and `X ≤ ρ`, where `X` bounds the degree and the discriminant of `F`
(`BoundsDegreeDiscr`), and so the distance from any point of `F ⊗ ℝ` to `𝓞 F`. There is a family
`a j` of `2 l` integers with all conjugates of absolute value in `[ρ, 3 ρ]`, such that any two
distinct embeddings `σ`, `τ` have `|σ (a j) + τ (a j)| ≤ 2 X` for some `j`. -/
theorem BoundsDegreeDiscr.exists_nearly_opposite {X ρ : ℝ} (h : BoundsDegreeDiscr F X) (hρ : X ≤ ρ)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ a : Fin l ⊕ Fin l → 𝓞 F, (∀ j (σ : F →+* ℂ), ‖σ (a j)‖ ∈ Set.Icc ρ (3 * ρ)) ∧
      Pairwise fun σ τ : F →+* ℂ => ∃ j, ‖σ (a j) + τ (a j)‖ ≤ 2 * X := by
  -- Label the embeddings by `l` bits. The bits of `σ` and its conjugate give a fourth root of
  -- unity. If two of these differ, they or their squares are opposite.
  obtain ⟨label⟩ : Nonempty ((F →+* ℂ) ↪ Finset (Fin l)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Embeddings.card] using hl)
  let ζ (j σ) : ℂ := if j ∈ label σ then if j ∈ label (conjugate σ) then 1 else I
    else if j ∈ label (conjugate σ) then -I else -1
  let ε := Sum.elim ζ (ζ ^ 2)
  have norm_eq : ∀ j σ, ‖ε j σ‖ = 1 := by simp [ε, ζ, apply_ite norm]
  have conj_eq : ∀ j σ, ε j (conjugate σ) = star (ε j σ) := by
    have eq (j σ) : ζ j (conjugate σ) = star (ζ j σ) := by
      simp only [ζ, conjugate, star_star]
      split_ifs <;> simp
    simp [ε, eq]
  have opposite {σ τ} (ne : σ ≠ τ) : ∃ j, ε j σ = -ε j τ := by
    obtain ⟨j, hj⟩ : ∃ j, ¬ (j ∈ label σ ↔ j ∈ label τ) :=
      not_forall.1 (mt Finset.ext (label.injective.ne ne))
    refine Sum.exists.2 (exists_or.1 ⟨j, ?_⟩)
    simp only [ε, ζ, Sum.elim_inl, Sum.elim_inr, Pi.pow_apply]
    split_ifs <;> simp_all
  -- Every point of `F ⊗ ℝ` is near an integer: take integers near `2 ρ` times these roots of unity.
  have ρ_pos : 0 < ρ := by linarith [h.one_le]
  choose a near using fun j => exists_integer_norm_sub_le
    (x := fun σ => 2 * ρ * ε j σ) fun σ => by simp [conj_eq, map_ofNat]
  refine ⟨a, fun j σ => ?_, fun σ τ ne => (opposite ne).imp fun j hj => ?_⟩
  · have close : |2 * ρ - ‖σ (a j)‖| ≤ ρ := by
      simpa [norm_eq, abs_of_pos ρ_pos] using
        (abs_norm_sub_norm_le _ _).trans ((near j σ).trans (h.field_le.trans hρ))
    constructor <;> linarith [abs_le.1 close]
  · calc _ = ‖(2 * ρ * ε j σ - σ (a j)) + (2 * ρ * ε j τ - τ (a j))‖ := by
          rw [hj, ← norm_neg]
          ring_nf
      _ ≤ 2 * X := by grw [norm_add_le, near, near, h.field_le, two_mul]

/-- **A separating polynomial with a norm free of the discriminant.** Let `d = [F : ℚ] ≤ 2 ^ l` and
`X ≥ exp (8 (1 + log d) + log |disc F| / d)` (`BoundsDegreeDiscr`). In some set `S` of at most `2 l`
integers of house at most `X ^ (2 l + 3)` there is a polynomial `E` over `F` in the variables
`T x`, `x ∈ S`, with the value `1` at the point `T x = x`, where all its other conjugates vanish
(`SeparatesConjugates`), of degree at most `2 l + 1` and `houseNorm` at most `3 ^ (2 l + 1)`. Traces
of multiples of `E` give rational approximations. -/
theorem BoundsDegreeDiscr.exists_isShort_separatesConjugates {X : ℝ} (h : BoundsDegreeDiscr F X)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (2 * l) (X ^ (2 * l + 3)) ∧
      ∃ E, IsShort F S 3 (2 * l + 1) E ∧ SeparatesConjugates E ∧ value E = 1 := by
  -- Take nearly opposite integers of sizes between `ρ` and `3 ρ`.
  classical
  let ρ := X ^ (2 * l + 2)
  have one_le := h.one_le
  have three_le : 3 ≤ X := by linarith [h.hundred_le]
  have le_ρ : X ≤ ρ := le_self_pow₀ one_le (by omega)
  obtain ⟨a, size, opposite⟩ := h.exists_nearly_opposite le_ρ hl
  let S := univ.image a
  have house_le (j) : house (a j : F) ≤ 3 * ρ :=
    house_le_iff_forall_embedding.2 fun σ => (size j σ).2
  have inv_le (j) (σ : F →+* ℂ) : ‖σ (2 * a j : F)⁻¹‖ ≤ (2 * ρ)⁻¹ := by
    grw [(size j σ).1]
    simp [map_ofNat]
  -- The factors `(T (a j) + a j) / (2 a j)` have norm at most `3`.
  let f (j) : IntegerVarPolynomial F := (2 * a j : F)⁻¹ • (C (a j : F) + .X (a j))
  have short (j) : IsShort F S 3 1 (f j) :=
    have hX : IsShort F S (3 * ρ) 1 (.X (a j)) := isShort_X (by simp [S]) (house_le j)
    { mem := Submodule.smul_mem _ _ (add_mem (C_mem_ofDegreeLE _) hX.mem)
      norm_le :=
        calc _ ≤ (2 * ρ)⁻¹ * (3 * ρ + (3 * ρ) ^ 1) := by
              grw [IntegerVarPolynomial.houseNorm_smul_le, Algebra.algebraMap_self_apply,
                house_le_iff_forall_embedding.2 (inv_le j), map_add_le_add, houseNorm_C, house_le,
                  hX.norm_le]
          _ = _ := by field }
  have short_prod (I) : IsShort F S 3 (2 * l) (∏ j ∈ I, f j) :=
    (IsShort.prod fun j _ => short j).mono (by norm_num) (by simpa [two_mul] using card_le_univ I)
  -- Their product is `1` at `g`. In another conjugate, one factor nearly vanishes there.
  have value_eq (j) : value (f j) = 1 := by
    have ne : (a j : F) ≠ 0 := fun zero => by
      linarith [show ρ ≤ 0 by simpa [zero] using (size j (Classical.arbitrary _)).1]
    simp [f, ← two_mul, field]
  have small ⦃τ σ⦄ (ne : τ ≠ σ) : ‖conjValue τ σ (∏ j, f j)‖ ≤ 1 / (2 * finrank ℚ F) := by
    obtain ⟨j, cancel⟩ := opposite ne.symm
    have conjValue_eq : conjValue τ σ (f j) = σ (2 * a j : F)⁻¹ * (σ (a j) + τ (a j)) := by
      simp [f, conjValue, smul_eq_C_mul, mul_add]
    have pos : 0 < finrank ℚ F := finrank_pos
    calc _ = ‖conjValue τ σ (f j)‖ * ‖conjValue τ σ (∏ i ∈ univ.erase j, f i)‖ := by
          rw [← mul_prod_erase _ _ (mem_univ j), map_mul, norm_mul]
      _ ≤ (2 * ρ)⁻¹ * (2 * X) * X ^ (2 * l) := by
          grw [conjValue_eq, norm_mul, inv_le, cancel, norm_conjValue_le, (short_prod _).norm_le,
            three_le]
      _ = 1 / X := by simp [ρ, pow_add, field]
      _ ≤ _ := by grw [h.two_mul_finrank_le]
  -- Correct the product to a separating polynomial.
  exact ⟨S,
    { card_le := card_image_le.trans (by simp [two_mul])
      house_le := forall_mem_image.2 fun j _ => by grw [house_le, three_le, ← pow_succ'] },
    (short_prod univ).exists_separatesConjugates (by simp [value_eq]) small⟩

/-- **Rational approximation with a loss free of the discriminant.** Let `d = [F : ℚ] ≤ 2 ^ l`, and
let `X` bound the degree and discriminant of `F`. There is a set `S` of at most `2 l` integers of
house at most `X ^ (2 l + 3)` with the following property. Let `(n + 1)² (2 l + 2) ≤ i`, and let `P`
be a polynomial over `F` of degree at most one in the variables `T x`, `x ∈ S`. Then `P` agrees
to order `n` at `g` with a polynomial over `ℚ` in these variables, of degree at most `i` and norm
at most `3 ^ i` times that of `P`. -/
theorem BoundsDegreeDiscr.exists_finset_rat_approx_houseNorm_le {X : ℝ} (h : BoundsDegreeDiscr F X)
    {l : ℕ} (hl : finrank ℚ F ≤ 2 ^ l) :
    ∃ S : Finset (𝓞 F), FewSmallIntegers S (2 * l) (X ^ (2 * l + 3)) ∧
      ∀ {n i : ℕ}, (n + 1) ^ 2 * (2 * l + 2) ≤ i → ∀ P ∈ ofDegreeLE F S 1,
        ∃ p ∈ ofDegreeLE ℚ S i,
          p - P ∈ vanishingIdealAt ^ n ∧ houseNorm p ≤ 3 ^ i * houseNorm P := by
  -- Take the trace of `P R`, where `R` is a short polynomial in a separating `E` of level `k`.
  obtain ⟨S, hS, E, short, separates, value_eq⟩ := h.exists_isShort_separatesConjugates hl
  refine ⟨S, hS, fun {n i} hi P hP => ?_⟩
  set k := 2 * l + 1
  have one_le : (1 : ℝ) ≤ 3 := by norm_num
  have one_sub {l Q} (hQ : IsShort F S 3 l Q) : IsShort F S 3 (l + 1) (1 - Q) :=
    isShort_one.sub (by norm_num) hQ
  let R := 1 - (1 - E ^ n) ^ n
  have hR : IsShort F S 3 (n * (n * k + 1) + 1) R := one_sub ((one_sub (short.pow n)).pow n)
  have near : trace (P * R) - P ∈ vanishingIdealAt ^ n :=
    separates.trace_hermite_interpolation value_eq (by simp) (zero_add n).symm
  -- The trace loses the factor `d ≤ 3 ^ k`. The room `k ≥ 1` also covers the degree of `P`.
  have finrank_le : finrank ℚ F ≤ 3 ^ k := hl.trans (by gcongr <;> omega)
  have level_le : k + (n * (n * k + 1) + 1) ≤ i := by grind
  refine ⟨_, ofDegreeLE_mono (trace_mem (SetLike.mul_mem_graded hP hR.mem)), near, ?_⟩
  calc _ ≤ (3 ^ k : ℕ) * (houseNorm P * 3 ^ (n * (n * k + 1) + 1)) := by
        grw [houseNorm_trace_le, map_mul_le_mul, hR.norm_le, finrank_le]
    _ = 3 ^ (k + (n * (n * k + 1) + 1)) * houseNorm P := by grind
    _ ≤ _ := by grw [level_le]

end WittVanishing
