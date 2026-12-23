import Lib.NumberField.Place.Average

/-!
# Absolute heights

This file defines the absolute logarithmic Weil height, the basic `h` of the proofs, for a point of
projective space over a field of characteristic zero (`absLogHeight`). The height of an affine point
`x` is that of `(1 : x)` (`affineAbsLogHeight`); Mathlib's height of a number, `absLogHeight₁`, is
the case of the affine line. Mathlib's `logHeight` is the height relative to a number field `K`,
that is, `[K : ℚ] h`. As always in Lean, `log 0 = 0` and `log t = log |t|`.

Over `K` we have `h(x) = ∑_w [K_w : ℚ_p] / [K : ℚ] · log max |x i|_w`, where `|·|_w` extends the
usual absolute value of `ℚ` at the place `p` below `w` (`absLogHeight_eq_placeAverage`). Such a sum
is called `placeAverage`; its weights add up to `1` above each place of `ℚ`. The height is invariant
under field embeddings, scaling, and repeating coordinates (`absLogHeight_mul_map_comp_pow`).
Bounds for the coordinates at all places add up to a bound for the height
(`absLogHeight_le_placeAverage`). Conversely the height bounds each complex absolute value
(Liouville's inequality, `abs_log_norm_le_finrank_mul_absLogHeight₁`) and the normalised degree of
the divisor of zeros (`primeAverage_le_absLogHeight₁`).

Reference: Bombieri, Gubler, *Heights in Diophantine Geometry*, 2006, §1.4, §1.5.
-/

open Module Function Real IsDedekindDomain IntermediateField Height

@[fun_prop]
theorem Function.HasFiniteSupport.indicator {α M : Type*} [Zero M] {f : α → M}
    (hf : HasFiniteSupport f) (s : Set α) : HasFiniteSupport (s.indicator f) :=
  hf.subset (by simp)

theorem Real.le_exp_posLog (t : ℝ) : t ≤ exp (log⁺ t) :=
  (le_exp_log t).trans (exp_le_exp.mpr (le_max_right _ _))

/-- The largest absolute value of the coordinates of a nonzero vector is positive. -/
theorem AbsoluteValue.iSup_apply_pos {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    {x : ι → K} (hx : x ≠ 0) : 0 < ⨆ i, w (x i) :=
  have ⟨i, hi⟩ := ne_iff.1 hx
  (w.pos hi).trans_le (Finite.le_ciSup_of_le i le_rfl)

/-- Multiplying a nonzero vector by `c ≠ 0` adds `log |c|` to the logarithm of the largest absolute
value of its coordinates. -/
theorem AbsoluteValue.log_iSup_mul {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    {c : K} (hc : c ≠ 0)
    {x : ι → K} (hx : x ≠ 0) : log (⨆ i, w (c * x i)) = log (w c) + log (⨆ i, w (x i)) := by
  simp only [map_mul, ← Real.mul_iSup_of_nonneg (w.nonneg c),
    log_mul (w.ne_zero hc) (w.iSup_apply_pos hx).ne']

/-- The logarithm of the largest absolute value of a coordinate of `(1 : x)` is `log⁺ max |x i|`. -/
theorem AbsoluteValue.log_iSup_elim_one {K ι : Type*} [Field K] [Finite ι] (w : AbsoluteValue K ℝ)
    (x : ι → K) : log (⨆ o : Option ι, w (o.elim 1 x)) = log⁺ (⨆ i, w (x i)) := by
  -- The largest coordinate and `max 1 (max |x i|)` have the same upper bounds.
  rw [posLog_eq_log_max_one (Real.iSup_nonneg fun _ ↦ w.nonneg _)]
  refine congrArg log (eq_of_forall_ge_iff fun c ↦ ?_)
  cases isEmpty_or_nonempty ι <;> simp [ciSup_le_iff, Option.forall, -ciSup_unique]

namespace NumberField

/-- A subfield of finite degree over `ℚ` is a number field. -/
instance {K : Type*} [Field K] [CharZero K] (F : IntermediateField ℚ K) [FiniteDimensional ℚ F] :
    NumberField F where

/-- The absolute logarithmic Weil height of a point `x` of projective space over a field of
characteristic zero; for example `h(2 : 4 : 6) = log 3`. Take coordinates `y` of the point in a
number field `F`, and divide their height relative to `F` by `[F : ℚ]`. For a finite index type
all choices of `F` and `y` give the same value (`absLogHeight_mul_map_eq_div`), and the supremum
picks it. If there are none, the value is `0`. -/
@[irreducible] noncomputable def absLogHeight {K ι : Type*} [Field K] [CharZero K]
    (x : ι → K) : ℝ :=
  sSup {h | ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
    (x = fun i ↦ c * y i) ∧ h = logHeight y / finrank ℚ F}

/-- The *affine absolute logarithmic height* of a point `x` of affine space: the height of the
projective point `(1 : x)`. It is `0` if a coordinate is transcendental. -/
noncomputable def affineAbsLogHeight {K ι : Type*} [Field K] [CharZero K] (x : ι → K) : ℝ :=
  absLogHeight fun o : Option ι ↦ o.elim 1 x

variable {ι κ : Type*} [Finite ι] [Finite κ]

/-! ### Independence of the number field -/

section Relative

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]

/-- The height relative to `K`, divided by `[K : ℚ]`, is the weighted average of `log max |x i|`
over the places: the two sums differ only in the normalisation of the absolute values. -/
theorem logHeight_div_finrank_eq_placeAverage (x : ι → K) :
    logHeight x / finrank ℚ K = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) := by
  rw [div_eq_iff_mul_eq (mod_cast finrank_pos.ne'), mul_comm, eq_comm]
  obtain rfl | ne := eq_or_ne x 0
  · simp
  have infinite (v : InfinitePlace K) : (⨆ i, v (x i)) ^ v.mult ≠ 0 :=
    (pow_pos (v.1.iSup_apply_pos ne) _).ne'
  have finite (v : FinitePlace K) : 0 < ⨆ i, v (x i) := v.1.iSup_apply_pos ne
  calc logHeight x = ∑ v : InfinitePlace K, log ((⨆ i, v (x i)) ^ v.mult) +
        ∑ᶠ v : FinitePlace K, log (⨆ i, v (x i)) := by
        rw [logHeight_eq_log_mulHeight, mulHeight_eq ne, ← log_finprod finite,
          ← log_prod fun v _ ↦ infinite v, log_mul (Finset.prod_ne_zero_iff.2 fun v _ ↦ infinite v)
            (finprod_ne_zero fun v ↦ (finite v).ne')]
    _ = _ := by
        -- Mathlib's absolute values and multiplicities raise `w.abs` to the local degree.
        have : Nonempty ι := (ne_iff.1 ne).nonempty
        rw [FinitePlace.finrank_mul_placeAverage]
        simp only [← log_pow, Real.iSup_pow fun _ ↦ apply_nonneg _ _, FinitePlace.apply_eq_abs_pow,
          Place.abs_infinite]

/-- The height relative to a number field, divided by the degree of the field, does not change when
the field is enlarged. -/
theorem logHeight_map_div_finrank (φ : K →+* L) (x : ι → K) :
    logHeight (fun i ↦ φ (x i)) / finrank ℚ L = logHeight x / finrank ℚ K := by
  -- Both sides are the average over the places of `K`, since the weights above a place add up.
  let := φ.toAlgebra
  rw [logHeight_div_finrank_eq_placeAverage, logHeight_div_finrank_eq_placeAverage,
    ← placeAverage_under (K := K) L]
  simp only [← Place.abs_algebraMap, φ.algebraMap_toAlgebra]

/-- The absolute height may be computed in any number field in which the point has coordinates: a
nonzero multiple of the image of `x` under an embedding of `K` has as absolute height the height of
`x` relative to `K`, divided by `[K : ℚ]`. -/
theorem absLogHeight_mul_map_eq_div {Ω : Type*} [Field Ω] [CharZero Ω] (φ : K →+* Ω) (x : ι → K)
    {c : Ω} (hc : c ≠ 0) : absLogHeight (fun i ↦ c * φ (x i)) = logHeight x / finrank ℚ K := by
  -- The image `K'` of `K` is one of the fields in the definition. So it is enough that no other
  -- choice gives a larger value.
  let K' := φ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] K' := φ.toRatAlgHom.equivFieldRange
  have : FiniteDimensional ℚ K' := e.toLinearEquiv.finiteDimensional
  rw [absLogHeight, ← logHeight_map_div_finrank e.toRingHom]
  refine IsGreatest.csSup_eq ⟨⟨K', {}, c, hc, _, rfl, rfl⟩, ?_⟩
  -- Let `y` be coordinates in another field `F`. In the compositum `E`, `x` is a multiple of `y`.
  rintro _ ⟨F, _, a, ha, y, eq, rfl⟩
  obtain rfl | ne := eq_or_ne y 0
  · simpa using by positivity
  obtain ⟨j, hj : y j ≠ 0⟩ := ne_iff.1 ne
  let E := F ⊔ K'
  let y' (i) : E := inclusion le_sup_left (y i)
  let x' (i) : E := inclusion le_sup_right (e (x i))
  have value (i) : (x' i : Ω) = a / c * y' i := by
    rw [div_mul_eq_mul_div, eq_div_iff hc, mul_comm]
    exact congrFun eq i
  have multiple : x' = (x' j / y' j) • y' := funext fun i ↦ Subtype.ext (by simp [value, y', hj])
  have factor_ne : x' j / y' j ≠ 0 := by simp [Subtype.ext_iff, value, y', ha, hc, hj]
  calc logHeight y / finrank ℚ F = logHeight y' / finrank ℚ E :=
        (logHeight_map_div_finrank (inclusion le_sup_left).toRingHom y).symm
    _ = logHeight x' / finrank ℚ E := by rw [multiple, logHeight_smul_eq_logHeight _ factor_ne]
    _ ≤ _ := (logHeight_map_div_finrank (inclusion le_sup_right).toRingHom _).le

/-- Over a number field `K`, the absolute height is the height relative to `K` divided by
`[K : ℚ]`. -/
theorem absLogHeight_eq_logHeight_div_finrank (x : ι → K) :
    absLogHeight x = logHeight x / finrank ℚ K := by
  simpa using absLogHeight_mul_map_eq_div (.id K) x one_ne_zero

/-- The absolute height is the weighted average over the places `w` of `log max |x i|_w`. -/
theorem absLogHeight_eq_placeAverage (x : ι → K) :
    absLogHeight x = placeAverage fun w : Place K ↦ log (⨆ i, w.abs (x i)) :=
  (absLogHeight_eq_logHeight_div_finrank x).trans (logHeight_div_finrank_eq_placeAverage x)

end Relative

/-! ### Heights in a field of characteristic zero -/

section CharZero

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

theorem absLogHeight_nonneg (x : ι → K) : 0 ≤ absLogHeight x := by
  rw [absLogHeight]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨F, _, c, -, y, -, rfl⟩
  positivity

omit [Finite ι] in
/-- The height of a point with a transcendental ratio has the junk value `0`. -/
theorem absLogHeight_of_not_isIntegral {x : ι → K} (i j : ι) (hx : ¬IsIntegral ℚ (x i / x j)) :
    absLogHeight x = 0 := by
  rw [absLogHeight, ← Real.sSup_empty]
  refine congrArg _ (Set.eq_empty_of_forall_notMem ?_)
  rintro _ ⟨F, _, c, hc, y, rfl, -⟩
  exact hx (by simpa [mul_div_mul_left, hc] using (IsIntegral.of_finite ℚ (y i / y j)).map F.val)

/-- A finite tuple of algebraic numbers comes from a tuple in a number field. -/
theorem exists_numberField_map_eq_of_isIntegral {x : ι → K} (hx : ∀ i, IsIntegral ℚ (x i)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (y : ι → F), x = fun i ↦ (y i : K) :=
  have := finiteDimensional_adjoin (Set.forall_mem_range.mpr hx)
  ⟨adjoin ℚ (Set.range x), {}, fun i ↦ ⟨x i, subset_adjoin ℚ _ ⟨i, rfl⟩⟩, rfl⟩

omit [Finite ι] in
/-- A vector with ratios in a subfield is a nonzero multiple of a vector with entries in that
subfield. -/
theorem _root_.IntermediateField.exists_eq_mul_coe_of_div_mem {E : Type*} [Field E] [Algebra E K]
    (F : IntermediateField E K) {x : ι → K} (h : ∀ i j, x i / x j ∈ F) :
    ∃ c ≠ (0 : K), ∃ y : ι → F, x = fun i ↦ c * y i := by
  by_cases! zero : ∀ i, x i = 0
  · exact ⟨1, one_ne_zero, 0, by simp [funext_iff, zero]⟩
  · obtain ⟨i, hi⟩ := zero
    exact ⟨x i, hi, fun j ↦ ⟨x j / x i, h j i⟩, funext fun j ↦ (mul_div_cancel₀ _ hi).symm⟩

/-- A vector with algebraic ratios is a nonzero multiple of a vector with entries in a number
field. -/
theorem exists_numberField_eq_mul_coe {x : ι → K} (hx : ∀ i j, IsIntegral ℚ (x i / x j)) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F), ∃ c ≠ (0 : K), ∃ y : ι → F,
      x = fun i ↦ c * y i := by
  obtain ⟨F, _, r, eq⟩ := exists_numberField_map_eq_of_isIntegral fun p : ι × ι ↦ hx p.1 p.2
  exact ⟨F, ‹_›, F.exists_eq_mul_coe_of_div_mem fun i j ↦ (congrFun eq (i, j)).symm ▸ (r (i, j)).2⟩

/-- **Invariance of the height.** The height of a projective point does not change under an
embedding of fields, multiplication by a nonzero constant, and reordering or repeating the
coordinates. It is multiplied by `n` if all coordinates are raised to the power `n > 0`. The next
three lemmas and `absLogHeight_pow` are the special cases. -/
theorem absLogHeight_mul_map_comp_pow (φ : K →+* L) {f : κ → ι} (hf : Surjective f) (x : ι → K)
    {c : L} (hc : c ≠ 0) {n : ℕ} (hn : 0 < n) :
    absLogHeight (fun j ↦ c * φ (x (f j) ^ n)) = n * absLogHeight x := by
  obtain ⟨g, section_eq⟩ := hf.hasRightInverse
  by_cases! hx : ∀ i j, IsIntegral ℚ (x i / x j)
  · -- An algebraic point has coordinates in a number field `F`. Compute both heights in `F`.
    obtain ⟨F, _, a, ha, x, rfl⟩ := exists_numberField_eq_mul_coe hx
    have same : logHeight (x ∘ f) = logHeight x := le_antisymm (logHeight_comp_le f x) <| by
      simpa [comp_assoc, section_eq.comp_eq_id] using logHeight_comp_le g (x ∘ f)
    simp only [mul_pow, map_mul, ← mul_assoc]
    calc _ = logHeight ((x ∘ f) ^ n) / finrank ℚ F :=
          absLogHeight_mul_map_eq_div (φ.comp (algebraMap F K)) ((x ∘ f) ^ n) (by simp [hc, ha])
      _ = n * (logHeight x / finrank ℚ F) := by rw [logHeight_pow, same, mul_div_assoc]
      _ = _ := congrArg _ (absLogHeight_mul_map_eq_div (algebraMap F K) x ha).symm
  · -- A transcendental ratio stays transcendental, so both sides are zero.
    obtain ⟨i, j, hij⟩ := hx
    rw [absLogHeight_of_not_isIntegral i j hij, mul_zero,
      absLogHeight_of_not_isIntegral (g i) (g j)]
    simpa [mul_div_mul_left, hc, section_eq _, ← div_pow, IsIntegral.pow_iff hn] using
      mt (isIntegral_algHom_iff φ.toRatAlgHom φ.injective).1 hij

/-- The height of a projective point is invariant under embeddings of fields. -/
@[simp] theorem absLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : absLogHeight (fun i ↦ φ (x i)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (φ : K →+* L) surjective_id x one_ne_zero one_pos

/-- The height does not change when the coordinates are reordered or repeated. -/
theorem absLogHeight_comp_of_surjective {f : κ → ι} (hf : Surjective f) (x : ι → K) :
    absLogHeight (fun j ↦ x (f j)) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (.id K) hf x one_ne_zero one_pos

/-- The height does not change when all coordinates are multiplied by a nonzero constant. -/
theorem absLogHeight_const_mul (x : ι → K) {c : K} (hc : c ≠ 0) :
    absLogHeight (fun i ↦ c * x i) = absLogHeight x := by
  simpa using absLogHeight_mul_map_comp_pow (.id K) surjective_id x hc one_pos

/-- The height of a projective point is the affine height of its coordinates divided by any nonzero
one of them. -/
theorem absLogHeight_eq_affineAbsLogHeight_div {x : ι → K} {j : ι} (hj : x j ≠ 0) :
    absLogHeight x = affineAbsLogHeight fun i ↦ x i / x j := by
  -- The extra coordinate `1` repeats the coordinate `x j / x j`.
  have onto : Surjective fun o : Option ι ↦ o.getD j := fun i ↦ ⟨some i, rfl⟩
  rw [← absLogHeight_const_mul x (inv_ne_zero hj), ← absLogHeight_comp_of_surjective onto,
    affineAbsLogHeight]
  congr with (_ | i) <;> simp [hj, div_eq_inv_mul]

/-- The height of a number `x` is the height of the point `(x : 1)`. -/
theorem absLogHeight₁_eq_absLogHeight (x : K) : absLogHeight₁ x = absLogHeight ![x, 1] := by
  by_cases hx : IsIntegral ℚ x
  · have : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hx
    have eq : ![x, 1] = fun i ↦ algebraMap ℚ⟮x⟯ K (![AdjoinSimple.gen ℚ x, 1] i) := by
      ext i
      fin_cases i <;> rfl
    rw [eq, absLogHeight_map, absLogHeight_eq_logHeight_div_finrank, ← logHeight₁_eq_logHeight,
      logHeight₁_eq_log_mulHeight₁, absLogHeight₁, absMulHeight₁, dite_eq_left hx,
      log_rpow (mulHeight₁_pos _), inv_mul_eq_div]
  · rw [absLogHeight_of_not_isIntegral 0 1 (by simpa)]
    simp [absLogHeight₁, absMulHeight₁, hx]

/-- The height of a number is its height as a point of the affine line. -/
theorem absLogHeight₁_eq_affineAbsLogHeight (x : K) :
    absLogHeight₁ x = affineAbsLogHeight fun _ : Fin 1 ↦ x := by
  rw [absLogHeight₁_eq_absLogHeight, affineAbsLogHeight,
    ← absLogHeight_comp_of_surjective finSuccEquivLast.surjective]
  congr with i
  fin_cases i <;> rfl

/-- The height of an affine point is invariant under embeddings of fields. -/
@[simp] theorem affineAbsLogHeight_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : ι → K) : affineAbsLogHeight (fun i ↦ φ (x i)) = affineAbsLogHeight x := by
  rw [affineAbsLogHeight, affineAbsLogHeight, ← absLogHeight_map φ]
  congr 1
  ext (_ | i) <;> simp

/-- The height of a number is invariant under embeddings of fields. -/
@[simp] theorem absLogHeight₁_map {Φ : Type*} [FunLike Φ K L] [RingHomClass Φ K L] (φ : Φ)
    (x : K) : absLogHeight₁ (φ x) = absLogHeight₁ x := by
  simp only [absLogHeight₁_eq_affineAbsLogHeight, affineAbsLogHeight_map φ fun _ ↦ x]

section Coe

variable {E Ω : Type*} [Field E] [Field Ω] [CharZero Ω] [Algebra E Ω] (F : IntermediateField E Ω)

@[simp] theorem absLogHeight_coe (x : ι → F) : absLogHeight (fun i ↦ (x i : Ω)) = absLogHeight x :=
  absLogHeight_map F.val x

@[simp] theorem affineAbsLogHeight_coe (x : ι → F) :
    affineAbsLogHeight (fun i ↦ (x i : Ω)) = affineAbsLogHeight x :=
  affineAbsLogHeight_map F.val x

@[simp] theorem absLogHeight₁_coe (x : F) : absLogHeight₁ (x : Ω) = absLogHeight₁ x :=
  absLogHeight₁_map F.val x

end Coe

theorem affineAbsLogHeight_nonneg (x : ι → K) : 0 ≤ affineAbsLogHeight x := absLogHeight_nonneg _

theorem absLogHeight₁_nonneg (x : K) : 0 ≤ absLogHeight₁ x :=
  (absLogHeight_nonneg _).trans_eq (absLogHeight₁_eq_absLogHeight x).symm

theorem sum_absLogHeight₁_nonneg {ι : Type*} [Fintype ι] (x : ι → K) :
    0 ≤ ∑ i, absLogHeight₁ (x i) :=
  Finset.sum_nonneg fun _ _ ↦ absLogHeight₁_nonneg _

/-- The absolute height of a number may be computed in any number field containing it. -/
theorem absLogHeight₁_eq_logHeight₁_div_finrank {F : Type*} [Field F] [NumberField F] (x : F) :
    absLogHeight₁ x = logHeight₁ x / finrank ℚ F := by
  rw [absLogHeight₁_eq_absLogHeight, absLogHeight_eq_logHeight_div_finrank, logHeight₁_eq_logHeight]

/-- The height of `x ∈ Kⁿ` is that of the point `(1 : x)`, indexed by `Fin (n + 1)`. -/
theorem affineAbsLogHeight_eq_absLogHeight_cons {n : ℕ} (x : Fin n → K) :
    affineAbsLogHeight x = absLogHeight (Fin.cons 1 x : Fin (n + 1) → K) := by
  rw [affineAbsLogHeight, ← absLogHeight_comp_of_surjective (finSuccEquiv n).surjective]
  congr with i
  cases i using Fin.cases <;> simp

@[simp] theorem absLogHeight_zero : absLogHeight (0 : ι → K) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank,
    ← Pi.zero_def] using absLogHeight_map (algebraMap ℚ K) (0 : ι → ℚ)

@[simp] theorem absLogHeight_one : absLogHeight (fun _ : ι ↦ (1 : K)) = 0 := by
  simpa [absLogHeight_eq_logHeight_div_finrank] using absLogHeight_map (algebraMap ℚ K) (1 : ι → ℚ)

/-- Raising all coordinates to the power `n` multiplies the height by `n`. -/
theorem absLogHeight_pow (x : ι → K) (n : ℕ) :
    absLogHeight (fun i ↦ x i ^ n) = n * absLogHeight x := by
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  · simpa using absLogHeight_mul_map_comp_pow (.id K) surjective_id x one_ne_zero hn

@[simp] theorem absLogHeight₁_pow (x : K) (n : ℕ) :
    absLogHeight₁ (x ^ n) = n * absLogHeight₁ x := by
  simp only [absLogHeight₁_eq_absLogHeight, ← absLogHeight_pow]
  congr with i
  fin_cases i <;> simp

@[simp] theorem absLogHeight₁_neg (x : K) : absLogHeight₁ (-x) = absLogHeight₁ x := by
  simpa only [absLogHeight₁_pow, mul_right_inj' (by simp : ((2 : ℕ) : ℝ) ≠ 0)] using
    congrArg absLogHeight₁ (neg_sq x)

@[simp] theorem absLogHeight₁_inv (x : K) : absLogHeight₁ x⁻¹ = absLogHeight₁ x := by
  obtain rfl | hx := eq_or_ne x 0
  · rw [inv_zero]
  -- The point `(x⁻¹ : 1)` is `(1 : x)`.
  simp only [absLogHeight₁_eq_absLogHeight]
  rw [← absLogHeight_const_mul _ hx, ← absLogHeight_comp_of_surjective Fin.rev_surjective]
  congr with i
  fin_cases i <;> simp [hx]

@[simp] theorem absLogHeight₁_zpow (x : K) (n : ℤ) :
    absLogHeight₁ (x ^ n) = |(n : ℝ)| * absLogHeight₁ x := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

/-- The height of a fraction `a / b` in lowest terms is `log max |a| b`. -/
theorem absLogHeight₁_ratCast (q : ℚ) : absLogHeight₁ (q : K) = log (max q.num.natAbs q.den) := by
  rw [← eq_ratCast (algebraMap ℚ K), absLogHeight₁_map, absLogHeight₁_eq_logHeight₁_div_finrank,
    Rat.logHeight₁_eq_log_max]
  simp

@[simp] theorem absLogHeight₁_natCast (n : ℕ) : absLogHeight₁ (n : K) = log n := by
  rw [← Rat.cast_natCast, absLogHeight₁_ratCast, ← log_of_nat_eq_posLog,
    posLog_eq_log_max_one n.cast_nonneg]
  simp [max_comm]

@[simp] theorem absLogHeight₁_zero : absLogHeight₁ (0 : K) = 0 := by
  simpa using absLogHeight₁_natCast (K := K) 0

@[simp] theorem absLogHeight₁_one : absLogHeight₁ (1 : K) = 0 := by
  simpa using absLogHeight₁_natCast (K := K) 1

@[simp] theorem absLogHeight₁_ofNat (n : ℕ) [n.AtLeastTwo] :
    absLogHeight₁ (ofNat(n) : K) = log ofNat(n) :=
  absLogHeight₁_natCast n

/-- The height of an integer `n` is `log |n|`, which is what `Real.log n` means for `n < 0`. -/
@[simp] theorem absLogHeight₁_intCast (n : ℤ) : absLogHeight₁ (n : K) = log n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp

end CharZero

/-! ### The height as an average over places -/

section NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The height relative to `K` is `[K : ℚ]` times the absolute height. -/
theorem finrank_mul_absLogHeight (x : ι → K) : finrank ℚ K * absLogHeight x = logHeight x := by
  rw [absLogHeight_eq_logHeight_div_finrank, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]

/-- The height of a number relative to `K` is `[K : ℚ]` times its absolute height. -/
theorem finrank_mul_absLogHeight₁ (x : K) : finrank ℚ K * absLogHeight₁ x = logHeight₁ x := by
  rw [absLogHeight₁_eq_logHeight₁_div_finrank, mul_div_cancel₀ _ (mod_cast finrank_pos.ne')]

/-- The height of an affine point is the weighted average over the places of `log⁺ max |x i|_w`. -/
theorem affineAbsLogHeight_eq_placeAverage (x : ι → K) :
    affineAbsLogHeight x = placeAverage fun w : Place K ↦ log⁺ (⨆ i, w.abs (x i)) := by
  simp only [affineAbsLogHeight, absLogHeight_eq_placeAverage, AbsoluteValue.log_iSup_elim_one]

/-- The height of a number is the weighted average over the places of `log⁺ |x|_w`. -/
theorem absLogHeight₁_eq_placeAverage (x : K) :
    absLogHeight₁ x = placeAverage fun w : Place K ↦ log⁺ (w.abs x) := by
  simp only [absLogHeight₁_eq_affineAbsLogHeight, affineAbsLogHeight_eq_placeAverage, ciSup_const]

/-- At a prime, `log⁺ |x|` is the order of the pole of `x` times `-log |π|`, for a uniformiser
`π`. -/
theorem Place.posLog_abs_finite (v : HeightOneSpectrum (𝓞 K)) (x : K) :
    log⁺ ((finite v).abs x) = ((-v.ord x)⁺ : ℤ) * (finite v).valueGroupStep := by
  rw [posLog_apply, log_abs_finite, posPart_def, max_comm]
  simp [max_mul_of_nonneg _ _ (finite v).valueGroupStep_nonneg]

/-- The height of a number is the mean of `log⁺ ‖σ x‖` over the complex embeddings `σ`, plus the
degree of its divisor of poles divided by `[K : ℚ]`. Here `v.ord x` is the order of vanishing of `x`
at the prime `v`, and `primeAverage b = (∑ b v · log N v) / [K : ℚ]`. -/
theorem absLogHeight₁_eq_embeddings_add_primeAverage (x : K) :
    absLogHeight₁ x = (∑ σ : K →+* ℂ, log⁺ ‖σ x‖) / finrank ℚ K +
      primeAverage fun v : HeightOneSpectrum (𝓞 K) ↦ ((-v.ord x)⁺ : ℤ) := by
  rw [absLogHeight₁_eq_placeAverage,
    placeAverage_eq_embeddings_add_primeAverage (Place.posLog_abs_finite · x)]
  simp only [Place.abs_infinite, InfinitePlace.apply]

/-! ### From local bounds to the height -/

theorem Place.abs_le_exp_log_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_log _)

theorem Place.abs_le_exp_posLog_iSup (w : Place K) (x : ι → K) (i : ι) :
    w.abs (x i) ≤ exp (log⁺ (⨆ i, w.abs (x i))) :=
  (Finite.le_ciSup (fun i ↦ w.abs (x i)) i).trans (le_exp_posLog _)

/-- If `x ≠ 0` and all coordinates satisfy `|x i|_w ≤ exp (f w)` at each place `w`, where `f` has
finite support, then the height of `x` is at most the weighted average of `f`. -/
theorem absLogHeight_le_placeAverage {x : ι → K} (hx : x ≠ 0) {f : Place K → ℝ}
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight x ≤ placeAverage f := by
  rw [absLogHeight_eq_placeAverage]
  refine placeAverage_mono fun w ↦ ?_
  rw [log_le_iff_le_exp (w.abs.iSup_apply_pos hx)]
  exact Real.iSup_le (hf w) (exp_nonneg _)

/-- If all coordinates satisfy `|x i|_w ≤ exp (f w)` at each place `w`, where `f ≥ 0` has finite
support, then the affine height of `x` is at most the weighted average of `f`. -/
theorem affineAbsLogHeight_le_placeAverage {x : ι → K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w i, w.abs (x i) ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    affineAbsLogHeight x ≤ placeAverage f :=
  absLogHeight_le_placeAverage (ne_iff.mpr ⟨none, one_ne_zero⟩) (by simp [Option.forall, *])

/-- If `|x|_w ≤ exp (f w)` at each place `w`, where `f ≥ 0` has finite support, then the height of
`x` is at most the weighted average of `f`. -/
theorem absLogHeight₁_le_placeAverage {x : K} {f : Place K → ℝ} (hf₀ : ∀ w, 0 ≤ f w)
    (hf : ∀ w, w.abs x ≤ exp (f w)) (hf_fin : HasFiniteSupport f := by fun_prop) :
    absLogHeight₁ x ≤ placeAverage f := by
  rw [absLogHeight₁_eq_affineAbsLogHeight]
  exact affineAbsLogHeight_le_placeAverage hf₀ fun w _ ↦ hf w

/-! ### From the height to local bounds -/

/-- **Liouville's inequality** for a complex embedding `σ`: `|log ‖σ x‖| ≤ [K : ℚ] h(x)`. For
`x = 0` both sides are zero. -/
theorem abs_log_norm_le_finrank_mul_absLogHeight₁ (x : K) (σ : K →+* ℂ) :
    |log ‖σ x‖| ≤ finrank ℚ K * absLogHeight₁ x := by
  -- The height is the average of `log⁺ |x|`. The lower bound is the upper bound for `x⁻¹`.
  have upper (y : K) : log ‖σ y‖ ≤ finrank ℚ K * absLogHeight₁ y := by
    grw [absLogHeight₁_eq_placeAverage,
      ← le_finrank_mul_placeAverage (fun _ ↦ posLog_nonneg) (.infinite (.mk σ))]
    exact le_max_right _ _
  exact abs_le'.mpr ⟨upper x, by simpa using upper x⁻¹⟩

/-- The weighted average of `|log |x|_w|` over the places `w` is twice the height. -/
theorem placeAverage_abs_log_abs (x : K) :
    placeAverage (fun w : Place K ↦ |log (w.abs x)|) = 2 * absLogHeight₁ x := by
  -- It is the sum of the averages of `log⁺ |x|` and `log⁺ |x⁻¹|`.
  simp only [abs_log_eq_posLog_add_posLog_inv, ← map_inv₀]
  rw [placeAverage_add, ← absLogHeight₁_eq_placeAverage, ← absLogHeight₁_eq_placeAverage,
    absLogHeight₁_inv, two_mul]

/-- The degree of the divisor of zeros of `x`, divided by `[K : ℚ]`, is at most the height of
`x`. -/
theorem primeAverage_posPart_ord_le_absLogHeight₁ (x : K) :
    primeAverage (fun v : HeightOneSpectrum (𝓞 K) ↦ ((v.ord x)⁺ : ℤ)) ≤ absLogHeight₁ x := by
  -- These are the poles of `x⁻¹`, which make up the finite part of its height.
  rw [← absLogHeight₁_inv, absLogHeight₁_eq_embeddings_add_primeAverage]
  simp only [Valuation.ord_inv, neg_neg, le_add_iff_nonneg_left]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ posLog_nonneg) (Nat.cast_nonneg _)

/-- **A divisor of zeros is bounded by the height.** Let `b` be a divisor of `K` with real
coefficients. Its pull-back to an extension `L` has at a prime `Q` the coefficient `e · b v`, where
`v = Q.under (𝓞 K)` is the prime below `Q` and `e` the ramification index. Let `x ≠ 0` in `L`
vanish at least to this order at each `Q` where it is positive. Then the degree of `b`, divided by
`[K : ℚ]`, is at most the height of `x`. -/
theorem primeAverage_le_absLogHeight₁ {L : Type*} [Field L] [NumberField L] [Algebra K L] {x : L}
    {b : HeightOneSpectrum (𝓞 K) → ℝ} (finite : b.HasFiniteSupport)
    (le : ∀ Q : HeightOneSpectrum (𝓞 L),
      0 < b (Q.under (𝓞 K)) → Q.asIdeal.ramificationIdx (𝓞 K) * b (Q.under (𝓞 K)) ≤ Q.ord x) :
    primeAverage b ≤ absLogHeight₁ x := by
  grw [← primeAverage_under L finite, ← primeAverage_posPart_ord_le_absLogHeight₁]
  refine primeAverage_mono (fun Q ↦ ?_) (.fun_mul_right _ (finite_preimage_under L finite))
  obtain nonpos | pos := le_or_gt (b (Q.under (𝓞 K))) 0
  · grw [nonpos, mul_zero, ← posPart_nonneg, Int.cast_zero]
  · grw [le Q pos, ← le_posPart]

end NumberField

/-! ### Algebraic extensions of `ℚ` -/

section Algebraic

/-- The algebraic closure of an algebraic extension of `ℚ` is algebraic over `ℚ`. -/
instance isAlgebraic_rat_algebraicClosure (K : Type*) [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] : Algebra.IsAlgebraic ℚ (AlgebraicClosure K) :=
  Algebra.IsAlgebraic.trans ℚ K _

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K]

/-- Two finite tuples in a field algebraic over `ℚ` come from a common number field. -/
theorem exists_numberField_map_eq₂ (x : ι → K) (y : κ → K) :
    ∃ (F : IntermediateField ℚ K) (_ : NumberField F) (x' : ι → F) (y' : κ → F),
      (x = fun i ↦ (x' i : K)) ∧ y = fun j ↦ (y' j : K) := by
  obtain ⟨F, hF, z, hz⟩ := exists_numberField_map_eq_of_isIntegral fun i ↦
    Algebra.IsIntegral.isIntegral (Sum.elim x y i)
  exact ⟨F, hF, z ∘ Sum.inl, z ∘ Sum.inr, congr($hz ∘ Sum.inl), congr($hz ∘ Sum.inr)⟩

end Algebraic

end NumberField

