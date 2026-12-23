import Lib.NumberField.Discriminant.Different
import Lib.NumberField.Presentation.ShortPolynomial
import Lib.Polynomial.Multivariate.Taylor

/-!
# Separating a point from its conjugates

This file turns polynomials over a number field `F` into polynomials over `ℚ` with the same Taylor
expansion, to a given order `n`, at one point. The polynomials have a variable `T x` for each
`x ∈ 𝓞 F`, the point `g` is `T x = x`, and the trace `Tr` acts on coefficients. A polynomial `E`
over `F` separates if all its conjugates other than `E` itself vanish at `g`, counted by the
embeddings of `F` (so `E = 1` separates only for `F = ℚ`). Then `Tr (P E ^ n)`,
the sum of the conjugates of `P E ^ n`, agrees with `P E ^ n` to order `n` at `g`. The main result
is a Hermite interpolation: if moreover `E(g) = 1`, `n = i + j` and `P` vanishes to order `i` at
`g`, then `Tr (P R)` with `R = 1 - (1 - E ^ n) ^ j` agrees with `P` to order `n` at `g`
(`SeparatesConjugates.trace_hermite_interpolation`); `i = 0` allows any `P`. The linear form
made from an integral basis and its trace-dual basis separates. These facts are known. The files
`Bezoutian` and `WittVanishing.CriticalValue.SeparatingPolynomial` construct separating polynomials
with small norm, and `WittVanishing.CriticalValue.Defs` applies the interpolation to powers of the
different.
-/

open NumberField Module Finset MvPolynomial

noncomputable section

variable {F : Type} [Field F] [NumberField F]

namespace WittVanishing.IntegerVarPolynomial

variable {A : Type} [CommRing A] [Algebra A F] {S : Finset (𝓞 F)} {Y : ℝ} {j k n : ℕ}
  {P E : IntegerVarPolynomial F} (L : F →+ F)

/-! ### Additive maps of the coefficients -/

omit [NumberField F] in
/-- If `L` maps the image of `A` into that of `B`, then, applied to each coefficient, it turns
polynomials over `A` into polynomials over `B` with the same variables and degree bound. -/
theorem map_mem_ofDegreeLE {B : Type} [CommRing B] [Algebra B F] (hP : P ∈ ofDegreeLE A S k)
    (mem : ∀ z : A, ∃ c, algebraMap B F c = L (algebraMap A F z)) :
    AddMonoidAlgebra.map L P ∈ ofDegreeLE B S k :=
  have ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  mem_ofDegreeLE.2 ⟨(Finsupp.support_mapRange (hf := L.map_zero)).trans subset,
    fun m => (coeffs m).elim fun z hz => by simpa [← hz] using mem z⟩

/-- If `L` multiplies houses by at most `c`, then, applied to each coefficient, it multiplies house
norms by at most `c`. -/
theorem houseNorm_map_le {c : ℝ} (le : ∀ z, house (L z) ≤ c * house z)
    (P : IntegerVarPolynomial F) : houseNorm (AddMonoidAlgebra.map L P) ≤ c * houseNorm P := by
  have terms : AddMonoidAlgebra.map L P = ∑ m ∈ P.support, monomial m (L (P.coeff m)) := by
    classical
    ext
    simp +contextual [coeff_monomial]
  grw [terms, map_sum_le_sum, houseNorm_apply P, mul_sum]
  simp only [houseNorm_monomial, ← mul_assoc, Finsupp.prod]
  gcongr
  · exact prod_nonneg fun x _ => pow_nonneg (house_nonneg _) _
  · apply le

/-- The field trace from `F` to `ℚ`, applied to each coefficient. The result is a polynomial over
`ℚ`, the sum of the conjugates of the given one. -/
def trace : IntegerVarPolynomial F →ₗ[ℚ] IntegerVarPolynomial F := AddMonoidHom.toRatLinearMap <|
  .mk' (AddMonoidAlgebra.map (Algebra.linearMap ℚ F ∘ₗ Algebra.trace ℚ F).toAddMonoidHom)
    (AddMonoidAlgebra.map_add _)

@[simp] theorem coeff_trace (P : IntegerVarPolynomial F) (m) :
    (trace P).coeff m = Algebra.trace ℚ F (P.coeff m) := rfl

/-- The trace of a polynomial has rational coefficients and the same degree bound. -/
theorem trace_mem (hP : P ∈ ofDegreeLE A S k) : trace P ∈ ofDegreeLE ℚ S k :=
  map_mem_ofDegreeLE _ hP fun _ => ⟨_, rfl⟩

/-- The trace of a polynomial over `𝓞 F` has coefficients in `ℤ` and the same degree bound. -/
theorem trace_mem_ofDegreeLE_int (hP : P ∈ ofDegreeLE (𝓞 F) S k) : trace P ∈ ofDegreeLE ℤ S k :=
  map_mem_ofDegreeLE _ hP fun z => ⟨Algebra.trace ℤ _ z, by simp [← Algebra.coe_trace_int]⟩

/-- The trace multiplies the house norm by at most the degree of `F`. -/
theorem houseNorm_trace_le (P : IntegerVarPolynomial F) :
    houseNorm (trace P) ≤ finrank ℚ F * houseNorm P :=
  houseNorm_map_le _ (fun z => house_le_iff_forall_embedding.2 fun _ => by
    simpa using abs_trace_le_finrank_mul_house z) P

/-- If `Y` bounds the degree and the discriminant of `F` (`BoundsDegreeDiscr`), the trace of a
polynomial over `𝓞 F` of level `k` is one over `ℤ` of level `k + 1`. -/
theorem IsShort.trace (h : IsShort (𝓞 F) S Y k P) (large : BoundsDegreeDiscr F Y) :
    IsShort ℤ S Y (k + 1) (trace P) :=
  have := large.one_le
  ⟨ofDegreeLE_mono (trace_mem_ofDegreeLE_int h.mem),
    by grw [houseNorm_trace_le, large.finrank_le, h.norm_le, pow_succ']⟩

/-- The trace is linear over the polynomials with rational coefficients. -/
theorem trace_mul (hP : P ∈ ofDegreeLE ℚ S k) (Q : IntegerVarPolynomial F) :
    trace (P * Q) = P * trace Q := by
  classical
  choose q hq using (mem_ofDegreeLE.1 hP).2
  ext m
  simp [coeff_mul, ← hq, ← Rat.smul_def]

/-! ### Separating polynomials -/

/-- `E` separates `g` from its conjugates: for distinct embeddings `σ` and `τ`, the conjugate of `E`
by `τ` vanishes at `σ g`. So all conjugates of `E` but `E` itself vanish at `g`. For `F = ℚ(θ)`, `θ`
an integer with minimal polynomial `f`, the quotient `f(T) / (T - θ)` in the variable `T θ` is an
example. -/
def SeparatesConjugates (E : IntegerVarPolynomial F) : Prop :=
  Pairwise fun σ τ => conjValue σ τ E = 0

/-- Let all conjugates of `E` but `E` itself vanish at the point `g` given by `T x = x`. Then the
difference between a multiple `P` of `E ^ n` and the sum of its conjugates vanishes to order `n` at
`g`. -/
theorem SeparatesConjugates.trace_sub_mem_of_pow_dvd (h : SeparatesConjugates E)
    (dvd : E ^ n ∣ P) : trace P - P ∈ vanishingIdealAt ^ n := by
  -- Under an embedding `σ` the difference is the sum of the other conjugates of `P`.
  classical
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have others : map σ (trace P - P) = ∑ τ ∈ univ.erase σ, map τ P := by
    ext
    simp [coeff_map, ratCast_trace_eq_sum]
  refine (map_mem_ker_eval_pow_iff σ.injective).1 ?_
  rw [others]
  -- Each is a multiple of the `n`-th power of a conjugate of `E`, which vanishes at `σ g`.
  refine sum_mem fun τ hτ => Ideal.mem_of_dvd _ (map_dvd (map τ) dvd) ?_
  rw [map_pow]
  exact Ideal.pow_mem_pow ((eval_map ..).trans (h (ne_of_mem_erase hτ).symm)) n

/-- If `E` separates and `n > 0`, the trace of `q E ^ n` has the same value at `g` as `q E ^ n`. -/
theorem SeparatesConjugates.value_trace_smul_pow (h : SeparatesConjugates E) (hn : 0 < n)
    (q : 𝓞 F) : value (trace (q • E ^ n)) = value (E ^ n) * q := by
  simpa [smul_def, sub_eq_zero, mul_comm] using
    Ideal.pow_le_self hn.ne' (h.trace_sub_mem_of_pow_dvd (dvd_smul_of_dvd q dvd_rfl))

/-- **Hermite interpolation.** Let `E` have the value `1` at the point `g` given by `T x = x`, while
its other conjugates vanish there, and let `n = i + j`. If `P` vanishes to order `i` at `g`, then
the sum of the conjugates of `P (1 - (1 - E ^ n) ^ j)`, a polynomial over `ℚ`, agrees with `P` to
order `n` at `g`. -/
theorem SeparatesConjugates.trace_hermite_interpolation (h : SeparatesConjugates E)
    (value_eq : value E = 1) {i : ℕ} (hP : P ∈ vanishingIdealAt ^ i) (hn : n = i + j) :
    trace (P * (1 - (1 - E ^ n) ^ j)) - P ∈ vanishingIdealAt ^ n := by
  -- The second factor is a multiple of `E ^ n`, and it is `1` to order `j`.
  set R := P * (1 - (1 - E ^ n) ^ j)
  have factor : E ^ n ∣ R := by
    simpa using (one_sub_dvd_one_sub_pow (1 - E ^ n) j).mul_left P
  have trace_error : trace R - R ∈ vanishingIdealAt ^ n := h.trace_sub_mem_of_pow_dvd factor
  have zero : 1 - E ^ n ∈ vanishingIdealAt := by simp [value_eq]
  have product_error : P - R ∈ vanishingIdealAt ^ n := by
    simpa [R, mul_sub, hn, pow_add] using Ideal.mul_mem_mul hP (Ideal.pow_mem_pow zero j)
  simpa using sub_mem trace_error product_error

open Classical in
/-- If the values at the points `σ g` of the conjugates of `E` form the identity matrix, then `E`
separates and has the value `1`. -/
theorem separatesConjugates_of_eq_ite (unit : ∀ σ τ, conjValue σ τ E = if σ = τ then 1 else 0) :
    SeparatesConjugates E ∧ value E = 1 := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  exact ⟨fun σ τ ne => by simp [unit, ne], σ.injective (by simp [← conjValue_self, unit])⟩

variable (F) in
/-- Some polynomial `E` with coefficients in the inverse different has the value `1` at the point
`g` given by `T x = x`, while all other conjugates of `E` vanish there. -/
theorem exists_separatesConjugates_mem_coeffsIn_inverseDifferent :
    ∃ E ∈ coeffsIn (𝓞 F) (inverseDifferent ℚ F), SeparatesConjugates E ∧ value E = 1 := by
  -- Take the linear form `∑ β i T (b i)` for an integral basis `b` with the trace-dual basis `β`.
  classical
  obtain ⟨β, mem, dual⟩ := exists_mem_inverseDifferent_sum_mul_eq_ite F ℂ
  let E : IntegerVarPolynomial F := ∑ i, C (β i) * X (RingOfIntegers.basis F i)
  have diagonal (σ τ : F →+* ℂ) : conjValue σ τ E = if σ = τ then 1 else 0 := by
    simpa [E, conjValue, mul_comm] using dual σ τ
  exact ⟨E, sum_mem fun i _ => by simp [mem], separatesConjugates_of_eq_ite diagonal⟩

end WittVanishing.IntegerVarPolynomial
