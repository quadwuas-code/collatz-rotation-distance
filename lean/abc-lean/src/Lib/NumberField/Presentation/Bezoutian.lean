import Lib.LinearAlgebra.Rank.Basic
import Lib.NumberField.Presentation.Separation

/-!
# A separating polynomial from the Bezoutian

This file constructs a small polynomial over `𝓞 F` that is nonzero at a given point while all its
other conjugates vanish there; its value serves as a common denominator for trace constructions.

Let `F` be a number field and `S` a finite set of integers of `F`. Polynomials have one variable
`T x` for each integer `x`, and `g` is the point `T x = x`. The number `Y` bounds the degree and
the discriminant (`BoundsDegreeDiscr`) and the houses of `S`; short of level `k` means degree at
most `k` and weighted `ℓ¹` norm at most `Y ^ k` (`IsShort`). Suppose that every polynomial of degree
at most one in `S` agrees to order two at `g` with one over `ℚ` of degree at most `k`. Then some
short polynomial over `𝓞 F` is nonzero at `g` while its other conjugates vanish there
(`exists_bezoutian`). In the proof Siegel's lemma gives `#S` polynomials
`f i = ∑ x, h i x * (T x - x)` with short `h i x` and nonzero Jacobian at `g`, all of whose
conjugates vanish at all conjugates of `g`; take the Bezoutian `det h`,
whose value at `g` is the Jacobian. The existence of small equations with a smooth point and this
property of the Bezoutian are known. `New.WittVanishing.CriticalValue.Main` uses the result.

Reference: Couveignes, Enumerating number fields, arXiv 1907.13617, Theorem 1 (O(log n) variables,
short equations, smooth point); Scheja–Storch, Über Spurfunktionen bei vollständigen Durchschnitten,
1975, via Brazelton–McKean–Pauli, arXiv 2103.16614, Definition 3.1, Proposition 3.3.
-/

open NumberField Module Finset MvPolynomial SetLike
open scoped Matrix

noncomputable section

namespace WittVanishing.IntegerVarPolynomial

variable {F : Type} [Field F] [NumberField F] {S : Finset (𝓞 F)} {Y : ℝ} {k : ℕ}

variable (S) in
/-- The polynomial `T x - x`, the coordinate centred at `g`. -/
def centeredVar (x : S) : IntegerVarPolynomial F := X x.1 - C (x.1 : F)

variable (large : BoundsDegreeDiscr F Y) (hS : ∀ x ∈ S, house (x : F) ≤ Y)
include large hS

/-- A monomial `M` of degree at most `k` in `S` can be written `M(g) + ∑ x, h x * (T x - x)`, where
the difference quotients `h x` are polynomials over `𝓞 F` of degree at most `2 k` and
house norm at most `Y ^ (2 k)`. -/
theorem exists_differenceQuotients_monomial {m : 𝓞 F →₀ ℕ} (hm : m ∈ exponents S k) :
    ∃ h : S → IntegerVarPolynomial F, (∀ x, IsShort (𝓞 F) S Y (2 * k) (h x)) ∧
      monomial m 1 = C (value (monomial m (1 : F))) + h ⬝ᵥ centeredVar S := by
  -- By induction on the degree: `M T - M(g) x = M (T - x) + x (M - M(g))`.
  classical
  refine exponents_induction hm ?one (fun k m ⟨h, short, eq⟩ => ?succ)
    fun k m lower x hx ⟨h, short, eq⟩ => ?mul_X
  case one => exact ⟨0, fun _ => ⟨zero_mem _, by simp⟩, by simp⟩
  case succ => exact ⟨h, fun y => (short y).mono large.one_le, eq⟩
  have hM : IsShort (𝓞 F) S Y k (monomial m 1) := isShort_monomial large.one_le hS lower
  rw [monomial_add_single, pow_one]
  generalize (monomial m 1 : IntegerVarPolynomial F) = M at eq hM ⊢
  -- Both terms have level at most `2 k + 1`, and their difference one more.
  have first (y : S) : IsShort (𝓞 F) S Y k (Pi.single (M := fun _ => _) ⟨x, hx⟩ M y) := by
    rw [Pi.single_apply]
    split_ifs
    · exact hM
    · exact ⟨zero_mem _, by simpa using hM.pow_nonneg⟩
  have second (y) : IsShort (𝓞 F) S Y (1 + 2 * k) ((-x) • h y) :=
    (short y).smul (by simpa [house] using hS x hx)
  refine ⟨Pi.single ⟨x, hx⟩ M - (-x) • h,
    fun y => (first y).sub large.two_le (second y), ?_⟩
  simp [smul_dotProduct, smul_def, centeredVar]
  linear_combination C (x : F) * eq

variable (rational : ∀ P ∈ ofDegreeLE F S 1, ∃ p ∈ ofDegreeLE ℚ S k, p - P ∈ vanishingIdealAt ^ 2)
include rational

/-- **The gradients of short relations span.** Let every polynomial of degree at most one in `S`
agree to order two at the point `g` (`T x = x`) with one over `ℚ` of degree at most `k`. Consider
the `f = ∑ x, h x * (T x - x)` that vanish at every conjugate of `g`, under every embedding of the
coefficients, where the `h x` are over `𝓞 F`, of degree at most `K = 3 k + 4` and house norm at most
`Y ^ K`. The gradient of `f` at `g` is the vector `value ∘ h` of the values of the `h x` there.
These gradients span `F ^ S`; so `#S` such `f` have nonzero Jacobian. -/
theorem span_gradient_eq_top : Submodule.span F ((value ∘ ·) '' {h : S → IntegerVarPolynomial F |
    (∀ x, IsShort (𝓞 F) S Y (3 * k + 4) (h x)) ∧ ∀ σ τ, conjValue σ τ
    (h ⬝ᵥ centeredVar S) = 0}) = ⊤ := by
  -- Let a functional `φ ≠ 0` vanish on them. The value and the derivative `D` along `φ` map the
  -- polynomials over `ℚ` onto `F × F`, so some `2 d` monomials have independent images, `d` the
  -- degree of `F`. But a short combination of them vanishes at `g`, and so does its image by `D`.
  classical
  by_contra ne
  obtain ⟨φ, hφ, kills⟩ := Submodule.exists_le_ker_of_lt_top _ (Ne.lt_top ne)
  let D := mkDerivation F fun x : 𝓞 F =>
    (C (φ fun y => if x = y then 1 else 0) : IntegerVarPolynomial F)
  let Φ : IntegerVarPolynomial F →ₗ[ℚ] F × F :=
    (value.toLinearMap.prod (value.toLinearMap ∘ₗ D.toLinearMap)).restrictScalars ℚ
  have Φ_apply (z : F) (h : S → IntegerVarPolynomial F) :
      Φ (C z + h ⬝ᵥ centeredVar S) = (z, φ (value ∘ h)) := by
    simp [Φ, D, dotProduct, centeredVar, mkDerivation_X, φ.pi_apply_eq_sum_univ (value ∘ h)]
  have onto : (ofDegreeLE ℚ S k).map Φ = ⊤ := by
    -- Each pair comes from a linear polynomial `P`, which is rational to order two.
    refine Submodule.eq_top_iff'.2 fun ⟨z, y⟩ => ?_
    obtain ⟨v, rfl⟩ := φ.surjective hφ y
    let P : IntegerVarPolynomial F := C z + (C ∘ v) ⬝ᵥ centeredVar S
    have linear : P ∈ ofDegreeLE F S (0 + 1) := add_mem (C_mem_ofDegreeLE z) <| sum_mem fun x _ =>
      mul_mem_graded (C_mem_ofDegreeLE _) (sub_mem (X_mem_ofDegreeLE x.2) (C_mem_ofDegreeLE _))
    obtain ⟨p, hp, near⟩ := rational P linear
    -- By the Leibniz rule `Φ` vanishes on the square of the ideal of `g`.
    have same : Φ (p - P) = 0 := Submodule.mul_induction_on ((sq vanishingIdealAt).le near)
      (by simp +contextual [Φ]) (by simp +contextual)
    exact ⟨p, hp, by simpa [sub_eq_zero, P, Φ_apply, Function.comp_def, -map_add] using same⟩
  -- Take `2 d` monomials whose images form a basis `e`, and a short relation among them.
  rw [ofDegreeLE, Submodule.map_span, Set.image_image] at onto
  obtain ⟨e, mem⟩ := (finBasisOfFinrankEq (n := 2 * finrank ℚ F) _ _
    (by simp [two_mul])).exists_forall_mem_of_span_eq_top onto
  choose m hm basis using mem
  obtain ⟨c, ne_zero, c_le, relation⟩ :=
    exists_value_sum_zsmul_eq_zero large fun i => isShort_monomial large.one_le hS (hm i)
  -- Its difference quotients `h` are combinations of those of the monomials.
  choose q q_short q_eq using fun i => exists_differenceQuotients_monomial large hS (hm i)
  set f : IntegerVarPolynomial F := ∑ i, c i • monomial (m i) 1
  let h := ∑ i, c i • q i
  have f_eq : f = C (value f) + h ⬝ᵥ centeredVar S := by
    simp only [f, h, map_sum, map_zsmul, sum_dotProduct, smul_dotProduct, ← sum_add_distrib,
      ← smul_add, ← q_eq]
  have short (x : S) : IsShort (𝓞 F) S Y (3 * k + 4) (h x) := by
    simpa [h] using (isShort_sum_zsmul large (q_short · x) c_le).mono large.one_le
  -- The coefficients of `f` are integers, so it vanishes at all conjugates of `g`.
  have vanishes (σ τ) : conjValue σ τ (h ⬝ᵥ centeredVar S) = 0 :=
    calc _ = conjValue σ τ f := by rw [f_eq, relation, C_0, zero_add]
      _ = conjValue σ σ f := by simp [f, conjValue, eval₂Hom_monomial, -coe_eval₂Hom]
      _ = 0 := by rw [conjValue_self, relation, map_zero]
  -- So `φ` vanishes on the gradient of `f`, and `Φ f = 0` contradicts the independence.
  have image_eq : Φ f = 0 := by
    rw [f_eq, Φ_apply, relation, kills (Submodule.subset_span ⟨h, ⟨short, vanishes⟩, rfl⟩)]
    rfl
  have combination : ∑ i, c i • e i = 0 := by
    simpa only [← basis, f, map_sum, map_zsmul] using image_eq
  exact ne_zero (funext <|
    Fintype.linearIndependent_iff.1 (e.linearIndependent.restrict_scalars' ℤ) c combination)

/-- **A separating polynomial.** Let `Y` bound the degree and the discriminant of `F`
(`BoundsDegreeDiscr`) and the houses of `S`. If every polynomial of degree at most one in `S` agrees
to order two at `g` with one over `ℚ` of degree at most `k`, there is a polynomial over `𝓞 F` in
`S`, of degree at most `K = #S (3 k + 4 + #S)` and house norm at most `Y ^ K` (`IsShort`), that does
not vanish at `g`, while for embeddings `σ ≠ τ` its conjugate by `τ` vanishes at `σ g`. The proof
takes the Bezoutian `det h` of `#S` of the relations of `span_gradient_eq_top`. -/
theorem exists_bezoutian :
    ∃ Γ, IsShort (𝓞 F) S Y (#S * (3 * k + 4 + #S)) Γ ∧ SeparatesConjugates Γ ∧ value Γ ≠ 0 := by
  -- Take short relations with independent gradients, and the matrix `H` of their difference
  -- quotients.
  classical
  obtain ⟨h, det_ne⟩ := Matrix.exists_det_ne_zero_of_span_eq_top
    (Set.image_eq_range _ _ ▸ span_gradient_eq_top large hS rational)
  let H : Matrix S S (IntegerVarPolynomial F) := .of fun i => (h i).1
  have short (i x) : IsShort (𝓞 F) S Y (3 * k + 4) (H i x) := (h i).2.1 x
  have vanishes (i σ τ) : conjValue σ τ (H i ⬝ᵥ centeredVar S) = 0 := (h i).2.2 σ τ
  have jacobian : value H.det ≠ 0 := by rwa [AlgHom.map_det]
  -- The determinant is a sum of `#S !` products of `#S` short entries, and
  -- `#S ! ≤ #S ^ #S ≤ (Y ^ #S) ^ #S`.
  have term_short (π : Equiv.Perm S) :
      IsShort (𝓞 F) S Y (0 + #univ * (3 * k + 4)) (((π.sign : ℤ) : 𝓞 F) • ∏ i, H (π i) i) :=
    (IsShort.prod fun i _ => short _ _).smul (by simp [-Int.cast_abs, π.sign_abs])
  have count_le : #(univ : Finset (Equiv.Perm S)) ≤ Y ^ (#S * #S) := by
    grw [card_univ, Fintype.card_perm, Nat.factorial_le_pow, Fintype.card_coe, Nat.cast_pow,
      pow_mul, ← large.add_one_le_pow, ← zero_le_one, add_zero]
  have det_short : IsShort (𝓞 F) S Y (#S * (3 * k + 4 + #S)) H.det := by
    convert IsShort.sum large.one_le count_le fun π _ => term_short π using 1
    · simp
      ring
    · simp [Matrix.det_apply', smul_def]
  refine ⟨H.det, det_short, fun σ τ ne => ?_, jacobian⟩
  -- The `τ`-conjugate of `H` at `σ g` has the vector `u` of the `σ x - τ x` in its kernel.
  let u : S → ℂ := conjValue σ τ ∘ centeredVar S
  have kernel : H.map (conjValue σ τ) *ᵥ u = 0 :=
    funext fun i => (RingHom.map_dotProduct ..).symm.trans (vanishes i σ τ)
  -- If `u = 0` then `σ = τ`, since each `y` is the value of a rational polynomial in `S`.
  have apart : u ≠ 0 := fun zero => ne <| RingHom.ext fun y => by
    have agree (x) (hx : x ∈ S) : σ x = τ x := by
      simpa [u, conjValue, centeredVar, sub_eq_zero] using congrFun zero ⟨x, hx⟩
    obtain ⟨p, hp, near⟩ := rational _ (C_mem_ofDegreeLE y)
    obtain rfl : value p = y := by simpa [sub_eq_zero] using Ideal.pow_le_self two_ne_zero near
    exact value_mem hp (R := AlgHom.equalizer σ.toRatAlgHom τ.toRatAlgHom) agree
  calc conjValue σ τ H.det = (H.map (conjValue σ τ)).det := RingHom.map_det ..
    _ = 0 := Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, apart, kernel⟩

end WittVanishing.IntegerVarPolynomial
