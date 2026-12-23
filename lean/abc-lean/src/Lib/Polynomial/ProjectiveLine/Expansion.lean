import Lib.Polynomial.Homogeneous.Direction

/-!
# Sections of line bundles on the projective line and their local expansions

This file treats Taylor expansion at a finite point and at infinity of `ℙ¹` in the same way. Over a
commutative ring `A`, a section of `O(e - 1)` is a binary form `F` of degree `e - 1` (`IsSection`).
Matrices `γ` act on forms by substitution, and `F(γ (T, 1))` is the expansion in the frame `γ`
(`expansion`, `expansion_bind₁`). A point `s` of `A ∪ {∞}` has an invertible matrix that takes `0`
to `s` (`frame`). The local expansion at `s` (`localExpansion`) is `F(s + T, 1)` for finite `s` and
`F(1, T)` for `s = ∞`; its coefficients are the jets of `F` at `s`. It is a map of algebras, which
sends the coordinates in the frame, the local parameter and the local unit, to `T` and `1`.

Polars (`MvPolynomial.polar`), that is, divided derivatives along a vector, turn jets into values
and lower orders of vanishing by at most their order. The matrices of substitution, jets and
multiplication are in `Lib.Polynomial.ProjectiveLine.JetMatrix`.
-/

open Polynomial OnePoint Matrix

/-! ### Polars -/

/-- If `π` divides the constant term of `c`, then `π ^ (m - l)` divides the coefficient of `X ^ l`
in every multiple of `c ^ m`. -/
theorem Polynomial.pow_sub_dvd_coeff {A : Type*} [CommRing A] {π : A} {c : A[X]}
    (hc : π ∣ c.coeff 0) (g : A[X]) (m l : ℕ) : π ^ (m - l) ∣ (c ^ m * g).coeff l := by
  -- Index the factors by `none` for `g` and by `Fin m` for the copies of `c`. Their coefficients
  -- `k` are divisible by `π ^ (0 - k)` and `π ^ (1 - k)`, and such bounds add up in a product.
  have factor : ∀ (o : Option (Fin m)) k,
      (o.elim g fun _ => c).coeff k ∈ Ideal.span {π} ^ ((o.elim 0 fun _ => 1) - k) := by
    rintro (_ | _) (_ | k) <;> simp [Ideal.mem_span_singleton, hc]
  simpa [mul_comm, Ideal.span_singleton_pow, Ideal.mem_span_singleton] using
    coeff_prod_mem_ideal_pow_tsub .univ _ _ _ (fun o _ => factor o) l

namespace MvPolynomial

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {P Q : MvPolynomial ι R}
  {v : ι → R} {k : ℕ}

variable (v k) in
/-- The `k`-th polar of a polynomial `P` with respect to the vector `v`: the coefficient of `T ^ k`
in `P(X + T v)`. Its product with `k!` is the `k`-th derivative in the direction `v`. -/
noncomputable def polar : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  (Polynomial.lcoeff _ k).restrictScalars R ∘ₗ (onLine X v).toLinearMap

/-- The value at `y` of the `k`-th polar is the coefficient of `T ^ k` in `P(y + T v)`. -/
theorem aeval_polar (y : ι → A) : aeval y (polar v k P) = (onLine y v P).coeff k := by
  have eq : (Polynomial.mapAlgHom (aeval y)).comp (onLine X v) = onLine y v :=
    algHom_ext (by simp [Algebra.smul_def])
  simp [← eq, polar]

/-- The `k`-th polar of a form of degree `k + d` is a form of degree `d`. -/
theorem IsHomogeneous.polar [Finite ι] {d : ℕ} (hP : P.IsHomogeneous (k + d)) :
    (polar v k P).IsHomogeneous d := by
  -- Take `T` as a further variable.
  have eq : (optionEquivLeft R ι).symm (onLine X v P) =
      P.aeval fun i => X (.some i) + C (v i) * X none := by
    rw [onLine, ← AlgEquiv.coe_toAlgHom, comp_aeval_apply]
    simp [optionEquivLeft, C_mul']
  refine .coeff_isHomogeneous_of_optionEquivLeft_symm ?_ k d (one_mul _).symm
  exact eq ▸ hP.aeval _ fun i => (isHomogeneous_X ..).add (isHomogeneous_C_mul_X ..)

/-- The `k`-th polar of a multiple of `Q ^ j` is a multiple of `Q ^ (j - k)`. -/
theorem pow_sub_dvd_polar (j : ℕ) : Q ^ (j - k) ∣ polar v k (Q ^ j * P) := by
  simpa [polar] using Polynomial.pow_sub_dvd_coeff (c := onLine X v Q)
    (by simp [coeff_zero_onLine]) (onLine X v P) j k

end MvPolynomial

open MvPolynomial (IsHomogeneous bind₁ onLine polar isHomogeneous_X isHomogeneous_X_pow)

namespace ParabolicBundle

/-- The polynomials in the homogeneous coordinates `X 0`, `X 1` of the projective line. -/
scoped notation:max A "[X,Y]" => MvPolynomial (Fin 2) A

variable {A : Type} [CommRing A]

/-- The form `F` is a section of `O(e - 1)`, with `e ≥ 1`: it is homogeneous of degree `e - 1`, so
it has `e` coefficients. -/
def IsSection (e : ℕ) (F : A[X,Y]) : Prop := ∃ n, n + 1 = e ∧ F.IsHomogeneous n

/-- The monomials `X ^ j * Y ^ (e - 1 - j)`, a basis of the sections of `O(e - 1)`. -/
noncomputable def monomials (e : ℕ) (j : Fin e) : A[X,Y] := .X 0 ^ (j : ℕ) * .X 1 ^ (e - 1 - j)

/-- The expansion of a form `F` in the frame `γ`, a matrix with the columns `v` and `p`: the
polynomial `F(γ (T, 1)) = F(p + T v)`. -/
noncomputable def expansion {ι : Type} (γ : Matrix ι (Fin 2) A) : MvPolynomial ι A →ₐ[A] A[X] :=
  onLine (γ · 1) (γ · 0)

/-- To substitute `γ` and to expand in the frame `δ` is to expand in the frame `γ δ`. -/
theorem expansion_bind₁ {ι : Type} (γ : Matrix ι (Fin 2) A) (δ : Matrix (Fin 2) (Fin 2) A) (F) :
    expansion δ (bind₁ γ.toMvPolynomial F) = expansion (γ * δ) F := by
  -- Both sides are maps of algebras, so compare them on the variables.
  have eq : (expansion δ).comp (bind₁ γ.toMvPolynomial) = expansion (γ * δ) := by
    ext1 i
    simp [expansion, Matrix.toMvPolynomial, Matrix.mul_apply, ← MvPolynomial.C_mul_X_eq_monomial,
      smul_eq_C_mul]
    ring
  exact congr($eq F)

variable (s : OnePoint A)

/-- The frame at `s`, an invertible matrix that takes `0` to `s`: the translation by `s`, or the
exchange of the coordinates for `s = ∞`. -/
@[simps -isSimp] def frame : GL (Fin 2) A where
  val := s.elim !![0, 1; 1, 0] (!![1, ·; 0, 1])
  inv := s.elim !![0, 1; 1, 0] (!![1, -·; 0, 1])
  val_inv := by cases s <;> simp [one_fin_two]
  inv_val := by cases s <;> simp [one_fin_two]

/-- The local parameter at `s`, a linear form that vanishes at `s`: it is `X - s Y` for finite `s`
and `Y` for `s = ∞`. -/
noncomputable def localParameter : A[X,Y] := s.elim (.X 1) (.X 0 - .C · * .X 1)

/-- The local unit at `s`, a linear form that trivializes `O(1)` near `s`: it is `Y` for finite `s`
and `X` for `s = ∞`. -/
noncomputable def localUnit : A[X,Y] := s.elim (.X 0) fun _ => .X 1

/-- The expansion of a form `F` in the local parameter at `s`: the polynomial `F(s + T, 1)` for
finite `s`, and `F(1, T)` for `s = ∞`. -/
noncomputable def localExpansion : A[X,Y] →ₐ[A] A[X] := expansion (frame s).1

/-- The value of a form `F` at `s`: `F(s, 1)` for finite `s`, and `F(1, 0)` for `s = ∞`. These
coordinates of `s` are the second column of the frame. -/
noncomputable def valueAt : A[X,Y] →ₐ[A] A := MvPolynomial.aeval (frame s · 1)

variable {e k : ℕ} {F Q : A[X,Y]}

@[simp] theorem coeff_zero_localExpansion : (localExpansion s F).coeff 0 = valueAt s F :=
  MvPolynomial.coeff_zero_onLine ..

theorem map_frame {B : Type} [CommRing B] (f : A →+* B) :
    (frame s).1.map f = frame (s.map f) := by
  cases s <;> simp [val_frame, ← Matrix.ext_iff]

/-- As a Möbius map, the frame at `s` takes `0` to `s`. -/
theorem frame_smul_zero {K : Type} [Field K] [DecidableEq K] (s : OnePoint K) :
    frame s • ((0 : K) : OnePoint K) = s := by
  cases s <;> simp [smul_some_eq_ite, val_frame]

@[simp] theorem expansion_one : expansion 1 = MvPolynomial.aeval ![(X : A[X]), 1] :=
  MvPolynomial.algHom_ext (by simp [expansion])

@[simp] theorem localExpansion_coe (c : A) :
    localExpansion (c : OnePoint A) = MvPolynomial.aeval ![X + C c, 1] :=
  MvPolynomial.algHom_ext (by simp [localExpansion, expansion, val_frame, add_comm])

@[simp] theorem localExpansion_infty :
    localExpansion (∞ : OnePoint A) = MvPolynomial.aeval ![1, X] :=
  MvPolynomial.algHom_ext (by simp [localExpansion, expansion, val_frame])

/-- The local parameter and the local unit are the coordinates in the frame at `s`. -/
theorem toMvPolynomial_inv_frame :
    (frame s)⁻¹.1.toMvPolynomial = ![localParameter s, localUnit s] := by
  cases s <;> simp [val_inv_frame, funext_iff, Matrix.toMvPolynomial, localParameter, localUnit,
    ← MvPolynomial.C_mul_X_eq_monomial, sub_eq_add_neg, -coe_units_inv]

@[simp] theorem localExpansion_localParameter : localExpansion s (localParameter s) = X := by
  cases s <;> simp [localParameter]

@[simp] theorem localExpansion_localUnit : localExpansion s (localUnit s) = 1 := by
  cases s <;> simp [localUnit]

@[simp] theorem valueAt_localUnit : valueAt s (localUnit s) = 1 := by
  simp [← coeff_zero_localExpansion]

@[simp] theorem valueAt_X (i) : valueAt s (.X i) = s.elim ![1, 0] (![·, 1]) i := by
  cases s <;> fin_cases i <;> simp [valueAt, val_frame]

/-- The local parameter at `t` vanishes at `t` only. -/
@[simp] theorem valueAt_localParameter_eq_zero [Nontrivial A] {s t : OnePoint A} :
    valueAt s (localParameter t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [localParameter, sub_eq_zero]

/-! ### Degrees -/

theorem isHomogeneous_localParameter : (localParameter s).IsHomogeneous 1 := by
  simpa only [toMvPolynomial_inv_frame] using! (frame s)⁻¹.1.toMvPolynomial_isHomogeneous 0

theorem isHomogeneous_localUnit : (localUnit s).IsHomogeneous 1 :=
  s.rec (isHomogeneous_X ..) fun _ => isHomogeneous_X ..

/-- The product of the local parameters at the `ν v`, to the powers `m v`, has the degree
`∑ m v`. -/
theorem isHomogeneous_prod_localParameter {ι : Type*} (ν : ι → OnePoint A)
    (m : ι → ℕ) (I : Finset ι) :
    (∏ v ∈ I, localParameter (ν v) ^ m v).IsHomogeneous (∑ v ∈ I, m v) :=
  .prod _ _ _ fun v _ => by simpa using (isHomogeneous_localParameter (ν v)).pow (m v)

variable {s}

theorem isSection_monomials (j : Fin e) : IsSection e (monomials e j : A[X,Y]) :=
  ⟨_, by omega, (isHomogeneous_X_pow ..).mul (isHomogeneous_X_pow ..)⟩

/-- The product of a form of degree `k` and a section of `O(e - 1)` is a section of
`O(e + k - 1)`. -/
theorem IsSection.mul {e' : ℕ} (hF : IsSection e F) (hQ : Q.IsHomogeneous k)
    (degree : e + k = e' := by rfl) : IsSection e' (Q * F) :=
  let ⟨_, eq, hF⟩ := hF
  ⟨_, by omega, hQ.mul hF⟩

/-- A linear substitution takes sections to sections. -/
theorem IsSection.bind₁ (hF : IsSection e F) (γ : Matrix (Fin 2) (Fin 2) A) :
    IsSection e (bind₁ γ.toMvPolynomial F) :=
  hF.imp fun _ => .imp_right fun hF => by simpa using hF.aeval _ γ.toMvPolynomial_isHomogeneous

/-- A section of `O(e - 1)` is the sum of its coefficients times the monomials. -/
theorem IsSection.eq_sum_monomials (hF : IsSection e F) :
    F = ∑ j : Fin e, (expansion 1 F).coeff j • monomials e j := by
  obtain ⟨n, rfl, hF⟩ := hF
  calc F = (expansion 1 F).homogenize n := (homogenize_eq_of_isHomogeneous hF (by simp)).symm
    _ = _ := by
        rw [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range]
        simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, Algebra.smul_def, monomials]

/-! ### Polars in the direction of the frame -/

/-- The `k`-th polar of a section of `O(e + k)` is a section of `O(e)`. -/
theorem IsSection.polar {v} (hF : IsSection (e + k + 1) F) : IsSection (e + 1) (polar v k F) := by
  obtain ⟨n, degree, hF⟩ := hF
  obtain rfl : n = k + e := by omega
  exact ⟨e, rfl, hF.polar⟩

/-- At a finite point these polars are derivatives in `X`, so they commute with the local parameter
`Y` at `∞`. -/
theorem polar_localParameter_infty_pow_mul (finite : s ≠ ∞) (j : ℕ) :
    polar (frame s · 0) k (localParameter ∞ ^ j * F) =
      localParameter ∞ ^ j * polar (frame s · 0) k F := by
  cases s <;> simp_all [polar, localParameter, val_frame, ← coeff_C_mul]

end ParabolicBundle
