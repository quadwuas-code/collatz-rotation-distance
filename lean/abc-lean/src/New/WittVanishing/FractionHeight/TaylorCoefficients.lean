import Lib.Polynomial.Multivariate.TaylorMatrix
import New.WittVanishing.Interpolant.Defs

/-!
# Taylor coefficients of low order in several variables

This file is the linear algebra behind `FractionHeight.Jets`, which moves the centre of a Taylor
expansion. Polynomials of degree at most `d` in each variable are given by their coefficients
(`BoxExponent`). Take fixed polynomials `Ψ β` over `ℤ`, numbers `G β` and a polynomial `a` of total
degree below `n`. The Taylor coefficients of `a + ∑ G β Ψ β` at a centre `g / q` are linear in
`(a, G)` (`jets`; these are ordinary jets, not Witt jets). Four facts stand out. Moving one
coordinate of `g` is a Taylor shift in one variable (`chart_taylorMatrix_mulVec`). A coefficient of
order `k` involves only polynomials of degree at least `k` (`degree_le_of_jets_ne_zero`). The
summand `a`, which will be noise, makes the coefficients of order below `n`, together with `G`, the
image of `(a, G)` under a square matrix, nonsingular over a domain of characteristic zero
(`det_jets_ne_zero`). Where `Ψ β` has total degree at most `d` and interpolates `y β`, its
coefficients of order below `n` are those of the constant `y β` (`mul_jets_inr_of_interpolates`).
-/

open NumberField Finset Function Matrix ParabolicBundle ModP SpectralMeasure MvPolynomial

noncomputable section

namespace FractionHeight

variable {R ι γ : Type} [CommRing R] [Fintype ι] {d n : ℕ}

variable (ι d) in
/-- The exponent vectors of the monomials of degree at most `d` in each variable; they index
coefficients and Taylor coefficients. -/
abbrev BoxExponent : Type := ι → Fin (d + 1)

/-- The total degree `|e|` of the monomial with exponent vector `e`; the number `d` bounds each
`e i`, not `|e|`. -/
def degree (e : BoxExponent ι d) : ℕ := ∑ i, (e i : ℕ)

@[simp] theorem degree_zero : degree (0 : BoxExponent ι d) = 0 := by simp [degree]

theorem degree_boxExponent (e : BoxExponent ι d) : (boxExponent e).degree = degree e :=
  Finsupp.degree_eq_sum _

variable (ι d n) in
/-- The exponent vectors in the box of total degree below `n`; they index the Taylor coefficients of
order below `n`. -/
abbrev LowExponent : Type := {e : BoxExponent ι d // degree e < n}

/-- Order below one leaves the constant term alone. -/
instance : Subsingleton (LowExponent ι d 1) :=
  ⟨fun e e' => Subtype.ext <| funext fun _ => by
    have ⟨lt, lt'⟩ := And.intro e.2 e'.2
    simp_all [degree]⟩

variable (q : ι → ℕ)

/-- The number `∏ i, q i ^ (d - e i)`, for natural numbers `q i`, one for each variable. It is a
denominator for the Taylor coefficient of order `e` at a centre with coordinates `g i / q i`, `g i`
integral, of a polynomial over `ℤ` of degree at most `d` in each variable. -/
def jetDenominator (e : BoxExponent ι d) : ℕ := ∏ i, q i ^ (d - e i)

@[simp] theorem jetDenominator_one (e : BoxExponent ι d) : jetDenominator 1 e = 1 := by
  simp [jetDenominator]

theorem jetDenominator_pos (pos : ∀ i, 0 < q i) (e : BoxExponent ι d) : 0 < jetDenominator q e :=
  prod_pos fun i _ => pow_pos (pos i) _

variable [DecidableEq ι]

/-- There are at most `(k + 1) ^ n` exponents of total degree below `n` in `k` variables. -/
theorem card_lowExponent_le : Fintype.card (LowExponent ι d n) ≤ (Fintype.card ι + 1) ^ n := by
  -- Homogenised, they are among the monomials of degree `n` in `k + 1` variables.
  let homogenise (e : LowExponent ι d n) (i : Option ι) : ℕ := i.elim (n - degree e.1) (e.1 ·)
  have mem (e) : homogenise e ∈ piAntidiag univ n := by
    simpa [homogenise] using! Nat.sub_add_cancel e.2.le
  have injective : Injective homogenise := fun _ _ eq =>
    Subtype.ext (funext fun i => Fin.ext (congrFun eq i))
  calc _ ≤ #(piAntidiag univ n) := card_le_card_of_injOn _ (fun e _ => mem e) injective.injOn
    _ = (Fintype.card ι + n).choose n := by
        simp [← map_sym_eq_piAntidiag, Sym.card_sym_eq_choose]
    _ ≤ _ := Nat.choose_add_le_add_one_pow ..

variable (d) in
/-- Reads a polynomial in several variables as a family of polynomials in the variable `i`
(`PolynomialCoords`: an index set for the family, a degree bound `d`, and a bijection of the pairs
(member, order) with the coefficients). The family is indexed by the exponent vectors of the other
variables: for two variables `X`, `Y` and `i = X`, the sum `∑ c k l X ^ k Y ^ l` is read as the
polynomials `∑ k, c k l X ^ k`, one for each `l`. -/
abbrev coordsAt (i : ι) : PolynomialCoords (BoxExponent ι d) :=
  ⟨_, d, (Equiv.prodComm ..).trans (Equiv.funSplitAt i _).symm⟩

/-- The exponent vector with `l` at `i` and `e` elsewhere has total degree `l + |e|`. -/
theorem degree_coord (i : ι) (x) : degree ((coordsAt d i).coord x) = x.2 + degree x.1 := by
  rw [degree, Fintype.sum_eq_add_sum_subtype_ne _ i]
  simpa [Equiv.funSplitAt] using! sum_congr rfl fun j _ => by rw [ite_eq_right j.2]

/-- Translating the variable `i` by `s` moves the centre of the Taylor expansion. Here
`chart (.some s)` is the Taylor shift `f(X) ↦ f(X + s)` to the finite point `s` of `ℙ¹`, not a chart
of an atlas. -/
theorem chart_taylorMatrix_mulVec (g : ι → R) (i : ι) (s : R) (c : BoxExponent ι d → R) :
    (coordsAt d i).chart (.some s) (taylorMatrix (update g i 0) *ᵥ c) =
      taylorMatrix (update g i s) *ᵥ c := by
  -- The Taylor matrix is the tensor product of those for the variable `i` and for the others.
  set P := coordsAt d i
  have entry (s x y) : taylorMatrix (update g i s) (P.coord x) (P.coord y) =
      jetMatrix (.some s) _ x.2 y.2 * taylorMatrix (g ·.1) x.1 y.1 := by
    rw [taylorMatrix, Fintype.prod_eq_mul_prod_subtype_ne _ i, jetMatrix_coe_apply,
      mul_comm (s ^ _)]
    exact congrArg₂ _ (by simp [P, Equiv.funSplitAt])
      (prod_congr rfl fun j _ => by simp [P, Equiv.funSplitAt, j.2])
  -- So expand first in the other variables, where `s = 0` makes the first factor the identity, and
  -- then in the variable `i`.
  have expand (e l) : (taylorMatrix (update g i s) *ᵥ c) (P.coord (e, l)) =
      ∑ m, jetMatrix (.some s) _ l m * (taylorMatrix (update g i 0) *ᵥ c) (P.coord (e, m)) := by
    simp [mulVec, dotProduct, ← P.coord.sum_comp, Fintype.sum_prod_type_right, entry,
      jetMatrix_zero, Matrix.one_apply, mul_sum, mul_assoc, -Equiv.trans_apply]
  exact funext (P.coord.surjective.forall.2 fun (e, l) => by rw [expand, P.chart_coord])

open Subring in
/-- Let a polynomial of degree at most `d` in each of `k` variables have coefficients of house at
most `e ^ y`. Its Taylor coefficients at a centre of house at most `e ^ z ≥ 1` have house at most
`e ^ (y + k d (z + 2))`. -/
theorem taylorMatrix_mulVec_mem_logHouseBall {F : Type} [Field F] [NumberField F]
    {Λ : Subring (𝓞 F)} {y z : ℝ} (hz : 0 ≤ z) {g : ι → 𝓞 F} (hg : ∀ i, g i ∈ Λ.logHouseBall z)
    {c : BoxExponent ι d → 𝓞 F} (hc : ∀ e, c e ∈ Λ.logHouseBall y) (e) :
    (taylorMatrix g *ᵥ c) e ∈ Λ.logHouseBall (y + Fintype.card ι * d * (z + 2)) := by
  -- Binomial coefficients are at most `e ^ d`, and there are at most `e ^ (k d)` terms.
  have entry (e') : taylorMatrix g e e' ∈ Λ.logHouseBall (∑ _ : ι, (d + d * z)) := by
    refine prod_mem_logHouseBall fun i => logHouseBall_mono _ ?_ <|
      mul_mem_logHouseBall _ (choose_mem_logHouseBall ..) (pow_mem_logHouseBall (hg i) _)
    grw [Nat.sub_le, (e' i).is_le]
  have few : (Fintype.card (BoxExponent ι d) : ℝ) ≤ Real.exp (Fintype.card ι * d) := by
    grw [Real.exp_nat_mul, ← Real.add_one_le_exp]
    simp
  refine logHouseBall_mono _ (le_of_eq ?_) <|
    sum_mem_logHouseBall (fun e' => mul_mem_logHouseBall _ (entry e') (hc e')) few
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

variable (Ψ : γ → MvPolynomial ι ℤ) (g : ι → R)

/-- The monomials of total degree below `n` and the polynomials `Ψ β`, by their coefficients in the
box; terms of `Ψ β` of degree above `d` in a variable are dropped. -/
abbrev generators : LowExponent ι d n ⊕ γ → BoxExponent ι d → ℤ :=
  Sum.elim (Pi.single · 1) fun β e => (Ψ β).coeff (boxExponent e)

/-- The column `x` lists the Taylor coefficients at `g / q` of the polynomial `x` among the
`generators`, each multiplied by its `jetDenominator` to make it an integer (`map_jets`). So the
matrix takes `(a, G)` to the scaled Taylor coefficients of `a + ∑ G β Ψ β`, if the `Ψ β` have degree
at most `d` in each variable. For `q = 1` there is no factor. -/
def jets : Matrix (BoxExponent ι d) (LowExponent ι d n ⊕ γ) R :=
  (taylorMatrix g : Matrix (BoxExponent ι d) _ R) *
    of fun (e : BoxExponent ι d) x => (jetDenominator q e : R) * generators Ψ x e

section

variable {q Ψ g} {e : BoxExponent ι d} {x : LowExponent ι d n ⊕ γ}

theorem jets_inl (e' : LowExponent ι d n) :
    jets q Ψ g e (.inl e') = taylorMatrix g e e'.1 * jetDenominator q e'.1 := by
  simp [jets, Matrix.mul_apply, Pi.single_apply]

theorem jets_zero_inr (β : γ) : jets (n := n) q 0 g e (.inr β) = 0 := by
  simp [jets, Matrix.mul_apply]

/-- Let a ring map `f : R → R'` and a point `s` over `R'` have `f (g i) = q i * s i`, so that `s` is
the centre `g / q`. Then `f` takes the entry `(e, x)` of `jets q Ψ g` to `jetDenominator q e` times
the Taylor coefficient of order `e` at `s` of the generator `x`, the entry of `jets 1 Ψ s`. -/
theorem map_jets {R' : Type} [CommRing R'] (f : R →+* R') {s : ι → R'}
    (eq : ∀ i, f (g i) = q i * s i) :
    f (jets q Ψ g e x) = jetDenominator q e * jets 1 Ψ s e x := by
  have entry (e') : f (taylorMatrix g e e') * jetDenominator q e' =
      jetDenominator q e * taylorMatrix s e e' := by
    -- The entry `(e, e')` of the Taylor matrix has the degree `e' - e` in the centre.
    simp only [taylorMatrix, jetDenominator, Nat.cast_prod, map_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    obtain lt | le := lt_or_ge (e' i : ℕ) (e i)
    · simp [Nat.choose_eq_zero_of_lt lt]
    · rw [show d - e i = e' i - e i + (d - e' i) by omega]
      simp only [map_mul, map_pow, map_natCast, Nat.cast_pow, eq]
      ring
  simp [jets, Matrix.mul_apply, mul_sum, ← mul_assoc, entry]

/-- **The Taylor coefficient `e` involves only polynomials of total degree at least `|e|`.** -/
theorem degree_le_of_jets_ne_zero (ne : jets q Ψ g e x ≠ 0) :
    degree e ≤ x.elim (degree ·.1) fun β => (Ψ β).totalDegree := by
  -- As the Taylor matrix is triangular, the polynomial `x` has a term `e' ≥ e`.
  obtain ⟨e', -, ne⟩ := exists_ne_zero_of_sum_ne_zero ne
  have le : degree e ≤ degree e' :=
    sum_le_sum fun i _ => le_of_taylorMatrix_ne_zero g (left_ne_zero_of_mul ne) i
  have term : generators Ψ x e' ≠ 0 := fun zero => ne (by simp [zero])
  obtain x | β := x
  · rwa [show e' = x.1 by simpa [Pi.single_apply] using term] at le
  · rw [← degree_boxExponent e'] at le
    exact le.trans (le_totalDegree (mem_support_iff.2 term))

/-- Let `Ψ β`, of total degree at most `d`, interpolate `y` at `g` to order `n`. Then its Taylor
coefficients at `g` of order below `n` are those of the constant `y`, that is, `y` times the column
`0` of the Taylor matrix. -/
theorem jets_inr_of_interpolates {β y}
    (h : ((Ψ β).map (Int.castRingHom R)).Interpolates g n y) (le : (Ψ β).totalDegree ≤ d)
    (lt : degree e < n) : jets (n := n) 1 Ψ g e (.inr β) = taylorMatrix g e 0 * y := by
  -- The low Taylor coefficients of `Q = Ψ β - y` vanish.
  let Q := (Ψ β).map (Int.castRingHom R) - C y
  have fits : Q.totalDegree < d + 1 :=
    Nat.lt_succ_of_le (by grw [totalDegree_sub_C_le, totalDegree_map_le, le])
  have coeff_eq (e' : BoxExponent ι d) :
      Q.coeff (boxExponent e') = (Ψ β).coeff (boxExponent e') - if e' = 0 then y else 0 := by
    simp [Q, coeff_map, coeff_C, Finsupp.ext_iff, funext_iff, eq_comm (a := 0)]
  rw [← sub_eq_zero]
  calc _ = ∑ e', taylorMatrix g e e' * (Ψ β).coeff (boxExponent e') - taylorMatrix g e 0 * y := by
        simp [jets, Matrix.mul_apply]
    _ = ∑ e', taylorMatrix g e e' * Q.coeff (boxExponent e') := by simp [coeff_eq, mul_sub]
    _ = (taylor g Q).coeff (boxExponent e) := (coeff_taylor_boxExponent g fits e).symm
    _ = 0 := mem_ker_eval_pow_iff.1 h _ ((degree_boxExponent e).trans_lt lt)

/-- **Interpolants act as constants.** Let `Ψ β`, of total degree at most `d`, interpolate `z / D`
at `t / q` to order `n`, where `D ≠ 0` and all `q i > 0`. Then the Taylor coefficients at `t / q` of
order below `n` of `D Ψ β` are `z` times those of the monomial `o = 1`. -/
theorem mul_jets_inr_of_interpolates {F : Type} [Field F] [NumberField F] {t : ι → 𝓞 F} {D z : 𝓞 F}
    {β : γ} (h : ((Ψ β).map (Int.castRingHom F)).Interpolates (fun i => t i / q i) n (z / D))
    (pos : ∀ i, 0 < q i) (ne : D ≠ 0) (le : (Ψ β).totalDegree ≤ d) (lt : degree e < n)
    {o : LowExponent ι d n} (zero : o.1 = 0) :
    D * jets (n := n) q Ψ t e (.inr β) = jets q Ψ t e (.inl o) * z := by
  -- Up to the factor `jetDenominator q e` both are Taylor coefficients at `s = t / q` over `F`.
  set c := jets (n := n) q Ψ t e
  let s (i) : F := t i / q i
  have entry (x) : (c x : F) = jetDenominator q e * jets 1 Ψ s e x :=
    map_jets (algebraMap _ F) fun i => (mul_div_cancel₀ _ (mod_cast (pos i).ne')).symm
  -- There `Ψ β` has the coefficient of the constant `z / D`.
  have value : jets (n := n) 1 Ψ s e (.inr β) = jets 1 Ψ s e (.inl o) * (z / D) := by
    simp [s, jets_inr_of_interpolates h le lt, jets_inl, zero]
  ext
  push_cast [entry, value]
  field [RingOfIntegers.coe_ne_zero_iff.2 ne]

end

/-- **The low Taylor coefficients and `G` determine `(a, G)`.** Over a domain of characteristic zero
the scaled Taylor coefficients of order below `n` of the monomials of degree below `n` form a
nonsingular matrix if all `q i > 0`. In the proof it is a Taylor matrix times a diagonal matrix of
products of powers of the `q i`. -/
theorem det_jets_ne_zero [IsDomain R] [CharZero R] (pos : ∀ i, 0 < q i) :
    ((jets (n := n) q Ψ g).submatrix ((↑) : LowExponent ι d n → _) id).toCols₁.det ≠ 0 := by
  let i : LowExponent ι d n ↪ _ := .subtype _
  have block : ((jets (n := n) q Ψ g).submatrix (↑) id).toCols₁ =
      (taylorMatrix g).submatrix i i * diagonal fun e => (jetDenominator q e.1 : R) := by
    ext
    simp [i, jets_inl]
  simp [block, det_submatrix_taylorMatrix, prod_eq_zero_iff, (jetDenominator_pos q pos _).ne']

end FractionHeight
