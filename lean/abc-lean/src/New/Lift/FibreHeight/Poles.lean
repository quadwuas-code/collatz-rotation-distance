import New.Model.Adelic.Pencil.Capacity

/-!
# Principal parts on discs about poles

The folder `FibreHeight` bounds heights of interpolated filtrations, for steps 6(b) and 7 of the
overview. Put definable filtrations `z v` at points of `ℙ¹` over a number field `K`, and let `y` be
the fibre at another point of their Harder–Narasimhan filtration. Given suitable discs of radii
`r v`, `r₀` about the points, `height y ≤ ∑ (height (z v) - log (r v) ‖z v‖² / 2) - log r₀ ‖y‖² / 2`
up to lower order. This comes from the *capacity bound* `AdelicModel.capacity_bound` (Bost's slope
method), applied to a basis of polynomials that is small on the discs. Read `Poles` (the basis),
then `Main` (the main theorem). Larger discs give better bounds;
`Zeta.HeightUpperBound.QuadrantDiscs` has radii near `1 / 2` about the fourth roots of unity.

Let `π v`, `v ∈ P`, be finitely many points of `ℙ¹` over the integers of `K` (`P` is an index set).
Each is a pole of a rational function `ψ v` with at most simple poles at these points, and the
centre of a disc `|X| ≤ r v`, parametrised by integral series in `X`. On the disc about `π w` the
product `X ψ v` is an integral series `χ` with `∑ house (χₙ) (r w)ⁿ ≤ r w / r v`, so on all rims
`|ψ v| ≤ 1 / r v` (`PoleDiscs`). For a point `a` or `∞`, in homogeneous coordinates `X₀`, `X₁`, the
form `localParameter` is `X₀ - a X₁` or `X₁`, `localUnit` is `X₁` or `X₀`, and `valueAt` of a form
`F` is `F(a, 1)` or `F(1, 0)`. Let `L v` be the product of the local parameters of the other points.
The `ψ v ^ j * L v` with `j < c`, over a common denominator, are a basis of the forms of one degree,
because their polar parts are triangular (`exists_inverse_coeffMatrix`). Main result
(`PoleDiscs.exists_isSmallOnDisc`): their products with `X ^ (c - 1)` are small integral series on
each disc. Any distinct points have such discs (`nonempty_of_injective`; the proof takes small round
ones).
-/

open Finset NumberField ParabolicBundle PowerSeries
open scoped NNReal House

noncomputable section

variable {K P : Type} [Field K] [NumberField K] [Fintype P]

/-- Rational functions `ψ v` with a simple pole at `π v` and at most simple poles at the other
points, and integral parametrisations of discs about the points `π w` by `|X| ≤ r w`, such that
`|ψ v| ≤ 1 / r v` on the rim of every disc, in all embeddings. The radii are measured in the
parameter `X`. The picture is that `X = 1 / ψ w`, and that the discs are disjoint components of
the regions `|ψ w| > 1 / r w`, of conformal radius `r w`. The simplest case is
`ψ v = n / (x - π v)`, with `x = π w + n X` on a small round disc; here the integer `n` is divisible
by all differences `π w - π v`, so that `X ψ v = n X / (π w - π v + n X)` is an integral series. A
series `g` is bounded by `a` on the disc of radius `r` if `∑ house (gₙ) rⁿ ≤ a` (`SizeLE`). -/
structure PoleDiscs (π : P → OnePoint (𝓞 K)) (r : P → ℝ≥0) where
  /-- The function `ψ v` is this binary form over the product of the linear forms of all points. -/
  numerator : P → (𝓞 K)[X,Y]
  /-- The restriction of forms to the disc about `π w`: series in the parameter `X` replace the
  homogeneous coordinates `.X 0`, `.X 1`. -/
  disc : P → (𝓞 K)[X,Y] →ₐ[𝓞 K] (𝓞 K)⟦X⟧
  /-- The points are distinct. -/
  injective : π.Injective
  /-- The radii are positive. -/
  pos v : 0 < r v
  /-- The numerator has the degree of the denominator. -/
  isHomogeneous_numerator v : (numerator v).IsHomogeneous (Fintype.card P)
  /-- The function `ψ v` has a pole at `π v`. -/
  valueAt_numerator_ne_zero v : valueAt (π v) (numerator v) ≠ 0
  /-- The centre of the disc is `π w`. -/
  constantCoeff_disc_X w i : constantCoeff (disc w (.X i)) = valueAt (π w) (.X i)
  /-- Forms are bounded on the disc. -/
  exists_sizeLE_disc w F : ∃ a, SizeLE (r w) (disc w F) a
  /-- On the disc about `π w` the product `X ψ v` is an integral series `χ` that is bounded by
  `r w / r v`; the equation is `X ψ v = χ` with the denominator cleared. On the rim `|X| = r w` this
  gives `|ψ v| ≤ 1 / r v`. -/
  exists_sizeLE v w : ∃ χ, SizeLE (r w) χ (r w / r v) ∧
    disc w (numerator v) * X = disc w (∏ u, localParameter (π u)) * χ

namespace PoleDiscs

variable {π : P → OnePoint (𝓞 K)} {r : P → ℝ≥0} (Λ : PoleDiscs π r) {c : ℕ}

open scoped Classical

-- The linear form and the Lagrange polynomial of a point, and the number of principal parts.
local notation "l" v:max => localParameter (π v)
local notation "L" v:max => ∏ w ∈ ({v}ᶜ : Finset P), localParameter (π w)
local notation "E" c:max => Fintype.card P * c

/-- At the centre of the disc about `π w` a form has its value at `π w`. -/
theorem constantCoeff_disc (w F) : constantCoeff (Λ.disc w F) = valueAt (π w) F := by
  induction F using MvPolynomial.induction_on <;> simp [*, Λ.constantCoeff_disc_X]

variable (c) in
/-- Let `L v` be the *Lagrange polynomial* of `π v`, the product of the linear forms `l w` of the
other points. For `j < c` the product `ψ v ^ j * L v` has a pole of order `j` at `π v`, like a term
of a principal part, and of lower order at the other points if `j > 0`. This is its numerator over
the common denominator `(∏ w, l w) ^ (c - 1)`; here `j.rev = c - 1 - j`. Example: for the poles `0`,
`∞` of `1 / x`, `x` and `c = 2`, in coordinates `x = X₀ / X₁`, the forms are `X₀ X₁²`, `X₁³` and
`X₀² X₁`, `X₀³`. -/
def principalPart : P × Fin c → (𝓞 K)[X,Y]
  | (v, j) => (L v) * Λ.numerator v ^ j.1 * (∏ w, l w) ^ j.rev.1

-- The matrix over `K` whose columns hold the coefficients of the principal parts.
local notation "B" c:max => Matrix.mapAlgebraMap K (coeffMatrix (E c) (Λ.principalPart c))

/-- A principal part is a form of degree `|P| c - 1`, so it has `|P| c` coefficients (`IsSection`).
-/
theorem isSection_principalPart (k) : IsSection (E c) (Λ.principalPart c k) := by
  obtain ⟨v, j⟩ := k
  have product (I : Finset P) : (∏ w ∈ I, l w).IsHomogeneous #I := by
    simpa using isHomogeneous_prod_localParameter π 1 I
  have degree := calc #{v}ᶜ + Fintype.card P * j + Fintype.card P * j.rev + #{v}
    _ = Fintype.card P * (j + j.rev + 1) := by linarith [card_compl_add_card {v}]
    _ = E c := by grind
  exact ⟨_, degree, ((product _).mul ((Λ.isHomogeneous_numerator v).pow j)).mul ((product _).pow _)⟩

variable (c) in
/-- The principal parts form a basis over `K` of the binary forms of degree `|P| c - 1`: their
square matrix of coefficients has an inverse. -/
theorem exists_inverse_coeffMatrix : ∃ A : Matrix (P × Fin c) (Fin (E c)) K, (B c) * A = 1 := by
  -- The form `(v, j)` vanishes at `π v` to the exact order `c - 1 - j`, and the others with no
  -- larger exponent vanish there to a higher order.
  have exact : ∀ k : P × Fin c, ∃ G,
      Λ.principalPart c k = l k.1 ^ k.2.rev.1 * G ∧ valueAt (π k.1) G ≠ 0 := by
    refine fun (v, j) => ⟨(L v) * Λ.numerator v ^ j.1 * (L v) ^ j.rev.1, ?_, ?_⟩
    · rw [principalPart, Fintype.prod_eq_mul_prod_compl v]
      ring
    · simp [prod_eq_zero_iff, Λ.injective.eq_iff, Λ.valueAt_numerator_ne_zero]
  have higher : ∀ i k : P × Fin c, k ≠ i → i.2.rev.1 ≤ k.2.rev.1 →
      l i.1 ^ (i.2.rev.1 + 1) ∣ Λ.principalPart c k := by
    rintro ⟨v, i⟩ ⟨u, j⟩ ne le
    have power {n} (le : n ≤ j.rev.1) : l v ^ n ∣ (∏ w, l w) ^ j.rev.1 :=
      pow_dvd_pow_of_dvd_of_le (dvd_prod_of_mem _ (mem_univ _)) le
    obtain rfl | other := eq_or_ne v u
    · -- At the same point `j < i`.
      exact (power (by grind)).mul_left _
    · -- At another point the Lagrange polynomial vanishes.
      have lagrange : l v ∣ L u := dvd_prod_of_mem _ (by simpa)
      exact pow_succ' (l v) _ ▸ mul_dvd_mul (lagrange.mul_right _) (power le)
  -- So their jets `J * B` are triangular, and `B` is square.
  obtain ⟨J, ne⟩ : ∃ J : Matrix (P × Fin c) (Fin (E c)) (𝓞 K),
      (J * coeffMatrix (E c) (Λ.principalPart c)).det ≠ 0 :=
    ⟨_, formRows_mul_coeffMatrix _ Λ.isSection_principalPart ▸ det_jets_ne_zero exact higher⟩
  have unit : IsUnit (J.mapAlgebraMap K * B c) := by
    simpa [← Matrix.map_mul, Matrix.isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply,
      ← RingHom.map_det]
  obtain ⟨A, inverse⟩ := unit.exists_left_inv
  use A * J.mapAlgebraMap K
  rwa [Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simp), Matrix.mul_assoc]

/-- **The principal parts are small on the discs.** There is a `b`, independent of `c`, with this
property. On the disc about `π w` the forms `principalPart c (v, j)`, `j < c`, become series whose
sizes have logarithms at most `b - (j + 1 / 2) log (r v) + (c - 1 / 2) log (r w)`
(`IsSmallOnDisc`). The last term is the one that `AdelicModel.capacity_bound` asks for poles of
order `c`. As `∑ (j + 1 / 2) = c² / 2` over `j < c`, the sum of the middle terms cancels the terms
`c² / 2 * log (r v)` of that bound exactly. -/
theorem exists_isSmallOnDisc : letI s (v) := Real.log (r v)
    ∃ b : ℝ, ∀ c w, ∃ g, IsSmallOnDisc (Λ.principalPart c) ((π w).map (algebraMap _ K)) (r w)
      (fun k => b - (k.2 + 1 / 2) * s k.1 + (c - 1 / 2) * s w) g := by
  -- On the disc about `π w` the Lagrange polynomial of `π v` is bounded by some `a v w`.
  let s (v) := Real.log (r v)
  choose a lagrange_le using fun v w => Λ.exists_sizeLE_disc w (L v)
  obtain ⟨b, le_b⟩ := Finite.exists_le fun (v, w) => Real.log (a v w) + (s v - s w) / 2
  refine ⟨b, fun c w => ?_⟩
  -- The local parameter is `X t`, the denominator `X V`, and the numerators are `V χ v`.
  let ε := Λ.disc w
  obtain ⟨t, param⟩ : X ∣ ε (l w) := X_dvd_iff.2 (by simp [ε, Λ.constantCoeff_disc])
  let V := t * ε (L w)
  have denominator : ε (∏ u, l u) = X * V := by
    rw [Fintype.prod_eq_mul_prod_compl w, map_mul, param, mul_assoc]
  choose χ χ_le quotient using (Λ.exists_sizeLE · w)
  have numerator (v) : ε (Λ.numerator v) = V * χ v :=
    mul_right_cancel₀ X_ne_zero (by linear_combination quotient v + χ v * denominator)
  -- The numerator at `w` does not vanish at the centre, so neither do its factors `V` and `t`.
  have pole : constantCoeff (V * χ w) ≠ 0 := by
    simpa only [← numerator, ε, Λ.constantCoeff_disc] using Λ.valueAt_numerator_ne_zero w
  obtain ⟨hV, ht⟩ : constantCoeff V ≠ 0 ∧ constantCoeff t ≠ 0 := by grind
  have units : constantCoeff (V ^ (c - 1) * ε (localUnit (π w))) ≠ 0 := by
    simp [hV, ε, Λ.constantCoeff_disc]
  -- So the principal parts over `V ^ (c - 1)` are integral series `g k`.
  let g : P × Fin c → _ := fun (v, j) => ε (L v) * χ v ^ j.1 * X ^ j.rev.1
  have expand : ∀ k, ε (Λ.principalPart c k) = V ^ (c - 1) * g k := fun (v, j) => by
    simp only [principalPart, map_mul, map_pow, numerator, denominator,
      show c - 1 = j + j.rev by grind]
    ring
  -- Over the field the disc is given by the series `x i`.
  let f := algebraMap (𝓞 K) K
  let x (i) := (ε (.X i)).map f
  have restrict (F : (𝓞 K)[X,Y]) : F.aeval x = (ε F).map f := by
    induction F using MvPolynomial.induction_on <;>
      simp [*, x, f, IsScalarTower.algebraMap_apply (𝓞 K) K K⟦X⟧]
  have forms : (localParameter ((π w).map f)).aeval x = (ε (l w)).map f ∧
      (localUnit ((π w).map f)).aeval x = (ε (localUnit (π w))).map f := by
    cases π w <;> simp [localParameter, localUnit, x]
  refine ⟨g, Λ.pos w, ?disc, fun (v, j) => ?_⟩
  case disc =>
    refine ⟨x, (V ^ (c - 1)).map f, ?_, ?_, fun k => by rw [restrict, expand, map_mul]⟩
    · have simple : constantCoeff (t.map f) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 ht
      exact forms.1 ▸ order_eq_nat.2 (by simp [param, coeff_one_mul, simple])
    · rw [forms.2, ← map_mul]
      exact RingOfIntegers.coe_ne_zero_iff.2 units
  -- The size of `g (v, j)` is at most the product of the sizes of its three factors.
  have radius_eq (v) : (r v : ℝ) = Real.exp (s v) := (Real.exp_log (Λ.pos v)).symm
  have orders : (j + j.rev + 1 : ℝ) = c := mod_cast by grind
  refine (((lagrange_le v w).mul ((χ_le v).pow j)).mul ((sizeLE_X _).pow j.rev)).mono ?_
  calc a v w * (r w / r v) ^ j.1 * r w ^ j.rev.1
    _ ≤ Real.exp (Real.log (a v w)) * (r w / r v) ^ j.1 * r w ^ j.rev.1 := by
        grw [← Real.le_exp_log]
    _ = Real.exp (Real.log (a v w) + j * (s w - s v) + j.rev * s w) := by
        simp only [radius_eq, Real.exp_add, Real.exp_nat_mul, Real.exp_sub]
    _ ≤ Real.exp (b - (j + 1 / 2) * s v + (c - 1 / 2) * s w) :=
        Real.exp_le_exp.2 (by linear_combination le_b (v, w) + s w * orders)

/-! ### Small round discs -/

/-- **A function with one pole is small near another point.** Let `p ≠ q` be `∞` or integers of
house `‖·‖` at most `H ≥ 1`. The quotient `localUnit p / localParameter p` is the function
`1 / (x - p)`, or `x` for `p = ∞`. Put `x = q + t`, or `x = 1 / t` for `q = ∞` (`localExpansion`).
Here `t = δ y`, where `δ` is `q - p`, or `1` if a point is `∞`, and the series `y` has no constant
term and is bounded by `1 / (2 H)` at the radius `r` (`SizeLE`). Then `t` times the function is an
integral series `χ` bounded by one; the equation has its denominator cleared. -/
theorem exists_sizeLE_localUnit_div_localParameter {p q : OnePoint (𝓞 K)} (ne : p ≠ q) {H : ℝ}
    (one_le : 1 ≤ H) (hp : ‖p.elim 0 id‖ ≤ H) (hq : ‖q.elim 0 id‖ ≤ H) {r}
    {y t : (𝓞 K)⟦X⟧} (y_le : SizeLE r y (2 * H)⁻¹) (zero : constantCoeff y = 0)
    (t_eq : t = C (valueAt q (localParameter p)) * y) :
    letI disc (F) := (localExpansion q F).aeval t
    ∃ χ, SizeLE r χ 1 ∧ t * disc (localUnit p) = disc (localParameter p) * χ := by
  -- The series `y`, `p y` and `q y` are bounded by `1 / 2`.
  have small {c : 𝓞 K} (le : ‖c‖ ≤ H) : SizeLE r (C c * y) 2⁻¹ :=
    ((sizeLE_C c).mul y_le).mono (by grw [le]; simp [field])
  have half : SizeLE r y 2⁻¹ := by simpa using small (norm_one.trans_le one_le)
  subst t_eq
  cases p <;> cases q
  case infty.infty => exact absurd rfl ne
  case infty.coe q =>
    -- The function is `x`, at `x = q + y`.
    exact ⟨_, ((half.mul half).add (small hq)).mono (by norm_num),
      by simp [localParameter, localUnit, mul_add, mul_comm]⟩
  case coe.infty p =>
    -- The function `1 / (x - p)` at `x = 1 / y` is `y / (1 - p y)`.
    obtain ⟨χ, χ_le, eq⟩ :=
      (half.mul half).exists_div_one_sub (small hp) (by simp [zero]) two_inv_lt_one
    exact ⟨χ, χ_le.mono (by norm_num), by simpa [localParameter, localUnit] using eq.symm⟩
  case coe.coe p q =>
    -- At `x = q + δ y`, with `δ = q - p`, it is `1 / (δ (1 + y))`.
    obtain ⟨χ, χ_le, eq⟩ := half.exists_div_one_sub half.neg (by simp [zero]) two_inv_lt_one
    refine ⟨χ, χ_le.mono (by norm_num), ?_⟩
    simp [localParameter, localUnit]
    linear_combination (C p - C q) * eq

/-- **Small discs exist.** Let `π v` be distinct points of `𝓞 K ∪ {∞}`, the finite ones of house at
most `H ≥ 1`. Then there are discs about them, all of the radius `r = (2 H) ^ (-|P| ^ 2)`, and
for each point a rational function with a simple pole there and at most simple poles at the others,
which is at most `1 / r` on the rims of all discs (`PoleDiscs`). In the proof the discs are round
and each function has only one pole. -/
theorem nonempty_of_injective (injective : π.Injective) {H : ℝ≥0} (one_le : 1 ≤ H)
    (le : ∀ v, ‖(π v).elim 0 id‖ ≤ H) :
    Nonempty (PoleDiscs π fun _ => ((2 * H) ^ Fintype.card P ^ 2)⁻¹) := by
  -- Let `n` be the product of the values `δ (v, w)` of the local parameters `l v` at the other
  -- points. The functions are `n * unit v / l v`, for the local units, and on the disc about a
  -- point its local parameter is `n X`.
  let unit (v) := localUnit (π v)
  let δ (p : P × P) := valueAt (π p.2) (l p.1)
  let n := ∏ p ∈ univ.offDiag, δ p
  have n_ne : n ≠ 0 := prod_ne_zero_iff.2 fun (v, w) => by simpa [δ, injective.eq_iff] using Ne.symm
  let disc (w) := (Polynomial.aeval (C n * X)).comp (localExpansion (π w))
  -- The values `δ` are `0`, `1` or differences of two integers.
  set G := 2 * H
  set r := (G ^ Fintype.card P ^ 2)⁻¹
  have one_le_G : (1 : ℝ) ≤ G := mod_cast one_le_mul_of_one_le_of_one_le one_le_two one_le
  have δ_le : ∀ p, ‖δ p‖ ≤ G := fun (v, w) => by
    have sub_le := (norm_sub_le ..).trans (add_le_add (le w) (le v))
    cases hv : π v <;> cases hw : π w <;> simp_all [δ, G, localParameter, two_mul]
  -- The series `X ψ v = n X unit v / l v` has size at most one on every disc.
  have bounds (v w) : ∃ χ, SizeLE r χ 1 ∧ C n * X * disc w (unit v) = disc w (l v) * χ := by
    obtain rfl | ne := eq_or_ne v w
    · -- On its own disc the function is `1 / X`.
      exact ⟨1, sizeLE_one, by simp [disc, unit]⟩
    -- On another disc `n = δ (v, w) m`, where `m` is a product of fewer than `|P| ^ 2` values.
    have mem : (v, w) ∈ univ.offDiag := by simpa
    let I := univ.offDiag.erase (v, w)
    have card_le : #I + 1 ≤ Fintype.card P ^ 2 :=
      (card_erase_lt_of_mem mem).trans_le ((card_le_univ _).trans_eq (by simp [sq]))
    have m_le : ‖∏ p ∈ I, δ p‖ * r ≤ (G : ℝ)⁻¹ := by
      grw [I.norm_prod_le, δ_le, prod_const, NNReal.coe_inv, NNReal.coe_pow, ← card_le]
      simp [pow_succ, field]
    exact exists_sizeLE_localUnit_div_localParameter (injective.ne ne) one_le (le v) (le w)
      (((sizeLE_C _).mul (sizeLE_X r)).mono m_le) (by simp)
      (by rw [← mul_assoc, ← map_mul, mul_prod_erase _ δ mem])
  exact ⟨{
    numerator v := .C n * ((L v) * unit v)
    disc
    injective
    pos _ := by positivity
    isHomogeneous_numerator v := by
      simpa [← card_compl_add_card {v}] using
        ((isHomogeneous_prod_localParameter π 1 {v}ᶜ).mul (isHomogeneous_localUnit _)).C_mul n
    -- None of the factors `n`, `L v`, `unit v` vanishes at `π v`.
    valueAt_numerator_ne_zero := by simp [unit, n_ne, prod_eq_zero_iff, injective.eq_iff]
    constantCoeff_disc_X v := by cases h : π v <;> simp [disc, h]
    exists_sizeLE_disc _ _ := ((sizeLE_C n).mul (sizeLE_X _)).exists_aeval _
    exists_sizeLE v w := by
      obtain ⟨χ, χ_le, quotient⟩ := bounds v w
      refine ⟨χ, χ_le.mono (div_self (by positivity)).ge, ?_⟩
      simp only [Fintype.prod_eq_mul_prod_compl v, map_mul, MvPolynomial.algHom_C, algebraMap_eq]
      linear_combination disc w (L v) * quotient }⟩

end PoleDiscs
