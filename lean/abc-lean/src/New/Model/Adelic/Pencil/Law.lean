import New.Model.Adelic.Pencil.Capacity
import New.Model.Adelic.Pencil.FarPoint

/-!
# The pencil law at a fraction with a large denominator

This file proves the *pencil law at a fraction*, a form of the general pencil law `capacity_bound`
of the step *Adelic model* (step 4); in its limit form
(`New.WittVanishing.DigitHeight.FarPencilLaw`) it lets step 6(b) interpolate from integers to
fractions. Let `A` be an adelic model over a number field `K`, and `h y = -∫ deg y_a da` the height
of a filtration. Put filtrations `y v` with definable steps and integer jumps in `[-R v, R v]` at
the points `v = ∞, -1, …, -k` of `ℙ¹`, let `ρ = ∑ R v`, and let `w` be the fibre of their
Harder–Narasimhan filtration (`Pencil.Capacity`) at a fraction `t / Q`, with `t` and `Q` coprime,
that is far from them at the infinite places and congruent to `v` modulo
`u v = Q, t + Q, …, t + k Q` (`Pencil.FarPoint`). The *pairing* `b_u(w, y)` is the fall of `h w`
when the lattice at the primes of `u` gets the denominators `u ^ s` on the steps `y_s`.

Main result (`AdelicModel.height_fibre_harderNarasimhanFiltration_le`), up to an error free of `t`
and `Q`: `h w + log Q ‖w‖² ≤ ∑ (h (y v) + b_(u v)(w, y v))`. So height arises only at the primes of
the `u v`, as `h(1 / Q) = log Q` arises at `Q`. If only `y ∞` is nonzero, then `w = y ∞` and the
pairing cancels the term `log Q ‖w‖²`. An earlier interpolation may have allowed a denominator `a`
along `y ∞`, made of primes of `Q`; then `b_a(y v, y ∞)` is subtracted from `h (y v)`, and `a Q`
takes the place of `u ∞ = Q`.

The `y v` and `w` of this file are the `z v` and `y` of `Pencil.Capacity`. Use that file for the
monomials, with discs of radius one about the marked points and the disc `(t + X, Q)` of radius `Q`.
There the form that vanishes at `t / Q` becomes `Q X`, so on its multiples of order `n` the
coefficient of `X ^ n` is `Q ^ n` times an integral value. This gives the term `(ρ² - ‖w‖²) log Q`.
The bound improves at the primes where `t / Q` is close to a marked point `v`, as with the proximity
function in Diophantine approximation: by Taylor's formula the value lies in the smaller lattice
`Λ = ∑ π ^ (e i) ((y v)_(R v - i) ∩ o)`, with `e` the order of `u v`. This adds the pairings
`b_(u v)(w + ρ, y v - R v) ≤ 0`, where `w + ρ` is `w` with its jumps raised by `ρ`. As the `u v`
are nearly coprime with mean log norm near `log Q`, they add up to at most about
`∑ b_(u v)(w, y v) - ρ² log Q`.

Example: for the three lines of `Pencil.Capacity` and `K = ℚ` the `u v` are `t, t - Q, Q`, pairwise
coprime. If `y v` has the line `L`, then `Λ = (L ∩ o) + π ^ e o`. In it the line `w₂` loses nothing,
and the four steps `w₁, …, w₋₂` equal to `W` lose `e / 2` each, so
`b_(u v)(w + ρ, y v - R v) = -2 log |u v|`. If all `|u v|` are about `Q`, the term
`(ρ² - ‖w‖²) log Q = 13 / 2 * log Q` falls to `log Q / 2`, the true size of `h w`.
-/

open NumberField IsDedekindDomain ValuedModule RankModule Matrix Finset RealFiltration
  ParabolicBundle PowerSeries DigitHeight
open MvPolynomial (isHomogeneous_C_mul_X)
open scoped NNReal House

noncomputable section

variable {K : Type} [Field K] [NumberField K]

/-- **The monomials on a disc** about a point `p` of `ℙ¹`. Put integral power series `x 0`, `x 1` of
size (`SizeLE`) at most `exp h` at the radius `R` for the coordinates; `x'` is `x` read over `K`.
Let the linear form that vanishes at `p` (`localParameter`) become `X`, and let the coordinate that
is one at `p` (`localUnit`) get a nonzero constant term. Then the `E` monomials of degree `E - 1`
have log size at most `(E - 1) h` on this disc (`IsSmallOnDisc`). -/
theorem ParabolicBundle.isSmallOnDisc_monomials {p : OnePoint K} {x : Fin 2 → (𝓞 K)⟦X⟧} {R : ℝ≥0}
    (pos : 0 < R) {h : ℝ} (small : ∀ i, SizeLE R (x i) h.exp) (E : ℕ) :
    letI x' (i) := (x i).map (algebraMap _ K)
    (localParameter p).aeval x' = X → constantCoeff ((localUnit p).aeval x') ≠ 0 →
      IsSmallOnDisc (monomials E) p R (fun _ => (E - 1) * h)
        fun i => (monomials (A := 𝓞 K) E i).aeval x := by
  -- No factor is taken out: `V = 1`. Sizes are submultiplicative.
  refine fun param ne => ⟨pos, ?disc, fun i : Fin E => ?_⟩
  case disc => exact ⟨_, 1, by rw [param, order_X], by rwa [one_mul], by simp [monomials]⟩
  have degree : Real.exp ((E - 1) * h) = h.exp ^ i.1 * h.exp ^ (E - 1 - i) := by
    rw [← Nat.cast_pred i.pos, Real.exp_nat_mul, pow_mul_pow_sub _ (by omega)]
  simpa [monomials, degree] using ((small 0).pow i).mul ((small 1).pow _)

/-- At a fraction `a / q` of house at most `h` put the series `a + X`, `q` for the coordinates. At
the radius `q` both have size at most `(h + 1) q ≤ exp h * q`, so the monomials of degree `E - 1`
have log size at most `(E - 1) (h + log q)` (`IsSmallOnDisc`). -/
theorem ParabolicBundle.isSmallOnDisc_monomials_div {a : 𝓞 K} {q : ℕ} (pos : 0 < q) {h : ℝ}
    (le : house (a : K) ≤ h * q) (E : ℕ) :
    IsSmallOnDisc (monomials E) (.some (a / q : K)) q (fun _ => (E - 1) * (h + .log q))
      fun i => (monomials (A := 𝓞 K) _ i).aeval ![C a + X, C (q : 𝓞 K)] := by
  have size : house (a : K) + q ≤ (h + .log q).exp := by
    grw [le, Real.exp_add, Real.exp_log (by positivity), ← Real.add_one_le_exp, add_one_mul]
  have small : ∀ i, SizeLE q (![C a + X, C (q : 𝓞 K)] i) (h + .log q).exp := Fin.forall_fin_two.2
    ⟨((sizeLE_C a).add (sizeLE_X q)).mono size,
      (sizeLE_C _).mono (.trans (by simp [house]) size)⟩
  -- The local parameter `x - (a / q) y` becomes `X`, and the local unit `y` becomes `q`.
  have cancel : (a / q : K) * (q : 𝓞 K) = a := by simp [pos.ne']
  exact isSmallOnDisc_monomials (mod_cast pos) small E
    (by simp [localParameter, MvPolynomial.C_mul', smul_eq_C_mul, ← map_mul, -map_natCast, cancel])
    (by simp [localUnit, pos.ne'])

/-- About each of the points `∞, -1, …, -k` there is a disc of radius one on which the monomials of
degree `E - 1` have log size at most `(E - 1) (k + 1)`. -/
theorem ParabolicBundle.exists_isSmallOnDisc_negMarkedPoints {k : ℕ} (E : ℕ) : ∀ v : Option (Fin k),
    ∃ g, IsSmallOnDisc (monomials E) (negMarkedPoints K k v) 1 (fun _ => (E - 1) * (k + 1)) g
  | none => by
    -- At `∞` take the disc `(1, X)`.
    have one_le : 1 ≤ Real.exp (k + 1) := Real.one_le_exp (by positivity)
    have small : ∀ i, SizeLE 1 (![C (1 : 𝓞 K), X] i) (.exp (k + 1)) := Fin.forall_fin_two.2
      ⟨(sizeLE_C 1).mono (norm_one.trans_le one_le), (sizeLE_X 1).mono one_le⟩
    exact ⟨_, isSmallOnDisc_monomials one_pos small E
      (by simp [negMarkedPoints_apply, localParameter])
      (by simp [negMarkedPoints_apply, localUnit])⟩
  | some i => by
    have le : house ((-((i : ℕ) + 1) : 𝓞 K) : K) ≤ (k + 1) * (1 : ℕ) := by
      simp [house, ← Nat.cast_succ, -Nat.cast_add, -neg_add_rev]
    exact ⟨_, by simpa [negMarkedPoints_apply] using isSmallOnDisc_monomials_div one_pos le E⟩

/-- **Values of sections near a point.** Let `b` be an algebraic integer or `∞`. Let the polynomials
in `S`, of degree below `n`, have their Taylor coefficient `j` at `b` in the step `r - j` of a
filtration `x` (`jetFiltration`), and let `e` be the order at `𝔭` (`divisor`) of `u = t - b Q` (`Q`
if `b = ∞`); it says how close `t / Q` is to `b`. Let `x'` be `x` with its jumps lowered by `r`,
`lat` the integral points at `𝔭` and `π` a uniformiser. If the coefficients lie in
`∑ π ^ (-α k) lat x'_k`, the Rees lattice of `α • x'`, then the value at `(t : Q)` lies in that of
`(α + e) • x'`. For `α = 0` the coefficients are just integral. -/
theorem LocalLattices.homogeneousEvalMatrix_mem_reesHom {G : GaussianModel K} {𝔭}
    (L : LocalLattices G 𝔭) {b : OnePoint (𝓞 K)} {x : G.M.Filtration} {r : ℝ} {n : ℕ}
    {S : G.M.Sub (Fin n)}
    (jets : S ≤ (jetFiltration (b.map (algebraMap _ K)) n x).step r) (t Q : 𝓞 K) (α : ℝ≥0) :
    letI e := divisor ((localParameter b).aeval ![t, Q]) 𝔭
    homogeneousEvalMatrix t Q n ∈
      L.reesHom S (α • x.shift (-r)) ((α + e) • x.shift (-r)) := by
  -- By Taylor's formula the value is a combination of the terms `u ^ i` times the jet of order `i`
  -- at `b`. The jet lies in the lattice of `(α + e) x' + i e`, and `u ^ i` lowers this by `i e`.
  set x' := x.shift (-r)
  set u := (localParameter b).aeval ![t, Q]
  set e := divisor u 𝔭
  have term (i : ℕ) : u ^ i • jetRow b n i ∈ L.reesHom S (α • x') ((α + e) • x') := by
    have jet : S.map ((jetRow b n i).mapAlgebraMap K) ≤ (e • x').step (e * -i) := calc
      _ ≤ x.step (r - i) := by
          grw [Matrix.mapAlgebraMap, jetRow_map, jets, map_jetRow_step_jetFiltration_le]
      _ = x'.step (-i) := congrArg x.step (by ring)
      _ ≤ _ := step_le_step_smul ..
    simpa [RealFiltration.shift_shift, RealFiltration.shift_zero, e, mul_comm (i : ℝ)]
      using L.pow_smul_mem_reesHom (L.mem_reesHom_of_map_le jet) u i
  rw [homogeneousEvalMatrix, formRows_eq_sum b]
  refine sum_mem fun i _ => ?_
  rw [AlgHom.toLinearMap_apply, map_mul, map_pow, mul_comm (u ^ i.1), mul_smul]
  exact Submodule.smul_mem _ _ (term i)

/-- **Taylor coefficients at `t / Q`, in lowest terms, are divisible by powers of `Q`.** A
filtration `x` gives at a prime `𝔭` with uniformiser `π` the *Rees lattice* `∑ π ^ (-k) (x_k ∩ o)`.
Let the polynomials in `Γ`, of degree at most `e`, with coefficients in the lattice of `θ` have
their values at `(t : Q)` in that of `ζ`. Let `f` be `(Q X - t Y) ^ n` times such a polynomial, with
coefficients in the lattice of `θ`. Then the coefficient `n` of `f (t + X, Q)` lies in `Q ^ n` times
the lattice of `ζ`, which is the lattice of `ζ - n ord Q`. -/
theorem LocalLattices.coeff_mem_reesHom {G : GaussianModel K} {𝔭} (L : LocalLattices G 𝔭)
    {t Q : 𝓞 K} (coprime : IsCoprime t Q) (ne : Q ≠ 0) {θ ζ : G.M.Filtration} {e E n : ℕ}
    (he : e + 1 + n = E) {Γ : G.M.Sub (Fin (e + 1))}
    (values : homogeneousEvalMatrix t Q (e + 1) ∈ L.reesHom Γ θ ζ) :
    letI ε := MvPolynomial.aeval ![C t + X, C Q]
    formRows (fun _ : Unit => coeff n ∘ₗ ε.toLinearMap) E ∈ L.reesHom
      (Γ.map (mulMatrix (localParameter (.some (t / Q : K)) ^ n) (e + 1) E)) θ
      (ζ.shift (-(n * divisor Q 𝔭))) := by
  -- Clear the denominators: the space is the image of `Γ` under the integral multiplication `i`.
  set value := homogeneousEvalMatrix t Q (e + 1)
  set x : K := t / Q
  set S := Γ.map (mulMatrix (localParameter (.some x) ^ n) (e + 1) E)
  set ε : (𝓞 K)[X,Y] →ₐ[𝓞 K] _ := MvPolynomial.aeval ![C t + X, C Q]
  set r := formRows (fun _ : Unit => coeff n ∘ₗ ε.toLinearMap) E
  let ℓ : (𝓞 K)[X,Y] := .C Q * .X 0 - .C t * .X 1
  let i := mulMatrix (ℓ ^ n) (e + 1) E
  have hQ : (Q : K) ≠ 0 := mod_cast ne
  have i_eq : i.mapAlgebraMap K = (Q : K) ^ n • mulMatrix
      (localParameter (.some x) ^ n) (e + 1) E := by
    have t_eq : (t : K) = Q * x := (mul_div_cancel₀ _ hQ).symm
    simp [i, ℓ, mulMatrix_map, ← mulMatrix_C_mul, ← mul_pow, localParameter, mul_sub,
      mul_assoc, t_eq]
  have S_eq : S = Γ.map (i.mapAlgebraMap K) := by
    simp [S, i_eq, Sub.map_smul_of_isUnit, hQ]
  -- The form `Q X - t Y` becomes `Q X`. So the coefficient `n` of a multiple is `Q ^ n` times the
  -- value of the quotient.
  have jet_eq : r * i = Q ^ n • value := by
    have param : ε ℓ = X * C Q := by
      simp [ℓ, ε]
      ring
    have degree : (ℓ ^ n).IsHomogeneous (1 * n) :=
      .pow (.sub (isHomogeneous_C_mul_X ..) (isHomogeneous_C_mul_X ..)) n
    refine (formRows_mul_mulMatrix _ degree (by omega)).trans ?_
    ext1 _ j
    calc _ = Q ^ n * constantCoeff (ε (monomials (e + 1) j)) := by
          simp [formRows, param, mul_pow, mul_assoc, coeff_X_pow_mul']
      _ = _ := by simp [value, homogeneousEvalMatrix, formRows, monomials, ε]
  -- The division `g` is integral, so it is enough to look at the quotients.
  obtain ⟨g, divides : g * i = 1⟩ := exists_mul_mulMatrix_pow_eq_one_of_isCoprime coprime he
  rw [S_eq]
  refine L.mem_reesHom_map_of_mul_eq_one divides ?_
  rw [jet_eq]
  exact L.pow_smul_mem_reesHom values Q n

/-! ### The height bound -/

namespace AdelicModel

open CatZeroCone FiltrationPairing

variable {t : 𝓞 K} {Q a k : ℕ} {A : AdelicModel K}
  {y : Option (Fin k) → A.M.Filtration} {R : _ → ℕ} (far : HasDominantDenominator t Q)
  (jumps : ∀ v, (y v).HasIntegerJumps (R v))
  (stepsIn : ∀ v, (y v).StepsIn {U | IsDefinableFrom A.steps U})
include far jumps stepsIn

-- The sum `ρ` of the jump bounds, the sections `Γ`, the fibre `w`, the integers
-- `u v = a Q, t + Q, …, t + k Q`, the pairing `b_c` at the primes of `c`, and the filtrations
-- `w + ρ`, `y v + R v`, `y v - R v` with translated jumps.
local notation "ρ" => ((∑ v, R v : ℕ) : ℝ)
local notation "Γ" => parabolicSections (negMarkedPoints K k) y (R ·)
local notation "w" =>
  BundleFiltration.fibre (harderNarasimhanFiltration (negMarkedPoints K k) y) ((t : K) / Q : K)
local notation "u" => markedPointModulus t Q a
local notation "b[" c "]" => BusemannPairing.pair (toBusemannPairing (pairing A c))
local notation "w⁺" => RealFiltration.shift w ρ
local notation "y⁺" v:max => RealFiltration.shift (y v) (R v)
local notation "y⁻" v:max => RealFiltration.shift (y v) (-R v)

/-- **The slope method for the monomials.** Let filtrations `y v` with definable steps and integer
jumps in `[-R v, R v]` sit at `v = ∞, -1, …, -k`, and put `ρ = ∑ R v`. Let `t`, `Q` be coprime with
`2 house t ≤ Q`, and let `w` be the fibre at `t / Q` of the Harder–Narasimhan filtration. Change the
lattices at primes `𝔭 ∈ T`, among them those of `Q`: let the sections with coefficients in the Rees
lattice `∑ 𝔭 ^ (-c) ((θ 𝔭)_c ∩ o)` have their values at `(t : Q)` in that of `ζ 𝔭`. Let `β (p, ζ)`
be the fall of the height `h` of `p` in the lattices of the `ζ 𝔭` (`GlobalLattices.pair`), and let
`p + c` be `p` with its jumps raised by `c`. Then `h w - β (w + ρ, ζ)` is at most
`∑ (h (y v) - β (y v + R v, θ)) + (ρ² - ‖w‖²) log Q + 40 ρ² (k + 1)²`. -/
theorem height_fibre_harderNarasimhanFiltration_sub_pair_le {T}
    (primes : (divisor (Q : 𝓞 K)).support ⊆ T)
    {θ ζ : _ → A.M.Filtration}
    (values : ∀ 𝔭 e, homogeneousEvalMatrix t Q e ∈ (A.lattices 𝔭).reesHom (Γ e) (θ 𝔭) (ζ 𝔭)) :
    A.height w - A.lattices.pair T w⁺ ζ ≤ ∑ v, (A.height (y v) - A.lattices.pair T (y⁺ v) θ) +
      Real.log Q * (ρ ^ 2 - ‖w‖ ^ 2) + 40 * ρ ^ 2 * (k + 1) ^ 2 := by
  -- The monomials have the log size `σ` on discs of radius one about the marked points.
  have one_le : (1 : ℝ) ≤ k + 1 := by simp
  let σ := (2 * ρ - 1) * (k + 1)
  let E := 2 * ∑ v, R v
  have basis (E) : coeffMatrix E (monomials (A := 𝓞 K) E) = 1 := by simpa using! substMatrix_one
  have discs (v) : ∃ g, IsSmallOnDisc (monomials E) (negMarkedPoints K k v) 1
      (fun _ => σ + (R v - 1 / 2) * Real.log (1 : ℝ≥0)) g := by
    simpa [σ, E] using exists_isSmallOnDisc_negMarkedPoints E v
  -- About `x = t / Q` expand by `ε` on the disc of radius `Q`. The coefficient `j` of a section
  -- that vanishes to the order `j` is divisible by `Q ^ j`, so the log capacity is `2 log Q`.
  let x : OnePoint K := .some (t / Q)
  let ε : (𝓞 K)[X,Y] →ₐ[𝓞 K] _ := MvPolynomial.aeval ![C t + X, C (Q : 𝓞 K)]
  have centre : IsSmallOnDisc (monomials E) x Q (fun _ => σ + (ρ - 1 / 2) * (2 * .log Q))
      fun i => ε (monomials E i) := by
    convert isSmallOnDisc_monomials_div far.pos
      (far.le.trans (le_mul_of_one_le_left Q.cast_nonneg one_le)) E using 2
    simp only [σ, E, Nat.cast_mul, Nat.cast_two]
    ring
  have divisible (e j) (he : e + 1 + j = E) (𝔭) (_ : 𝔭 ∈ T) :
      formRows (fun _ : Unit => coeff j ∘ₗ ε.toLinearMap) E ∈ (A.lattices 𝔭).reesHom
        ((Γ _).map (mulMatrix (localParameter x ^ j) (e + 1) E)) (θ 𝔭)
        ((ζ 𝔭).shift (-(j * divisor (Q : 𝓞 K) 𝔭))) :=
    (A.lattices 𝔭).coeff_mem_reesHom far.isCoprime (mod_cast far.pos.ne') he (values 𝔭 _)
  have orders : ∑ 𝔭 ∈ T, 𝔭.normalizedLogNorm * divisor (Q : 𝓞 K) 𝔭 = Real.log Q :=
    (normalizedLogAbsNorm_eq_sum_of_subset primes).symm.trans (normalizedLogAbsNorm_natCast Q)
  -- Apply the capacity bound for the levels `R v`. The radius one at the marked points gains
  -- nothing, the log capacity `2 log Q` has one half from the radius `Q` and one from the primes,
  -- and the `E = 2 ρ` monomials cost `σ` each.
  have capacity : A.height w - A.lattices.pair T w⁺ ζ ≤
      ∑ v, (A.height (y v) - A.lattices.pair T (y⁺ v) θ) -
      Real.log Q * (‖w‖ ^ 2 - ρ ^ 2) + 2 * ρ * σ + 2 * ρ * (3 + Real.log (2 * ρ)) := by
    have law := A.capacity_bound isSection_monomials (card := by simp) (A := 1)
      (right := by simp [basis]) jumps stepsIn (le := fun _ => le_rfl) (hE := two_mul _)
      (nodes := discs) far.notMem_range_negMarkedPoints (s := T) (d := (divisor (Q : 𝓞 K) ·))
      (capacity := by simp [orders, two_mul]) (small := centre)
      (maps := by simpa only [Sub.map_one] using! divisible)
    simpa [E, -Fintype.sum_option, -Nat.cast_sum] using law
  -- For the error use `log x ≤ x`, then `ρ ≤ ρ ^ 2` and `1 ≤ k + 1`.
  have error : 2 * ρ * σ + 2 * ρ * (3 + Real.log (2 * ρ)) ≤ 40 * ρ ^ 2 * (k + 1) ^ 2 := by
    grw [Real.log_le_self (by positivity), ← le_self_pow₀ one_le two_ne_zero]
    nlinarith [(mod_cast Nat.le_self_pow two_ne_zero _ : ρ ≤ ρ ^ 2), (by positivity : 0 ≤ ρ)]
  linear_combination capacity + error

variable (dvd : ∃ m : ℕ, a ∣ Q ^ m)
include dvd

omit stepsIn in
/-- **The lattice of the values at a prime.** Let `t`, `Q` be coprime with `2 house t ≤ Q`. Put
filtrations `y v` with integer jumps in `[-R v, R v]` at
`v = ∞, -1, …, -k`, let `w` be the fibre at `t / Q` of their Harder–Narasimhan filtration, and
`ρ = ∑ R v`; `p + c` is `p` with its jumps raised by `c`. Let `a` divide a power of `Q` and put
`u v = a Q, t + Q, …, t + k Q`. Let `β ζ` be the pairing at `𝔭` of `w + ρ` with `ζ`: the sum over
the steps `S` of `w + ρ` at the levels `1, 2, …` of the length of `S ∩ Λ` relative to `S ∩ o`, for
the Rees lattice
`Λ = ∑ π ^ (-c) (ζ_c ∩ o)` of `ζ`. Sections with coefficients in the Rees lattice of
`ord a • (y ∞ - R ∞)` have their values at `(t : Q)` in that of some `ζ` with
`β ζ ≤ ∑ β (ord (u v) • (y v - R v)) + 4 ρ² ord (k !)`, for the orders at `𝔭`. -/
theorem exists_mem_reesHom_and_pair_le (𝔭 : HeightOneSpectrum (𝓞 K)) :
    letI β := (A.lattices 𝔭).pairing.pair w⁺
    ∃ ζ, (∀ n, homogeneousEvalMatrix t Q n ∈
        (A.lattices 𝔭).reesHom (Γ n) (divisor a 𝔭 • y⁻ none) ζ) ∧
      β ζ ≤ ∑ v, β (divisor (u v) 𝔭 • y⁻ v) + divisor k.factorial 𝔭 * (4 * ρ ^ 2) := by
  -- Take for `ζ` the filtration `z v = e (u v) • (y v - R v)` of the nearest marked point, where
  -- the order is largest. The others are at most the orders of the elements of `(u v, u near)`.
  set β := (A.lattices 𝔭).pairing.pair w⁺
  let e (c : 𝓞 K) := divisor c 𝔭
  let z (v) := e (u v) • y⁻ v
  have order : e (a * Q : ℕ) = e a + e Q := by
    simp [e, divisor_mul, (far.pos_of_dvd dvd).ne', far.pos.ne']
  obtain ⟨near, nearest⟩ := Finite.exists_max fun v : Option (Fin k) => e (u v)
  have below (v) {c} (ne : c ≠ 0) (mem : c ∈ Ideal.span {u v, u near}) : e (u v) ≤ e c :=
    (min_eq_left (nearest v)).ge.trans (min_divisor_le_of_mem_span ne mem)
  refine ⟨z near, fun n => ?values, ?bound⟩
  case values =>
    -- Taylor's formula adds to `α` the order of the local parameter `ℓ`.
    let ℓ (v) := (localParameter (negMarkedPoints (𝓞 K) k v)).aeval ![t, Q]
    have jets : Γ n ≤ (jetFiltration _ n (y near)).step (R near) := iInf_le _ near
    rw [← map_negMarkedPoints (algebraMap (𝓞 K) K) near] at jets
    have taylor (α : ℝ≥0) : homogeneousEvalMatrix t Q n ∈
        (A.lattices 𝔭).reesHom (Γ n) (α • y⁻ near) ((α + e (ℓ near)) • y⁻ near) :=
      (A.lattices 𝔭).homogeneousEvalMatrix_mem_reesHom jets t Q α
    obtain _ | j := near
    · -- At `∞` take `α = e a`.
      have param : ℓ none = Q := by simp [ℓ, localParameter, negMarkedPoints_apply]
      simpa only [param, ← order] using! taylor (e a)
    -- At a finite point take `α = 0`. Here `a` is a unit, as `a Q` is prime to `u j`.
    have param : ℓ (some j) = u (some j) := by
      simp [ℓ, localParameter, negMarkedPoints_apply, -neg_add_rev]
    have unit : divisor a 𝔭 = 0 := nonpos_iff_eq_zero.1 <| calc e a
      _ ≤ e (a * Q : ℕ) := le_self_add.trans order.ge
      _ ≤ e 1 := below none one_ne_zero ((far.span_eq_top dvd _).ge trivial)
      _ = 0 := by simp [e]
    simpa only [param, unit, zero_add, zero_smul] using taylor 0
  -- For the other points `u v` has at most the order of `k !`, so their terms are small: a pairing
  -- is at most the product of the norms, and the translations at most double the jump bounds.
  have short {q : A.M.Filtration} {n : ℕ} {c : ℝ} (hq : q.HasIntegerJumps n) (hc : |c| ≤ n) :
      ‖q.shift c‖ ≤ 2 * n := by
    grw [← coneAdd_const, CatZeroCone.norm_coneAdd_le, norm_const,
      hq.isBounded.norm_le n.cast_nonneg, hc]
    simp [two_mul]
  have others (v) (mem : v ∈ univ.erase near) : -β (z v) ≤ e k.factorial * (2 * R v) * (2 * ρ) := by
    have le : e (u v) ≤ e k.factorial :=
      below v (mod_cast k.factorial_ne_zero) (far.factorial_mem_span dvd (ne_of_mem_erase mem))
    have source : ‖w⁺‖ ≤ 2 * ρ :=
      short (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps _) (Nat.abs_cast _).le
    calc -β (z v) ≤ e (u v) * ‖y⁻ v‖ * ‖w⁺‖ := by
          grw [neg_le_abs, BusemannPairing.abs_pair_le, one_mul, CatZeroCone.norm_smul]
      _ ≤ _ := by
          grw [short (jumps v) (by simp), le, source] <;> exact norm_nonneg w⁺
  calc β (z near) = ∑ v, β (z v) + ∑ v ∈ univ.erase near, -β (z v) := by simp
    _ ≤ ∑ v, β (z v) + ∑ v, e k.factorial * (2 * R v) * (2 * ρ) := by
        grw [sum_le_sum others, erase_subset]
    _ = _ := by
        rw [← sum_mul, ← mul_sum, ← mul_sum, ← Nat.cast_sum]
        ring

omit stepsIn in
/-- **Translating the jumps lowers the pairings by at least about `ρ² log Q`.** Let `t`, `Q` be
coprime with `2 house t ≤ Q`. Put filtrations `y v` with integer jumps in `[-R v, R v]` at
`v = ∞, -1, …, -k`, let `w` be the fibre at `t / Q` of their
Harder–Narasimhan filtration, and `ρ = ∑ R v`; `p + c` is `p` with its jumps raised by `c`. Let `a`
divide a power of `Q`, put `u v = a Q, t + Q, …, t + k Q`, and let `b_c` be the pairing at the
primes of `c` (`AdelicModel.pairing`). Then
`∑ (b_(u v) (w + ρ, y v - R v) - b_a (y v + R v, y ∞ - R ∞)) + ρ² log Q` is at most
`∑ (b_(u v) (w, y v) - b_a (y v, y ∞)) + 3 ρ² (k + 1)`. This cancels the term `ρ² log Q` of
`height_fibre_harderNarasimhanFiltration_sub_pair_le`. -/
theorem sum_pair_shift_le :
    ∑ v, (b[u v] w⁺ (y⁻ v) - b[a] (y⁺ v) (y⁻ none)) + Real.log Q * ρ ^ 2 ≤
      ∑ v, (b[u v] w (y v) - b[a] (y v) (y none)) + 3 * ρ ^ 2 * (k + 1) := by
  -- The translations lower `b_c (w, y v)` by `g v` times the mean log norm `ν c`.
  let ν (c : 𝓞 K) := normalizedLogAbsNorm (c : K)
  let g (v) := R v * mean w + ρ * (R v - mean (y v))
  have targets (v) : b[u v] w⁺ (y⁻ v) = b[u v] w (y v) - ν (u v) * g v := by
    simp [ν, g, shift_left, shift_right, mean_shift]
    ring
  -- They lower the sum of the `b_a` by `g ∞ log a`, and `∑ g v = ρ²`, as the means of the `y v` add
  -- up to that of `w`. So only the errors of the weights `ν (u v) ≈ c v = log (a Q), log Q, …` are
  -- left.
  let c (v : Option (Fin k)) := v.elim (Real.log a) (fun _ => 0) + Real.log Q
  have sources : ∑ v, b[a] (y⁺ v) (y⁻ none) =
      ∑ v, b[a] (y v) (y none) + Real.log Q * ρ ^ 2 - ∑ v, c v * g v := by
    simp [c, g, shift_left, shift_right, mean_shift,
      mean_fibre_harderNarasimhanFiltration jumps, add_mul, sum_add_distrib, ← sum_mul, ← mul_sum]
    ring
  have near : ∀ v, |c v - ν (u v)| ≤ k + 1
    | none =>
      by simp [c, ν, normalizedLogAbsNorm_mul, (far.pos_of_dvd dvd).ne', far.pos.ne', add_nonneg]
    | some j => by
      obtain ⟨lower, upper⟩ := far.normalizedLogAbsNorm_mem_Icc j
      simp only [c, ν, Option.elim_some, abs_le]
      constructor <;> linarith [k.cast_nonneg (α := ℝ)]
  -- Each error is at most `k + 1`, and it is multiplied by at most `3 ρ R v`.
  have small (v) : |g v| ≤ 3 * ρ * R v := by
    grw [abs_add_le, abs_mul, abs_mul, abs_sub, Nat.abs_cast, Nat.abs_cast,
      (hasIntegerJumps_fibre_harderNarasimhanFiltration jumps _).isBounded.abs_mean_le,
      (jumps v).isBounded.abs_mean_le, A.M.val_top_unit]
    exact le_of_eq (by ring)
  have error : ∑ v, (c v - ν (u v)) * g v ≤ ∑ v, (k + 1) * (3 * ρ * R v) :=
    sum_le_sum fun v _ => by grw [le_abs_self (_ * g v), abs_mul, near, small]
  simp only [sum_sub_distrib, targets, sources, sub_mul, ← mul_sum, ← Nat.cast_sum] at error ⊢
  linear_combination error

/-- **The pencil law at a fraction with a large denominator.** Put filtrations `y v` with definable
steps and integer jumps in `[-R v, R v]` at the points `v = ∞, -1, …, -k` of `ℙ¹`, and let
`ρ = ∑ R v`. Let `t`, `Q` be coprime with `2 house t ≤ Q`, and let `w` be the fibre at `t / Q` of
the Harder–Narasimhan filtration. Let `b_c (p, q)` be the pairing at the primes of `c`
(`AdelicModel.pairing`: the fall of the height `h` of `p` when the lattice there is moved along
`q`). Put `u v = a Q, t + Q, …, t + k Q` (`markedPointModulus`), where `a` divides a power of `Q`.
For `a = 1` the fraction is congruent to `v` modulo `u v`; in general `a` is a denominator already
allowed along `y ∞`. Then
`h w + log Q ‖w‖² ≤ ∑ (h (y v) - b_a (y v, y ∞)) + ∑ b_(u v) (w, y v) + 47 ρ² (k + 1)²`. -/
theorem height_fibre_harderNarasimhanFiltration_le :
    A.height w + Real.log Q * ‖w‖ ^ 2 ≤ ∑ v, (A.height (y v) - b[a] (y v) (y none)) +
      ∑ v, b[u v] w (y v) + 47 * ρ ^ 2 * (k + 1) ^ 2 := by
  -- Take the lattices `ζ 𝔭` at the set `T` of the primes of `a`, `Q` and the `u v`.
  classical
  set l : ℝ := k + 1
  let m : 𝓞 K := k.factorial
  let T := (divisor a).support ∪ (divisor Q).support ∪
    univ.biUnion fun v : Option (Fin k) => (divisor (u v)).support
  choose ζ values bound using exists_mem_reesHom_and_pair_le far jumps dvd
  have law : A.height w - A.lattices.pair T w⁺ ζ ≤ ∑ v, (A.height (y v) - b[a] (y⁺ v) (y⁻ none)) +
      Real.log Q * (ρ ^ 2 - ‖w‖ ^ 2) + 40 * ρ ^ 2 * l ^ 2 := by
    simpa only [A.pair_eq_of_subset (by grind : (divisor (a : 𝓞 K)).support ⊆ T)] using
      height_fibre_harderNarasimhanFiltration_sub_pair_le far jumps stepsIn (by grind) values
  -- Add up the local bounds. The orders of `m = k !` add up to at most `log k ! ≤ l ^ 2`.
  have terms (v) : b[u v] w⁺ (y⁻ v) = A.lattices.pair T w⁺ (divisor (u v) · • y⁻ v) :=
    A.pair_eq_of_subset (by grind) ..
  have weight : ∑ 𝔭 ∈ T, 𝔭.normalizedLogNorm * divisor m 𝔭 ≤ l ^ 2 := by
    refine (sum_normalizedLogNorm_mul_divisor_le T m).trans
      ((normalizedLogAbsNorm_natCast _).trans_le ?_)
    grw [Nat.factorial_le_pow, Nat.cast_pow, Real.log_pow, Real.log_le_self k.cast_nonneg, ← sq,
      show (k : ℝ) ≤ l by simp [l]]
  have targets := calc A.lattices.pair T w⁺ ζ
    _ ≤ ∑ v, b[u v] w⁺ (y⁻ v) + (∑ 𝔭 ∈ T, 𝔭.normalizedLogNorm * divisor m 𝔭) * (4 * ρ ^ 2) := by
        simpa only [terms, GlobalLattices.pair, Filtration.pow_unit, mul_add, mul_sum, sum_mul,
          sum_add_distrib, sum_comm (s := T), mul_assoc] using sum_le_sum fun 𝔭 (_ : 𝔭 ∈ T) =>
            mul_le_mul_of_nonneg_left (bound 𝔭) 𝔭.normalizedLogNorm_pos.le
    _ ≤ ∑ v, b[u v] w⁺ (y⁻ v) + l ^ 2 * (4 * ρ ^ 2) := by grw [weight]
  -- Undoing the translations cancels the term `ρ² log Q`.
  have gain := sum_pair_shift_le far jumps dvd
  simp only [sum_sub_distrib] at law gain ⊢
  linear_combination law + targets + gain +
    3 * ρ ^ 2 * le_self_pow₀ (by simp [l] : 1 ≤ l) two_ne_zero

end AdelicModel
