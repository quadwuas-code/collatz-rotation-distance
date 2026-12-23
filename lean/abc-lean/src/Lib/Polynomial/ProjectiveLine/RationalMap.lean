import Lib.Polynomial.ProjectiveLine.JetMatrix

/-!
# Rational self-maps of the projective line

This file describes how a rational map `φ : ℙ¹ → ℙ¹` over a field `K` pulls back sections of line
bundles. The map is given by two binary forms of the same degree without a common zero on `K ∪ {∞}`
(`RationalMap`). A section of `O(e - 1)` is a form of degree `e - 1`, and its pull-back is the
substitution of this pair (`substitutionMatrix`). The fibre over `b`, with its multiplicities, is
the set of zeros of the pull-back of the local parameter at `b` (`multiplicity`).

By homogeneity, the value of a pull-back at `s` is a nonzero multiple of the value at
`φ s` (`jetRow_zero_mul_substitutionMatrix`). The structure `HasFibres` lists points of finitely
many finite fibres, with lower bounds for their multiplicities that add up to the degree in each
fibre. The examples are quotients of polynomials, the maps `u ↦ u ^ k`, among them powers of
Frobenius, and Möbius maps. The file is used to pull back bundles on `ℙ¹` in
`New.Foundations.Sections` and `New.ModP`.
-/

open Polynomial OnePoint
open MvPolynomial (bind₁ isHomogeneous_X_pow isHomogeneous_C_mul_X)

namespace ParabolicBundle

variable {K : Type} [Field K]

variable (K) in
/-- A rational map `ℙ¹ → ℙ¹`, given by two binary forms of the same positive degree that have no
common zero on `ℙ¹(K)`. -/
structure RationalMap where
  /-- The degree of the two forms. It is the degree of the map if they are coprime. -/
  degree : ℕ
  degree_pos : 0 < degree
  /-- The numerator `coord 0` and the denominator `coord 1`. -/
  coord : Fin 2 → K[X,Y]
  isHomogeneous (i) : (coord i).IsHomogeneous degree
  /-- The two forms have no common zero. -/
  valueAt_ne_zero (s) : valueAt s (coord 0) ≠ 0 ∨ valueAt s (coord 1) ≠ 0

namespace RationalMap

variable (φ : RationalMap K)

open Classical in
/-- The map of points: `s` goes to `(num(s) : den(s))`. -/
noncomputable def toFun (s : OnePoint K) : OnePoint K :=
  if valueAt s (φ.coord 1) = 0 then ∞ else ↑(valueAt s (φ.coord 0) / valueAt s (φ.coord 1))

noncomputable instance : CoeFun (RationalMap K) fun _ => OnePoint K → OnePoint K := ⟨toFun⟩

/-- The matrix of the pull-back along `φ`, from sections of `O(e - 1)` to sections of
`O(degree * (e - 1))`. It substitutes the numerator and the denominator in a binary form. -/
noncomputable def substitutionMatrix (e : ℕ) : Matrix (Fin (φ.degree * (e - 1) + 1)) (Fin e) K :=
  formMatrix (bind₁ φ.coord).toLinearMap e _

/-- The multiplicity of `s` in the fibre over `b`: the order of vanishing at `s` of the pull-back of
the local parameter at `b`. It is `0` if `φ s ≠ b`. -/
noncomputable def multiplicity (s b : OnePoint K) : ℕ∞ :=
  emultiplicity X (localExpansion s (bind₁ φ.coord (localParameter b)))

/-- The pull-back of a section of `O(e - 1)` is a section of `O(degree * (e - 1))`. -/
theorem isSection_bind₁ {e : ℕ} (F : K[X,Y]) (hF : IsSection e F) :
    IsSection (φ.degree * (e - 1) + 1) (bind₁ φ.coord F) := by
  obtain ⟨n, rfl, hF⟩ := hF
  exact ⟨_, rfl, hF.aeval _ φ.isHomogeneous⟩

variable {φ} {m : ℕ} {s b : OnePoint K}

/-! ### Values and multiplicities -/

variable (φ s) in
/-- There is `c ≠ 0` such that the value at `s` of the pull-back of any form of degree `n` is
`c ^ n` times its value at `φ s`. -/
theorem exists_valueAt_bind₁ : ∃ c ≠ (0 : K), ∀ {n} {F : K[X,Y]}, F.IsHomogeneous n →
    valueAt s (bind₁ φ.coord F) = c ^ n * valueAt (φ s) F := by
  -- The values of the two forms at `s` are proportional to the coordinates `v` of `φ s`.
  let v : Fin 2 → K := (frame (φ s) · 1)
  obtain ⟨c, ne, proportional⟩ : ∃ c ≠ (0 : K), (fun i => valueAt s (φ.coord i)) = c • v := by
    obtain pole | finite := eq_or_ne (valueAt s (φ.coord 1)) 0
    · use valueAt s (φ.coord 0)
      simpa [v, toFun, pole, val_frame, funext_iff] using φ.valueAt_ne_zero s
    · use valueAt s (φ.coord 1), finite
      simp [v, toFun, finite, val_frame, funext_iff, mul_div_cancel₀]
  refine ⟨c, ne, fun {n F} hF => ?_⟩
  calc valueAt s (bind₁ φ.coord F) = F.aeval (c • v) := by
        rw [bind₁, MvPolynomial.comp_aeval_apply, proportional]
    _ = c ^ n * valueAt (φ s) F := hF.aeval_smul_eq_pow_mul ..

theorem le_multiplicity_iff :
    m ≤ φ.multiplicity s b ↔ X ^ m ∣ localExpansion s (bind₁ φ.coord (localParameter b)) :=
  pow_dvd_iff_le_emultiplicity.symm

theorem apply_eq_iff_one_le_multiplicity : φ s = b ↔ 1 ≤ φ.multiplicity s b := by
  -- The local parameter at `b`, a linear form, vanishes at `b` only. So its pull-back vanishes
  -- at `s` exactly when `φ s = b`.
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  rw [← Nat.cast_one, le_multiplicity_iff, pow_one, X_dvd_iff, coeff_zero_localExpansion,
    value (isHomogeneous_localParameter b)]
  simp [ne]

theorem apply_eq_of_le_multiplicity (hm : m ≠ 0) (le : m ≤ φ.multiplicity s b) : φ s = b :=
  apply_eq_iff_one_le_multiplicity.2 (le.trans' (mod_cast hm.pos))

variable (φ)

open Classical in
/-- A description of the fibres of the map `φ` over finitely many points `ν v`. These fibres are
finite. Each point `ν' w` has multiplicity at least `m w` in the fibre over `ν (j w)`, and for each
`v` the `m w` with `j w = v` add up to the degree. If `K` is infinite and the `ν' w` are distinct, a
count of zeros (not done here) shows that they include all points of these fibres, and that the
`m w` are their exact multiplicities. -/
structure HasFibres {ι κ : Type} [Fintype κ] (ν' : κ → OnePoint K) (ν : ι → OnePoint K)
    (j : κ → ι) (m : κ → ℕ) : Prop where
  /-- Only finitely many points lie over the `ν v`. -/
  eventually_notMem : ∀ᶠ s in Filter.cofinite, φ s ∉ Set.range ν
  /-- The point `ν' w` has multiplicity at least `m w` in the fibre over `ν (j w)`. -/
  le_multiplicity (w) : m w ≤ φ.multiplicity (ν' w) (ν (j w))
  /-- For each `v`, the `m w` with `j w = v` add up to the degree. -/
  sum_fibre (v) : ∑ w with j w = v, m w = φ.degree

variable {φ} in
/-- Pulling back weights `r v` multiplies their sum by the degree. -/
theorem HasFibres.sum_eq {ι κ : Type} [Fintype ι] [Fintype κ] {ν' ν m} {j : κ → ι}
    (cover : φ.HasFibres ν' ν j m) (r : ι → ℝ) :
    ∑ w, m w * r (j w) = φ.degree * ∑ v, r v := by
  classical
  calc _ = ∑ v, (∑ w with j w = v, m w : ℕ) * r v := by
        simp [Finset.sum_mul, Finset.sum_filter, Finset.sum_comm (γ := ι)]
    _ = _ := by simp only [cover.sum_fibre, Finset.mul_sum]

variable {ι : Type} [Fintype ι] {ν' ν : ι → OnePoint K}

variable {φ} in
/-- Let `φ` be injective, and let the multiplicity of each `ν' v` over `ν v` be at least the degree.
Then `HasFibres` holds with the one listed point `ν' v` over each `ν v`: these fibres are finite,
and the degree is a lower bound for the multiplicity. -/
theorem hasFibres_of_injective (injective : Function.Injective φ)
    (ramified : ∀ v, φ.degree ≤ φ.multiplicity (ν' v) (ν v)) :
    φ.HasFibres ν' ν id fun _ => φ.degree where
  eventually_notMem :=
    injective.tendsto_cofinite.eventually (Set.finite_range ν).eventually_cofinite_notMem
  le_multiplicity := ramified
  sum_fibre v := Finset.sum_eq_single_of_mem v (by simp) (by simp)

/-- The value at `s` of the pull-back of a section is its value at `φ s`, up to a nonzero factor;
this is `exists_valueAt_bind₁` in terms of matrices. -/
theorem jetRow_zero_mul_substitutionMatrix (s : OnePoint K) (e : ℕ) :
    ∃ c ≠ (0 : K), jetRow s (φ.degree * (e - 1) + 1) 0 * φ.substitutionMatrix e =
      c • jetRow (φ s) e 0 := by
  obtain ⟨c, ne, value⟩ := φ.exists_valueAt_bind₁ s
  use c ^ (e - 1), pow_ne_zero _ ne
  refine (formRows_mul_formMatrix _ φ.isSection_bind₁).trans (Matrix.ext fun _ i => ?_)
  -- The entry `i` is the value of the pull-back of a monomial, a form of degree `e - 1`.
  obtain ⟨n, rfl, form⟩ := isSection_monomials (A := K) i
  simp [jetRow, formRows, jetAt_frame, value form]

/-! ### Examples -/

/-- **Quotients of polynomials.** Let `N` and `D` have no common root, and let `deg D + m ≤ deg N`
with `m ≥ 1`. Then `N / D` is a rational map, given by forms of degree `deg N`, that fixes `∞` with
multiplicity at least `m`. It takes a finite `c` to a finite `b` if and only if `N(c) = b D(c)`, and
the multiplicity of `c` over `b` is its order as a root of `N - b D`. -/
theorem exists_of_eval_ne_zero {N D : K[X]} (values : ∀ c, N.eval c ≠ 0 ∨ D.eval c ≠ 0)
    (pos : 0 < m) (le : D.natDegree + m ≤ N.natDegree) :
    ∃ φ : RationalMap K, φ.degree = N.natDegree ∧ m ≤ φ.multiplicity ∞ ∞ ∧
      (∀ c b : K, φ c = b ↔ N.eval c = b * D.eval c) ∧
      ∀ (c b : K) (k : ℕ), k ≤ φ.multiplicity c b ↔ (X - C c) ^ k ∣ N - b • D := by
  -- Homogenize `N` and `D` to the degree `n` of `N`. At finite points the expansions are Taylor's,
  -- and at `∞` the coefficients are reversed.
  set n := N.natDegree
  let G := ![N.homogenize n, D.homogenize n]
  have finite {P : K[X]} (le : P.natDegree ≤ n) (c : K) :
      localExpansion (.some c) (P.homogenize n) = P.comp (X + C c) := by
    rw [localExpansion_coe, aeval_homogenize_of_eq_one le _ rfl]
    rfl
  have infinite (P : K[X]) {j} (le : j ≤ n) :
      (localExpansion ∞ (P.homogenize n)).coeff j = P.coeff (n - j) := by
    rw [homogenize, ← Finset.Nat.sum_antidiagonal_swap,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [MvPolynomial.monomial_eq, Finsupp.prod_fintype, coeff_X_pow, le]
  have D_le : D.natDegree ≤ n := le_of_add_le_left le
  -- So the two forms have no common zero.
  have apart : ∀ s, valueAt s (N.homogenize n) ≠ 0 ∨ valueAt s (D.homogenize n) ≠ 0
    | ∞ => .inl <| by
      rw [← coeff_zero_localExpansion, infinite N n.zero_le]
      exact leadingCoeff_ne_zero.2 (ne_zero_of_natDegree_gt (n := 0) (by omega))
    | .some c => by
      simpa only [← coeff_zero_localExpansion, finite le_rfl, finite D_le, ← taylor_apply,
        taylor_coeff_zero] using values c
  let φ : RationalMap K :=
    { degree := n
      degree_pos := by omega
      coord := G
      isHomogeneous := Fin.forall_fin_two.2 ⟨isHomogeneous_homogenize N, isHomogeneous_homogenize D⟩
      valueAt_ne_zero := apart }
  -- The local parameter `Y` at `∞` pulls back to the form of `D`, and `X - b Y` to that of
  -- `N - b D`.
  have pole : bind₁ G (localParameter ∞) = D.homogenize n := by
    simp [localParameter, G]
  have fibre (b : K) : bind₁ G (localParameter b) = (N - b • D).homogenize n := by
    simp [localParameter, G, MvPolynomial.C_mul']
  have order (c b : K) (k : ℕ) : k ≤ φ.multiplicity c b ↔ (X - C c) ^ k ∣ N - b • D := by
    rw [le_multiplicity_iff, fibre, finite (by compute_degree; omega), X_sub_C_pow_dvd_iff]
  refine ⟨φ, rfl, le_multiplicity_iff.2 (X_pow_dvd_iff.2 fun j lt => ?_), fun c b => ?_, order⟩
  · rw [pole, infinite D (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]
  · simpa [apply_eq_iff_one_le_multiplicity, dvd_iff_isRoot, sub_eq_zero] using order c b 1

variable (K) in
/-- The map `u ↦ u ^ k`, for `k ≥ 1`. -/
@[simps degree] noncomputable def pow (k : ℕ) [NeZero k] : RationalMap K where
  degree := k
  degree_pos := NeZero.pos k
  coord i := .X i ^ k
  isHomogeneous _ := isHomogeneous_X_pow ..
  valueAt_ne_zero s := by cases s <;> simp

theorem pow_apply (k : ℕ) [NeZero k] (s : OnePoint K) : pow K k s = s.map (· ^ k) := by
  cases s <;> simp [toFun, pow, NeZero.ne k]

/-- In exponential characteristic `p`, the map `u ↦ u ^ p ^ f` has multiplicity at least `p ^ f` at
every point `s`, over its image `b`. -/
theorem le_multiplicity_pow_char {p f : ℕ} [ExpChar K p] [NeZero p] (root : s.map (· ^ p ^ f) = b) :
    (p ^ f : ℕ) ≤ (pow K (p ^ f)).multiplicity s b := by
  rw [← root, le_multiplicity_iff]
  cases s <;> simp [localParameter, pow, add_pow_expChar_pow]

/-- In exponential characteristic `p`, if `u ↦ u ^ p ^ f` sends each `ν' v` to `ν v`, then
`HasFibres` holds with the one listed point `ν' v` over each `ν v`, of multiplicity at least
`p ^ f`. -/
theorem hasFibres_pow_char {p f : ℕ} [ExpChar K p] [NeZero p]
    (hν : ∀ v, (ν' v).map (· ^ p ^ f) = ν v) :
    (pow K (p ^ f)).HasFibres ν' ν id fun _ => p ^ f := by
  have injective : Function.Injective (pow K (p ^ f)) := by
    rw [_root_.funext (pow_apply _)]
    exact Option.map_injective (iterateFrobenius_inj K p f)
  exact hasFibres_of_injective injective fun v => le_multiplicity_pow_char (hν v)

variable (γ : GL (Fin 2) K)

/-- The Möbius map `u ↦ (a u + b) / (c u + d)` of an invertible matrix with rows `(a, b)` and
`(c, d)`. -/
@[simps degree] noncomputable def mobius : RationalMap K where
  degree := 1
  degree_pos := one_pos
  coord i := .C (γ i 0) * .X 0 + .C (γ i 1) * .X 1
  isHomogeneous := by simp [isHomogeneous_C_mul_X, MvPolynomial.IsHomogeneous.add]
  valueAt_ne_zero s := by
    -- A common zero of the two forms would be a nonzero vector in the kernel.
    have det := Matrix.det_fin_two γ.1 ▸ γ.det_ne_zero
    cases s <;> simp <;> grind

variable [DecidableEq K]

@[simp] theorem mobius_apply (s : OnePoint K) : mobius γ s = γ • s := by
  cases s <;> simp [toFun, mobius, smul_infty_eq_ite, smul_some_eq_ite]

/-- If a Möbius map sends each `ν' v` to `ν v`, then `HasFibres` holds with the one listed point
`ν' v` over each `ν v`, of multiplicity at least `1`. -/
theorem hasFibres_mobius (hν : ∀ v, γ • ν' v = ν v) : (mobius γ).HasFibres ν' ν id 1 :=
  hasFibres_of_injective (fun _ _ => by simp)
    fun v => apply_eq_iff_one_le_multiplicity.1 (by simp [hν])

end RationalMap

end ParabolicBundle
