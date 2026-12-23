import Lib.WittJet.Disc

/-!
# Integer powers to the first order on a disc of Witt vectors

This file linearises Laurent monomials in Witt vectors, for the short tangent theorem (step 9). Its
charts contain powers `U ^ j` of a unit `U`, with `j` of either sign, and it moves `U` to
`U (1 + α)`, where `α = ∑ aₖ Zₖ` is a linear form in variable Witt vectors `Zₖ`
(`New.Vojta.TangentVectors.Jet.Schwarz`). Main result (`exists_isLinearApprox_zpow`): over a
valued field of characteristic `p`, if `α` is small, then `(1 + α) ^ j = 1 + j α`
up to an error that is quadratic in `α`. Such approximations (`IsLinearApprox`) obey the rules of
calculus.

Let `v` be a real valuation of a `K`-algebra `S`, trivial on `K`. A Witt vector `y` has *size* at
most `c` in *depth* `n` if `v yᵢ ≤ exp (p ^ i c)` for all `i < n` (`WittSizeLE`). On the *disc*,
`Zₖ` has size at most `ℓ k`, and `polydiscNorm` is the Gauss norm of polynomials in the coordinates
of the `Zₖ`. In characteristic `p` the Gauss norm is the value at a generic point, with coordinates
in a valued field (`exists_eval_eq_polydiscNorm`). There `1 + α` is a unit if `|α₀| < 1`.
-/

open MvPolynomial WittJet WittVector SetLike

noncomputable section

namespace Valuation

variable {p : ℕ} [Fact p.Prime] {K S κ : Type} [CommRing K] [CommRing S] [Algebra K S] {n : ℕ}
  {v : Valuation S NNReal} [v.IsTrivialOn K] {ℓ : κ → ℝ} {c : ℝ}

/-! ### Approximation to the first order -/

variable (v K n) in
/-- A Witt vector `y` of size `c` changes to `y'`, with the differential `dy`, under a move of size
`τ ≤ 0`. Sizes are upper bounds on a logarithmic scale (`WittSizeLE`). For `c = 0` and a step
`h = exp τ` this reads `y = O(1)`, `dy = O(h)` and `y' = y + dy + O(h ^ 2)`. -/
structure IsLinearApprox (τ c : ℝ) (y dy y' : WittVector p S) : Prop where
  /-- The size of the vector. -/
  size : v.WittSizeLE K n c y
  /-- The differential is linear in the move. -/
  deriv : v.WittSizeLE K n (c + τ) dy
  /-- The error is quadratic in the move. -/
  error : v.WittSizeLE K n (c + τ + τ) (y' - y - dy)

namespace IsLinearApprox

open Finset

variable {τ c' : ℝ} {y dy y' z dz z' : WittVector p S}

theorem linear (hy : v.WittSizeLE K n c y) (hdy : v.WittSizeLE K n (c + τ) dy) :
    v.IsLinearApprox K n τ c y dy (y + dy) :=
  ⟨hy, hdy, by simpa using .zero⟩

theorem const (hy : v.WittSizeLE K n c y) : v.IsLinearApprox K n τ c y 0 y := by
  simpa using linear hy .zero

theorem add (hy : v.IsLinearApprox K n τ c y dy y') (hz : v.IsLinearApprox K n τ c z dz z') :
    v.IsLinearApprox K n τ c (y + z) (dy + dz) (y' + z') where
  size := hy.size.add hz.size
  deriv := hy.deriv.add hz.deriv
  error := by simpa only [add_sub_add_comm] using hy.error.add hz.error

theorem mono (hy : v.IsLinearApprox K n τ c y dy y') (le : c ≤ c') :
    v.IsLinearApprox K n τ c' y dy y' :=
  ⟨hy.size.mono le, hy.deriv.mono (by gcongr), hy.error.mono (by gcongr)⟩

variable (hτ : τ ≤ 0)
include hτ

theorem wittSizeLE_sub (hy : v.IsLinearApprox K n τ c y dy y') :
    v.WittSizeLE K n (c + τ) (y' - y) := by
  simpa using (hy.error.mono (add_le_of_nonpos_right hτ)).add hy.deriv

/-- **Leibniz's rule.** -/
theorem mul (hy : v.IsLinearApprox K n τ c y dy y') (hz : v.IsLinearApprox K n τ c' z dz z') :
    v.IsLinearApprox K n τ (c + c') (y * z) (dy * z + y * dz) (y' * z') := by
  have mul {a b : WittVector p S} {s t u} (ha : v.WittSizeLE K n s a) (hb : v.WittSizeLE K n t b)
      (eq : s + t = u := by ring) : v.WittSizeLE K n u (a * b) := eq ▸ ha.mul hb
  refine ⟨mul hy.size hz.size, .add (mul hy.deriv hz.size) (mul hy.size hz.deriv), ?_⟩
  rw [show y' * z' - y * z - (dy * z + y * dz) =
    (y' - y - dy) * z + y * (z' - z - dz) + (y' - y) * (z' - z) by ring]
  exact .add (.add (mul hy.error hz.size) (mul hy.size hz.error))
    (mul (hy.wittSizeLE_sub hτ) (hz.wittSizeLE_sub hτ))

/-- **Taylor's formula** of the first order. Let each `x l`, of size `c ≥ 0`, change to `x' l` with
the differential `dx l` under a move of size `τ ≤ 0` (`IsLinearApprox`). If `f` is a polynomial over
`W(K)` of degree at most `d`, then `f(x)` has size `d c` and changes to `f(x')`, with the
differential `∑ ∂f/∂xₗ(x) dxₗ`. -/
theorem taylor {σ : Type} [Fintype σ] (hc : 0 ≤ c) {x dx x' : σ → WittVector p S}
    (hx : ∀ l, v.IsLinearApprox K n τ c (x l) (dx l) (x' l)) {f : MvPolynomial σ (WittVector p K)}
    {d : ℕ} (hf : f.totalDegree ≤ d) : v.IsLinearApprox K n τ (d * c) (valueAt x f)
      (∑ l, valueAt x (pderiv l f) * dx l) (valueAt x' f) := by
  classical
  -- Let `𝒜 s` consist of the polynomials for which the formula holds with the size `s`.
  let 𝒜 (s : ℝ) : AddSubmonoid (MvPolynomial σ (WittVector p K)) :=
    { carrier := {f | v.IsLinearApprox K n τ s (valueAt x f)
        (∑ l, valueAt x (pderiv l f) * dx l) (valueAt x' f)}
      zero_mem' := by simpa using const .zero
      add_mem' hf hg := by simpa [add_mul, sum_add_distrib] using add hf hg }
  have C_mem (r) : C r ∈ 𝒜 0 := by simpa [𝒜] using const (.const r)
  have X_mem (l) : X l ∈ 𝒜 c := by simpa [𝒜, Pi.single_apply, apply_ite] using hx l
  -- By Leibniz's rule, sizes add under multiplication.
  have : GradedMonoid 𝒜 :=
    { one_mem := C_mem 1
      mul_mem _ _ _ _ hf hg := by
        simpa [𝒜, mul_add, sum_add_distrib, mul_sum, mul_comm, mul_left_comm, add_comm]
          using mul hτ hf hg }
  -- So a polynomial of degree at most `d` lies in `𝒜 (d c)`.
  have f_mem : f.eval₂ C X ∈ 𝒜 (d • c) := eval₂_mem_of_mem_weightLE 𝒜
    (fun _ _ le _ hf ↦ mono hf le) C_mem X_mem (mem_weightLE_of_totalDegree_le hc hf)
  rwa [eval₂_eta, nsmul_eq_mul] at f_mem

end IsLinearApprox

/-- **The power rule** at `1`, for integer exponents, over a valued field of characteristic `p`. If
`α` has size `τ < 0` (`WittSizeLE`), then `θ = 1 + α` is a unit with `|θ₀| = 1`, and `θ ^ j` is
`1 + j α` to the first order: if `y` moves to `y'` with the differential `dy`, then it moves to
`y' θ ^ j` with the differential `dy + j y α`. -/
theorem exists_isLinearApprox_zpow {T : Type} [Field T] [Algebra K T] [CharP T p]
    {v : Valuation T NNReal} [v.IsTrivialOn K] {α : WittVector p T} {τ : ℝ}
    (hα : v.WittSizeLE K (n + 1) τ α) (hτ : τ < 0) :
    ∃ θ : (WittVector p T)ˣ, θ = 1 + α ∧ v (θ.val.coeff 0) = 1 ∧
      ∀ (j : ℤ) {c y dy y'}, v.IsLinearApprox K (n + 1) τ c y dy y' →
        v.IsLinearApprox K (n + 1) τ c y (dy + y * j • α) (y' * (θ ^ j).val) := by
  -- As `|α₀| < 1`, we have `|θ₀| = 1`. So `θ` is a unit, and division by it costs nothing.
  have size : v.WittSizeLE K (n + 1) 0 (1 + α) := .add .one (hα.mono hτ.le)
  have small : v (α.coeff 0) < 1 :=
    (hα.coeff_zero_mem n.succ_pos).trans_lt (Real.exp_lt_one_iff.2 hτ)
  have norm : v ((1 + α).coeff 0) = 1 := by
    simpa [add_coeff_zero] using v.map_one_add_of_lt small
  obtain ⟨θ, eq⟩ := isUnit_of_coeff_zero_ne_zero (1 + α) fun zero ↦ by simp [zero] at norm
  rw [← eq] at size norm
  have inv_le : v.WittSizeLE K (n + 1) 0 θ⁻¹.val := by
    simpa [norm] using size.zpow (-1)
  -- Treat `θ` and `θ⁻¹ = 1 - α + θ⁻¹ α ^ 2`, then multiply by Leibniz's rule.
  have self : v.IsLinearApprox K (n + 1) τ 0 1 α θ := eq ▸ .linear .one (by simpa)
  have error_eq : θ⁻¹.val - 1 - -α = θ⁻¹.val * α * α := by
    linear_combination (1 - α) * (θ.inv_mul - θ⁻¹.val * eq)
  have inv : v.IsLinearApprox K (n + 1) τ 0 1 (-α) θ⁻¹.val :=
    { size := .one
      deriv := by simpa using IsIsobaricBelow.zero.sub hα
      error := error_eq ▸ (inv_le.mul hα).mul hα }
  refine ⟨θ, eq, norm, fun j c y dy y' hy ↦ ?_⟩
  induction j with
  | zero => simpa
  | succ j ih => simpa [zpow_add, add_mul, mul_add, add_assoc, mul_assoc] using ih.mul hτ.le self
  | pred j ih =>
    simpa [sub_eq_add_neg, zpow_add, add_mul, mul_add, add_assoc, mul_assoc] using ih.mul hτ.le inv

/-! ### Testing a disc at points -/

/-- **Maximum principle** over an extension `v'` of `v`. Let `F` have norm at most `exp c` on the
disc of radius `exp ρ` about `x` (`wittDiscNorm`). If each `Z l - x l` has size at most `ρ`,
then `F(Z)` has value at most `exp c`. -/
theorem eval_mem_ball_of_mem_ball_wittDiscNorm {T : Type} [CommRing T] [Algebra K T] [Algebra S T]
    [IsScalarTower K S T] {v' : Valuation T NNReal} [v'.IsTrivialOn K]
    (extends_eq : ∀ a, v' (algebraMap S T a) = v a) {x : κ → WittVector p S}
    {Z : κ → WittVector p T} {F : JetRing K κ n} {ρ : ℝ} (hF : F ∈ (v.wittDiscNorm x ρ).ball K c)
    (near : ∀ l, v'.WittSizeLE K n ρ (Z l - (x l).map (algebraMap S T))) :
    eval K _ Z F ∈ v'.ball K c := by
  simpa [eval_translate] using eval_mem_ball_of_mem_ball_polydiscNorm extends_eq near hF

variable (K p v) in
/-- In characteristic `p`, a real valuation that is trivial on `K` extends to the field of fractions
of the quotient by its support, which again has characteristic `p`. -/
theorem exists_extends_fractionRing [CharP S p] :
    let T := FractionRing (S ⧸ v.supp)
    ∃ (v' : Valuation T NNReal) (_ : v'.IsTrivialOn K) (_ : CharP T p),
      ∀ a, v' (algebraMap S T a) = v a := by
  intro T
  obtain ⟨v', comap_eq⟩ := exists_comap_eq_of_isFractionRing T (v.onQuot le_rfl) v.supp_quot_supp
  have extends_eq (a) : v' (algebraMap S T a) = v a :=
    DFunLike.congr_fun comap_eq (Ideal.Quotient.mk _ a)
  refine ⟨v', ⟨fun a ha ↦ ?_⟩, (CharP.charP_iff_prime_eq_zero Fact.out).2 ?_, extends_eq⟩
  · rw [IsScalarTower.algebraMap_apply K S, extends_eq, IsTrivialOn.eq_one a ha]
  · simp [← map_natCast (algebraMap S T)]

variable (K p v n ℓ) in
/-- **The generic point of a polydisc.** Let `v` be a valuation of the `K`-algebra `S` of
characteristic `p`, and take the polydisc where `Z j` has size `ℓ j` in depth `n`. Over some field
`T`, with a valuation `v'` that extends `v`, it has a point `Z` at which the value of each
polynomial `f` over `S` in the coordinates of `Z` is its Gauss norm. So a bound on the polydisc can
be tested at `Z`. -/
theorem exists_eval_eq_polydiscNorm [CharP S p] :
    ∃ (T : Type) (_ : Field T) (_ : Algebra K T) (_ : Algebra S T) (_ : IsScalarTower K S T)
      (_ : CharP T p) (v' : Valuation T NNReal) (_ : v'.IsTrivialOn K) (Z : κ → WittVector p T),
      (∀ a, v' (algebraMap S T a) = v a) ∧
      (∀ j, v'.WittSizeLE K n (ℓ j) (Z j)) ∧
      ∀ f, v' (eval S n Z f) = v.polydiscNorm p n ℓ f := by
  -- The Gauss norm extends to the field `T` of fractions of polynomials modulo those of norm zero.
  -- The map to `T` is the evaluation at a point `Z`, whose coordinates are the variables.
  let T := FractionRing (JetRing S κ n ⧸ (v.polydiscNorm p n ℓ).supp)
  obtain ⟨v', _, _, norm_eq⟩ := (v.polydiscNorm p n ℓ).exists_extends_fractionRing p K
  obtain ⟨Z, eval_eq⟩ := exists_eval_eq (p := p) (IsScalarTower.toAlgHom S (JetRing S κ n) T)
  have generic (f) : v' (eval S n Z f) = v.polydiscNorm p n ℓ f := eval_eq ▸ norm_eq f
  have size (l) : v'.WittSizeLE K n (ℓ l) (Z l) := fun j hj ↦ by
    simpa [mem_ball, coordWeight] using NNReal.coe_mono (generic (X ⟨l, j, hj⟩)).le
  exact ⟨T, _, _, _, inferInstance, ‹_›, v', ‹_›, Z, fun a ↦ by simpa using generic (C a), size,
    generic⟩

end Valuation
