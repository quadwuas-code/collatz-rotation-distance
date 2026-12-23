import Lib.WittJet.Normalized
import Lib.WittJet.Pullback

/-!
# Weighted orders of vanishing at a tuple of Witt vectors

This file defines the order to which a polynomial in Witt coordinates vanishes at a point. The proof
of the Witt vanishing theorem uses it to show that a polynomial of low weight with high order at
many points of a line vanishes on the line (`New.WittVanishing.JetElimination.Line`).

Let `K` be a field, `p` a prime and `y` a tuple of Witt vectors over `K`. A jet polynomial
`F : JetRing K ι n` is a polynomial over `K` in the first `n` coordinates of Witt vectors `X l`.
Given real weights of these coordinates, `F` *vanishes to order at least* `θ` at `y` if every
monomial of `F(y + X)` has weight at least `θ`, where `+` is Witt addition (`vanishingOrderGE`). For
`p = 2` and the weights `(t, 2 t)` with `t > 0`, the polynomial `X₁` becomes `X₁ - y₀ X₀` at
`y = (y₀, 0)`. So its order there is `2 t` if `y₀ = 0`, but only `t` otherwise, because of the
carry.

The main result, `pullback_mem_vanishingOrderGE`, says that orders do not drop under the pull-back
`F ↦ F ∘ Φ` along a polynomial map `Φ` over `W(K)` (`pullback`), if all `j`-th coordinates, in
source and target, have the weight `p ^ j / p ^ (n - 1)` (`normalizedWeight`). The file also defines
the value at a tuple of `p`-adic integers (`padicEval`).
-/

open MvPolynomial
open WittVector (ofPadicInt)

noncomputable section

namespace MvPolynomial

variable {κ R : Type*} [CommRing R] {c : ℝ}

/-- If the weights of the variables are nonnegative, every monomial has weight at least zero. -/
theorem mem_weightGE_zero {w : κ → ℝ} (hw : 0 ≤ w) (f : MvPolynomial κ R) : f ∈ weightGE R w 0 :=
  mem_weightGE.2 fun _ _ ↦ Finset.sum_nonneg fun v _ ↦ nsmul_nonneg (hw v) _

/-- Let `𝒜` be a multiplicative family with `𝒜 0` the whole ring, so that each `𝒜 c` is an ideal.
Polynomials respect congruence modulo `𝒜 c`. -/
theorem eval₂_sub_eval₂_mem {A τ : Type*} [CommRing A] [SetLike τ A] [AddSubmonoidClass τ A]
    {𝒜 : ℝ → τ} [SetLike.GradedMonoid 𝒜] (top : ∀ a, a ∈ 𝒜 0) (φ : R →+* A)
    {x y : κ → A} (congruent : ∀ l, x l - y l ∈ 𝒜 c) (f) : eval₂ φ x f - eval₂ φ y f ∈ 𝒜 c := by
  -- Pass to the quotient by the ideal.
  let I : Ideal A :=
    ⟨.ofClass (𝒜 c), fun a _ mem ↦ by simpa using! SetLike.mul_mem_graded (top a) mem⟩
  refine (Ideal.Quotient.eq (I := I)).1 ?_
  rw [eval₂_comp_left, eval₂_comp_left]
  exact congr(eval₂ _ $(_root_.funext fun l ↦ Ideal.Quotient.eq.2 (congruent l)) f)

end MvPolynomial

namespace WittJet

variable {ι κ : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {n : ℕ}
  (y : ι → WittVector p K) (w : WittIndex ι n → ℝ) {θ θ' : ℝ}

/-- The jet polynomials `F` that vanish at `y` to order at least `θ`: every monomial of `F(y + X)`,
with `+` the addition of Witt vectors, has weight at least `θ` for the weights `w` of the
coordinates. For vectors of length one and weights one, the order is the usual multiplicity at
`y`. -/
def vanishingOrderGE (θ : ℝ) : Submodule K (JetRing K ι n) :=
  (weightGE K w θ).comap (translate n y).toLinearMap

/-- The order of a product is at least the sum of the orders. -/
instance : SetLike.GradedMonoid (vanishingOrderGE y w) where
  one_mem := by simpa [vanishingOrderGE] using SetLike.one_mem_graded _
  mul_mem θ θ' F G hF hG := by
    simpa [vanishingOrderGE] using SetLike.mul_mem_graded (A := weightGE K w) hF hG

variable {y w}

theorem mem_vanishingOrderGE {F} :
    F ∈ vanishingOrderGE y w θ ↔ translate n y F ∈ weightGE K w θ := Iff.rfl

theorem vanishingOrderGE_anti (h : θ ≤ θ') : vanishingOrderGE y w θ' ≤ vanishingOrderGE y w θ :=
  Submodule.comap_mono (weightLE_mono (M := ℝᵒᵈ) h)

/-- For the negated weights, the order at the origin is minus the degree. -/
theorem mem_vanishingOrderGE_origin_iff {w' : WittIndex ι n → ℝ} (neg : w' = -w) {F} :
    F ∈ vanishingOrderGE (0 : ι → WittVector p K) w' (-θ) ↔ F ∈ weightLE K w θ := by
  simp [neg, mem_vanishingOrderGE, mem_weightGE, mem_weightLE, Finsupp.weight_apply]

theorem mem_vanishingOrderGE_zero (hw : 0 ≤ w) {F} : F ∈ vanishingOrderGE y w 0 :=
  mem_weightGE_zero hw _

variable (y w) in
/-- A component of `X l - y l` vanishes at `y` to order at least the weight of its coordinate. -/
theorem coeff_sub_mem_vanishingOrderGE (v : WittIndex ι n) :
    (genericWittPoint p K n v.1 - (y v.1).map C).coeff v.2 ∈ vanishingOrderGE y w (w v) := by
  have eq : (genericWittPoint p K n v.1 - (y v.1).map C).coeff v.2 =
      translate n (-y) (X v : JetRing K ι n) := by
    simp [translate, pullback, sub_eq_neg_add]
  rw [mem_vanishingOrderGE, eq, translate_translate, add_neg_cancel, translate_zero]
  exact X_mem_weightGE v

/-- **Pull-back does not lower orders of vanishing.** Let `Φ` be a polynomial map over `W(K)`, and
give the `j`-th coordinates the weight `p ^ j / p ^ (n - 1)`. If `F` vanishes at `Φ(y)` to order at
least `θ`, then `F ∘ Φ` vanishes at `y` to order at least `θ`. -/
theorem pullback_mem_vanishingOrderGE {Φ : κ → MvPolynomial ι (WittVector p K)} {F : JetRing K _ n}
    (hF : F ∈ vanishingOrderGE (fun c ↦ (Φ c).eval y) (normalizedWeight p 1) θ) :
    pullback n Φ F ∈ vanishingOrderGE y (normalizedWeight p 1) θ := by
  -- The map `Ψ = Φ(y + X) - Φ(y)` has no constant terms: it has order `t` if the variables have the
  -- weight `t`.
  let t : ℝ := 1 / p ^ (n - 1)
  let Ψ (c) := eval₂ C (fun l ↦ C (y l) + X l) (Φ c) - C ((Φ c).eval y)
  have order (c) : Ψ c ∈ weightGE _ (fun _ ↦ t) t := by
    unfold Ψ
    rw [eval₂_comp]
    exact eval₂_sub_eval₂_mem (mem_weightGE_zero fun _ ↦ by positivity) _
      (fun l ↦ by simpa using X_mem_weightGE l) _
  -- The expansion at `y` is the pull-back along `Ψ` of the expansion at `Φ(y)`: both are
  -- `F(Φ(y + X))`.
  have expansion : translate n y (pullback n Φ F) =
      pullback n Ψ (translate n (fun c ↦ (Φ c).eval y) F) := by
    rw [translate_eq_eval, eval_pullback, pullback, eval_translate]
    simp [Ψ, valueAt, ← eval₂_assoc]
  rw [mem_vanishingOrderGE, expansion]
  exact pullback_mem_weightGE order hF

variable (K n) in
/-- The value of a jet polynomial at a tuple `z` of `p`-adic integers: substitute the Witt
coordinates of the images of the `z l` under `ℤ_p = W(𝔽_p) → W(K)`. This is how jet polynomials are
evaluated at points over a number field, which become `p`-adic points at an unramified prime of
degree one where they are integral. -/
def padicEval [CharP K p] (z : ι → ℤ_[p]) : JetRing K ι n →ₐ[K] K := eval K n (ofPadicInt p K ∘ z)

end WittJet
