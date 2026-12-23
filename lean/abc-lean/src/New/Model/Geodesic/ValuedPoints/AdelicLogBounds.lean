import New.Model.Geodesic.ValuedPoints.BaseChange

/-!
# Adelic log bounds of tensors

This file is Liouville's argument for tensors, for step 2: bounds at finitely many places give a
global bound. `𝓞 K` is the ring of integers of a number field, with the house `‖·‖` and the
trivial absolute value. The mass of a tensor or linear form is the sum of the houses of its
coefficients (`mass`). A pair `(a, x)` proposes the bound `F a ≤ exp x` for a functional
`F`; `+` is the Kronecker product. `ImagesInHull δ e (a, x) B` says that each image `S` of `a` under
0-1 matrices is dominated by at most `exp e` images `R j` of members `(b j, y j)` of `B`:
`|φ S| exp (-x) ≤ exp e * ‖φ‖ ^ δ * max |φ (R j)| exp (-y j)` for all linear forms `φ`, where
`‖φ‖ = exp c ≥ 1` bounds the mass. Over `𝓞 K` this means that `φ S = 0` if `φ (R j) = 0` for all `j`
with `y j ≤ x + e + δ c`. The relation `IsAsympRestriction δ` asks this of the `k`-th powers, with
any exponent above `δ` and a loss `o(k)`, and `(a, x) ≼ B` is the case `δ = 0`.

Take valued points `i`, weights `w i` of sum one and `λ` with `0 ≤ ∑ w i log |z|_i + λ log ‖z‖`
for `z ≠ 0` (`WeightedValuedPoints`). If `(a, u i) ≼ B` at each `i` and `a` has mass at most
`exp h`, call `∑ w i u i + λ h` an adelic log bound. Main result
(`isAsympRestriction_massCoeff_of_adelicLogBounds`): over `𝓞 K` these follow from `B` as in `≼`, but
with the exponent `λ`. Let `φ` vanish on the `R j` with `y j ≤ t`, and put `z = φ S ∈ 𝓞 K`. Then
`|z|_i ≤ exp (u i + e - t)` and `‖z‖ ≤ exp (c + h)`, so `z = 0` as soon as
`t > ∑ w i u i + λ h + e + λ c` (`imagesInHull_of_forall_valuedPoint`). `Segments` makes the
exponent small by scaling all log bounds down.
-/

open Finset Filter Real NumberField
open scoped Pointwise

namespace Tensor

open TensorClass ValuedPoint

variable {K P W : Type} [Field K] [NumberField K]

variable (K) in
/-- Finitely many valued points of an `𝓞 K`-algebra with weights `w i` of sum one and a number `λ`
such that `∑ w i log |z|_i + λ log ‖z‖ ≥ 0` for `z ≠ 0`: the half of the product formula that
Liouville's inequality uses, with `λ log ‖z‖` in place of the archimedean terms. For `K = ℚ` and one
prime `ℓ` take `|z| = exp (-t ord_ℓ z)` with `t > 0`, the weight one and `λ = t / log ℓ`. For
primes `𝔭` of `K` put `v 𝔭 = log N𝔭 / [K : ℚ]` and `v = ∑ v 𝔭`, and take
`|z| = exp (-t ord_𝔭 z)`, the weights `v 𝔭 / v` and `λ = t / v` (`ofPrimes` in
`Gaussian.ProductFormula.LocalFunctional`). One trivial valued point with `λ = 0` also serves. The
weights add up to one so that a bound valid at all `i` is reproduced up to `λ h`
(`add_massCoeff_mul_mem_adelicLogBounds`); they are nonnegative by the inequality for `z = 1`. -/
structure WeightedValuedPoints where
  /-- The index set of the valued points. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The ring on which the absolute values are defined. `Gaussian.ProductFormula.Rank` takes the
  ring of all algebraic integers. -/
  {O' : Type}
  [commRing : CommRing O']
  [algebra : Algebra (𝓞 K) O']
  /-- The valued points. -/
  valuedPoint : ι → ValuedPoint O'
  /-- The weights `w i` of the valued points. -/
  weight : ι → ℝ
  sum_weight : ∑ i, weight i = 1
  /-- The coefficient `λ` of the logarithm of the house or mass, the weight of the archimedean
  places. -/
  massCoeff : ℝ
  /-- The product formula as an inequality, stated for upper bounds `y i` of `log |z|_i` and `h` of
  `log ‖z‖`. -/
  product_formula {z : 𝓞 K} {y : ι → ℝ} {h : ℝ} :
      z ≠ 0 → (∀ i, (valuedPoint i).val (algebraMap (𝓞 K) O' z) ≤ exp (y i)) →
    ‖z‖ ≤ exp h →
    0 ≤ ∑ i, weight i * y i + massCoeff * h

attribute [instance] WeightedValuedPoints.fintype WeightedValuedPoints.commRing
  WeightedValuedPoints.algebra
attribute [simp] WeightedValuedPoints.sum_weight

namespace WeightedValuedPoints

variable {𝒱 : WeightedValuedPoints K} {B : Set (TensorClass (𝓞 K) P × ℝ)} {a : TensorClass (𝓞 K) P}
    {h p : ℝ} {q : TensorClass (𝓞 K) P × ℝ}

variable (𝒱 B) in
/-- Global upper bounds for the log value of a tensor class `a`, put together from local ones as in
the product formula. Let the given bounds `B` imply the bound `u i` for `a` at the valued point `i`,
that is `(a, u i) ≼ B` there, and let `a` have mass at most `exp h`. The set consists of the pairs
`(a, ∑ w i u i + λ h)`. For a scalar `z ≠ 0` and `B = {0}` (the scalar `1` with the bound `0`) one
such number is `∑ w i log |z|_i + λ log ‖z‖ ≥ 0`, if no `|z|_i` is zero. `Geodesic.Main` shows that
these numbers bound the log value of `a` under a suitable functional; see `ObeysLiouville` there for
a matrix of low rank modulo a prime power. -/
def adelicLogBounds : Set (TensorClass (𝓞 K) P × ℝ) := {q | ∃ h, q.1.mass ≤ exp h ∧ ∃ u : _ → ℝ,
  (∀ i, (q.1, u i) ∈ (𝒱.valuedPoint i).localLogBounds B) ∧
    ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h = q.2}

/-- If `(a, p)` is in `B` and `a` has mass at most `exp h`, then `p + λ h` is an adelic log bound of
`a`: take `u i = p` for all `i`, and the weights add up to one. -/
theorem add_massCoeff_mul_mem_adelicLogBounds (ha : (a, p) ∈ B)
    (mass_le : a.mass ≤ exp h) : (a, p + 𝒱.massCoeff * h) ∈ 𝒱.adelicLogBounds B :=
  ⟨h, mass_le, fun _ => p, fun _ => subset_localLogBounds ha, by simp [← sum_mul]⟩

/-- If the scalar `1` with the bound `0` is in `B`, it is an adelic log bound too. -/
theorem zero_mem_adelicLogBounds (zero : 0 ∈ B) : 0 ∈ 𝒱.adelicLogBounds B := by
  simpa using! 𝒱.add_massCoeff_mul_mem_adelicLogBounds (h := 0) zero mass_zero_le

/-- Adelic log bounds add up under the Kronecker product, if the given bounds are multiplied too. -/
theorem add_mem_adelicLogBounds {q' B' C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (hq' : q' ∈ 𝒱.adelicLogBounds B') (subset : B + B' ⊆ C) : q + q' ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨⟨h, mass_le, u, rel, eq⟩, h', mass_le', u', rel', eq'⟩ := And.intro hq hq'
  exact ⟨_, mass_add_le_exp mass_le mass_le', u + u',
    fun i => add_mem_localLogBounds (rel i) (rel' i) subset,
    by simp [← eq, ← eq', mul_add, sum_add_distrib, add_add_add_comm]⟩

/-- If moving the legs along `ρ` maps `B` into `C`, it maps the adelic log bounds under `B` into
those under `C`. -/
theorem push_mem_adelicLogBounds {ρ : P → W} {C} (hq : q ∈ 𝒱.adelicLogBounds B)
    (maps : ∀ q ∈ B, (.push ρ q.1, q.2) ∈ C) : (.push ρ q.1, q.2) ∈ 𝒱.adelicLogBounds C := by
  obtain ⟨h, mass_le, u, rel, eq⟩ := hq
  refine ⟨h, by rwa [mass_push], u, fun i => ?_, eq⟩
  -- Extension of scalars commutes with moving the legs.
  let v := 𝒱.valuedPoint i
  have lifted (q) (hq : q ∈ B) :
      (.push ρ (q.1.map (algebraMap (𝓞 K) v.Ω)), q.2) ∈ v.boundBaseChange '' C :=
    ⟨_, maps q hq, by simp⟩
  simpa [localLogBounds] using isAsympRestriction_push (rel i) (Set.forall_mem_image.2 lifted)

/-- If `q` follows by asymptotic restriction (`≼`) from the adelic log bounds made from `B`
(`adelicLogBounds`), it follows from those made from a finite part of `B`. -/
theorem exists_finite_of_isAsympRestriction (hq : q ≼ 𝒱.adelicLogBounds B) :
    ∃ Z ⊆ B, Z.Finite ∧ q ≼ 𝒱.adelicLogBounds Z := by
  -- Finitely many bounds `y ∈ Y` are used. Each is made from a log mass `h y` and local bounds
  -- `u y i`, and for each of these a finite part `Z y i` of `B` suffices.
  obtain ⟨Y, adelic, hY, below⟩ := hq.exists_finite
  have := hY.to_subtype
  choose h mass_le u rel eq using fun y : Y => adelic y.2
  choose Z subset finite enough using
    fun y i => Set.exists_subset_image_finite_and.1 (rel y i).exists_finite
  have part (y : Y) : y.1 ∈ 𝒱.adelicLogBounds (⋃ y, ⋃ i, Z y i) := ⟨h y, mass_le y, u y,
    fun i => (enough y i).mono (Set.image_mono (Set.subset_iUnion₂ (s := Z) y i)), eq y⟩
  exact ⟨_, Set.iUnion₂_subset subset, Set.finite_iUnion fun y => Set.finite_iUnion (finite y),
    below.mono fun y hy => part ⟨y, hy⟩⟩

/-- **Liouville's argument for one tensor.** Let the tensor `a` have mass at most `exp h`; the mass
is the sum of the houses of its coefficients, the weights of its samples (`TensorClass.mass`). At
each of the valued points (finite places) `i`, after extension of scalars (`boundBaseChange`), let
the images of `(a, u i)` be dominated by at most `exp e` images of members of `B`, up to the factor
`exp e` and with any exponent `δ` (`ImagesInHull`). Then over `𝓞 K` the same holds with the
log bound `∑ w i u i + λ h`, the exponent `λ` and any loss `e' > e + log #ι`, where `#ι` is the
number of valued points. The exponent and the term `λ h` pay for the house of the value of a form on
an image. For example, over `ℤ` at a prime `ℓ`, with `λ = 1`, let `S = R₀ + ℓ ^ k R₁`, where `R₀`,
`R₁` have the log bounds `0` and `k log ℓ`, so that `u = 0` serves. If a form `φ` vanishes on `R₀`,
then `ℓ ^ k` divides `φ S`, so `φ S = 0` if `φ` and `S` are small. -/
theorem imagesInHull_of_forall_valuedPoint {u : 𝒱.ι → ℝ} {δ e e' : ℝ}
    (mass_le : a.mass ≤ exp h)
    (local_hull : ∀ i, ImagesInHull δ e ((𝒱.valuedPoint i).boundBaseChange (a, u i))
      ((𝒱.valuedPoint i).boundBaseChange '' B)) (lt : log (Fintype.card 𝒱.ι) + e < e') :
    ImagesInHull 𝒱.massCoeff e' (a, ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h) B := by
  -- Take the terms `R i j`, images of members `q i j` of `B`, of all valued points `i` together.
  intro W A _ g τ S hS
  choose J _ q R few mem image bound using
    fun i => exists_images_val_le (local_hull i) hS
  have total : Fintype.card (Σ i, J i) ≤ exp e' := by
    grw [card_sigma_le_exp (le_exp_log _) few, lt]
  refine ⟨Σ i, J i, _, Sigma.uncurry q, Sigma.uncurry R, total, Sigma.forall.2 mem,
    Sigma.forall.2 image, fun φ c hφ => forall_abv_lt_exp_iff.2 fun vanishes => ?_⟩
  -- Let the form `φ` vanish on the terms with log bounds at most `t`. Then `φ S` is small at each
  -- valued point, and so it is zero by the product formula.
  set t := ∑ i, 𝒱.weight i * u i + 𝒱.massCoeff * h + e' + 𝒱.massCoeff * c
  have local_le (i) : (𝒱.valuedPoint i).val (algebraMap (𝓞 K) _ (φ ⬝ᵥ S)) ≤ exp (u i + e - t) :=
    bound i φ t fun j => vanishes ⟨i, j⟩
  have norm_le : ‖φ ⬝ᵥ S‖ ≤ exp (c + h) := norm_dotProduct_le_exp hφ (by rwa [mass_push]) hS
  by_contra ne
  have nonneg := calc 0
    _ ≤ ∑ i, 𝒱.weight i * (u i + e - t) + 𝒱.massCoeff * (c + h) :=
      𝒱.product_formula ne local_le norm_le
    _ = e - e' := by
      simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_weight]
      ring
  linarith [log_natCast_nonneg (Fintype.card 𝒱.ι)]

/-- **Liouville's argument for products.** Let `q` follow (`≼`) from the adelic log bounds made from
`B` (`adelicLogBounds`). Then over `𝓞 K` it is an asymptotic restriction of `B` itself, with the
exponent `λ` (`massCoeff`) in place of zero (`IsAsympRestriction`): a linear form `φ` is allowed a
further factor `‖φ‖ ^ λ`, which is its share in the archimedean term of the product formula. -/
theorem isAsympRestriction_massCoeff_of_adelicLogBounds (hq : q ≼ 𝒱.adelicLogBounds B) :
    IsAsympRestriction 𝒱.massCoeff {q} B := by
  -- It suffices to treat finite sets `Z` of given bounds and `Y` of adelic log bounds.
  obtain ⟨Z, subset, hZ, enough⟩ := exists_finite_of_isAsympRestriction hq
  obtain ⟨Y, adelic, hY, below : q ≼ Y⟩ := enough.exists_finite
  suffices IsAsympRestriction 𝒱.massCoeff Y Z by simpa using (below.trans_add this).mono subset
  -- Each `y ∈ Y` has a log mass `h y` and local bounds `u y i`, with `∑ w i u y i + λ h y = y.2`
  -- (`eq`). At each valued point the products of members of `Y` are asymptotic restrictions of
  -- those of members of `Z`.
  choose! h mass_le u rel eq using fun y (hy : y ∈ Y) => adelic hy
  let lift (i) (y : TensorClass (𝓞 K) P × ℝ) := (𝒱.valuedPoint i).boundBaseChange (y.1, u y i)
  have approx (i) : IsAsympRestriction 0 (lift i '' Y) ((𝒱.valuedPoint i).boundBaseChange '' Z) :=
    .of_forall (hY.image _) (Set.forall_mem_image.2 (rel · · i))
  -- Given `ε`, let `D'` bound the constants of the losses at all valued points. Take a product of
  -- `k` members `y l` of `Y`.
  refine ⟨Z, le_rfl, hZ, fun ε hε => ?_⟩
  choose D hull using fun i => (approx i).exists_forall_imagesInHull hε
  obtain ⟨D', le : ∀ i, D i ≤ D'⟩ := Finite.exists_le D
  refine ⟨log (Fintype.card 𝒱.ι) + D' + 1, fun k _ product => ?_⟩
  obtain ⟨y, mem, rfl⟩ := Set.mem_nsmul_iff_sum.1 product
  -- Local bounds and log masses add up, and so the log bound of the product is made from them.
  have local_hull (i) : ImagesInHull (0 + ε) (ε * k + D') ((𝒱.valuedPoint i).boundBaseChange
      (∑ l, (y l).1, ∑ l, u (y l) i)) ((𝒱.valuedPoint i).boundBaseChange '' (k • Z)) := by
    rw [prod_mk_sum, map_sum, Set.image_nsmul]
    refine (hull i k _ ?_).mono le_rfl (by grw [le i]) le_rfl
    exact Set.mem_nsmul_iff_sum.2 ⟨_, fun l => ⟨y l, mem l, rfl⟩, rfl⟩
  have total : (∑ l, (y l).1).mass ≤ exp (∑ l, h (y l)) :=
    mass_sum_le_exp fun l => mass_le _ (mem l)
  have sum_eq : ∑ l, y l =
      (∑ l, (y l).1, ∑ i, 𝒱.weight i * ∑ l, u (y l) i + 𝒱.massCoeff * ∑ l, h (y l)) := by
    simp [mul_sum, sum_comm (γ := 𝒱.ι), ← sum_add_distrib, eq, mem, prod_mk_sum]
  -- So Liouville's argument applies to the product. It gives the exponent `λ ≤ λ + ε`.
  rw [sum_eq]
  exact (imagesInHull_of_forall_valuedPoint total local_hull (by linarith)).mono
    (le_add_of_nonneg_right hε.le) le_rfl le_rfl

end WeightedValuedPoints

/-- The adelic log bounds made from the values of the functional `F`: the pairs
`(a, ∑ w i u i + λ h)`, where `a` has mass at most `exp h` and the true bounds `F b ≤ exp x` imply
the bound `u i` for `a` at each valued point `i` of `𝒱` (`WeightedValuedPoints.adelicLogBounds`).
They contain the scalar `1` with the bound `0` and add up under Kronecker products, so they form a
monoid. -/
noncomputable def Functional.adelicLogBounds (F : Functional (𝓞 K) P) (𝒱 : WeightedValuedPoints K) :
    AddSubmonoid (TensorClass (𝓞 K) P × ℝ) where
  carrier := 𝒱.adelicLogBounds F.logBounds
  zero_mem' := 𝒱.zero_mem_adelicLogBounds (zero_mem _)
  add_mem' hy hy' := 𝒱.add_mem_adelicLogBounds hy hy' (by simp)

end Tensor

