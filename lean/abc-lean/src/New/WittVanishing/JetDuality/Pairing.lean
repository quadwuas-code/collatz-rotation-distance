import Lib.Polynomial.BinomialModP
import New.WittVanishing.JetDuality.Block
import New.WittVanishing.JetDuality.Moments

/-!
# A pairing of polynomials in Witt coordinates

Jet duality pairs a vector with a polynomial `G` by turning the vector into polynomials `V β`
(`Annihilator`); this file pairs `G` with the `V β`, by a substitute for the apolar form. On
polynomials of degree at most `H` on a line that form is `⟨X ^ i, X ^ (H - i)⟩ = 1 / H.choose i`, so
`⟨P, (X + x) ^ H⟩ = P(x)`, and `⟨(X - x) ^ c, (X + x) ^ e⟩ = 0` unless `c + e = H`. For `H = 1` it
is `⟨a + b X, a' + b' X⟩ = a b' + b a'`. The form `⟨G(-X), V⟩` has the values
`(-1) ^ i / H.choose i` and pairs powers about one point to zero unless `c + e = H`; it is the form
of `Moments`, and the one imitated below. The prime `p` may divide `H.choose i`, so we use a form
with this property up to an error `δ` (`Moments`; it is `3 Δ` in `Annihilator`). Points
are tuples of Witt vectors over an infinite field `K` of characteristic `p`. The coordinate
`β = (l, i)` has the degree `p ^ (i + 1 - n)`, those `≤ β` are the `(l, j)`, `j ≤ i`, and the
order of `G` at `w` is the least degree of a monomial of `G(w + X)` (`vanishingOrderGE`; at `w = 0`,
`MvPolynomial.weightGE`). A *finite measure* is a finite `K`-linear combination of points.

Main result (`exists_isPairingMeasure`): let `T` be a lower set of coordinates, all
`k β < p ^ (a + 1)` integers, and `δ` a multiple of `p ^ a`. Some finite measure on tuples of points
`(ξ, η)` pairs `G`, of degree at most every `k β - #T δ` in the coordinates of `T`, with `V β`,
`β ∈ T`, of degree at most `k β` in the coordinates `≤ β`. The integral of `G(ξ) ∏ V β (η β)` is
zero if the orders of the factors at some point add up to more than `∑ (k β + δ)`, or their degrees
to less than `∑ (k β - δ)`. It is `G(0) ∏ V β (π β)`, with `π β = p ^ (d - 1)` for a block of depth
`d` (`lastPoint`), if each `V β` has an order above `k β - δ` at the origin. Idea: pair `G` and
`V β` in a highest coordinate `β`, which carries into no other (`axisPairing`); the result is free
of `β` and of hardly higher degree than `G`, so repeat. For one vector of length two, `X₁` goes
first, then `X₀`.
-/

open MvPolynomial Set
open Finsupp (single linearCombination)

noncomputable section

namespace WittJet

variable {ι : Type*} {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] {n : ℕ}
  {ν : K × K →₀ K} {β : WittIndex ι n} {L E : WittIndex ι n →₀ ℕ} {G V : JetRing K ι n}
  {T : Set (WittIndex ι n)} {a : WittIndex ι n → ℝ} {c k δ θ θ' : ℝ} {w : ι → WittVector p K}

-- The degrees of the coordinates, the points, and the monomials `(X - w) ^ I` about a point.
local notation "𝐰" => normalizedWeight p (ι := ι) (n := n) 1
local notation "𝐏" => ι → WittVector p K
local notation:max "𝐗[" w "]^" I:max => translate n (-w) (monomial I (1 : K))

/-- The order at `w` of a monomial about `w` is at least its degree. -/
theorem monomial_mem_vanishingOrderGE : 𝐗[w]^L ∈ vanishingOrderGE w a (L.weight a) := by
  simp [mem_vanishingOrderGE, translate_translate, monomial_mem_weightGE]

/-- Expand two polynomials about `w`. A bilinear map takes them into each subspace that contains its
values at the pairs of monomials that occur. -/
theorem map₂_mem_of_forall_monomial {W : Type*} [AddCommGroup W] [Module K W]
    (f : JetRing K ι n →ₗ[K] JetRing K ι n →ₗ[K] W) {A : Submodule K W} (w : 𝐏)
    (mem : ∀ L ∈ (translate n w G).support, ∀ E ∈ (translate n w V).support,
      f 𝐗[w]^L 𝐗[w]^E ∈ A) : f G V ∈ A := by
  have expansion (F : JetRing K ι n) :
      F = ∑ I ∈ (translate n w F).support, (translate n w F).coeff I • 𝐗[w]^I := by
    simpa [translate_translate] using map_eq_sum (translate n (-w)).toLinearMap
      (translate n w F)
  rw [expansion G, expansion V]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_mem fun E hE => A.smul_mem _ <| sum_mem fun L hL => A.smul_mem _ (mem L hL E hE)

/-! ### One coordinate -/

variable (ν k δ) in
/-- A finite measure `ν` on pairs `(s, t) ∈ K × K` pairs polynomials `G`, `V` in one variable by
`∫ G(s) V(t) dν`. Example: `G(0) V(1) - G(1) V(0)`, which is the apolar form of degree one of `G(X)`
and `V(-X)` up to sign. Give the variable the degree `u`, so that its `c`-th power has the degree
`c u`, and let
`ν.moment c e = ∫ (x + s) ^ c (x + t) ^ e dν`, a polynomial in `x`: the pairing of two powers about
the point `-x`. For `u = 1` the apolar form of degree `k` with the sign `(-1) ^ c` (`Moments`) has
the moment zero unless `(c + e) u = k`. The
measure is nearly apolar if this holds up to the error `δ`, and if it integrates `G(s) V(t)` to
`G(0) V(1)` when `V` has an order above `k - δ` at zero. Both are asked for powers of degrees at
most `k - δ` in `s` and `k` in `t`. -/
structure IsNearlyApolar (u : ℝ) : Prop where
  /-- About any point, only products of degree near `k` have a nonzero integral. -/
  abs_sub_le {c e : ℕ} (hc : c * u ≤ k - δ) (he : e * u ≤ k) (moment_ne : ν.moment c e ≠ 0) :
    |(c + e) * u - k| ≤ δ
  /-- If `t ^ e` has a degree above `k - δ`, the integral of `s ^ c t ^ e` is its value at
  `(0, 1)`. -/
  coeff_zero {c e : ℕ} (hc : c * u ≤ k - δ) (he : e * u ∈ Ioc (k - δ) k) :
    (ν.moment c e).coeff 0 = 0 ^ c

variable (K) in
/-- In characteristic `p` there is a nearly apolar measure for a variable with the degree `u` of a
coordinate `β`, for each integer `k < p ^ (a + 1)` and each multiple `δ` of `p ^ a`. The conditions
come from Kummer's theorem, by which one can integrate by parts to the order of degree `δ`. -/
theorem exists_isNearlyApolar [Infinite K] [CharP K p] {k a δ : ℕ} (hk : k < p ^ (a + 1))
    (dvd : p ^ a ∣ δ) (β : WittIndex ι n) : ∃ ν : K × K →₀ K, IsNearlyApolar ν k δ (𝐰 β) := by
  -- The power `X β ^ p ^ r` has the degree one, so the exponents `H` and `D` give the degrees `k`
  -- and `δ`.
  let r : ℕ := β.2.rev
  let u := 𝐰 β
  let H := k * p ^ r
  let D := δ * p ^ r
  have ⟨H_mul, D_mul⟩ : H * u = k ∧ D * u = δ := by
    simp [H, D, u, r, mul_assoc, pow_mul_normalizedWeight, -Fin.val_rev]
  have unit (j) (mem : j ∈ Icc D H) : (j.choose D : K) ≠ 0 := by
    have multiple : p ^ (a + r) ∣ D := pow_add p a r ▸ Nat.mul_dvd_mul_right dvd _
    have lt : j < p ^ (a + r + 1) := by
      grw [mem.2, add_right_comm, pow_add, mul_lt_mul_iff_left₀ (NeZero.pos _), hk]
    exact mt (CharP.cast_eq_zero_iff K p _).1 (Nat.not_dvd_choose_of_pow_dvd multiple mem.1 lt)
  obtain ⟨ν, hν⟩ : ∃ ν : K × K →₀ K, ∀ c e : ℕ, c + D ≤ H → e ≤ H →
      (ν.moment c e ≠ 0 → H ≤ c + e + D ∧ c + e ≤ H + D) ∧
        (¬e + D ≤ H → (ν.moment c e).coeff 0 = 0 ^ c) := exists_moment_eq_zero_pow unit
  -- Multiply each of these inequalities between exponents by `u`.
  have scale {i j : ℕ} : i ≤ j ↔ i * u ≤ j * u := by simp [u, normalizedWeight_pos]
  simp only [scale, Nat.cast_add, add_mul, H_mul, D_mul] at hν
  refine ⟨ν, fun {c e} hc he ne => ?_, fun {c e} hc he => ?_⟩
  · obtain ⟨lower, upper⟩ : k ≤ c * u + e * u + δ ∧ c * u + e * u ≤ k + δ :=
      (hν c e (by linarith) he).1 ne
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact (hν c e (by linarith) he.2).2 (by linarith [he.1])

variable [DecidableEq ι]

variable (ν β) in
/-- Put `X β = s` in the first polynomial and `X β = t` in the second, and integrate the product
over the pairs `(s, t)`. -/
def axisPairing : JetRing K ι n →ₗ[K] JetRing K ι n →ₗ[K] JetRing K ι n :=
  ν.linearCombination K fun s =>
    (LinearMap.mul K _).compl₁₂ (substitute β s.1).toLinearMap (substitute β s.2).toLinearMap

theorem axisPairing_apply : axisPairing ν β G V =
    ∑ s ∈ ν.support, ν s • (substitute β s.1 G * substitute β s.2 V) := by
  simp [axisPairing, Finsupp.linearCombination_apply, Finsupp.sum]

/-- The pairing is free of `X β`. -/
theorem axisPairing_mem_supported (hG : G ∈ supported K T) (hV : V ∈ supported K T) :
    axisPairing ν β G V ∈ supported K (T \ {β}) := by
  rw [axisPairing_apply]
  exact sum_mem fun s _ => Subalgebra.smul_mem _
    (mul_mem (substitute_mem_supported _ hG) (substitute_mem_supported _ hV)) _

/-- The pairing of two monomials: `(X - w) ^ L` without variables above `β`, and `(X - w) ^ E` with
only variables `≤ β`. The coordinate `β` of `X - w` is `X β + x` with `x` a polynomial in lower
coordinates. So its powers give the integral of `(x + s) ^ L β (x + t) ^ E β`, and the other factors
stay. -/
theorem axisPairing_monomial (hL : ∀ v ∈ L.support, ¬β < v) (hE : ∀ v ∈ E.support, v ≤ β) :
    axisPairing ν β 𝐗[w]^L 𝐗[w]^E =
      (ν.moment (L β) (E β)).aeval (translate n (-w) (X β : JetRing K ι n) - X β) *
        (𝐗[w]^(L.erase β) * 𝐗[w]^(E.erase β)) := by
  simp only [axisPairing_apply, substitute_translate_monomial _ _ hL,
    substitute_translate_monomial _ _ fun v hv => (hE v hv).not_gt,
    mul_mul_mul_comm _ 𝐗[w]^(L.erase β)]
  simp [Finsupp.moment, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]

namespace IsNearlyApolar

-- The polynomial `G` has no variables above `β`, and `V` only those `≤ β`. Their degrees are at
-- most `k - δ` and `k`.
variable (hν : IsNearlyApolar ν k δ (normalizedWeight p 1 β))
  (hG : G ∈ supportedWeightLE p K (Ioi β)ᶜ (k - δ)) (hV : V ∈ supportedWeightLE p K (Iic β) k)
include hν hG hV

/-- Let `ν` be nearly apolar of degree `k` with the error `δ` (`hν`, `IsNearlyApolar`). Let `G` have
degree at most `k - δ` and no variables above `β` (`hG`), and let `V` have only variables `≤ β` and
only monomials of degree in `(k - δ, k]` (`hV`, `order`). Then `ν` acts at the origin as the Dirac
mass at `(0, 1)`: the pairing of `G` and `V` in the coordinate `β = (l, i)` has the value
`G(0) V(π)` there, where `π` is the point with all entries `p ^ i` (`lastPoint`). -/
theorem eval_zero_axisPairing [CharP K p] (order : ∀ E ∈ V.support, k - δ < E.weight 𝐰) :
    eval K n (0 : 𝐏) (axisPairing ν β G V) =
      eval K n (0 : 𝐏) G * eval K n (lastPoint p β : 𝐏) V := by
  -- The pairing for `ν` minus the Dirac mass vanishes at the origin. Check this on monomials.
  have zero : axisPairing (ν - single (0, 1) 1) β G V ∈ (eval K n (0 : 𝐏)).toLinearMap.ker := by
    refine map₂_mem_of_forall_monomial _ (0 : 𝐏) fun L hL E hE => ?_
    rw [translate_zero] at hL hE
    obtain ⟨top, light⟩ := mem_supportedWeightLE.1 hG L hL
    obtain ⟨top', light'⟩ := mem_supportedWeightLE.1 hV E hE
    rw [axisPairing_monomial top top']
    by_cases pure : E.erase β = 0
    · -- If `X ^ E` is a power of `X β`, it has nearly the degree `k`, so the moments agree.
      have weight : E β * 𝐰 β = E.weight 𝐰 := by
        simpa [pure, eq_sub_iff_add_eq] using Finsupp.weight_erase 𝐰 E β
      have heavy : E β * 𝐰 β ∈ Ioc (k - δ) k := weight ▸ ⟨order E hE, light'⟩
      have moment : ((ν - single (0, 1) 1).moment (L β) (E β)).coeff 0 = 0 := by
        rw [map_sub, Polynomial.coeff_sub,
          hν.coeff_zero ((mul_normalizedWeight_le L).trans light) heavy]
        simp [Finsupp.moment, Polynomial.coeff_zero_eq_eval_zero]
      simp [← Polynomial.coeff_zero_eq_aeval_zero', moment, -map_sub]
    · -- Otherwise the other factors of `X ^ E` vanish at the origin.
      simp [eval_zero, constantCoeff_monomial, pure, -monomial_mul_monomial]
  have origin : eval K n (0 : 𝐏) (substitute β 0 G) = eval K n (0 : 𝐏) G := by
    simp [eval_zero, substitute, hom_bind₁, Function.update_apply, apply_ite]
  rw [eval_lastPoint hV.1]
  simpa [axisPairing, sub_eq_zero, origin] using zero

/-- Let `ν` be nearly apolar, with `G` and `V` bounded in degree and variables as above (`hG`,
`hV`). Multiply the degree of each coordinate `γ` by a factor `a γ`, with `|a β| ≤ 1`. If `G` and
`V` vanish at `w`, for these factors, to the orders `θ` and `θ'`, then their pairing vanishes to the
order `θ + θ' - (a β * k + δ)`. For `w = 0` the `a γ` may be negative: order at least `-c` at `0`
for the degrees `-u` of the coordinates means degree at most `c` for `u`. So one lemma treats orders
and degrees. -/
theorem axisPairing_mem_vanishingOrderGE (sign : 0 ≤ a ∨ w = 0) (abs_le : |a β| ≤ 1)
    (order : G ∈ vanishingOrderGE w (a * 𝐰) θ) (order' : V ∈ vanishingOrderGE w (a * 𝐰) θ') :
    axisPairing ν β G V ∈ vanishingOrderGE w (a * 𝐰) (θ + θ' - (a β * k + δ)) := by
  -- Treat the terms `(X - w) ^ L` of `G` and `(X - w) ^ E` of `V`. The pairing replaces their
  -- powers of the coordinate `β` by a moment.
  refine map₂_mem_of_forall_monomial _ w fun L hL E hE => ?_
  obtain ⟨top, light⟩ :=
    mem_supportedWeightLE.1 (translate_mem_supportedWeightLE (IsUpperSet.Ioi β).compl w hG) L hL
  obtain ⟨top', light'⟩ :=
    mem_supportedWeightLE.1 (translate_mem_supportedWeightLE (.Iic β) w hV) E hE
  rw [axisPairing_monomial top top']
  by_cases zero : ν.moment (L β) (E β) = 0
  · simp [zero]
  -- If the moment is not zero, these powers have the degree `k` up to `δ`.
  have near : |(L β + E β) * 𝐰 β - k| ≤ δ := hν.abs_sub_le
    ((mul_normalizedWeight_le L).trans light) ((mul_normalizedWeight_le E).trans light') zero
  have lost : a β * ((L β + E β) * 𝐰 β - k) ≤ δ := by
    grw [le_abs_self (_ * _), abs_mul, abs_le, near, one_mul]
  have rest : θ + θ' - (a β * k + δ) ≤
      0 + ((L.erase β).weight (a * 𝐰) + (E.erase β).weight (a * 𝐰)) := by
    simp only [Finsupp.weight_erase, Pi.mul_apply]
    linarith [mem_weightGE.1 order L hL, mem_weightGE.1 order' E hE]
  refine vanishingOrderGE_anti rest (SetLike.mul_mem_graded ?moment
    (SetLike.mul_mem_graded monomial_mem_vanishingOrderGE monomial_mem_vanishingOrderGE))
  -- The moment has order at least zero, as the factors are nonnegative or it is a constant.
  obtain nonneg | rfl := sign
  · exact mem_vanishingOrderGE_zero (mul_nonneg nonneg fun v => (normalizedWeight_pos v).le)
  · simpa [← Polynomial.coeff_zero_eq_aeval_zero'] using
      SetLike.algebraMap_mem_graded (vanishingOrderGE (0 : 𝐏) (a * 𝐰)) _

/-- For `ν` nearly apolar and `G`, `V` as above (`hG`, `hV`), the degree of the pairing exceeds that
of `G` by at most `δ`. This is the case `a = -1` of the bound for orders. -/
theorem axisPairing_mem_weightLE (degree : G ∈ weightLE K 𝐰 c) :
    axisPairing ν β G V ∈ weightLE K 𝐰 (c + δ) := by
  -- For the degrees `-𝐰`, order at least `-θ` at the origin means degree at most `θ`.
  have dual {θ F} : F ∈ vanishingOrderGE (0 : 𝐏) (-1 * 𝐰) (-θ) ↔ F ∈ weightLE K 𝐰 θ :=
    mem_vanishingOrderGE_origin_iff (neg_one_mul _)
  have order : axisPairing ν β G V ∈ vanishingOrderGE (0 : 𝐏) (-1 * 𝐰) (-c + -k - (-1 * k + δ)) :=
    hν.axisPairing_mem_vanishingOrderGE hG hV (.inr rfl) (by simp) (dual.2 degree) (dual.2 hV.2)
  exact dual.1 (vanishingOrderGE_anti (by linarith) order)

end IsNearlyApolar

/-! ### All coordinates -/

-- From here on `V` and `k` are families indexed by the coordinates, and `T` is finite.
variable {V : WittIndex ι n → JetRing K ι n} {k : WittIndex ι n → ℝ} {T : Finset (WittIndex ι n)}

variable (p G V T) in
/-- The integral of `G(ξ) ∏ β ∈ T, V β (η β)` for a finite measure on tuples of points `(ξ, η)`. -/
def integral : (𝐏 × (WittIndex ι n → 𝐏) →₀ K) →ₗ[K] K :=
  linearCombination K fun x => eval K n x.1 G * ∏ β ∈ T, eval K n (x.2 β) (V β)

variable (c δ k T) in
/-- The analogue of `IsNearlyApolar` for several coordinates. Integrate `G(ξ) ∏ β ∈ T, V β (η β)`,
where `G` has degree at most `c` in the coordinates of `T`, and `V β` at most `k β` in the
coordinates `≤ β`. The integral is zero if the orders at a point add up to more than `∑ k β`, or the
degrees to less, up to the error `δ` for each `β`. If the `V β` vanish at the origin to orders
above `k β - δ`, it is the value at one tuple of points. The measure `μ` lives on tuples `(ξ, η)`
of points, that is of families of `p`-typical Witt vectors (`𝐏`), and `𝐰` gives the coordinate
`(l, i)` its degree `p ^ (i + 1 - n)`. -/
structure IsPairingMeasure (μ : 𝐏 × (WittIndex ι n → 𝐏) →₀ K) : Prop where
  /-- Multiply the degree of the coordinate `γ` by a factor `a γ ∈ [-1, 1]`, nonnegative unless
  `w = 0`. If the integral is not zero, the orders `θ` of `G` and `θ' β` of the `V β` at `w` add up
  to at most `∑ (a β * k β + δ)`. For `a = 1` this is the bound on orders, and for `a = -1`,
  `w = 0` that on degrees, as the order at `0` is then minus the degree. -/
  le_sum {G : JetRing K ι n} {V : WittIndex ι n → JetRing K ι n} {a : WittIndex ι n → ℝ} {θ : ℝ}
      {w : 𝐏} {θ' : WittIndex ι n → ℝ}
      (hG : G ∈ supportedWeightLE p K T c) (hV : ∀ β, V β ∈ supportedWeightLE p K (Iic β) (k β))
      (sign : 0 ≤ a ∨ w = 0) (abs_le : ∀ β, |a β| ≤ 1)
      (order : G ∈ vanishingOrderGE w (a * 𝐰) θ)
      (order' : ∀ β, V β ∈ vanishingOrderGE w (a * 𝐰) (θ' β))
      (integral_ne : integral p G V T μ ≠ 0) :
    θ ≤ ∑ β ∈ T, (a β * k β + δ - θ' β)
  /-- If the `V β` have orders above `k β - δ` at the origin, `μ` acts as the Dirac mass at
  `ξ = 0` and `η β = π β` (`lastPoint`). -/
  integral_eq {G : JetRing K ι n} {V : WittIndex ι n → JetRing K ι n}
      (hG : G ∈ supportedWeightLE p K T c) (hV : ∀ β, V β ∈ supportedWeightLE p K (Iic β) (k β))
      (order : ∀ β, ∀ E ∈ (V β).support, k β - δ < E.weight 𝐰) :
    integral p G V T μ = integral p G V T (single (0, (lastPoint p ·)) 1)

variable (ν) in
/-- The step from `T \ {β}` to `T`. For a measure `μ` there is a measure `μ'`, spread from `μ` by
moving the coordinate `β` of `ξ` to get the new `ξ` and `η β`, such that for all `G` and `V` the
integral of `G(ξ) ∏ γ ∈ T, V γ (η γ)` for `μ'` is that for `μ` with `G` replaced by
`axisPairing ν β G (V β)` and the factor at `β` left out. -/
theorem exists_integral_eq_axisPairing (mem : β ∈ T) (μ) : ∃ μ', ∀ G V,
    integral p G V T μ' = integral p (axisPairing ν β G (V β)) V (T.erase β) μ := by
  -- Let `u ξ s` be the point `ξ` with its coordinate `β` changed to `s`.
  choose u eval_u using fun (ξ : 𝐏) s =>
    exists_eval_eq (p := p) ((eval K n ξ).comp (substitute β s))
  -- Replace each `(ξ, η)` by the tuples with `u ξ s` for `ξ` and `u ξ t` for `η β`, where `(s, t)`
  -- is distributed by `ν`.
  let spread (x : 𝐏 × (WittIndex ι n → 𝐏)) := ν.mapDomain fun s =>
    (u x.1 s.1, Function.update x.2 β (u x.1 s.2))
  refine ⟨μ.linearCombination K spread, fun G V => ?_⟩
  have value (x) : integral p G V T (spread x) =
      eval K n x.1 (axisPairing ν β G (V β)) * ∏ γ ∈ T.erase β, eval K n (x.2 γ) (V γ) := by
    simp only [integral, spread, Finsupp.linearCombination_mapDomain, Function.comp_def,
      Function.apply_update fun γ η => eval K n η (V γ), Finset.prod_update_of_mem mem]
    simp [axisPairing_apply, eval_u, Finsupp.linearCombination_apply, Finsupp.sum,
      Finset.sum_mul, mul_assoc, Finset.sdiff_singleton_eq_erase]
  simp only [Finsupp.apply_linearCombination, Function.comp_def, value]
  rfl

variable [CharP K p]

variable (K) in
/-- **The pairing measure.** Let `k β < p ^ (a + 1)` be integers and `δ` a multiple of `p ^ a`. Then
a lower set `T` of coordinates has a pairing measure for the degree bound `c`, if `c + #T δ ≤ k β`
for all `β`: each coordinate that is removed raises the degree of `G` by at most `δ`. -/
theorem exists_isPairingMeasure [Infinite K] {k : WittIndex ι n → ℕ} {a δ : ℕ}
    (lt : ∀ β, k β < p ^ (a + 1)) (dvd : p ^ a ∣ δ)
    (lower : IsLowerSet (T : Set (WittIndex ι n))) (le : ∀ β, c + T.card * δ ≤ k β) :
    ∃ μ : 𝐏 × (WittIndex ι n → 𝐏) →₀ K, IsPairingMeasure c δ (k ·) T μ := by
  -- Induction on `T`: removing a highest coordinate raises the degree bound `c` by `δ`.
  induction T using Finset.eraseInduction generalizing c with | _ T ih => ?_
  obtain rfl | nonempty := T.eq_empty_or_nonempty
  · -- Without coordinates `G` is a constant, and a nonzero constant has order zero.
    refine ⟨single (0, (lastPoint p ·)) 1, fun hG _ _ _ order _ ne => ?_, fun _ _ _ => rfl⟩
    obtain ⟨g, rfl⟩ : ∃ g, C g = _ := by simpa [Algebra.mem_bot] using hG.1
    simpa using mem_weightGE.1 order 0 (by simpa [integral] using ne)
  -- Take a highest `β`. Spread a pairing measure `μ` for the other coordinates and the degree bound
  -- `c + δ` along the axis of `β`, by a nearly apolar measure `ν`.
  obtain ⟨β, max⟩ := T.exists_maximal nonempty
  have lower_erase : IsLowerSet (T.erase β : Set (WittIndex ι n)) := by
    simpa using lower.erase fun _ mem ge => max.eq_of_ge mem ge
  have le_erase (γ) : c + δ + (T.erase β).card * δ ≤ k γ := by
    simpa [← T.card_erase_add_one max.1, add_mul, add_comm, add_assoc] using le γ
  obtain ⟨μ, hμ : IsPairingMeasure (c + δ) δ (k ·) (T.erase β) μ⟩ :=
    ih β max.1 lower_erase le_erase
  obtain ⟨ν, hν : IsNearlyApolar ν (k β) δ (𝐰 β)⟩ := exists_isNearlyApolar K (lt β) dvd β
  -- An integral for `μ'` is that for `μ`, with `G` and `V β` replaced by their pairing.
  obtain ⟨μ', spread⟩ := exists_integral_eq_axisPairing ν max.1 μ
  -- A polynomial `G` in `T` can be paired in `β`, and the pairing is one in the other coordinates.
  have light : c ≤ k β - δ := le_sub_iff_add_le.2 ((le_erase β).trans' (by simp [mul_nonneg]))
  have top : supportedWeightLE p K T c ≤ supportedWeightLE p K (Ioi β)ᶜ (k β - δ) :=
    inf_le_inf (supported_mono fun _ => max.not_gt) (weightLE_mono light)
  have low {G V} (hG : G ∈ supportedWeightLE p K T c)
      (hV : V ∈ supportedWeightLE p K (Iic β) (k β)) :
      axisPairing ν β G V ∈ supportedWeightLE p K (T.erase β) (c + δ) :=
    ⟨T.coe_erase β ▸ axisPairing_mem_supported hG.1 (supported_mono (lower.Iic_subset max.1) hV.1),
      hν.axisPairing_mem_weightLE (top hG) hV hG.2⟩
  refine ⟨μ', fun {G V a θ w θ'} hG hV sign abs_le order order' ne => ?order,
    fun {G V} hG hV high => ?value⟩
  case order =>
    -- Pairing `G` with `V β` loses at most `a β * k β + δ` of the sum of their orders.
    have paired : axisPairing ν β G (V β) ∈
        vanishingOrderGE w (a * 𝐰) (θ + θ' β - (a β * k β + δ)) :=
      hν.axisPairing_mem_vanishingOrderGE (top hG) (hV β) sign (abs_le β) order (order' β)
    have others : θ + θ' β - (a β * k β + δ) ≤ ∑ γ ∈ T.erase β, (a γ * k γ + δ - θ' γ) :=
      hμ.le_sum (low hG (hV β)) hV sign abs_le paired order' (spread G V ▸ ne)
    rw [← T.add_sum_erase _ max.1]
    linarith
  case value =>
    -- The pairing of `G` with `V β` has the value `G(0) V β (π β)` at the origin.
    have origin : eval K n (0 : 𝐏) (axisPairing ν β G (V β)) =
        eval K n (0 : 𝐏) G * eval K n (lastPoint p β : 𝐏) (V β) :=
      hν.eval_zero_axisPairing (top hG) (hV β) (high β)
    rw [spread, hμ.integral_eq (low hG (hV β)) hV high]
    simp only [integral, Finsupp.linearCombination_single, origin, ← T.mul_prod_erase _ max.1,
      mul_assoc]

end WittJet
