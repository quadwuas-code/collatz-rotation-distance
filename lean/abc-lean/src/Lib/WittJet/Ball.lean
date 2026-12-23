import Lib.Polynomial.Roots.Hensel
import Lib.Valuation.Ball
import Lib.Valuation.Gauss.Norm
import Lib.WittJet.Normalized

/-!
# Sizes of Witt vectors at a real valuation

This file bounds Witt vectors, and polynomials in their coordinates, at a valuation. The Witt
vanishing theorem is stated with such bounds, and its proof clears denominators in them.

Let `v` be a real valuation of a `K`-algebra `S` that is trivial on `K`, for example `exp ∘ deg` on
`K[t]`. We write `|a|` for `v a`. Bounds are logarithmic: `v.ball K c` is the `K`-module of the `a`
with `|a| ≤ exp c`, and a Witt vector `x` has *size* at most `c` in depth `n` if
`|xⱼ| ≤ exp (p ^ j c)` for all `j < n` (`WittSizeLE`). A polydisc is given by the sizes of its
points. The main results are:

* Division (`WittSizeLE.of_pow_mul`): in characteristic `p`, if `|u₀| ≠ 0`, the sizes of `u` and
  `u ^ e x` together with `log |u₀|` bound the size of `x`.
* Roots (`WittSizeLE.pow_of_pow`): in characteristic `p`, if `p ∤ e` and `|u₀| ≠ 0`, the size of
  `u ^ e` and `log |u₀|` bound the sizes of all powers `u ^ k`, for a unit also of the negative ones
  (`WittSizeLE.zpow_of_pow`).
* Clearing a denominator (`WittSizeLE.mem_ball_of_clear_denominator`): in characteristic `p`, the
  analogue of the bound for `u ^ e P(y / u)` in terms of `y` and `u`.
* Cauchy's estimate (`mem_ball_polydiscNorm`, `coeff_mem_ball_of_weight_le`) and the maximum
  principle (`eval_mem_ball_of_mem_ball_polydiscNorm`) for the Gauss norm on a polydisc
  (`polydiscNorm`).
* Small coefficients at the monomials of low weight (`HasSmallTerms`), and how to drop a weight
  that the polynomial bounds (`HasSmallTerms.of_mem_weightLE`).
* The nearest root (`WittJet.exists_root_wittSizeLE_sub_mul`): let `K` be algebraically closed of
  characteristic `p`, and let `f` over `W(K)` be nonconstant with simple roots modulo `p`. If
  `f(β)` is small, then `β` is near a root, up to a loss that grows with the size of `β`. The proof
  of the theorems of Roth and Ridout needs this.

Reference: Davis, Langer, Zink, *Overconvergent Witt vectors*, 2012 (arXiv 1008.0305v1), Def. 2.1,
Prop. 2.3, Lemma 2.25, Prop. 2.27.
-/

open MvPolynomial WittJet WittVector Real
open scoped NNReal

namespace Valuation

/-! ### The size of a Witt vector -/

section Jet

variable {p : ℕ} [Fact p.Prime] (K : Type*) {S ι : Type*} [CommRing K] [CommRing S] [Algebra K S]
  (v : Valuation S ℝ≥0) [v.IsTrivialOn K]

/-- The Witt vector `x` has size at most `c` in depth `n`: for `j < n` its `j`-th coordinate has
value at most `exp (p ^ j * c)`. This is a logarithmic bound for a Gauss norm on Witt vectors; the
Teichmüller vector of `a` has size at most `c` if `v a ≤ exp c`. A common bound for two vectors is
one for their sum (`IsIsobaricBelow.add`), and bounds add up in products (`IsIsobaricBelow.mul`). -/
abbrev WittSizeLE (n : ℕ) (c : ℝ) (x : WittVector p S) : Prop := x.IsIsobaricBelow (v.ball K) n c

variable {K v} {m n e : ℕ} {c c' t s γ d : ℝ} {x u : WittVector p S}
    {z : ι → WittVector p S} {τ : ι → ℝ}

omit [CommRing K] [Algebra K S] [v.IsTrivialOn K] in
theorem apply_coeff_zero_ne_zero_of_mul_eq_one (inverse : u * x = 1) : v (u.coeff 0) ≠ 0 :=
  ((IsUnit.of_mul_eq_one _ inverse).map (v.comap constantCoeff)).ne_zero

omit [CommRing K] [Algebra K S] [v.IsTrivialOn K] in
theorem log_coeff_zero_zpow (u : (WittVector p S)ˣ) (g : ℤ) :
    log (v ((u ^ g).val.coeff 0)) = g * log (v (u.val.coeff 0)) := by
  have power : v ((u ^ g).val.coeff 0) = v (u.val.coeff 0) ^ g :=
    map_zpow ((v.comap constantCoeff).toMonoidHom.comp (Units.coeHom _)) u g
  rw [power, NNReal.coe_zpow, log_zpow]

/-- In characteristic `p`, for a unit `u`, the `m`-th ghost component of `u ^ g` is
`u₀ ^ (g p ^ m)`. So multiplying by it moves the logarithmic radius `c` of a ball by
`g p ^ m log |u₀|`. -/
theorem ghostComponent_zpow_mul_mem_ball_iff [CharP S p] {u : (WittVector p S)ˣ} {g : ℤ} {a : S} :
    ghostComponent m (u ^ g).val * a ∈ v.ball K c ↔
      a ∈ v.ball K (c - g * log (v (u.val.coeff 0)) * p ^ m) := by
  simp [mul_mem_ball_iff, ghostComponent_eq_pow, log_coeff_zero_zpow, mul_comm (p ^ m : ℝ),
    apply_coeff_zero_ne_zero_of_mul_eq_one (u ^ g).mul_inv]

/-- A vector `x` has size at most `c` in depth `n` if and only if
`|xⱼ| ^ (p ^ (n - 1 - j)) ≤ exp (c p ^ (n - 1))` for all `j < n`. These powers of the coordinates
all have the weight of the last coordinate. -/
theorem wittSizeLE_iff_coeff_pow_mem_ball :
    v.WittSizeLE K n c x ↔ ∀ j < n, x.coeff j ^ p ^ (n - 1 - j) ∈ v.ball K (c * p ^ (n - 1)) := by
  refine forall₂_congr fun j hj ↦ ?_
  have weight_eq : c * p ^ (n - 1) = (p ^ (n - 1 - j) : ℕ) * p ^ j • c := by
    simp [← mul_assoc, pow_sub_mul_pow _ (Nat.le_sub_one_of_lt hj), mul_comm c]
  exact weight_eq ▸ (pow_mem_ball_iff (NeZero.ne _)).symm

/-- In characteristic `p` and depth `m + 1` a `p ^ m`-th power is a Teichmüller vector, so it has
the size of its first coordinate. -/
theorem wittSizeLE_pow_prime_pow [CharP S p] (y : WittVector p S) :
    v.WittSizeLE K (m + 1) (p ^ m * log (v (y.coeff 0))) (y ^ p ^ m) := by
  have head : ghostComponent m y ∈ v.ball K (p ^ m * log (v (y.coeff 0))) := by
    simpa [ghostComponent_eq_pow] using pow_mem_ball (mem_ball_log (y.coeff 0)) (p ^ m)
  exact .of_truncate_eq (.teichmuller head) (truncate_pow_prime_pow_eq_teichmuller y m)

namespace WittSizeLE

omit [Fact p.Prime] in
theorem mono (hx : v.WittSizeLE K n c x) (le : c ≤ c') : v.WittSizeLE K n c' x :=
  IsIsobaricBelow.mono ball_mono hx le

/-- In characteristic `p`, if `x` has size at most `c` in depth `n > 0`, then its ghost component
`x₀ ^ (p ^ (n - 1))` has value at most `exp (c p ^ (n - 1))`. -/
theorem ghostComponent_mem_ball [CharP S p] (hn : 0 < n) (hx : v.WittSizeLE K n c x) :
    ghostComponent (n - 1) x ∈ v.ball K (c * p ^ (n - 1)) := by
  simpa [mul_comm c] using hx.ghostComponent_mem hn (n - 1)

omit [Fact p.Prime] in
/-- If `x` has size at most `c ≥ 0` in a positive depth, then `log |x₀| ≤ c`, where `log 0 = 0`. -/
theorem log_le (hx : v.WittSizeLE K (m + 1) c x) (hc : 0 ≤ c) : log (v (x.coeff 0)) ≤ c := by
  obtain zero | ne := eq_or_ne (v (x.coeff 0)) 0
  · simpa [zero]
  · exact log_le_of_mem_ball ne (hx.coeff_zero_mem m.succ_pos)

/-- If the inverse `x` of `u` has size at most `c` in a positive depth, then `|u₀| ≥ exp (-c)`. -/
theorem exp_neg_le_of_mul_eq_one (hx : v.WittSizeLE K (m + 1) c x) (inverse : u * x = 1) :
    exp (-c) ≤ v (u.coeff 0) := by
  have inverse_le : v (x.coeff 0) ≤ exp c := hx.coeff_zero_mem m.succ_pos
  grw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _), ← inverse_le]
  simp [← NNReal.coe_mul, ← map_mul, ← mul_coeff_zero, inverse]

/-- If `x ^ (e + 1)` has size at most `c ≥ 0` in a positive depth, then `log |x₀| ≤ c`. -/
theorem log_le_of_pow (hx : v.WittSizeLE K (m + 1) c (x ^ (e + 1))) (hc : 0 ≤ c) :
    log (v (x.coeff 0)) ≤ c := by
  have power_le : (e + 1) * log (v (x.coeff 0)) ≤ c := by
    simpa [pow_coeff_zero] using hx.log_le hc
  nlinarith [e.cast_nonneg (α := ℝ)]

/-- **Division.** In characteristic `p` and depth `n ≤ m + 1`, let `u` have size at most `c`,
let `u ^ e x` have size at most `c'`, and let `|u₀| ≠ 0`. Then `x` has size at most
`c' + m c - (e + m) log |u₀|`. -/
theorem of_pow_mul [CharP S p] (hn : n ≤ m + 1) (hu : v.WittSizeLE K n c u) (ne : v (u.coeff 0) ≠ 0)
    (hx : v.WittSizeLE K n c' (u ^ e * x)) :
    v.WittSizeLE K n (c' + m * c - (e + m) * log (v (u.coeff 0))) x := fun j hj ↦ by
  have cleared : (u.coeff 0 ^ (e + m)) ^ p ^ j * x.coeff j ∈ v.ball K (p ^ j • (m • c + c')) :=
    coeff_teichmuller_mul _ x j ▸ hu.teichmuller_pow_mul hn hx j hj
  have log_factor : log (v ((u.coeff 0 ^ (e + m)) ^ p ^ j)) =
      p ^ j * ((e + m) * log (v (u.coeff 0))) := by simp
  refine ball_mono (le_of_eq ?_) (mul_mem_ball_iff.1 cleared (by simp [ne]))
  rw [log_factor]
  ring

/-- **Roots.** In characteristic `p` and depth `m + 1`, let `u ^ e` have size at most `c`, with
`p ∤ e` and `|u₀| ≠ 0`, and put `L = log |u₀|`. Then each power `u ^ k` has size at most
`k L + m (c - e L)`: the size of its first coordinate, plus `m` times the excess of `c` over the
size of the first coordinate of `u ^ e`. For `k = 1` this bounds the root `u` of `u ^ e`. -/
theorem pow_of_pow [CharP S p] (he : ¬ p ∣ e) (hu : v.WittSizeLE K (m + 1) c (u ^ e))
    (ne : v (u.coeff 0) ≠ 0) (k : ℕ) : v.WittSizeLE K (m + 1)
      (k * log (v (u.coeff 0)) + m * (c - e * log (v (u.coeff 0)))) (u ^ k) := by
  -- As `e` is invertible modulo `p ^ m`, some product `(u ^ e) ^ f * u ^ k` is a `p ^ m`-th power.
  -- Divide it by `(u ^ e) ^ f`.
  obtain ⟨f, t, eq⟩ : ∃ f, p ^ m ∣ e * f + k := by
    have coprime : e.Coprime (p ^ m) := (Fact.out : p.Prime).coprime_pow_of_not_dvd he
    use ((e : ZMod (p ^ m))⁻¹ * -k).val
    rw [← ZMod.natCast_eq_zero_iff]
    simp [← mul_assoc, ZMod.coe_mul_inv_eq_one e coprime]
  have product : v.WittSizeLE K (m + 1) (p ^ m * (t * log (v (u.coeff 0))))
      ((u ^ e) ^ f * u ^ k) := by
    rw [← pow_mul, ← pow_add, eq, pow_mul']
    simpa [pow_coeff_zero] using wittSizeLE_pow_prime_pow (v := v) (u ^ t)
  refine (hu.of_pow_mul le_rfl (by simp [pow_coeff_zero, ne]) product).mono (le_of_eq ?_)
  rify at eq
  rw [pow_coeff_zero, map_pow, NNReal.coe_pow, log_pow]
  linear_combination -log (v (u.coeff 0)) * eq

/-- The bound of `pow_of_pow` holds for all integer powers of a unit. In characteristic `p` and
depth `m + 1`, let `u ^ e` have size at most `c`, with `p ∤ e`. Then `u ^ k` has size at most
`k log |u₀| + m (c - e log |u₀|)` for every integer `k`. -/
theorem zpow_of_pow [CharP S p] {u : (WittVector p S)ˣ} (he : ¬ p ∣ e)
    (hu : v.WittSizeLE K (m + 1) c (u.val ^ e)) (k : ℤ) : v.WittSizeLE K (m + 1)
      (k * log (v (u.val.coeff 0)) + m * (c - e * log (v (u.val.coeff 0)))) (u ^ k).val := by
  -- Divide `k` by `p ^ m` with remainder; the `p ^ m`-th power costs nothing.
  obtain ⟨t, r, rfl⟩ : ∃ (t : ℤ) (r : ℕ), t * (p ^ m : ℕ) + r = k :=
    ⟨_, _, (Int.divModEquiv (p ^ m)).symm_apply_apply k⟩
  have split : (u ^ (t * (p ^ m : ℕ) + r)).val = (u ^ t).val ^ p ^ m * u.val ^ r := by
    simp only [zpow_add, zpow_mul, zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]
  rw [split]
  refine .mono ((wittSizeLE_pow_prime_pow _).mul
    (hu.pow_of_pow he (apply_coeff_zero_ne_zero_of_mul_eq_one u.mul_inv) r)) (le_of_eq ?_)
  push_cast [log_coeff_zero_zpow]
  ring

/-- In characteristic `p` and depth `m + 1`, let the unit `u` have size at most `c`. Then `u ^ k`
has size at most `k log |u₀| + m (c - log |u₀|)` for every integer `k`. -/
theorem zpow [CharP S p] {u : (WittVector p S)ˣ} (hu : v.WittSizeLE K (m + 1) c u.val) (k : ℤ) :
    v.WittSizeLE K (m + 1) (k * log (v (u.val.coeff 0)) + m * (c - log (v (u.val.coeff 0))))
      (u ^ k).val := by
  simpa using zpow_of_pow (Fact.out : p.Prime).not_dvd_one (by simpa) k

/-- **Clearing a denominator**, in characteristic `p`. Take sizes in depth `n > 0`, put
`q = p ^ (n - 1)`, and let `e > 0`. Let `u` have size at most `c`, and the numerators
`u ^ w l * z l` of Witt vectors `z l` size at most `τ l + w l * c`. Suppose that
`|a| ≤ exp ((γ + e s) q)` for each `s ≥ 0` such that all `z l` have size at most
`τ l + (w l + n) s`. Then `|u₀ ^ (q e) * a| ≤ exp ((γ + e c) q)`, where `u₀ ^ q` is
`ghostComponent (n - 1) u`.

The hypothesis on `a` says that it is bounded like a polynomial of weighted degree `e` in the `z l`,
where `z l` has the weight `w l + n`; the term `n` covers the loss in `of_pow_mul`. The model is
`a = P(z)` with `P` over `K`, `z = y / u`, `n = w = 1` and `τ = γ = 0`: if `|u|` and `|y|` are at
most `exp c`, then `|u ^ e P(y / u)| ≤ exp (e c)`. This holds for `deg P ≤ e`, but the theorem
covers only `deg P ≤ e / 2`. The offset `τ l` is an extra allowance for the size of `z l`, and `γ`
is what these allowances add to the bound for `a`; in the Witt vanishing theorem both come with a
chart. -/
theorem mem_ball_of_clear_denominator [CharP S p] (hn : 0 < n) (he : 0 < e)
    (hu : v.WittSizeLE K n c u) {w : ι → ℕ}
    (hz : ∀ l, v.WittSizeLE K n (τ l + w l * c) (u ^ w l * z l)) {a : S}
    (ha : ∀ s ≥ 0, (∀ l, v.WittSizeLE K n (τ l + (w l + n) * s) (z l)) →
      a ∈ v.ball K ((γ + e * s) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  -- It suffices to show `log |a| ≤ (γ + e c) q - log |u₀ ^ (q e)|` when `|u₀| ≠ 0`. Division by `u`
  -- bounds the `z l` with `s = c - log |u₀|`, and for this `s` the hypothesis gives that bound.
  refine mul_mem_ball_iff.2 fun ne_pow ↦ ?_
  have ne : v (u.coeff 0) ≠ 0 := by simpa [ghostComponent_eq_pow, he.ne', NeZero.ne p] using ne_pow
  set size := log (v (u.coeff 0))
  have size_le : size ≤ c := log_le_of_mem_ball ne (hu.coeff_zero_mem hn)
  have a_mem : a ∈ v.ball K ((γ + e * (c - size)) * p ^ (n - 1)) :=
    ha _ (sub_nonneg.2 size_le) fun l ↦
      (hu.of_pow_mul n.le_succ ne (hz l)).mono (le_of_eq (by ring))
  -- The logarithm of the value of `u₀ ^ (q e)` is `e q size`.
  refine ball_mono (le_of_eq ?_) a_mem
  simp [ghostComponent_eq_pow, size]
  ring

/-- **Clearing a common denominator.** In characteristic `p` and depth `n > 0`, let `a` be bounded
like a polynomial of degree `k` in Witt vectors `z l`, with the offsets `τ l` and `γ` of
`mem_ball_of_clear_denominator`. Let `u` have size at most `c`, and `u * z l` at most `τ l + c`.
Then `e > 0` factors `u` clear `a` if `e ≥ k (1 + n)`, as division of Witt vectors takes `1 + n`
factors for each degree. -/
theorem mem_ball_of_common_denominator [CharP S p] (hn : 0 < n) (he : 0 < e) {k : ℕ}
    (le : k * (1 + n) ≤ e) (hu : v.WittSizeLE K n c u)
    (hz : ∀ l, v.WittSizeLE K n (τ l + c) (u * z l)) {a : S}
    (ha : ∀ r ≥ 0, (∀ l, v.WittSizeLE K n (τ l + r) (z l)) →
      a ∈ v.ball K ((γ + k * r) * p ^ (n - 1))) :
    ghostComponent (n - 1) u ^ e * a ∈ v.ball K ((γ + e * c) * p ^ (n - 1)) := by
  -- Give all `z l` the weight one, and use the hypothesis with `r = (1 + n) s`.
  refine hu.mem_ball_of_clear_denominator (w := 1) hn he (by simpa using hz) fun s hs z_le ↦ ?_
  have mem : a ∈ v.ball K ((γ + k * ((1 + n) * s)) * p ^ (n - 1)) :=
    ha _ (by positivity) (by simpa using z_le)
  refine ball_mono ?_ mem
  grw [← le, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc (k : ℝ)]

end WittSizeLE

end Jet

/-! ### Polydiscs -/

section Polydisc

variable {K S T σ : Type*} [CommRing K] [CommRing S] [CommRing T] [Algebra K S] [Algebra K T]
  (v : Valuation S ℝ≥0) (p n : ℕ) (w : σ → ℝ)

/-- The Gauss norm of jet polynomials on the polydisc where the `l`-th Witt vector has size at most
`w l`, so that its `j`-th coordinate has the radius `exp (p ^ j w l)`. It is the maximum over all
`I` of `|F.coeff I| * exp d`, where `d` is the `w`-weight of `I` (`coordWeight`). -/
noncomputable def polydiscNorm : Valuation (JetRing S σ n) ℝ≥0 :=
  v.monoidGauss ⟨fun I ↦ (exp (I.weight (coordWeight p n w))).toNNReal, by simp,
    by simp [exp_add, toNNReal_mul, exp_nonneg]⟩

variable {v p n w}

@[simp] theorem polydiscNorm_C (a : S) : v.polydiscNorm p n w (C a) = v a :=
  (v.supTerms_single ..).trans (by simp)

@[simp] theorem coe_polydiscNorm_X (s) :
    v.polydiscNorm p n w (X s) = exp (coordWeight p n w s) :=
  (congrArg _ (v.supTerms_single ..)).trans (by simp [Finsupp.weight_single, exp_nonneg])

variable [v.IsTrivialOn K] {v' : Valuation T ℝ≥0} [v'.IsTrivialOn K] {c : ℝ}
  {F : JetRing S σ n}

instance : (v.polydiscNorm p n w).IsTrivialOn K :=
  ⟨fun a ha ↦ (polydiscNorm_C _).trans (IsTrivialOn.eq_one a ha)⟩

/-- **Cauchy's estimate** and its converse: a jet polynomial has norm at most `exp c` on the
polydisc of radii `exp w` if and only if its coefficient at each `I` has value at most
`exp (c - d)`, where `d` is the `w`-weight of `I`. -/
theorem mem_ball_polydiscNorm : F ∈ (v.polydiscNorm p n w).ball K c ↔
    ∀ I : WittIndex σ n →₀ ℕ, F.coeff I ∈ v.ball K (c - I.weight (coordWeight p n w)) := by
  rw [mem_ball, ← le_toNNReal_iff_coe_le (exp_nonneg c)]
  refine (v.supTerms_le_iff _).trans ?_
  simp [mem_ball, ← NNReal.coe_le_coe, exp_nonneg, exp_sub, le_div_iff₀, exp_pos]

/-- **Cauchy's estimate**, by order and weight. For `r, s ≥ 0`, on the polydisc of radii
`exp (-(r + s ℓ k))` the coefficient of a monomial of order at most `j` and `ℓ`-weight at most `γ`
exceeds the norm by at most the factor `exp (j r + s γ)`. -/
theorem coeff_mem_ball_of_weight_le {ℓ : σ → ℝ} {r s j γ : ℝ} {I}
    (hF : F ∈ (v.polydiscNorm p n fun k ↦ -(r + s * ℓ k)).ball K c) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (low : monomialWeight p I ≤ j) (light : I.weight (coordWeight p n ℓ) ≤ γ) :
    F.coeff I ∈ v.ball K (c + (j * r + s * γ)) := by
  have weight_eq : I.weight (coordWeight p n fun k ↦ -(r + s * ℓ k)) =
      -(monomialWeight p I * r + s * I.weight (coordWeight p n ℓ)) := by
    simp [Finsupp.weight_apply, Finsupp.sum, coordWeight, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_add_distrib, mul_assoc, mul_left_comm, add_comm]
  refine ball_mono ?_ (mem_ball_polydiscNorm.1 hF I)
  grw [weight_eq, sub_neg_eq_add, low, light]

/-- **Maximum principle.** Let `F` have norm at most `exp c` on the polydisc of radii `exp w`,
and let `v'` extend `v` to an `S`-algebra. Then `v' (F z) ≤ exp c` at each point `z` of the
polydisc, that is, whenever each `z l` has size at most `w l` for `v'`. -/
theorem eval_mem_ball_of_mem_ball_polydiscNorm [Algebra S T]
    (extends_eq : ∀ a, v' (algebraMap S T a) = v a) {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) (hF : F ∈ (v.polydiscNorm p n w).ball K c) :
    WittJet.eval S n z F ∈ v'.ball K c := by
  rw [WittJet.eval, aeval_def, eval₂_eq]
  refine sum_mem fun I _ ↦ ?_
  have coeff_mem : algebraMap S T (F.coeff I) ∈ v'.ball K (c - I.weight (coordWeight p n w)) := by
    simpa only [mem_ball, extends_eq] using mem_ball_polydiscNorm.1 hF I
  have monomial_mem :
      ∏ i ∈ I.support, (z i.1).coeff i.2 ^ I i ∈ v'.ball K (I.weight (coordWeight p n w)) :=
    SetLike.prod_pow_mem_graded _ _ _ _ fun ⟨l, j, hj⟩ _ ↦ hz l j hj
  simpa using mul_mem_ball coeff_mem monomial_mem

/-- The `l`-th vector of variables has size at most `w l` on the polydisc of radii `exp w`. -/
theorem wittSizeLE_genericWittPoint (l : σ) :
    (v.polydiscNorm p n w).WittSizeLE K n (w l) (genericWittPoint p S n l) :=
  isIsobaricBelow_genericWittPoint fun j ↦ by simp [mem_ball, coordWeight]

/-! ### Small terms -/

variable {M : Type*} [AddCommMonoid M] {ω ω' ω₀ : σ → M} {A A' : Set M}

variable (v K p ω A) in
/-- The terms of `F` with weight in `A` are small: give the `l`-th Witt vector the weight `ω l`;
then the monomials whose weight lies in `A` have coefficients of value at most `exp c`. In use `A`
is a lower set. For `ω = 1` and `A = {a | a < t}` this is approximate vanishing to the order `t` at
the origin. -/
def HasSmallTerms (c : ℝ) (F : JetRing S σ n) : Prop :=
  ∀ I : WittIndex σ n →₀ ℕ, I.weight (coordWeight p n ω) ∈ A → F.coeff I ∈ v.ball K c

theorem HasSmallTerms.mono {s : ℝ} (small : v.HasSmallTerms K p ω A c F) (le : c ≤ s) :
    v.HasSmallTerms K p ω A s F :=
  fun I mem ↦ ball_mono le (small I mem)

/-- **Dropping a weight that `F` bounds.** Let the terms of `F` be small whose weight for `ω + ω'`
lies in the lower set `A`, and let `F` have weight at most `b` for `ω'`. If `A' + b ⊆ A`, then the
terms are small whose weight for `ω` lies in `A'`. -/
theorem HasSmallTerms.of_mem_weightLE [PartialOrder M] [IsOrderedAddMonoid M] {b : M}
    (small : v.HasSmallTerms K p ω₀ A c F) (lower : IsLowerSet A) (eq : ∀ l, ω₀ l = ω l + ω' l)
    (hF : F ∈ weightLE S (coordWeight p n ω') b) (hA : ∀ a ∈ A', a + b ∈ A) :
    v.HasSmallTerms K p ω A' c F := fun I mem ↦ by
  by_cases! occurs : I ∉ F.support
  · simp [notMem_support_iff.1 occurs]
  refine small I (lower ?_ (hA _ mem))
  grw [funext eq, weight_coordWeight_add, mem_weightLE.1 hF I occurs]

/-! ### Extension of the valued ring -/

variable [Fact p.Prime] {f : S →+* T} (extends_eq : ∀ a, v' (f a) = v a)
include extends_eq

/-- Sizes are kept by a ring map `f` that keeps values, such as the map to an extension of the
valued ring, or the inclusion of the constants in the polynomials on a polydisc. -/
theorem WittSizeLE.map {y : WittVector p S} (hy : v.WittSizeLE K n c y) :
    v'.WittSizeLE K n c (y.map f) :=
  fun j hj ↦ by simpa [mem_ball, extends_eq] using hy j hj

/-- At a point `z` of the polydisc of radii `exp w`, the linear form `∑ a l * z l` has size at
most `c` if each `a l` has size at most `c - w l`. -/
theorem wittSizeLE_dotProduct [Fintype σ] {z : σ → WittVector p T}
    (hz : ∀ l, v'.WittSizeLE K n (w l) (z l)) {a : σ → WittVector p S}
    (ha : ∀ l, v.WittSizeLE K n (c - w l) (a l)) :
    v'.WittSizeLE K n c (WittVector.map f ∘ a ⬝ᵥ z) :=
  .sum fun l _ ↦ by simpa using ((ha l).map extends_eq).mul (hz l)

end Polydisc

/-! ### The trivial valuation -/

section Trivial

variable {K S σ : Type*} [Field K] [CommRing S] [IsDomain S] [Algebra K S]
    [DecidablePred fun a : S ↦ a = 0]

instance : (1 : Valuation S ℝ≥0).IsTrivialOn K := ⟨fun a ha ↦ by simp [one_apply_def, ha]⟩

theorem mem_ball_one {a : S} {c : ℝ} : a ∈ (1 : Valuation S ℝ≥0).ball K c ↔ (a ≠ 0 → 0 ≤ c) := by
  by_cases zero : a = 0 <;> simp [zero, mem_ball, one_apply_def]

end Trivial

end Valuation

/-! ### The nearest root -/

variable {K S : Type*} [Field K] [IsAlgClosed K] [CommRing S] [Algebra K S] {v : Valuation S ℝ≥0}
  [v.IsTrivialOn K]

open Polynomial in
/-- **The nearest root**, at a valuation that is trivial on an algebraically closed field `K`. Let
`f` be a nonconstant polynomial over `K` with simple roots, and `b ∈ S`. Then `f = (T - a) g` with
`|g(b)| ≥ 1` for some root `a`, so that `|b - a| ≤ |f(b)|`. -/
theorem Valuation.exists_isRoot_one_le_aeval {f : K[X]} (degree_ne : f.degree ≠ 0)
    (separable : f.Separable) (b : S) :
    ∃ a, f.IsRoot a ∧ ∀ g, f = (.X - .C a) * g → 1 ≤ v (g.aeval b) := by
  -- Take the root `a` nearest to `b`. The other roots `a'`, those of `g`, have the distance one
  -- from `a`, so at least one from `b`.
  let l (a : K) := b - algebraMap K S a
  obtain ⟨a, root, nearest⟩ := Set.exists_min_image _ (v <| l ·)
    (finite_setOfPred_isRoot separable.ne_zero) (IsAlgClosed.exists_root _ degree_ne)
  refine ⟨a, root, ?_⟩
  rintro g rfl
  have not_root : ¬g.IsRoot a := by simpa using separable.aeval_derivative_ne_zero root
  have far (a') (ha' : a' ∈ g.roots) := calc
    1 = v (algebraMap K S (a' - a)) :=
      (IsTrivialOn.eq_one _ (sub_ne_zero.2 (ne_of_mem_of_not_mem ha' (by simp_all)))).symm
    _ = v (l a - l a') := by simp [l]
    _ ≤ v (l a') := v.map_sub_le (nearest a' (by simp_all)) le_rfl
  have lead : v (algebraMap K S g.leadingCoeff) = 1 := IsTrivialOn.eq_one _ fun _ ↦ by simp_all
  rw [(IsAlgClosed.splits g).eq_prod_roots]
  simpa [map_multiset_prod, lead, l] using
    Multiset.one_le_prod_of_one_le (Multiset.forall_mem_map_iff.2 far)

open Valuation Polynomial in
/-- **The nearest root in Witt vectors.** Take sizes of the first `m + 1` coordinates
(`WittSizeLE`), in characteristic `p`. Let `f` be a polynomial over `W(K)` of degree at most `d`
whose reduction modulo `p` is not constant and has simple roots, and let `β` have size at most
`s ≥ 0`. Then `f` has a root `α` in `W(K)` such that, for every Witt vector `y`, if `f(β) y` has
size at most `r`, then `(β - α) y` has size at most `r + m d s`. For `m > 0` the size of a product
is not determined by the sizes of its factors, so the comparison is stated with an arbitrary factor
`y`; one may take `y = 1`. -/
theorem WittJet.exists_root_wittSizeLE_sub_mul {p m d : ℕ} [Fact p.Prime] [CharP K p] [CharP S p]
    {f : (WittVector p K)[X]} (degree_le : f.natDegree ≤ d)
    (degree_ne : (f.map WittVector.constantCoeff).degree ≠ 0)
    (separable : (f.map WittVector.constantCoeff).Separable) {s : ℝ} (hs : 0 ≤ s)
    {β : WittVector p S} (hβ : v.WittSizeLE K (m + 1) s β) :
    ∃ α : f.rootSet (WittVector p K), ∀ r y,
      v.WittSizeLE K (m + 1) r (f.eval₂ (WittVector.map (algebraMap K S)) β * y) →
        v.WittSizeLE K (m + 1) (r + m * (d * s)) ((β - map (algebraMap K S) α.1) * y) := by
  -- Lift the root of the reduction that is nearest to `β₀` to a root `α`, by Hensel's lemma.
  obtain ⟨a, root, nearest⟩ := v.exists_isRoot_one_le_aeval degree_ne separable (β.coeff 0)
  obtain ⟨α, lift, rfl⟩ := exists_isRoot_lift (constantCoeff_surjective p) root
    (separable.aeval_derivative_ne_zero root)
  have ne_zero : f ≠ 0 := ne_zero_of_map (f := mapRingHom _) separable.ne_zero
  refine ⟨⟨α, (mem_rootSet_of_ne ne_zero).2 lift⟩, fun r y small ↦ ?_⟩
  -- With `f = (T - α) g` and `U = g(β)` we have `|U₀| ≥ 1`. So division by `U` costs only `m` times
  -- its size `d s`.
  obtain ⟨g, rfl⟩ := dvd_iff_isRoot.2 lift
  let U := g.eval₂ (WittVector.map (algebraMap K S)) β
  have coeff_eq : (g.map WittVector.constantCoeff).aeval (β.coeff 0) = U.coeff 0 :=
    (g.eval₂_map ..).trans (g.hom_eval₂ (WittVector.map _) WittVector.constantCoeff β).symm
  have one_le : 1 ≤ v (U.coeff 0) := coeff_eq ▸ nearest _ (by simp)
  have g_le : g.natDegree ≤ d := (natDegree_le_of_dvd (dvd_mul_left ..) ne_zero).trans degree_le
  have hU : v.WittSizeLE K (m + 1) (d * s) U := .sum fun i hi ↦ by
    -- The term `gᵢ β ^ i` has the size `i s`.
    refine WittSizeLE.mono ((IsIsobaricBelow.const _).mul (hβ.pow i)) ?_
    grw [zero_add, nsmul_eq_mul, le_natDegree_of_mem_supp i hi, g_le]
  have quotient_le : v.WittSizeLE K (m + 1) (r + m * (d * s) - ((1 : ℕ) + m) * log (v (U.coeff 0)))
      ((β - map (algebraMap K S) α) * y) := hU.of_pow_mul le_rfl (one_pos.trans_le one_le).ne'
    (by simpa [U, mul_left_comm, mul_assoc] using small)
  exact quotient_le.mono (sub_le_self _ (mul_nonneg (by positivity) (log_nonneg one_le)))
