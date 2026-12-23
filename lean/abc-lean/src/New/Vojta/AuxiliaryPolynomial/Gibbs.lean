import Lib.Analysis.Integral.Tonelli

/-!
# The weight of a random monomial in Witt coordinates

This file supplies the probabilities for the count of unknowns against conditions in
`AuxiliaryPolynomial.Main`, which has the plan of the folder; the glossary is below. It is plain
probability. Let `p ≥ 2`, `m ∈ ℕ` and `β > 0`. A monomial `∏ x_i ^ α_i` in the
coordinates `i = 1, …, m` has the weight `U = ∑ p ^ i * α_i` and the level `S = ∑ i * p ^ i * α_i`.
Draw `α` with probability proportional to `exp (-β S)`. Then `β * p ^ i * α_i` is `E_i / i` rounded
down to a multiple of `β p ^ i`, for independent exponential variables `E_i` of rate one. The sum
`∑ E_i / i` has the law of the maximum of `m` such variables (Rényi), so it is `log m + O(1)`. Upper
tail: `P(U ≥ c) ≤ m exp (-β c)` for `m > 0` (`gibbsMean_tail_le_tailBound`); this bounds the
conditions for a pole. Lower tail: the mean of `(c - U)₊`, which counts monomials of weight below
`c`, is `O(1 / β)` if `β (c + 2 p ^ m)` is near `log m` (`meanDeficit_le`). Both follow by
induction on `m`. For abc `β p ^ m = log 2 / 512`, so the rounding is small and the degree
`U / p ^ m` is `512 log₂ m + O(1)`. Both `D` and `M` in `dx ^ D x ^ (M - D)` are taken of this size,
so `M / D → 1`. The law is the Boltzmann measure `q ^ |λ|`, `q = exp (-β)`, on the partitions `λ`
with parts at most `m` in which the part `i` occurs `p ^ i * α_i` times.

## Glossary

* jet polynomial (`WittJet.JetRing`): a polynomial in the coordinates `0, …, m` of Witt vectors.
* weight: the coordinate `i` has the weight `p ^ i`. `WittJet.multidegree` lists the weights of a
  monomial in each vector, and `higherWeight` is the weight `U` in the coordinates `1, …, m`.
* degree: weight divided by `p ^ m`, so that `x_m` and `ū = u₀ ^ p ^ m` have degree one.
* level (`WittJet.levelWeight`): the coordinate `i` has the level `i p ^ i`. For `m = 2` the
  monomials `x₀ ^ p`, `x₁`, `x₂` have the weights `p`, `p`, `p ^ 2`, the degrees `1 / p`, `1 / p`,
  `1` and the levels `0`, `p`, `2 p ^ 2`.
* Gibbs law (`gibbsProb`): probability proportional to `exp (-β S)`, for any levels of the
  variables.
* Gibbs mean (`gibbsMean`): the mean of a function of `U` under the law above.
* mean deficit (`meanDeficit`): `E(c)`, the Gibbs mean of `(c - U)₊`.
* tail bound (`tailBound`): `m exp (-β c)`, a bound for the probability of `U ≥ c` if `m > 0`.

The rest is for the later files.

* expected size (`expectedCard`): the sum of `exp (-β S)` over a set of monomials, normalised.
* cost (`CostLE`): the expected size of conditions "the monomial `a` does not occur in `L P`" that
  ensure a property of `P`.
* pole of order at most `a` along `x = u ^ e w` (`WittJet.HasPoleOrderLE`): `ū ^ a F(u ^ e w)` is a
  jet polynomial in `u` and `w`.
* slice (`WittJet.slicePullback`): the substitution `x = u ^ n w` on the hyperplane `w i = 1`.
* auxiliary polynomial: a nonzero one with given degrees and poles (`poleOrder`) at given points;
  `WittJet.IsAuxiliary` is the condition at one point, moved to the origin.

Reference: Rényi, On the theory of order statistics, 1953 (sum of E_j/j has the law of a maximum of
exponentials); here in discrete form. Fristedt, The structure of random partitions of large
integers, 1993 (independent geometric multiplicities).
-/

open Real Function
open ENNReal (ofReal)
open scoped ENNReal

noncomputable section

namespace JetCount

section Law

variable {σ : Type*} [Fintype σ] {ω : σ → ℕ} {β : ℝ}

variable (ω β) in
/-- The Gibbs law for variables `v` with the levels `ω v`: the probability that a random monomial
has the exponents `a v` in the variables of positive level, when these are independent and
geometric with the rates `ω v * β`. It is proportional to `exp (-β S)` for the level
`S = ∑ ω v * a v` of the monomial (`gibbsProb_eq`). -/
def gibbsProb (a : σ → ℕ) : ℝ≥0∞ := ∏ v with ω v ≠ 0, geometricProb (ω v * β) (a v)

/-- The probability of a monomial `a` is `C exp (-β S)` for its level `S = a.weight ω`, where `C` is
the probability of the monomial `1`. -/
theorem gibbsProb_eq (a : σ →₀ ℕ) :
    gibbsProb ω β a = gibbsProb ω β 0 * ofReal (exp (-β)) ^ a.weight ω := by
  have ratio_eq (v) : ofReal (exp (-(ω v * β))) = ofReal (exp (-β)) ^ ω v := by
    rw [← ENNReal.ofReal_pow (exp_nonneg _), ← exp_nat_mul, mul_neg]
  have weight_eq : ∑ v with ω v ≠ 0, a v * ω v = a.weight ω := by
    simp +contextual [Finset.sum_filter_of_ne, Finsupp.weight_eq_sum]
  simp only [gibbsProb, geometricProb, ratio_eq, Finset.prod_mul_distrib, ← pow_mul',
    Finset.prod_pow_eq_pow_sum, weight_eq, Pi.zero_apply, pow_zero, mul_one]

/-- If all levels are positive, the Gibbs law has total mass one. -/
theorem tsum_gibbsProb (hω : ∀ v, ω v ≠ 0) (hβ : 0 < β) : ∑' a, gibbsProb ω β a = 1 := by
  have total (v) : ∑' n, geometricProb (ω v * β) n = 1 := by
    simpa using tsum_ite_geometricProb_eq (by positivity [hω v]) 0
  simp [gibbsProb, hω, ENNReal.tsum_pi_prod fun v ↦ geometricProb (ω v * β), total]

end Law

variable (p : ℕ) {m : ℕ} (β : ℝ)

/-- The weight `U = ∑ p ^ i * α_i` of a monomial with exponents `α` in the Witt coordinates
`i = 1, …, m`; the entry `j : Fin m` belongs to the coordinate `i = j + 1`. With the exponent of the
coordinate `0` added, it is the `WittJet.multidegree` of a monomial in one Witt vector. -/
def higherWeight (α : Fin m → ℕ) : ℕ := ∑ j : Fin m, p ^ (j + 1 : ℕ) * α j

variable (m) in
/-- The expectation of `f U` for a random monomial in the Witt coordinates `i = 1, …, m`. Its
exponents `α` follow the Gibbs law with the parameter `β` in which the coordinate `i = j + 1` has
the level `i p ^ i`, and `U = ∑ p ^ i * α_i` is its weight (`higherWeight`). Expected numbers of
unknowns and of conditions are products of such means. -/
def gibbsMean (f : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' α : Fin m → ℕ,
  gibbsProb (fun j : Fin m ↦ (j + 1) * p ^ (j + 1 : ℕ)) β α * f (higherWeight p α)

variable (m) in
/-- The mean `E(c)` of the deficit `(c - U)₊` under the Gibbs law. It counts the monomials of weight
below `c` in the coordinates `0, …, m`: if the coordinates `1, …, m` contribute the weight `U`, then
`(c - U)₊` exponents remain for the coordinate `0`. -/
def meanDeficit (c : ℕ) : ℝ≥0∞ := gibbsMean p m β fun n ↦ (c - n : ℕ)

variable (m) in
/-- The number `m exp (-β c)`, for `m > 0` a bound for the Gibbs probability of `U ≥ c`
(`gibbsMean_tail_le_tailBound`). It is the union bound for the maximum of `m` exponential variables
of rate `β`, and it counts the conditions for a pole. -/
def tailBound (c : ℝ) : ℝ≥0∞ := ofReal (m * exp (-β * c))

variable {p β} {f g : ℕ → ℝ≥0∞}

/-- Without coordinates the weight is zero. -/
theorem gibbsMean_zero : gibbsMean p 0 β f = f 0 := by simp [gibbsMean, gibbsProb, higherWeight]

/-- The expectation is monotone. -/
@[gcongr]
theorem gibbsMean_mono (le : ∀ n, f n ≤ g n) : gibbsMean p m β f ≤ gibbsMean p m β g :=
  tsum_le_tsum fun _ ↦ mul_le_mul_right (le _) _

/-- The expectation is additive. -/
theorem gibbsMean_add :
    gibbsMean p m β (fun n ↦ f n + g n) = gibbsMean p m β f + gibbsMean p m β g := by
  simp only [gibbsMean, mul_add, tsum_add]

/-- Constant factors leave the expectation. -/
theorem gibbsMean_const_mul (c : ℝ≥0∞) :
    gibbsMean p m β (fun n ↦ c * f n) = c * gibbsMean p m β f := by
  simp only [gibbsMean, mul_left_comm _ c, ENNReal.tsum_mul_left]

/-- The mean deficit is convex and monotone: up to the midpoint of `c` and `c'` it is at most the
average of its values there. -/
theorem two_mul_meanDeficit_le {c c' t : ℕ} (le : 2 * t ≤ c + c') :
    2 * meanDeficit p m β t ≤ meanDeficit p m β c + meanDeficit p m β c' := by
  simp only [meanDeficit, ← gibbsMean_const_mul, ← gibbsMean_add]
  exact gibbsMean_mono fun n ↦ mod_cast by omega

variable [NeZero p] (hβ : 0 < β)

/-- The mean for the coordinates `1, …, m + 1`: fix the exponent `a` of the last one, take the mean
over the others, and then that over `a`. -/
theorem gibbsMean_succ : gibbsMean p (m + 1) β f =
    ∑' a, geometricProb ((m + 1) * (β * p ^ (m + 1))) a *
      gibbsMean p m β fun n ↦ f (n + p ^ (m + 1) * a) := by
  -- Split each exponent vector into its last entry and the others. All levels are positive, so the
  -- probability is a product over all entries.
  simp only [gibbsMean, ← ENNReal.tsum_mul_left]
  rw [← (Fin.snocEquiv _).tsum_eq, tsum_prod']
  simp [gibbsProb, higherWeight, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc, mul_assoc,
    mul_left_comm, mul_comm β, NeZero.ne p]

include hβ

/-- The Gibbs law has total mass one, so a constant is its own expectation. -/
theorem gibbsMean_const (c : ℝ≥0∞) : gibbsMean p m β (fun _ ↦ c) = c := by
  rw [gibbsMean, ENNReal.tsum_mul_right, tsum_gibbsProb (by simp [NeZero.ne p]) hβ, one_mul]

/-- The deficit `(c - U)₊` is at most `c`, and so is its mean. -/
theorem meanDeficit_le_self (c : ℕ) : meanDeficit p m β c ≤ c := by
  grw [meanDeficit, Nat.sub_le, gibbsMean_const hβ]

/-! ### The tails

Both bounds are proved by induction on the number `m` of coordinates, for all thresholds `c` at
once. -/

/-- **Adding a coordinate.** Let `U` be the weight of a random monomial in Witt coordinates. Suppose
that in the coordinates `1, …, m` the mean of `f (U + s)` is at most `A exp (-k β s)` for all shifts
`s`, where `k > -(m + 1)`. Then with one more coordinate the mean of `f U` is at most any
`A' ≥ A (m + 1) / (m + 1 + k) * exp (k⁺ β p ^ (m + 1))`. The fraction is what an exponential
variable in the place of the last exponent would give; the last factor pays for rounding it to an
integer. -/
theorem gibbsMean_succ_le {k A A' : ℝ} (hk : 0 < m + 1 + k)
    (hA' : A * ((m + 1) / (m + 1 + k) * exp (max k 0 * (β * p ^ (m + 1)))) ≤ A')
    (mean_le : ∀ s : ℕ, gibbsMean p m β (f <| · + s) ≤ ofReal (A * exp (-(k * β * s)))) :
    gibbsMean p (m + 1) β f ≤ ofReal A' := by
  -- The last exponent `a` has the rate `(m + 1) t`, and it adds `t a` to `β U`.
  set t := β * p ^ (m + 1)
  have t_pos : 0 < t := by positivity [NeZero.pos p]
  calc _ ≤ ofReal A * ∑' a, geometricProb ((m + 1) * t) a * ofReal (exp (-(k * t * a))) := by
        grw [gibbsMean_succ, mean_le]
        simp [t, ENNReal.ofReal_mul' (exp_nonneg _), ← ENNReal.tsum_mul_left, mul_left_comm,
          mul_assoc]
    _ ≤ ofReal A * ofReal ((m + 1) / (m + 1 + k) * exp (max k 0 * t)) := by
        grw [tsum_geometricProb_mul_exp_le (by positivity) (by nlinarith), ← add_mul,
          mul_div_mul_right _ _ t_pos.ne', max_mul_of_nonneg _ _ t_pos.le, zero_mul]
    _ ≤ _ := by grw [← ENNReal.ofReal_mul' (by positivity), hA']

/-- **Upper tail.** Let `U` be the weight of a random monomial in the Witt coordinates `1, …, m`
(`gibbsMean`), where `m > 0`. Then `U ≥ c` has probability at most `m exp (-β c)`. This bounds the
number of conditions for a pole. -/
theorem gibbsMean_tail_le_tailBound (hm : 0 < m) (c : ℤ) :
    gibbsMean p m β (fun n ↦ if c ≤ n then 1 else 0) ≤ tailBound m β c := by
  change _ ≤ ofReal (m * exp (-β * c))
  induction m, hm using Nat.le_induction generalizing c with
  | base =>
    -- Here `U = p a` for one geometric variable `a`.
    have p_pos : (0 : ℝ) < p := mod_cast NeZero.pos p
    have le_iff (a : ℕ) : c ≤ p * a ↔ (c / p : ℝ) ≤ a := by
      rw [div_le_iff₀' p_pos]
      norm_cast
    calc _ = ∑' a : ℕ, if (c / p : ℝ) ≤ a then geometricProb (β * p) a else 0 := by
          simp [gibbsMean_succ, gibbsMean_zero, le_iff]
      _ ≤ ofReal (exp (-(β * p * (c / p)))) := tsum_ite_geometricProb_le (by positivity) _
      _ = _ := by simp [mul_assoc, mul_div_cancel₀ _ p_pos.ne']
  | succ m hm ih =>
    -- The event `U + s ≥ c` is `U ≥ c - s`, so a shift by `s` costs the factor `exp (β s)`.
    have shifted (s : ℕ) : gibbsMean p m β (fun n ↦ if c ≤ n + s then 1 else 0) ≤
        ofReal (m * exp (-β * c) * exp (β * s)) := by
      simpa [mul_assoc, ← exp_add, mul_sub, neg_add_eq_sub] using ih (c - s)
    -- So a coordinate is added with `k = -1`, which multiplies the bound by `(m + 1) / m`.
    have m_pos : (0 : ℝ) < m := mod_cast hm
    exact gibbsMean_succ_le hβ (k := -1) (A := m * exp (-β * c)) (by simpa) (by simp [field])
      (by simpa using shifted)

/-- **Lower tail**: for `p ≥ 2` and an integer `k > 0` the mean of the deficit `(c - U)₊` is at most
`(k exp (β (c + 2 p ^ m)) / (m + k)) ^ k / (e k β)`, for the weight `U = higherWeight p α` under the
Gibbs law. With `k = 1` this is `O(1 / β)` for `β (c + 2 p ^ m)` near `log m`. For the gap
`t = log m - β (c + 2 p ^ m)` the bound is at most `(k exp (-t)) ^ k / (e k β)`, and `k` near
`exp (t - 1)` makes it about `exp (-exp (t - 1)) / (e k β)`. -/
theorem meanDeficit_le (hp : 2 ≤ p) {k : ℕ} (hk : 0 < k) (c : ℕ) :
    meanDeficit p m β c ≤
      ofReal ((k / (m + k) * exp (β * (c + 2 * p ^ m))) ^ k / (exp 1 * k * β)) := by
  -- Call the bound `C m c` and prove it for all real `c`: it is Markov's bound
  -- `x₊ ≤ exp (k β x) / (e k β)` for `m = 0`, and each coordinate `j` adds a factor `j / (j + k)`.
  let C (m : ℕ) (c : ℝ) := (k / (m + k) * exp (β * (c + 2 * p ^ m))) ^ k / (exp 1 * k * β)
  suffices mean_le : ∀ c : ℝ, gibbsMean p m β (fun n ↦ ofReal (c - n)) ≤ ofReal (C m c) by
    simpa [meanDeficit, ENNReal.ofReal_sub] using mean_le c
  intro c
  induction m generalizing c with
  | zero =>
    -- Here `U = 0`, and `e x ≤ exp x` for `x = k β (c + 2)`.
    have le_exp : c ≤ exp (β * (c + 2)) ^ k / (exp 1 * k * β) := by
      grw [← exp_nat_mul, ← exp_one_mul_le_exp, le_div_iff₀ (by positivity)]
      linarith [show 0 ≤ exp 1 * k * β by positivity]
    simpa [C, gibbsMean_zero, hk.ne'] using ENNReal.ofReal_le_ofReal le_exp
  | succ m ih =>
    -- A shift of `U` by `s` lowers `c` by `s`, so it multiplies the bound by `exp (-k β s)`.
    have shift (s : ℕ) : C m (c - s) = C m c * exp (-(k * β * s)) := by
      simp only [C, sub_add_eq_add_sub, mul_sub, exp_sub, exp_neg, mul_assoc, exp_nat_mul]
      ring
    refine gibbsMean_succ_le hβ (k := k) (A := C m c) (by positivity) ?_ fun s ↦ by
      simpa [shift, sub_sub, add_comm] using ih (c - s)
    -- The new factor fits, by Bernoulli's inequality and `2 p ^ m ≤ p ^ (m + 1)`.
    have bernoulli : ((m + 1) / (m + 1 + k) : ℝ) ≤ ((m + k) / (m + 1 + k)) ^ k := by
      grw [← one_add_mul_sub_le_pow (neg_one_lt_zero.le.trans (by positivity))]
      exact le_of_eq (by field)
    have double : (2 * p ^ m : ℝ) ≤ p ^ (m + 1) :=
      mod_cast (Nat.mul_le_mul_right _ hp).trans (pow_succ' ..).ge
    unfold C
    grw [max_eq_left k.cast_nonneg, bernoulli, double]
    push_cast [two_mul, mul_add, exp_add, exp_nat_mul, mul_pow, div_pow]
    exact le_of_eq (by field)

end JetCount
