import New.Model.Adelic.Degree.SlopeInequality
import Lib.ValuedLattice.RealFiltration.IntegerJumps

/-!
# Local terms, and the slope inequality for a row

This file treats the local terms in the height inequalities of steps 6 to 8 and draws one case from
the slope inequality of step 4 (`slope_inequality`, in `Degree.SlopeInequality`). An adelic model
over a number field `K` gives `S ⊆ W ^ ι` the degree `boxDeg l S`, like the Arakelov degree for the
unit ball `{|yⱼ| ≤ exp (l j)}`, and we put `deg U = boxDeg 0 U` for `U ⊆ W`. At a prime `𝔭` a
filtration `x` of `W` has the *Rees lattice* `Λ = ∑ π ^ (-a) lat x_a`. If it replaces `o`, the
degree of `S` changes by `log [S ∩ Λ ^ ι : lat S]`, and the height `-∫ deg y_a da` of a filtration
`y` falls by the integral of these changes over the steps of `y`. In units of
`w_𝔭 = log N𝔭 / [K : ℚ]` this integral is the *pairing* `b_𝔭 (y, x)`.

`GlobalLattices.pair` sums the `w_𝔭 b_𝔭 (y, x 𝔭)` over a finite set of primes, and
`AdelicModel.pairing u` is the case `x 𝔭 = ord_𝔭 (u) • x`. Main result: the slope inequality
for a row (`slope_inequality_row`), which `Pencil.Capacity` applies to Taylor coefficients. For the
row `(1)`, `l = 0` and `b = 0` it says `deg U + deg V ≤ deg (U + V) + deg (U ∩ V) + 1` for definable
`U`, `V`, also with local terms; `New.Lift.Adelic.FiltrationHeight` integrates this to a bound for
the heights of `y ⊔ y'` and `y ⊓ y'`.
-/

open NumberField IsDedekindDomain RankModule ValuedModule PlaceModule CatZeroCone
  RealFiltration
open scoped NNReal

noncomputable section

variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι]
  {s : Finset (HeightOneSpectrum (𝓞 K))}

namespace AdelicModel

variable (𝒜 : AdelicModel K)

/-- If `y` has finitely many steps, its pairing with the `x 𝔭` less its height is the integral over
the steps (the Lovász extension) of the degree for the radius one and the lattices of the `x 𝔭`. -/
theorem pair_sub_height {y : 𝒜.M.Filtration} (hy : y.IsFinite) (x) :
    𝒜.lattices.pair s y x - 𝒜.height y = lovasz (𝒜.adelicDeg s 0 x) y := by
  have pair : 𝒜.lattices.pair s y x = lovasz (fun S => 𝒜.lattices.pair s (indicator S) x) y := by
    simp only [GlobalLattices.pair, hy.lovasz_sum, lovasz_const_mul,
      ← FiltrationPairing.eq_lovasz _ hy]
  rw [pair, height, sub_neg_eq_add, add_comm]
  exact (hy.lovasz_add ..).symm

open Finset in
/-- The terms of the slope inequalities add up over the steps of a filtration. Let `q` have integer
jumps in `[-R, R]`, let `R ≤ a`, and let `r` be a real number, later the logarithm of a radius. Add
`(t - 1 / 2) r dim q_t` to the degree (`adelicDeg`) of the step `q_t`. The sum of these numbers over
the integers `t = a - j` of `(-R, a]` is `β - height q + R deg W + r / 2 * (‖q‖ ^ 2 - R ^ 2)`. Here
`β` is the pairing with the `x 𝔭` (`GlobalLattices.pair`) of `q + R`, which is `q` with its jumps
raised by `R`, and `‖q‖ ^ 2` is the mean square of the jumps. The number `t - 1 / 2` is the integral
of the identity over `(t - 1, t]`, where the step is `q_t`; this is why the exponents `a v - 1 / 2`
in `Pencil.Capacity` give exact squares. -/
theorem sum_adelicDeg_step {q : 𝒜.M.Filtration} {R a : ℕ} (hq : q.HasIntegerJumps R) (le : R ≤ a)
    (x) (r : ℝ) : letI χ : 𝒜.M.Sub Unit → ℝ := 𝒜.adelicDeg s 0 x
    ∑ j ∈ range (a + R), (χ (q.step (a - j)) + (a - j - 1 / 2) * r * dim (q.step (a - j))) =
      𝒜.lattices.pair s (q.shift R) x - 𝒜.height q + R * 𝒜.boxDeg 0 (⊤ : 𝒜.M.Sub Unit) +
        r / 2 * (‖q‖ ^ 2 - R ^ 2) := by
  -- The jumps lie in `[-R, a]`, so both integrals are sums over these steps.
  have bounds : q ∈ Set.Icc (const (-R)) (const a) := ⟨hq.isBounded.1, (hq.mono le).isBounded.2⟩
  have dimensions : r / 2 * (‖q‖ ^ 2 - R ^ 2) =
      ∑ j ∈ range (a + R), (a - j - 1 / 2) * r * dim (q.step (a - j)) := by
    simpa [norm_sq_eq_sum hq.step_ceil bounds, mul_sum] using! sum_congr rfl fun j _ => by ring!
  have degrees : 𝒜.lattices.pair s q x - 𝒜.height q = ∑ j ∈ range (a + R),
      𝒜.adelicDeg s 0 x (q.step (a - j)) - R * 𝒜.adelicDeg s 0 x (⊤ : 𝒜.M.Sub Unit) :=
    (𝒜.pair_sub_height hq.isFinite x).trans
      (lovasz_eq_sum_of_mem_Icc hq.step_ceil bounds (by simp))
  rw [sum_add_distrib, ← dimensions, GlobalLattices.pair_shift]
  unfold adelicDeg at degrees ⊢
  linear_combination -degrees

/-- **The slope inequality for a row**, that is for one linear form `r : W ^ ι → W` with integral
coefficients, with the radius one in the target. Let `S ⊆ W ^ ι` and `U ⊆ W` be definable, and let
`r` have norm at most `e ^ b` on the box `{|yᵢ| ≤ exp (l i)}`. At the finitely many primes `𝔭 ∈ s`
and on `S` let it map the Rees lattices of the filtrations `x 𝔭` into those of the `z 𝔭`. Put
`Z = S ∩ r⁻¹ U` and `V = r S + U`. Then the degrees for these lattices (`adelicDeg`) satisfy
`deg_(l, x) S - deg_(l, x) Z ≤ deg_(0, z) V - deg_(0, z) U + b dim (V / U) + 1`. The `1` pays for
doubling a radius, as `2 ≤ e`. -/
theorem slope_inequality_row {S : 𝒜.M.Sub ι} {U : 𝒜.M.Sub Unit}
    (hS : IsDefinableFrom 𝒜.steps S) (hU : IsDefinableFrom 𝒜.steps U)
    {l : ι → ℝ} {r : Matrix Unit ι (𝓞 K)} {b : ℝ}
    (norm_le : ∑ i, house (r () i : K) * (l i).exp ≤ b.exp) {x z : _ → _}
    (maps : ∀ 𝔭 ∈ s, r ∈ (𝒜.lattices 𝔭).reesHom S (x 𝔭) (z 𝔭)) :
    letI V := S.mapSup (r.mapAlgebraMap K) U
    letI Z := S.infComap (r.mapAlgebraMap K) U
    𝒜.adelicDeg s l x S + 𝒜.adelicDeg s 0 z U ≤
      𝒜.adelicDeg s l x Z + 𝒜.adelicDeg s 0 z V + b * (dim V - dim U) + 1 := by
  -- Give `U` the radius `e ^ b`. Then the radius `e ^ (b + 1) ≥ 2 e ^ b` is enough for `V`.
  set V := S.mapSup (r.mapAlgebraMap K) U
  set Z := S.infComap (r.mapAlgebraMap K) U
  have radii : ∑ i, house (r () i : K) * (l i).exp + b.exp ≤ (b + 1).exp := by
    grw [norm_le, Real.exp_add, ← Real.exp_one_gt_two, mul_two]
  have exact : 𝒜.adelicDeg s l x S + 𝒜.adelicDeg s (fun _ => b) z U ≤
      𝒜.adelicDeg s l x Z + 𝒜.adelicDeg s (fun _ => b + 1) z V :=
    𝒜.slope_inequality hS hU (fun _ => radii) maps
  -- Scale both radii to one.
  unfold adelicDeg at exact ⊢
  rw [boxDeg_const hU, boxDeg_const (hS.mapSup _ hU)] at exact
  have le_one : dim V ≤ 1 := by simpa [dim_top] using dim_mono (le_top (a := V))
  linear_combination exact + le_one

/-- The pairing of filtrations `y`, `x` of `W` along the divisor of an integer `u` of `K`: the fall
of the height of `y` if at the primes of `u` the lattice gets the denominators `u ^ a` on the steps
`x_a`. It is `GlobalLattices.pair` for `x 𝔭 = ord_𝔭 (u) • x` (`pair_eq_of_subset`). It obeys the
laws of a `FiltrationPairing` with the factor `ν = log |N u| / [K : ℚ]`: it is at least `ν` times
the inner product of the filtrations `y` and `x`, zero for `x = 0`, positively homogeneous in `y`
and an integral over the steps of `y` if these are finitely many.
Example: in `W = ℚ ^ 2`, lengths divided by `2`, let `y` and
`x` have the jump `1` on the lines through `(1, 0)` and `(1, c)`, for an integer `c ≠ 0`, and `0` on
the quotients. For `u ≠ 0` the pairing is `log (gcd u c) / 2`. For `u = 0` the sum is empty. -/
def pairing (u : 𝓞 K) : FiltrationPairing (𝒜.M.Sub Unit) (normalizedLogAbsNorm (u : K)) :=
  .sum (divisor u).support (fun 𝔭 => (𝒜.lattices 𝔭).pairing.scale (divisor u 𝔭)
    𝔭.normalizedLogNorm_pos.le (mul_one _).symm) (normalizedLogAbsNorm_eq_sum_of_subset subset_rfl)

/-- The pairing along `u` may be summed over any set of primes that contains those of `u`. -/
theorem pair_eq_of_subset {u : 𝓞 K} (subset : (divisor u).support ⊆ s) (y x : 𝒜.M.Filtration) :
    (𝒜.pairing u).pair y x = 𝒜.lattices.pair s y (divisor u · • x) := by
  simp only [GlobalLattices.pair, Filtration.pow_unit]
  exact Finset.sum_subset subset fun 𝔭 _ notMem => mul_eq_zero_of_right _ <| by
    rw [Finsupp.notMem_support_iff.1 notMem, zero_smul, BusemannPairing.zero_right]

end AdelicModel
