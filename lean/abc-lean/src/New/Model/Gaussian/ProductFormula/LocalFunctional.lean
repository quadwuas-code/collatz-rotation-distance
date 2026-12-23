import Lib.Valuation.AbsoluteValue.Real
import New.Model.Gaussian.Spreading.Main
import New.Model.Gaussian.Spreading.Triangle
import Lib.NumberField.House.Bounds
import Lib.NumberField.Place.Basic
import Lib.NumberField.Prime.Weight

/-!
# Local functionals: Liouville's inequality split over the primes

This file belongs to step 3 of the overview (Gaussian model). It replaces the local terms in
Liouville's inequality of step 2 by values of functionals, from which `ProductFormula.Rank` builds
the ranks at the primes. A functional is a real function of tensors with legs at points of the
plane, multiplicative and monotone like rank. Let `F` be a `GeodesicFunctional` over a ring of
integers `𝓞 K` with the house `‖·‖`. Take non-archimedean absolute values `|·|_i ≤ 1` on an
`𝓞 K`-algebra (`ValuedPoint`), weights `w i` of sum one
and `λ` with `∑ w i log |z|_i + λ log ‖z‖ ≥ 0` for `z ≠ 0` (`WeightedValuedPoints`). Call `u` an
*implied bound* for `T` at `i` (`ValuedPoint.localLogBounds`) if, over the `i`-th valued ring,
`T / exp u` is an asymptotic restriction of finitely many `S / exp x` with `S` over `𝓞 K` and
`F S ≤ exp x`. For a scalar `z` with `|z|_i ≠ 0` the bound `log |z|_i` is implied; `ObeysLiouville`
has a matrix example.

Let `F` be homogeneous and obey Liouville's inequality (`ObeysLiouville`). By `Spreading.Main` some
compact set `k` of rate `λ` has `log F(T + k) ≤ ∑ w i u i + λ log ‖T‖` for implied bounds `u i`.
Here `T + k` repeats legs at their translates by `k`, and `‖T‖` is the sum of the houses of the
coefficients.

Implied bounds are a set of numbers for each tensor, while a rank at a prime is built from a
multiplicative, monotone function of tensors. A *local functional* at `i` (`LocalFunctional`, in
`Rank.MatrixLayout`) is such a function: a functional `G ≤ F` over the valued ring that equals `F`
on unit tensors. For a scalar `z ≠ 0` one has `F z = 1` and `G z = |z|_i`.

Main result (`size_spread_le`): for such `F` and `k` the inequality also
holds if `exp (u i)` exceeds the values `G T` of all local functionals at `i`. So the global value
`F(T + k)` is at most `‖T‖ ^ λ` times a product of local bounds. In the proof `u i` need not be
implied for `T`, but it is after a factor `S` is added that cancels again. Call `S` with a bound
`z ≥ log (F S)` a *pin* (`pins`) if spreading pays for its mass, `z + λ log ‖S‖ ≤ log F(S + k)`.
A unit tensor of two terms is one: `‖S‖ = 2`, and spreading multiplies `F S` by at least `2 ^ λ`. By
a theorem of Hahn–Banach type, some pin makes each `u i + z` an implied bound for `T ⊗ S`. In the
inequality for `T ⊗ S` the left side is at least `log F(T + k) + z + λ log ‖S‖`, and the last two
terms cancel against the right side. The sections are: the extension of `F` to the ring of a valued
point trivial on `𝓞 K` (`exists_localFunctional_eq`, for the rank over `K`); the main result; the
data for primes of a number field (`WeightedValuedPoints.ofPrimes`).
-/

open Finset Filter NumberField IsDedekindDomain Topology Tensor Real Bornology Classical
  TopologicalSpace Pointwise ValuedPoint
open Fintype (card)

noncomputable section

/-! ### Extension to a trivially valued ring -/

namespace Tensor.GeodesicFunctional

variable {K O' : Type} [Field K] [NumberField K] [CommRing O'] [Algebra (𝓞 K) O']
  {F : GeodesicFunctional (𝓞 K)}

variable (F) in
/-- Over the ring of a valued point the values of `F` imply a bound for each identity matrix, and so
for each tensor. So duality applies. -/
theorem exists_rel_map_boundBaseChange (v : ValuedPoint O') :
    ∀ b : TensorClass v.Ω Plane, ∃ x, (b, x) ≼ F.logBounds.map v.boundBaseChange :=
  exists_rel_of_wire_le 0 fun p =>
    ⟨_, ⟨(.wire _ 0 p, F.dist 0 p * log 2), by simp, rfl⟩, by simp [TensorClass.wire]⟩

/-- **Extension.** Let `F` obey Liouville's inequality (`ObeysLiouville`: a weighted mean of bounds
for a tensor at valued points, plus a term for its houses, bounds `log F`). If the absolute value
`v` is trivial on `𝓞 K`, then some local functional at `v` equals `F` on all tensors over `𝓞 K`. So
`F` extends to a ring with real powers, from which `ProductFormula.Rank` builds the rank over the
number field. -/
theorem exists_localFunctional_eq {v : ValuedPoint O'}
    (trivial : ∀ z ≠ 0, v.val (algebraMap (𝓞 K) O' z) = 1) (hF : F.ObeysLiouville) :
    ∃ G : F.LocalFunctional v, ∀ a, G.functional (.map (algebraMap (𝓞 K) v.Ω) a) = F a := by
  -- This point alone obeys the product formula with `λ = 0`. So no implied bound is below `log F`.
  let 𝒱 : WeightedValuedPoints K := {
    valuedPoint (_ : Unit) := v
    weight := 1
    sum_weight := by simp
    massCoeff := 0
    product_formula ne small _ := by simpa [trivial _ ne] using small () }
  have least (a y) (implied : (a, y) ∈ v.localLogBounds F.logBounds) : F a ≤ exp y := by
    have adelic : (a, y) ∈ F.adelicLogBounds 𝒱 :=
      ⟨log a.mass, le_exp_log _, fun _ => y, fun _ => implied, by simp [𝒱]⟩
    exact (hF 𝒱 adelic :)
  -- Hence duality gives a functional `G` over the valued ring that extends `F`.
  obtain ⟨G, -, eq⟩ : ∃ G : Functional v.Ω Plane,
      F.logBounds.map v.boundBaseChange ≤ G.logBounds ∧
        ∀ a, G (.map (algebraMap (𝓞 K) v.Ω) a) = F a :=
    F.exists_comp_eq (F.exists_rel_map_boundBaseChange v) _ (fun q hq => ⟨q, hq, rfl⟩) least
  -- An extension of `F` is a local functional.
  exact ⟨{ G with
    comap_ghz y := by simpa using eq (.push y (.ghz Bool))
    le a := (eq a).le }, eq⟩

end Tensor.GeodesicFunctional

/-! ### Spread tensors -/

namespace Gaussian.Layout

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}
  {𝒱 : WeightedValuedPoints K} {k : NonemptyCompacts Plane}

/-- The size of a spread tensor is supermultiplicative. -/
theorem size_spread_mul_le (S T : WeightedSamples (𝓞 K) Plane) (Q Q') :
    (S.partitions.spread Q fun _ => k).size F S.weight *
      (T.partitions.spread Q' fun _ => k).size F T.weight ≤
        ((S.kron T).partitions.spread (Q ∪ Q') fun _ => k).size F (S.kron T).weight :=
  (size_prod ..).ge.trans (size_le_of_partitionAt F (by simp +contextual [forall_and]))

variable (F k) in
/-- The tensors that can be cancelled in Liouville's inequality. A *pin* is a pair of a tensor `S`
and a number `z ≥ log (F S)` (`logBounds`) such that some weighted samples `T`, a number `h` and a
finite set `Q` of points have these properties:
* `T` represents `S` (`classOf`);
* `exp h` bounds the sum of the norms of the coefficients of `T` (`mass`);
* `z + V(k) h ≤ log F(T + k)`, where `V` is the GHZ rate (`ghzRateOn`) and `T + k` repeats the legs
  of `T` at the points of `Q` at their translates by `k` (`spread`).

So a pin cancels from both sides of Liouville's inequality for `T + k`. Duality is applied to the
functionals that have the value `exp z` on each pin. Example: a unit tensor `U` of two terms with
`z = log (F U)` and `h = log 2` (`push_ghz_mem_pins`); this pin forces `G U = F U`. -/
def pins : AddSubmonoid (TensorClass (𝓞 K) Plane × ℝ) := F.logBounds ⊓ {
  carrier := {(S, z) | ∃ (T : WeightedSamples (𝓞 K) Plane) (h : ℝ) (Q : Finset Plane),
    classOf T.partitions T.weight = S ∧
    mass T.weight ≤ exp h ∧
    exp (z + F.ghzRateOn k * h) ≤ (T.partitions.spread Q fun _ => k).size F T.weight}
  zero_mem' := ⟨⟨⊤, (1 : Unit → 𝓞 K)⟩, 0, ∅, rfl, by simp [mass, house], by simp [size]⟩
  add_mem' := by
    -- Take the product of the samples, the sum of the bounds and the union of the sets.
    rintro ⟨_, z⟩ ⟨_, z'⟩ ⟨S, h, Q, rfl, mass_le, large⟩ ⟨T, h', Q', rfl, mass_le', large'⟩
    refine ⟨S.kron T, h + h', Q ∪ Q', rfl, mass_kron_le_exp mass_le mass_le', ?_⟩
    grw [mul_add, add_add_add_comm, exp_add, large, large', size_spread_mul_le]
    bound }

variable [F.IsHomogeneous]

/-- The unit tensor `U = e₀ ⊗ ⋯ ⊗ e₀ + e₁ ⊗ ⋯ ⊗ e₁` with legs at the points `y v` and the log of its
value `F U = 2 ^ ghzRate y` form a pin. Repeating the legs at their translates by `k` adds at least
`ghzRateOn k` to the exponent, and the norms of the coefficients add up to two. -/
theorem push_ghz_mem_pins {V : Type} [Fintype V] [Nonempty V] (y : V → Plane) :
    (.push y (.ghz Bool), F.ghzRate y * log (card Bool)) ∈ pins F k := by
  -- The samples are the two values of a bit, known at the points `y v`. Let `S` be their set.
  let U : WeightedSamples (𝓞 K) Plane := ⟨.push ⊥ y, (1 : Bool → 𝓞 K)⟩
  let S : NonemptyCompacts Plane := ⟨⟨_, (Set.finite_range y).isCompact⟩, Set.range_nonempty y⟩
  let L := U.partitions.spread (univ.image y) fun _ => k
  have value : F (.push y (.ghz Bool)) = exp (F.ghzRate y * log (card Bool)) := F.comap_ghz ..
  -- Spreading tells the bit to each point of `S + k`, a translate of some `y v`.
  have discrete : ∀ p ∈ S + k, L.partitionAt p ≤ ⊥ := by
    rintro p ⟨_, ⟨v, rfl⟩, mem⟩
    calc L.partitionAt p ≤ U.partitions (y v) := Partitions.spread_le (by simp) ⟨_, rfl, mem⟩
      _ ≤ ⊥ := fun _ _ same => Partitions.push_apply.1 same v rfl
  refine ⟨value.le, U, log (card Bool), univ.image y, rfl, mass_one_le _, ?_⟩
  calc exp (F.ghzRate y * log (card Bool) + F.ghzRateOn k * log (card Bool))
    _ ≤ exp (F.ghzRateOn (S + k) * log (card Bool)) := by
        grw [F.ghzRateOn_add, add_mul, F.ghzRate_le_ghzRateOn (S := S) (⟨·, rfl⟩)]
    _ ≤ L.size F 1 := exp_le_size F discrete

variable (k) in
/-- **Duality at one valued point** `v`, an absolute value on an `𝓞 K`-algebra. Let `p = (T, x)`,
and let `G T < exp x` for all local functionals `G` at `v`. Then for some pin `e = (S, z)` the
tensor `T ⊗ S / exp (x + z)`, in Lean `p + e`, is over the ring of `v` an asymptotic restriction of
tensors `R / exp y` with `F R ≤ exp y` (`ValuedPoint.localLogBounds`). This is the local hypothesis
of Liouville's inequality. -/
theorem exists_add_mem_localLogBounds {O' : Type} [CommRing O'] [Algebra (𝓞 K) O']
    {v : ValuedPoint O'} {p : TensorClass (𝓞 K) Plane × ℝ}
    (small : ∀ G : F.LocalFunctional v, G.functional (p.1.map (algebraMap (𝓞 K) v.Ω)) < exp p.2) :
    ∃ e ∈ pins F k, p + e ∈ v.localLogBounds F.logBounds := by
  -- Let `ι` extend scalars. A functional under the bounds of `F` with equality on the pins is a
  -- local functional, so it is small at `p`.
  let ι : TensorClass (𝓞 K) Plane × ℝ →+ _ := v.boundBaseChange
  have lt (G : Functional v.Ω Plane) (obeys : F.logBounds.map ι ≤ G.logBounds)
      (eq : ∀ e ∈ (pins F k).map ι, G e.1 = exp e.2) : G (ι p).1 < exp p.2 :=
    small { G with
      comap_ghz y := by simpa [ι, F.comap_ghz] using eq _ ⟨_, push_ghz_mem_pins y, rfl⟩
      le T := le_of_forall_lt_exp (F.nonneg T) fun y lt => (obeys ⟨(T, y), lt.le, rfl⟩ :) }
  -- Duality gives the pin.
  obtain ⟨_, ⟨e, pin, rfl⟩, restriction⟩ : ∃ e' ∈ (pins F k).map ι, ι p + e' ≼ F.logBounds.map ι :=
    exists_add_rel_of_forall_lt (F.exists_rel_map_boundBaseChange v)
      (AddSubmonoid.monotone_map inf_le_left) lt
  rw [← map_add] at restriction
  exact ⟨e, pin, restriction⟩

/-- **Liouville's inequality with local functionals.** Let `T` be the tensor with the coefficients
`μ` whose legs are the partitions of the samples at the points of the plane (`L`); its size is the
supremum of the values of its finite parts. Write `T + k` for its legs at the points of `Q`,
repeated at their translates by a compact set `k` (`spread`). Let `w i` be the weights of `𝒱` and
`λ = 𝒱.massCoeff`. Let `F` be homogeneous, let Liouville's inequality hold with `T + k` on the left
(`keeps`), and let a unit tensor of `m` terms on `k` have the value `m ^ λ` (`rate`);
`exists_spreadSizeLE` gives such a `k`. Let the houses of the coefficients of `T` add up to at most
`exp h`, and let all local functionals at the point `i` give `T` a size below `exp (y i)`. Then
`T + k` has a size of at most `exp (∑ w i y i + λ h)`. -/
theorem size_spread_le (keeps : ∀ Q, SpreadSizeLE F 𝒱 Q fun _ => k)
    (rate : F.ghzRateOn k = 𝒱.massCoeff) {Ω : Type} [Fintype Ω] (L : Layout Ω) {μ : Ω → 𝓞 K} {h}
    {y : 𝒱.ι → ℝ} (mass_le : mass μ ≤ exp h)
    (small : ∀ i (G : F.LocalFunctional (𝒱.valuedPoint i)),
      L.size G.functional (algebraMap (𝓞 K) _ ∘ μ) < exp (y i)) (Q) :
    (L.partitionAt.spread Q fun _ => k).size F μ ≤
      exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) := by
  -- Spreading reads only the legs at `Q`, so it suffices to bound the tensor `T` with these legs.
  let T : WeightedSamples (𝓞 K) Plane := ⟨L.partitionAt.restrict Q, μ⟩
  refine (size_le_of_partitionAt F (L := T.partitions.spread Q fun _ => k)
    (by simp +contextual [T])).trans ?_
  -- Let `a` be its class. One pin `(b, z)` makes all `y i + z` implied bounds for `a ⊗ b`.
  let a := classOf T.partitions μ
  obtain ⟨⟨b, z⟩, pin, common⟩ : ∃ s ∈ pins F k,
      ∀ i, (a, y i) + s ∈ (𝒱.valuedPoint i).localLogBounds F.logBounds := by
    -- At `i` duality gives a pin `e i`, and their product serves all `i`.
    choose e pin cost using fun i => exists_add_mem_localLogBounds k (p := (a, y i))
      fun G => (apply_tensorOn_le_size ..).trans_lt (small i G)
    refine ⟨∑ j, e j, sum_mem fun j _ => pin j, fun i => ?_⟩
    have others : ∑ j ∈ univ.erase i, e j ∈ F.logBounds := sum_mem fun j _ => (pin j).1
    rw [← add_sum_erase _ e (mem_univ i), ← add_assoc]
    exact add_mem_localLogBounds (cost i) (subset_localLogBounds others) (by simp)
  -- Let `S` represent `b`. Apply Liouville's bound to `T ⊗ S`, and cancel the share of `S`.
  obtain ⟨S, h', Q', rfl, mass_le' : mass S.weight ≤ exp h', gain : exp (z + F.ghzRateOn k * h') ≤
      (S.partitions.spread Q' fun _ => k).size F S.weight⟩ := pin.2
  refine le_of_mul_le_mul_right ?_ (exp_pos (z + F.ghzRateOn k * h'))
  calc _ ≤ ((T.kron S).partitions.spread (Q ∪ Q') fun _ => k).size F (T.kron S).weight := by
        grw [gain, size_spread_mul_le]
        exact size_nonneg ..
    _ ≤ exp (∑ i, 𝒱.weight i * (y i + z) + 𝒱.massCoeff * (h + h')) :=
        keeps _ _ _ ⟨h + h', mass_kron_le_exp mass_le mass_le', (y · + z), common, rfl⟩
    _ = exp (∑ i, 𝒱.weight i * y i + 𝒱.massCoeff * h) * exp (z + F.ghzRateOn k * h') := by
        -- The weights add up to one.
        simp [mul_add, sum_add_distrib, ← sum_mul, ← exp_add, rate]
        ring

variable (𝒱) in
/-- If `F` is homogeneous and obeys Liouville's inequality, one of the valued points has a local
functional. -/
theorem exists_nonempty_localFunctional (hF : F.ObeysLiouville) :
    ∃ i, Nonempty (F.LocalFunctional (𝒱.valuedPoint i)) := by
  -- Otherwise the hypothesis on local functionals in `size_spread_le` is void, so any bounds `y`
  -- will do. For the scalar `1`, a layout on one sample, take `y = -1`.
  by_contra! none
  obtain ⟨k, rate, keeps⟩ := exists_spreadSizeLE 𝒱 hF
  have small : (1 : ℝ) ≤ exp (-1) := by
    simpa [size] using size_spread_le keeps rate (discreteOn 0 Unit) (μ := 1) (h := 0) (y := -1)
      (mass_le := by simp [mass, house]) (small := fun i => (none i).elim) ∅
  norm_num at small

/-! ### Primes

The ring of integers of a number field `K` with the house as norm, and the primes of `K` as weighted
valued points. The absolute value at `𝔭` is `exp (-t ord_𝔭)`, where `t > 0` is the scale of the
`RankFamily` to be built. -/

variable {K : Type} [Field K] [NumberField K] {h t : ℝ}

/-- For an extension `E` of `K`, a prime `𝔭` and `t > 0`, the ring `𝓞 E` has a valued point
whose absolute value on the nonzero `a ∈ 𝓞 K` is `exp (-t ord_𝔭 a)`. -/
theorem _root_.Tensor.exists_valuedPoint_val_eq_exp_ord (E : Type) [Field E] [Algebra K E]
    (𝔭 : HeightOneSpectrum (𝓞 K)) (ht : 0 < t) :
    ∃ w : ValuedPoint (𝓞 E),
      ∀ a : 𝓞 K, a ≠ 0 → w.val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))) := by
  -- Take the valuation `v` with the base `exp t`, whose values are those of `adicAbv`, and extend
  -- it to `E`.
  have base : 1 < NNReal.mk _ (exp_nonneg t) := one_lt_exp_iff.2 ht
  let v := (𝔭.valuation K).map ⟨_, (WithZeroMulInt.toNNReal_strictMono base).monotone⟩
  obtain ⟨u, hu⟩ := FunctionField.exists_valuation_comap_eq (K := E) v
  have integral (a : 𝓞 E) : u a ≤ 1 :=
    (Valuation.integer.integers u).mem_of_integral a.isIntegral_coe.tower_top
  refine ⟨⟨u.comap (algebraMap (𝓞 E) E), integral⟩, fun a ha => ?_⟩
  calc (u (algebraMap K E a) : ℝ) = 𝔭.adicAbv base (a : K) := congr($hu a)
    _ = _ := by simp [𝔭.adicAbv_eq_exp, ha, mul_comm]

variable {O' : Type} [CommRing O'] [Algebra (𝓞 K) O'] {v : HeightOneSpectrum (𝓞 K) → ValuedPoint O'}
  {P : Finset (HeightOneSpectrum (𝓞 K))}

/-- If a nonzero algebraic integer `z` has house at most `exp h`, then `∑ w_𝔭 ord_𝔭 z ≤ h` over any
finite set of primes, where `w_𝔭 = log #(𝓞 K / 𝔭) / [K : ℚ]`. -/
theorem sum_normalizedLogNorm_mul_ord_le {z : 𝓞 K} (ne : z ≠ 0) (le : ‖z‖ ≤ exp h) :
    ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm * 𝔭.ord (z : K) ≤ h := by
  -- All orders of `z` are nonnegative, so this follows from the product formula.
  have one_le : 1 ≤ ‖z‖ := one_le_house_of_isIntegral z.isIntegral_coe (by simpa)
  calc _ ≤ normalizedLogAbsNorm (z : K) := sum_normalizedLogNorm_mul_divisor_le P z
    _ ≤ h := (normalizedLogAbsNorm_le_log_of_house_le (one_le.trans le) le).trans_eq (log_exp h)

/-- A nonempty finite set `P` of primes as weighted valued points. The point at `𝔭` has the absolute
value `exp (-t ord_𝔭)` and the weight `w_𝔭 / w`, where `w = ∑ 𝔭 ∈ P, w_𝔭` makes the weights add up
to one, and `λ = t / w`. The required inequality is `sum_normalizedLogNorm_mul_ord_le` times
`t / w`. -/
def _root_.Tensor.WeightedValuedPoints.ofPrimes (ht : 0 < t)
    (hv : ∀ 𝔭 (a : 𝓞 K), a ≠ 0 → (v 𝔭).val (algebraMap _ _ a) = exp (-(t * 𝔭.ord (a : K))))
    {w : ℝ} (total : ∑ 𝔭 ∈ P, 𝔭.normalizedLogNorm = w) (pos : 0 < w) :
    WeightedValuedPoints K where
  valuedPoint (𝔭 : P) := v 𝔭
  weight 𝔭 := w⁻¹ * 𝔭.1.normalizedLogNorm
  sum_weight := by simp [← mul_sum, sum_attach, total, pos.ne']
  massCoeff := w⁻¹ * t
  product_formula {z y h} ne small le := by
    have deep (𝔭 : P) : -(t * 𝔭.1.ord (z : K)) ≤ y 𝔭 := exp_le_exp.1 (hv _ z ne ▸ small 𝔭)
    grw [← sum_normalizedLogNorm_mul_ord_le (P := P) ne le, ← deep, mul_sum, ← sum_coe_sort P]
    · simp [mul_mul_mul_comm]
    · exact (mul_pos (inv_pos.2 pos) (HeightOneSpectrum.normalizedLogNorm_pos _)).le

end Gaussian.Layout


