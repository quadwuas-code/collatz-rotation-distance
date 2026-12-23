import New.Model.Gaussian.Spreading.Basic

/-!
# Messages and tight sets

This file sets up the proof of the contraction lemma of step 3 (`SpreadSizeLE.exists_update`, in
`Spreading.Contraction`), in the notation of `Spreading.Basic`: `P` is an adelic log bound of a
tensor (`adelicLogBounds`), `λ` its coefficient of the log mass, and the unit tensor of `m` terms on
`S` has size `m ^ V(S)`. The lemma, for homogeneous `F`: let `P` remain a bound when the leg at each
point `p` of a finite set is copied to `p + k p` (`SpreadSizeLE`). If `V(k q) < λ` for a chosen
point `q`, the bound survives adding some point outside `k q` to `k q`.

A *message* (`Message`) is a tensor with a function of `m` values that factors through the partition
at `q`; to *tell* it to `S` is to refine the partitions on `S` by its fibres. The set `S` has
the *price* `r` (`HasPrice`) if the new log size is always at most `P + r log m`. The goal is a
point `v ∉ q + k q` of price `0`: telling it the class at `q` is adding `v - q` to `k q`. For
`S ⊇ q + k q` the price is at least `V(S) - λ`: the vector of `m` ones at `q` has `P = λ log m`, and
told its index it becomes the unit tensor on `S`, of log size `V(S) log m` (`bareIndex`). Call
`S` *tight* (`IsTight`) if it has the price `V(S) - λ`, so that this inequality is an equality, as
for tight sets in the theory of submodular functions. Main results: a large region is tight
(`isTight_of_support_le`), prices are not negative (`HasPrice.nonneg`), and they pass to limits of
sets (`isClosed_hasPrice`). `Spreading.Contraction` takes by compactness a minimal convex tight set
that contains `q + k q`, and finds `v` at its boundary with the help of `Spreading.CutTightSet`.
-/

open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)

noncomputable section

namespace Gaussian

open Layout Classical

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)}

variable (F) in
/-- The setting of the contraction lemma. Liouville's bound remains true when the leg at each point
`p` of a finite set `Q` is copied to the compact set `p + k p` (`SpreadSizeLE`). One point `q` is
chosen, whose set `k q` is to be enlarged. Example: `F` obeys Liouville's inequality, and all `k p`
are `{0}`. -/
structure PointedSpread : Type 1 where
  /-- The absolute values and weights in Liouville's bound; they give `λ = 𝒱.massCoeff`. -/
  {𝒱 : WeightedValuedPoints K}
  /-- The points whose legs are copied. -/
  {Q : Finset Plane}
  /-- The leg at `p` is copied to `p + k p`. -/
  {k : Plane → NonemptyCompacts Plane}
  /-- Liouville's bound remains true after the copying. -/
  keeps : SpreadSizeLE F 𝒱 Q k
  /-- The chosen point `q`. The case in use is `q ∈ Q`, but no proof needs this. -/
  point : Plane

namespace PointedSpread

variable (𝒩 : PointedSpread F) (S : NonemptyCompacts Plane) {M M' : Type}

/-- The set `q + k q`. For `q ∈ Q` its points hold a copy of the leg at the chosen point `q`. -/
abbrev copies : NonemptyCompacts Plane := {𝒩.point} + 𝒩.k 𝒩.point

/-- A message: a tensor, a Liouville bound `P` for its log size, and a function of
the sample, with values in `M`, that is constant on the parts of the partition at the chosen point
`q`. Picture: `q` announces the value to a set of points. Examples of functions are the part at `q`
itself and a constant. -/
structure Message (M : Type) : Type 1 extends WeightedSamples (𝓞 K) Plane where
  /-- The bound for the log size. -/
  {P : ℝ}
  /-- `P` is one of the right sides of Liouville's inequality for the tensor. -/
  hasLogBound : (classOf partitions weight, P) ∈ F.adelicLogBounds 𝒩.𝒱
  /-- The function that is announced. -/
  value : Ω → M
  /-- The function is constant on the classes at `q`. -/
  knows : partitions 𝒩.point ≤ .ker value

variable {𝒩}

namespace Message

variable (σ : 𝒩.Message M) (σ' : 𝒩.Message M')

/-- The layout after the legs are copied and the message is told to `S`: the partitions at the
points of `S` are refined by the fibres of `σ.value`. -/
abbrev told : Layout σ.Ω := (σ.partitions.spread 𝒩.Q 𝒩.k).refineByFibres σ.value S

/-- The product of two messages, with the pair of the values as the function. -/
abbrev prod : 𝒩.Message (M × M') where
  toWeightedSamples := σ.kron σ'.toWeightedSamples
  hasLogBound := add_mem σ.hasLogBound σ'.hasLogBound
  value := Prod.map σ.value σ'.value
  knows _ _ same := Prod.ext (σ.knows same.1) (σ'.knows same.2)

variable (𝒩) in
/-- The bare index: the message whose tensor is the vector of `m = #U` ones at the point `q` and
whose function is the index. Its samples are `U`, with the discrete partition at `q` and the trivial
one elsewhere, and its log bound is `λ log m` for `λ = 𝒩.𝒱.massCoeff`. If the partitions on a set
`S ⊇ q + k q` are refined by the index, it becomes the unit tensor `∑ eᵤ ⊗ ⋯ ⊗ eᵤ` on `S`, of size
`m ^ V(S)` for the GHZ rate `V`. -/
abbrev bareIndex (U : Type) [Fintype U] : 𝒩.Message U where
  toWeightedSamples := ⟨.single U 𝒩.point, 1⟩
  hasLogBound := 𝒩.𝒱.single_mem_adelicLogBounds ..
  value := id
  knows _ _ same := by simpa using same

/-- After the copying, only the points of `q + k q` know anything of `bareIndex`. -/
theorem partitionAt_spread_bareIndex {U : Type} [Fintype U] {p} {u u' : U} :
    (p ∈ 𝒩.copies → u = u') → ((bareIndex 𝒩 U).partitions.spread 𝒩.Q 𝒩.k).partitionAt p u u' := by
  simp +contextual [-Prod.forall]

/-- The same tensor, with a function of the value as the message. -/
abbrev map (f : M → M') : 𝒩.Message M' :=
  { σ with
    value := f ∘ σ.value
    knows := σ.knows.trans fun _ _ => congrArg f }

/-- The `n`-th tensor power of a message: the values are words of length `n`, and the log bound is
multiplied by `n`. -/
abbrev pow (n : ℕ) : 𝒩.Message (Fin n → M) where
  toWeightedSamples := ⟨.pi fun _ => σ.partitions, fun s => ∏ l, σ.weight (s l)⟩
  P := n • σ.P
  hasLogBound := by
    rw [classOf_pow]
    exact nsmul_mem σ.hasLogBound n
  value s := σ.value ∘ s
  knows _ _ same := funext fun l => σ.knows (same l)

end Message

open Message

variable (𝒩) in
/-- The set `S` has the *price* `r`: after the partitions on `S` are refined by a message with `m`
values and the log bound `P`, the size is at most `exp P * m ^ r`. Example: for `q ∈ Q` a point of
`q + k q` knows every message already, so it has the price `0`. -/
def HasPrice (r : ℝ) : Prop :=
  ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M))

variable (𝒩) in
/-- `S` is *tight* if it has the price `V(S) - λ`, where `V = F.ghzRateOn` is the rate and `λ` the
coefficient of the log mass in Liouville's bound. No set that contains `q + k q` has a lower price:
told to it, `bareIndex` has the log size `V(S) log m = P + (V(S) - λ) log m`. -/
abbrev IsTight : Prop := 𝒩.HasPrice S (F.ghzRateOn S - 𝒩.𝒱.massCoeff)

variable {S} {r : ℝ}

/-- It suffices to prove the bound in `HasPrice` up to a factor `exp x` that is the same for all
messages: apply it to the `n`-th power of a message (`Message.pow`) and take `n`-th roots. -/
theorem HasPrice.of_le_add (x : ℝ) (le : ∀ (M : Type) [Fintype M] [Nonempty M] (σ : 𝒩.Message M),
    (σ.told S).size F σ.weight ≤ exp (σ.P + r * log (card M) + x)) :
    𝒩.HasPrice S r := fun M _ _ σ => by
  refine le_of_forall_pow_le_pow_mul_exp (c := x) (d := 0) (exp_nonneg _) fun n _ => ?_
  -- A point that cannot tell two words apart cannot tell their letters apart, neither by a copied
  -- leg (`old`) nor by the message (`new`).
  have sizes : (σ.told S).size F σ.weight ^ n ≤ ((σ.pow n).told S).size F (σ.pow n).weight := by
    rw [← size_pow]
    exact size_le_of_partitionAt F fun _ _ _ ⟨old, new⟩ l =>
      ⟨fun q hq => old q hq l, fun hp => congrFun (new hp) l⟩
  -- The power has the log bound `n P` and `m ^ n` values, so its bound is the `n`-th power.
  simpa [← exp_nat_mul, ← exp_add, mul_add, mul_left_comm r] using
    sizes.trans (le _ (σ.pow n))

/-- Prices are not negative. So a tight set has rate at least `λ`. -/
theorem HasPrice.nonneg (price : 𝒩.HasPrice S r) : 0 ≤ r := by
  -- On one sample take a constant message with two possible values.
  simpa [size, log_pos] using price _ ((bareIndex 𝒩 Unit).map fun _ => true)

/-- **A large region is tight.** In the setting `𝒩` the factor of a tensor at each point `p ∈ Q` is
copied to `p + k p`. Let `E` contain all these sets and `k 0` (`spreadSupport`), and let its GHZ
rate `V` be at least the number `λ > 0` in Liouville's bound `P = ∑ w j u j + λ log ∑ ‖μ‖`. Then `E`
is tight (`IsTight`): if the partitions on `E` are refined by a function with `m` values that
factors through the partition at the chosen point, the size is at most `exp P * m ^ (V - λ)`. -/
theorem isTight_of_support_le {E} (pos : 0 < 𝒩.𝒱.massCoeff) (wide : 𝒩.𝒱.massCoeff ≤ F.ghzRateOn E)
    (inside : spreadSupport 𝒩.Q 𝒩.k ≤ E) : 𝒩.IsTight E := by
  -- Split the tensor into the parts `ν i` on the fibres of the function, of sizes `Z i`. Their
  -- masses add up, so `∑ Z i ^ (1 / λ) ≤ exp (P / λ)`. The size is at most
  -- `(∑ Z i ^ (1 / V)) ^ V`. Compare the two sums by the inequality of power means.
  intro M _ _ σ
  set V := F.ghzRateOn E
  set l := 𝒩.𝒱.massCoeff
  have V_pos : 0 < V := pos.trans_le wide
  let ν (i ω) := if i = σ.value ω then σ.weight ω else 0
  let Z (i) := (σ.told E).size F (ν i)
  -- Write `P = c + λ h` for the local terms `c = ∑ w j u j` and the log mass `h`. A part keeps the
  -- local bounds `u j`, as `q` can cut it out.
  obtain ⟨h, mass_le : mass σ.weight ≤ exp h, u, implied, P_eq : _ = σ.P⟩ := σ.hasLogBound
  set c := ∑ j, 𝒩.𝒱.weight j * u j
  have part_le (i y) (small : mass (ν i) ≤ exp y) : Z i ≤ exp (c + l * y) := by
    have simulated : classOf σ.partitions (ν i) ≤ classOf σ.partitions σ.weight :=
      IsSimulatedBy.ite (σ.knows.trans fun _ _ => congrArg (i = ·))
    have bound : (classOf σ.partitions (ν i), c + l * y) ∈ F.adelicLogBounds 𝒩.𝒱 :=
      ⟨y, small, u, fun j => ValuedPoint.mem_localLogBounds_of_le (implied j) simulated, rfl⟩
    -- On one part the message is constant, so telling it changes nothing.
    refine .trans (size_le_of_isSimulatedBy F ?_) (𝒩.keeps { σ with weight := ν i } _ bound)
    exact .of_le_on_support fun _ _ hs _ ht known =>
      ⟨known, fun _ => (ite_ne_right_iff.1 hs).1.symm.trans (ite_ne_right_iff.1 ht).1⟩
  -- Let `exp y` decrease to the mass of the part, and add up the masses.
  have root_le (i) : Z i ^ l⁻¹ ≤ mass (ν i) * exp (c / l) :=
    le_mul_exp_of_forall_lt_exp mass_nonneg fun y lt => by
      grw [part_le i y lt.le, ← exp_mul]
      · exact exp_le_exp.2 (le_of_eq (by field))
      · exact size_nonneg ..
  have total : ∑ i, Z i ^ l⁻¹ ≤ exp h * exp (c / l) := by
    grw [root_le, ← sum_mul]
    simpa [ν, mass, sum_comm (γ := M), apply_ite norm, exp_pos] using mass_le
  have subadditive : (σ.told E).size F σ.weight ≤ (∑ i, Z i ^ V⁻¹) ^ V := by
    have support : (σ.told E).support = E := sup_eq_right.2 inside
    have parts : σ.weight = ∑ i, ν i := by simp [ν, sum_fn]
    simpa only [support, parts] using size_sum_le F (L := σ.told E) (by rwa [support]) ν
  have nonneg (i) (_ : i ∈ univ) : 0 ≤ Z i ^ V⁻¹ := rpow_nonneg (size_nonneg ..) _
  rw [← rpow_le_rpow_iff (size_nonneg ..) (exp_nonneg _) (inv_pos.2 pos)]
  calc (σ.told E).size F σ.weight ^ l⁻¹
    _ ≤ (∑ i, Z i ^ V⁻¹) ^ (V / l) := by
        grw [subadditive, ← rpow_mul (sum_nonneg nonneg), div_eq_mul_inv]
        exact size_nonneg ..
    _ ≤ card M ^ (V / l - 1) * ∑ i, Z i ^ l⁻¹ := by
        simpa [Z, ← rpow_mul, size_nonneg, V_pos.ne', div_eq_mul_inv] using
          rpow_sum_le_const_mul_sum_rpow_of_nonneg univ ((one_le_div pos).2 wide) nonneg
    _ ≤ _ := by
        grw [total, rpow_def_of_pos (by positivity), ← exp_add, ← exp_add, ← exp_mul, ← P_eq]
        exact exp_le_exp.2 (le_of_eq (by field))

/-- For a continuous function `r`, the sets `S` with the price `r S` form a closed family for the
Hausdorff metric, as sizes are continuous in `S`. -/
theorem isClosed_hasPrice {r : NonemptyCompacts Plane → ℝ} (hr : Continuous r) :
    IsClosed {S | 𝒩.HasPrice S (r S)} := by
  simp only [HasPrice, Set.ofPred_forall]
  repeat refine isClosed_iInter fun _ => ?_
  exact isClosed_le (by fun_prop) (by fun_prop)

end PointedSpread

end Gaussian


