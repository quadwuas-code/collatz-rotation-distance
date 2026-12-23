import New.WittVanishing.JetDuality.Interpolation
import New.WittVanishing.JetDuality.Pairing

/-!
# Annihilators and jet duality

This file pairs vectors of a module with polynomials, as distributions (derivatives of Dirac masses)
are paired with functions, and so proves *jet duality* from the axioms `X : DistributionModel` and
one lower bound for a dimension, for `JetDuality.Main`. Let `K = 𝔽̄_p`. The polynomials are in the
coordinates `(l, j)` of Witt vectors, of degrees `p ^ (j + 1 - n)`; the *block* `β = (l, i)`
consists of the `(l, j)` with `j ≤ i`. In the model `δ_χ^(j)` is the `j`-th Taylor coefficient at
`χ`; on it `x β χ = -j` (minus the *order*), `y β = j` (the *weight*), and `total β = x β 0 + y β`
is zero. The *level* `k` is the integer part of the weight, up to `R = p ^ (a + 1)`. Of the
constants `Δ ≪ N` (table in `Margins`), `N` bounds degrees and `Δ` is the unit of errors; the loss
is ten units for each of the `b` blocks.

Idea: translate a vector from a variable point `η` to a fixed point `π ≠ 0` and take its component
on a high level. This is a polynomial in `η`, which a finite measure in place of the apolar form
(`IsPairingMeasure`) pairs with `G` (`measurePairing`). The result is read modulo `highSpan`, the
span of the vectors with `total ≥ Δ`, weight at least `R` or order at most `N` at `π`; in the
model `δ_0^(0) = ∑ (-π) ^ k δ_π^(k)` is not in it. So each subspace has an `annihilator` among the
polynomials of degree at most `N - 10 b Δ`. Up to the errors, distributions of large weight
annihilate polynomials of smaller degree (`mem_annihilator_of_weight_le`), those at a point
annihilate polynomials of higher order there (`mem_annihilator_distributionsAt`), and those of order
zero at `0` that annihilate some `G` with `G(0) ≠ 0` lie in `highSpan`
(`distributionsAt_inf_le_highSpan`). The definition `jetDuality` changes units and passes from
subspaces to filtrations; it assumes that the distributions of order zero are large modulo
`highSpan` (`large`).
-/

open MvPolynomial MetricLattice WittJet ValuedModule RankModule Set
open WittVector (ofPadicInt)

noncomputable section

namespace LocalComparison.DistributionModel

variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι]
  {M : RankModule 𝔽̄_[p]} {S : Margins p ι n} (X : DistributionModel M S) {m : M.Carrier}
  {G : JetRing 𝔽̄_[p] ι n} {A : M.Sub Unit} {β : WittIndex ι n}
  {E : WittIndex ι n → WittIndex ι n →₀ ℕ} {z : ι → WittVector p 𝔽̄_[p]} {θ : ℝ}
  {k : WittIndex ι n → Fin (p ^ (S.a + 1) + 1)}

local notation "K" => 𝔽̄_[p]
local notation "b" => Fintype.card (WittIndex ι n)

section

-- The degrees of the coordinates and of monomials, and the monomials `(X - z) ^ I` about a point.
local notation "w" => normalizedWeight p (ι := ι) (n := n) 1
local notation "wt" => Finsupp.weight (R := ℕ) w
local notation:max "𝐗[" z "]^" I:max => WittJet.translate n (-z) (monomial I (1 : K))

/-! ### The pairing of vectors with polynomials

The model is one variable on a line, where `δ_χ^(j)` is the `j`-th Taylor coefficient at `χ`, of
order and weight `j`. Translation from `η` to `π` takes `δ_χ^(j)` to
`∑ₖ (k.choose j) (χ - η) ^ (k - j) δ_π^(k)`, and the term `k` is the component of level `k`. -/

variable (k) in
/-- The pairing of polynomials `G` with vectors that a finite measure on tuples of points `(ξ, η)`
defines; it imitates the value of a distribution at `G`. In each block `β` translate the vector from
`η β` to the integer `π` (`lastPoint`) and take its component of weight about `k β` (`level`).
Multiply by `G(ξ)` and integrate. In the model the component is a multiple of `δ_π^(k β)`, by a
polynomial of degree at most `k β` in `η β`. -/
def measurePairing : ((ι → WittVector p K) × (WittIndex ι n → ι → WittVector p K) →₀ K) →ₗ[K]
    JetRing K ι n →ₗ[K] Module.End K M.Carrier :=
  Finsupp.linearCombination K fun x => (eval K n x.1).toLinearMap.smulRight <|
    X.projectedProduct (lastPoint p) k fun β =>
      (X.translation β (lastPoint p β) / X.translation β (x.2 β)).val

/-- A way to show that a vector is negligible for the pairing, which is read modulo `highSpan`. Take
an operator `f β` of each block, followed by the projection to weight about `k β` (`level`) at `π`.
Let the operators of the blocks other than `β` preserve `A`. If the factor of `β` maps `A` to
vectors of order at most `N` at `π` plus vectors with `total ≥ Δ`, then the product maps `A` into
`highSpan`. For the last level `k β = R` there is nothing to check, as `highSpan` contains the
weights at least `R`. -/
theorem projectedProduct_mem_highSpan {f A} (hf : ∀ β, f β ∈ X.blockOperators β)
    (hA : A ∈ X.blockSubspaces β) (hm : m ∈ A)
    (maps : k β ≠ .last _ → ∀ v ∈ A, X.level β (lastPoint p β) (k β) (f β v) ∈
      X.orderAtMost β (lastPoint p β) S.N ⊔ X.totalAtLeast β S.Δ) :
    X.projectedProduct (lastPoint p) k f m ∈ X.highSpan.toSubmodule := by
  -- Let `B` be the summand of `highSpan` that belongs to the block `β`.
  let B := X.weightAtLeast β (p ^ (S.a + 1)) ⊔
    (X.orderAtMost β (lastPoint p β) S.N ⊔ X.totalAtLeast β S.Δ)
  -- The other blocks preserve `A` and `B`, so it suffices that the factor of `β` maps `A` into `B`.
  have kept : B ∈ X.blockSubspaces β := Sublattice.sup_mem X.weightAtLeast_mem
    (Sublattice.sup_mem X.orderAtMost_mem X.totalAtLeast_mem)
  have factor (v) (hv : v ∈ A) : X.level β (lastPoint p β) (k β) (f β v) ∈ B :=
    X.level_mem_of_ne_last (by simp [B]) fun ne => Submodule.mem_sup_right (maps ne v hv)
  simp only [toSubmodule_iSup, Sub.toSubmodule_sup]
  exact Submodule.mem_iSup_of_mem β (projectedProduct_mem hf hA kept factor hm)

variable (z) in
/-- The span of the vectors that in some block `β` have weight at least `c β`, or order at most
`c β - 3 Δ` at `z` (`distributionsUpTo`). In the model it is the span of the `δ_z^(j)` with `j`
outside the interval `(c - 3 Δ, c)`. -/
abbrev offLevels (c : WittIndex ι n → ℝ) : Submodule K M.Carrier :=
  ⨆ β, X.weightAtLeast β (c β) ⊔ X.distributionsUpTo β (z β.1) (c β - 3 * S.Δ)

theorem distributionsAt_le_offLevels {T} {c : _ → ℝ} (hβ : β ∈ T) (le : θ + 3 * S.Δ ≤ c β) :
    (X.distributionsAt T z θ).toSubmodule ≤ X.offLevels z c :=
  le_iSup_of_le β <| le_sup_of_le_right <|
    (X.distributionsAt_le hβ).trans (X.distributionsUpTo_mono (le_sub_iff_add_le.2 le))

/-- One term of the pairing sees only a narrow band of levels; the other vectors (`offLevels`) go
to the span that is neglected (`highSpan`).
Let each `f β` move distributions from `z` to `π`, raising the level by at least the degree
`|E β|` and the order by at most `|E β| + Δ` (`raising`). Follow it by the projection to the level
`k β` at `π`. The product of these operators maps `offLevels z c` into `highSpan`, for
`c β = k β + 1 - |E β|`. -/
theorem offLevels_le_comap_highSpan {f}
    (hf : ∀ β, f β ∈ X.raising β (z β.1) (lastPoint p β) S.Δ (E β)) :
    (X.offLevels z fun β => k β + 1 - wt (E β)) ≤
      X.highSpan.toSubmodule.comap (X.projectedProduct (lastPoint p) k f) := by
  have block (β) : f β ∈ X.blockOperators β := (hf β).1.1
  refine iSup_le fun β => ?_
  obtain ⟨⟨-, order_le⟩, level_ge⟩ := hf β
  -- In both cases look at the component on the level `k β ≠ R` of `f β v`, for `v` in the summand.
  refine sup_le (fun m hm => ?weight) fun m hm => ?order
  case weight =>
    refine X.projectedProduct_mem_highSpan block X.weightAtLeast_mem hm fun ne v hv => ?_
    -- As `v` has weight at least `k β + 1 - |E β|`, it is zero on the levels `l ≤ k β - |E β|`.
    have high : v ∈ X.levelsAbove β (k β - wt (E β)) := fun l le _ => by
      have le' : l ≤ k β := mod_cast le.trans (sub_le_self _ (weight_nonneg _))
      have below : (l : ℝ) + 1 ≤ k β + 1 - wt (E β) := by linarith [le]
      exact X.weightAtLeast_le_ker (ne_top_of_le_ne_top ne le') below hv
    have moved : f β v ∈ X.levelsAbove β (k β) := level_ge _ fun _ => high
    have zero : X.level β (lastPoint p β) (k β) (f β v) = 0 := moved le_rfl _
    exact zero ▸ zero_mem _
  case order =>
    refine X.projectedProduct_mem_highSpan block X.distributionsUpTo_mem hm fun ne v hv => ?_
    -- The order rises by `|E β| + Δ`, to at most `k β - Δ`. On the level `k β` the weight exceeds
    -- it by `Δ`.
    have rise : k β + 1 - wt (E β) - 3 * S.Δ + (wt (E β) + S.Δ) ≤ k β - S.Δ := by
      linarith [S.one_le_Δ]
    have moved : f β v ∈ X.distributionsUpTo β (lastPoint p β) (k β - S.Δ) :=
      X.distributionsUpTo_mono rise (order_le hv)
    exact Submodule.mem_sup_right (X.level_mem_totalAtLeast ne moved (by simp))

/-- A criterion for the pairing of `G` with `m` to lie in `highSpan`. Fix a point `z`. Take all
families of monomials `X ^ E β` of degree `|E β| ≤ k β` in the coordinates `≤ β` for which the
integral of `G(ξ) ∏ (η β - z) ^ E β` is not zero. It suffices that for these `m` lies in
`offLevels z c` with `c β = k β + 1 - |E β|`. -/
theorem measurePairing_mem_highSpan [DecidableEq ι] {μ} (z)
    (mem : ∀ E : _ → _ →₀ ℕ, (∀ β, ↑(E β).support ⊆ Iic β ∧ wt (E β) ≤ k β) →
      integral p G (fun β => 𝐗[z]^(E β)) .univ μ ≠ 0 →
        m ∈ X.offLevels z fun β => k β + 1 - wt (E β)) :
    X.measurePairing k μ G m ∈ X.highSpan.toSubmodule := by
  -- Expand the translations about `z`, with the coefficients `u β I`, and integrate term by term.
  choose u raises taylor using fun β => (X.translation_div_mem β (lastPoint p β) z).2
  let terms := Fintype.piFinset (u · |>.support)
  let term (E : _ → _) := X.projectedProduct (lastPoint p) k fun β => u β (E β)
  have expansion (η : WittIndex ι n → _) : X.projectedProduct (lastPoint p) k
      (fun β => (X.translation β (lastPoint p β) / X.translation β (η β)).val) =
      ∑ E ∈ terms, (∏ β, eval K n (η β) 𝐗[z]^(E β)) • term E := by
    simpa [taylor, eval_translate_eq_eval_add] using
      map_polynomialMap (X.projectedProduct (lastPoint p) k) u (-z + η ·)
  let I (E : _ → _) := integral p G (fun β => 𝐗[z]^(E β)) .univ
  have value (μ) : X.measurePairing k μ G = ∑ E ∈ terms, I E μ • term E := by
    -- Both sides are additive in the measure, and for a point mass this is the expansion.
    induction μ using Finsupp.induction_linear with
    | single =>
      simp only [measurePairing, Finsupp.linearCombination_single, expansion]
      simp [I, integral, Finset.smul_sum, smul_smul]
    | _ => simp [add_smul, Finset.sum_add_distrib, *]
  -- A nonzero term has `|E β| ≤ k β` and `I E μ ≠ 0`, so `m` is off the levels that it sees.
  rw [value, LinearMap.sum_apply]
  refine sum_mem fun E _ => ?_
  by_cases zero : I E μ • term E = 0
  · simp [zero]
  have block (β) : ↑(E β).support ⊆ Iic β ∧ wt (E β) ≤ k β :=
    weight_le_of_projectedProduct_ne_zero (raises β _).2 (right_ne_zero_of_smul zero)
  have off : m ∈ X.offLevels z fun β => k β + 1 - wt (E β) :=
    mem E block (left_ne_zero_of_smul zero)
  exact Submodule.smul_mem _ _ (X.offLevels_le_comap_highSpan (raises · _) off)

/-! ### The annihilator -/

/-- The annihilator of a subspace `A`: the polynomials of degree at most `N - 10 b Δ` whose pairing
with each vector of `A` lies in `highSpan`, for all levels `k` and all measures under which
orders and degrees are dual up to `3 Δ` (`IsPairingMeasure`). It imitates the polynomials on which a
space of distributions vanishes, and it gives the field `annihilator` of `jetDuality`. -/
def annihilator (A : M.Sub Unit) : Submodule K (JetRing K ι n) :=
  weightLE K w (S.N - 10 * b * S.Δ) ⊓
    ⨅ (k) (μ) (_ : IsPairingMeasure (S.N - 10 * b * S.Δ) (3 * S.Δ) (k ·) .univ μ),
      A.toSubmodule.orthogonalBilin ((X.measurePairing k μ).flip.compr₂ X.highSpan.toSubmodule.mkQ)

theorem mem_annihilator : G ∈ X.annihilator A ↔ G ∈ weightLE K w (S.N - 10 * b * S.Δ) ∧
    ∀ k μ, IsPairingMeasure (S.N - 10 * b * S.Δ) (3 * S.Δ) (k ·) .univ μ →
      ∀ m ∈ A.toSubmodule, X.measurePairing k μ G m ∈ X.highSpan.toSubmodule := by
  simp [annihilator, -Sub.mem_toSubmodule]

variable [DecidableEq ι]
  (low : G ∈ weightLE _ (normalizedWeight p 1) (S.N - 10 * Fintype.card (WittIndex ι n) * S.Δ))
include low

/-- A subspace `A` annihilates `G` if in some block its vectors have a larger weight or a smaller
order than the terms of `G` can detect; this covers both orders and degrees. Let `G` have degree at
most `N - 10 b Δ`, for `b` blocks. Multiply the degree `w β` of the coordinate `β` by
`a β ∈ [-1, 1]`, with `a` antitone, and nonnegative unless `z = 0`. Let `G` have order at least `θ`
at `z` for these degrees. It suffices that `A` lies in `offLevels z c` whenever
`θ ≤ ∑ a β c β + 4 b Δ`. The number `4 b Δ` allows an error of `4 Δ` in each block. -/
theorem mem_annihilator_of_mem_vanishingOrderGE {a : WittIndex ι n → ℝ} (sign : 0 ≤ a ∨ z = 0)
    (abs_le : ∀ β, |a β| ≤ 1) (anti : Antitone a) (order : G ∈ vanishingOrderGE z (a * w) θ)
    (off : ∀ c, θ ≤ ∑ β, a β * c β + 4 * b * S.Δ → A.toSubmodule ≤ X.offLevels z c) :
    G ∈ X.annihilator A := by
  refine X.mem_annihilator.2 ⟨low, fun k μ hμ m hm =>
    X.measurePairing_mem_highSpan z fun E block ne => off _ ?_ hm⟩
  -- If the integral is not zero, the orders are small. In the block `β` the factors are at least
  -- `a β`.
  have light (β) : 𝐗[z]^(E β) ∈ supportedWeightLE p K (Iic β) (k β) :=
    translate_monomial_mem_supportedWeightLE _ (block β)
  have factor (β) : a β * wt (E β) ≤ (E β).weight (a * w) := by
    simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.mul_apply, mul_smul_comm]
    gcongr with γ hγ
    exacts [(normalizedWeight_pos γ).le, anti ((block β).1 hγ)]
  calc θ ≤ ∑ β, (a β * k β + 3 * S.Δ - (E β).weight (a * w)) :=
        hμ.le_sum ⟨by simp, low⟩ light sign abs_le order (fun _ => monomial_mem_vanishingOrderGE) ne
    _ ≤ ∑ β, (a β * (k β + 1 - wt (E β)) + 4 * S.Δ) :=
        Finset.sum_le_sum fun β _ => by
          linarith [factor β, neg_le_of_abs_le (abs_le β), S.one_le_Δ]
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
        ring

/-- **Distributions of large weight annihilate polynomials of small degree.** Give the variable `l`
the weight `τ l` with `|τ l| ≤ 1`, so that its coordinate `j` has the `τ`-weighted degree
`τ l * p ^ (j + 1 - n)`. Let `A` lie in the sum of the subspaces `{y β ≥ c β}` whenever
`∑ τ c < γ`, as the vectors with `∑ τ y ≥ γ` do if `τ ≥ 0`. Then `A` annihilates every polynomial of
`τ`-weighted degree at most `γ - 10 b Δ` and degree at most `N - 10 b Δ`. -/
theorem mem_annihilator_of_weight_le {τ : ι → ℝ} (abs_le : ∀ l, |τ l| ≤ 1) {γ : ℝ}
    (heavy : ∀ c : _ → ℝ, ∑ β : WittIndex ι n, τ β.1 * c β < γ → A ≤ ⨆ β, (X.y β).step (c β))
    (hG : G ∈ weightLE K (normalizedWeight p τ) (γ - 10 * b * S.Δ)) :
    G ∈ X.annihilator A := by
  -- For the factors `-τ` the order at the origin is minus the `τ`-weighted degree.
  have weights : (-τ ·.1) * w = -normalizedWeight p τ := by
    ext
    simp [coordWeight, div_eq_mul_inv, mul_left_comm]
  have order : G ∈ vanishingOrderGE (p := p) 0 ((-τ ·.1) * w) (-(γ - 10 * b * S.Δ)) :=
    (mem_vanishingOrderGE_origin_iff weights).2 hG
  have anti : Antitone fun β : WittIndex ι n => -τ β.1 := by
    rintro _ _ ⟨⟩
    rfl
  refine X.mem_annihilator_of_mem_vanishingOrderGE low (.inr rfl) (by simp [abs_le]) anti order
    fun c le => ?_
  -- The sum of the `τ c` is small, and the steps of the `y β` are summands of `offLevels`.
  have small : ∑ β, τ β.1 * c β < γ := by
    simp only [neg_mul, Finset.sum_neg_distrib] at le
    linarith [S.Δ_le_mul, S.Δ_pos]
  calc A.toSubmodule ≤ ⨆ β, X.weightAtLeast β (c β) := by
        grw [Sub.toSubmodule_le_toSubmodule.2 (heavy c small), toSubmodule_iSup]
    _ ≤ X.offLevels 0 c := iSup_mono fun _ => le_sup_left

/-- **Distributions annihilate polynomials of higher order.** Let `T` be a lower set of blocks. The
distributions at `z` of order at most `θ` in the blocks of `T` annihilate every polynomial of degree
at most `N - 10 b Δ` that vanishes at `z` to order at least `#T θ + 10 b Δ` in the coordinates of
`T`. -/
theorem mem_annihilator_distributionsAt {T : Finset (WittIndex ι n)}
    (hT : IsLowerSet (T : Set (WittIndex ι n)))
    (order : G ∈ vanishingOrderGE z ((T : Set _).indicator w) (T.card * θ + 10 * b * S.Δ)) :
    G ∈ X.annihilator (X.distributionsAt T z θ) := by
  have anti : Antitone (if · ∈ T then (1 : ℝ) else 0) := fun γ β le => by
    by_cases mem : β ∈ T <;> simp [mem, ite_nonneg, show β ∈ T → γ ∈ T from hT le]
  have weights : (T : Set _).indicator w = (if · ∈ T then 1 else 0) * w := by
    simp [funext_iff, indicator_apply]
  refine X.mem_annihilator_of_mem_vanishingOrderGE low (.inl fun β => by positivity) (by grind) anti
    (weights ▸ order) fun c le => ?_
  -- As `G` has high order in `T`, the level `c β` is well above `θ` in some block `β ∈ T`.
  obtain ⟨β, hβ, lt⟩ := Finset.exists_lt_of_sum_lt <| calc
    ∑ β ∈ T, (θ + 3 * S.Δ) < T.card * θ + 10 * b * S.Δ - 4 * b * S.Δ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        linarith [S.Δ_le_mul, S.card_mul_le T, S.Δ_pos]
    _ ≤ ∑ β ∈ T, c β := by simpa using le
  exact X.distributionsAt_le_offLevels hβ lt.le

omit low in
/-- **A space that annihilates `G` with `G(0) ≠ 0` misses the Dirac mass at `0`.** That is, its
vectors of order at most `0` at the origin in all blocks lie in `highSpan`, modulo which the pairing
is read. In the application the vectors of order `0` have a positive dimension modulo `highSpan`
(`cellProbability_le_relVal_highSpan`). -/
theorem distributionsAt_inf_le_highSpan (kills : G ∈ X.annihilator A)
    (ne : eval K n (0 : ι → WittVector p K) G ≠ 0) :
    X.distributionsAt .univ 0 0 ⊓ A ≤ X.highSpan := by
  -- The vector `m` is the sum of its components `e k` on levels `k β` at the points `π`. On a
  -- vector of order zero a pairing measure acts as the Dirac mass, which gives `G(0) e k`.
  refine Sub.toSubmodule_le_toSubmodule.1 fun m hm => ?_
  obtain ⟨source, mem⟩ := Sub.mem_inf.1 hm
  obtain ⟨low, killed⟩ := X.mem_annihilator.1 kills
  let e (k) := X.projectedProduct (lastPoint p) k 1 m
  suffices ∀ k, e k ∈ X.highSpan.toSubmodule by
    simpa [Pi.one_def] using X.mem_of_forall_projectedProduct_mem _ this
  intro k
  by_cases! high : ∃ β, k β ≠ .last _ → k β + 1 ≤ S.N
  · -- On a low level other than the last the order at `π` is small, as `total β ≥ 0` on `m`.
    obtain ⟨β, small⟩ := high
    obtain ⟨inside, order⟩ := X.mem_distributionsAt.1 source
    have total : m ∈ X.totalAtLeast β 0 :=
      X.mem_totalAtLeast (z := 0) (mod_cast order β (Finset.mem_univ β)) (inside β) (by simp)
    exact X.projectedProduct_mem_highSpan (fun _ => one_mem _) X.totalAtLeast_mem total
      fun ne _ hv => Submodule.mem_sup_left <|
        X.level_mem_orderAtMost_of_total ne hv (by linarith [small ne])
  -- High levels have a pairing measure: the errors `3 Δ` add up to `3 b Δ`.
  obtain ⟨μ, hμ⟩ := exists_isPairingMeasure K (c := S.N - 10 * b * S.Δ) (T := .univ)
    (fun β => Fin.val_lt_last (high β).1) (S.pow_dvd_Δ.mul_left 3) (by simp [isLowerSet_univ])
    fun β => by
      push_cast
      linarith [(high β).2, S.card_mul_le .univ, S.Δ_le_mul, S.one_le_Δ]
  push_cast at hμ
  let π (β : WittIndex ι n) : ι → WittVector p K := lastPoint p β
  have value :
      X.measurePairing k (.single (0, π) 1) G m = eval K n (0 : ι → WittVector p K) G • e k := by
    simp [measurePairing, π, e, Pi.one_def]
  have near : X.measurePairing k (μ - .single (0, π) 1) G m ∈ X.highSpan.toSubmodule := by
    -- The two measures differ only on terms that miss the full degree by `3 Δ` in some block.
    refine X.measurePairing_mem_highSpan 0 fun E block differ => ?_
    obtain ⟨β, light⟩ : ∃ β, wt (E β) ≤ k β - 3 * S.Δ := by
      by_contra! heavy
      -- Otherwise `μ` and the Dirac mass have the same integral.
      refine differ ?_
      simpa [sub_eq_zero, π] using hμ.integral_eq ⟨by simp, low⟩
        (fun β => translate_monomial_mem_supportedWeightLE 0 (block β))
        (by simpa [support_monomial] using heavy)
    exact X.distributionsAt_le_offLevels (Finset.mem_univ β) (by linarith) source
  rw [← Submodule.smul_mem_iff _ ne, ← value]
  simpa using sub_mem (killed k μ hμ m mem) near

end

/-! ### Jet duality -/

variable [DecidableEq ι]

open RealFiltration CatZeroCone WittVanishing.DistributionFiltrations in
/-- **Jet duality from the axioms.** This constructs, for each filtration `U` of the module, a space
of polynomials, its *annihilator*, and proves the four rules by which the filtrations of `P` act on
polynomials like spans of derivatives of Dirac masses (`WittVanishing.JetDuality`, at the point
`0`). Two things are assumed, for the constants `S` (`Margins`: the unit `Δ`, the ratio `ρ`, which
is also the scale of `P`, and `σ = ρ Δ`). The filtrations of `P`, multiplied by `σ`, are those of a
model `H : DistributionModel` at the `p`-adic integers (`x_eq`, `y_eq`). The analogue of the Dirac
mass at `0` has dimension at least `v = ρ ^ (-10 b)`, for `b` blocks, modulo `highSpan`, the
subspace that the pairing neglects (`large`).

Units. `H` measures in absolute values, and `P` in the unit `Δ = σ / ρ`, from base values
`(A, B)`, the *corner*; `H.atCorner` sets it. In `large` the vectors of order `θ = 0` at the point
`ξ = 0` in all blocks are taken for the corner `(A Δ, B Δ)`, and `highSpan` for the lower corner
`(A Δ - Δ / 8, B Δ - Δ / 8)`. Put `κ = 1 / (8 ρ) = Δ / (8 σ)`. A filtration `U` annihilates `F` if
its step at `-κ` does, for the lower corner. So the dimension `v` counts on all of `[-κ, 0]` in
`relVal`, the integral over `t` of the dimension of one step at `t` modulo another, and the lower
bound is `v κ`. -/
def jetDuality (H : DistributionModel M S)
    {P : WittVanishing.DistributionFiltrations p ι n (M.Sub Unit)} (ρ_eq : P.ρ = S.ρ)
    (x_eq : ∀ β w, H.x β (ofPadicInt p _ w) = S.σ • P.x β w)
    (y_eq : ∀ β, H.y β = S.σ • P.y β)
    (large : S.relLowerBound ≤ relVal
      ((H.atCorner (P.corner · * S.Δ)).distributionsAt .univ (ξ := 0) (θ := 0))
      (H.atCorner (P.corner · * S.Δ - S.Δ / 8)).highSpan) :
    WittVanishing.JetDuality S.Δ P 0 :=
  -- The rules are `Interpolation`, the two `mem_annihilator_…` and
  -- `distributionsAt_inf_le_highSpan`, applied to each step of the filtrations.
  -- The steps at `t` are the subspaces of the model `X t`, which has the corner
  -- `(A Δ + t σ, B Δ + t σ)`. Annihilators use the step at `-κ`.
  let X (t : ℝ) := H.atCorner (P.corner · * S.Δ + t * S.σ)
  let κ : ℝ := 1 / (8 * S.ρ)
  have := S.nonempty
  have Δ_pos := S.Δ_pos
  have σ_pos := S.σ_pos
  have le_ρ := S.le_ρ
  have κ_pos : 0 < κ := by positivity
  -- A degree `θ` in the unit `Δ` is the value `θ / ρ = θ Δ / σ` of a filtration of `P`.
  have div_eq (θ : ℝ) : θ / P.ρ = θ * S.Δ / S.σ := by
    rw [ρ_eq, S.coe_σ]
    field
  have N_eq : P.ρ / 2 ^ 30 * S.Δ = S.N := by
    rw [ρ_eq, Margins.N, S.coe_σ]
    ring
  have low_eq : (P.ρ / 2 ^ 30 - 10 * b : ℝ) * S.Δ = S.N - 10 * b * S.Δ := by rw [sub_mul, N_eq]
  have x_eq (t β w θ) : ((X t).x β (ofPadicInt p _ w)).step (-(θ * S.Δ)) =
      (P.x β w).step (t - (θ - P.corner (.inl β)) / P.ρ) := by
    rw [atCorner_x, step_shift, x_eq, step_smul S.σ_ne_zero, div_eq]
    exact congrArg _ (by field)
  have y_eq (t β c) :
      ((X t).y β).step c = (P.y β).step (t + P.corner (.inr β) / P.ρ + c / S.σ) := by
    rw [atCorner_y, step_shift, y_eq, step_smul S.σ_ne_zero, div_eq]
    exact congrArg _ (by field)
  have point (t w T θ) : (P.distributionsAt w T θ).step t =
      (X t).distributionsAt T (ofPadicInt p _ <| w ·) (θ * S.Δ) := by
    simp only [WittVanishing.DistributionFiltrations.distributionsAt, step_fold_inf, step_window,
      step_shift, distributionsAt, x_eq, y_eq, zero_div, add_zero]
  { distributionsAt_le vanish heavy near t := by
      rw [point]
      refine (X t).distributionsAt_le_of_forall_eval_eq_zero (N_eq ▸ vanish)
        (fun r le => .trans ?_ (heavy t)) fun g => by simpa only [point, add_mul] using near g t
      simp only [y_eq]
      refine iInf_step_le_step_weightGE one_le_sum_one ?_
      simpa [← Finset.sum_div, div_eq, N_eq] using div_le_div_of_nonneg_right le σ_pos.le
    annihilator U := (X (-κ)).annihilator (U.step (-κ))
    annihilator_sup U U' := by
      simp only [annihilator, step_sup, Sub.toSubmodule_sup, Submodule.orthogonalBilin_sup,
        iInf_inf_eq, inf_inf_distrib_left (weightLE ..)]
    le_annihilator_distributionsAt w T θ hT G hG := by
      rw [point]
      exact mem_annihilator_distributionsAt _ (low_eq ▸ hG.2) hT
        (by simpa only [add_mul, mul_assoc] using! hG.1)
    le_annihilator_weightGE hτ one_le γ G hG := by
      refine mem_annihilator_of_weight_le _ (low_eq ▸ hG.2) (by simpa using! hτ)
        (fun c lt => ?_) (sub_mul γ .. ▸ hG.1)
      simp only [y_eq]
      refine step_weightGE_le one_le ?_
      simpa only [← mul_div_assoc, ← Finset.sum_div, div_eq] using
        div_lt_div_of_pos_right lt σ_pos
    le_relVal {U F} hF kills := by
      -- Let `V` be the step at `0` of the source for all blocks. It lies in the step at `-κ`, whose
      -- part in `U` lies in `highSpan`.
      let V := (P.distributionsAt 0 .univ 0).step 0
      have inside : V ≤ (X (-κ)).distributionsAt .univ 0 0 := by
        simpa [V, point, ← Pi.zero_def] using
          (P.distributionsAt 0 .univ 0).antitone_step (neg_nonpos.2 κ_pos.le)
      have le_span : V ⊓ U.step (-κ) ≤ (X (-κ)).highSpan := (inf_le_inf_right _ inside).trans <|
        distributionsAt_inf_le_highSpan _ kills (by simpa [padicEval, ← Pi.zero_def] using hF)
      have κ_eq : κ * S.σ = S.Δ / 8 := by
        rw [S.coe_σ]
        field
      calc _ = S.relLowerBound * κ := by
            simp only [ρ_eq, κ, Margins.relLowerBound]
            field
        _ ≤ relVal V (X (-κ)).highSpan * κ := by
            grw [large]
            simp [V, point, X, κ_eq, ← Pi.zero_def, ← sub_eq_add_neg]
        _ ≤ relVal V (U.step (-κ)) * κ := by grw [relVal_le_of_inf_le le_span]
        _ ≤ relVal (P.distributionsAt 0 .univ 0) U := by
            simpa using! relVal_step_mul_le _ U (neg_nonpos.2 κ_pos.le) }

end LocalComparison.DistributionModel

