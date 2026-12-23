import Lib.LinearAlgebra.OrderedProduct
import New.WittVanishing.JetDuality.Margins
import New.Foundations.RankModule.Levels
import New.ModP.SpectralMeasure.Orbit.Splitting

/-!
# Subspaces that behave like distributions on Witt vectors

Jet duality is proved from axioms under which subspaces of a module behave like spaces of
distributions. This file states them (`DistributionModel`) and sets up the operators of the proof;
`WittAction.DigitExtension` verifies the axioms for digit filtrations, and `WittAction.Translation`,
`Interpolation` and `Annihilator` deduce the duality. Let `M` be a module over `K = 𝔽̄_p` with a
real dimension on subspaces (`RankModule`), and `β` a block (glossary in `JetDuality.Defs`). The
model is the dual of the polynomials of degree at most `R` on a line, with the basis `δ_χ^(k)` of
Taylor coefficients at `χ`.

* order at most `θ` at `χ ∈ W(K)` (`orderAtMost`): `{x β χ ≥ -θ}`; in the model the `δ_χ^(k)`,
  `k ≤ θ`.
* weight at least `c` (`weightAtLeast`): `{y β ≥ c}`; the `δ_χ^(k)`, `k ≥ c`. A monomial `ξ ^ I` has
  the degree `wt I`, where the coordinate `j` counts `p ^ (j + 1 - n)`.
* level `k` at a centre `z ∈ ℕ`, with projection `P_k^z` (`level`): the integer part of `y β`, up to
  `R = p ^ (a + 1)`, in a grading that splits `x β z` and `y β`; the line of `δ_z^(k)`.
* `total`: weight minus order; zero in the model. For digits it is like a Gaussian variable and
  `y β` is unbounded, whence the errors `p ^ a ≪ Δ ≪ N ≪ R` (`Margins`) and statements
  modulo `{y β ≥ R}`.

Main result (`level_mul_level_mem_raising`): for two centres and `k ≥ l`, `P_k^z' P_l^z` raises
order and weight by about `k - l`; in the model it takes `δ_z^(l)` to
`(k.choose l) (z - z') ^ (k - l) δ_z'^(k)`. Then come products of operators, one for each block
(`projectedProduct`), and `highSpan`, modulo which the pairing of `Annihilator` is read.
-/

open MvPolynomial WittJet ValuedModule RankModule RealFiltration Splitting Set
open scoped NNReal Pointwise CatZeroCone

noncomputable section

namespace LocalComparison

variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {M : RankModule 𝔽̄_[p]}
  {S : Margins p ι n}

local notation "K" => 𝔽̄_[p]

local notation "𝕎" => WittVector p K

variable (M S) in
/-- Axioms for filtrations that let vectors imitate distributions. The block `β = (l, i)`, `i < n`,
stands for the Witt vectors modulo `p ^ d`, where `d = i + 1` is its depth. It has filtrations
`x β χ` of `M` for `χ ∈ W(K)` (minus the order at `χ`), which depend only on `χ` modulo `p ^ d`, a
filtration `y β` (the weight), and for each centre `z ∈ ℕ` a real grading of `M` that induces
`y β`. The action of `Kˣ` attached to that grading, its *torus*, permutes the `x β χ` by the
homotheties `χ ↦ z + [t] (χ - z)`. The grading *splits* (`Splits`: all steps `{x ≥ c}` are graded
subspaces) every `y γ`, the `x γ χ` of the other blocks, and `x β z`; and the sum `x β z ∔ y β` does
not depend on `z`. The constants `S` are those of `Margins`.

Model: on the span of the `δ_χ^(k)`, `0 ≤ k ≤ R`, let `x χ` have the value `-k` and `y` the value
`k` on `δ_χ^(k)`, and let `δ_z^(k)` have the degree `k` in the grading at `z`. In characteristic
zero the apolar form identifies this space with the binary forms of degree `R`; then `R + x χ` and
`y` are the orders of vanishing at `χ` and at infinity, and the torus is that of `PGL₂` which fixes
`z` and infinity. -/
structure DistributionModel where
  /-- The filtration of a block at a point: `{x β χ ≥ -θ}` stands for order at most `θ` at `χ`. -/
  x : WittIndex ι n → 𝕎 → M.Filtration
  /-- The filtration of a block at infinity: `{y β ≥ a}` stands for weight at least `a`. -/
  y : WittIndex ι n → M.Filtration
  /-- The real grading of the block `β` at the centre `z`, given by its filtrations `{degree ≥ a}`
  and `{-degree ≥ a}`, which have the sum `0`. -/
  splitting : WittIndex ι n → ℕ → Splitting (M.Sub Unit)
  /-- The upper filtration of each grading is `y β`. -/
  up_eq : ∀ β z, (splitting β z).up = y β
  /-- All filtrations `y γ` have graded steps. -/
  splits_y : ∀ β z γ, (splitting β z).Splits (y γ)
  /-- The filtrations `x γ χ` that the torus fixes have graded steps: those of the other blocks, and
  `x β z` at the centre. -/
  splits_x : ∀ β (z : ℕ) γ (χ : 𝕎), (γ = β → χ = z) → (splitting β z).Splits (x γ χ)
  /-- The sum `x β z ∔ y β`, which adds the values in a common adapted basis, is the same for all
  centres. In the model it is the constant `0`. -/
  coneAdd_eq : ∀ β (z : ℕ), x β z ∔ y β = x β 0 ∔ y β
  /-- Only the point modulo `p ^ d` matters. -/
  periodic : ∀ β {χ χ'}, (p : 𝕎) ^ blockDepth β ∣ χ - χ' → x β χ = x β χ'
  /-- The map `orbitMap s` imitates, on filtrations, the operator that multiplies the real degree
  `c` of a grading by `s ^ c`; it is a fibre of a Harder–Narasimhan filtration
  (`Splitting.orbitMap`). In the model this operator multiplies `δ_z^(k)` by `s ^ k`, so it takes
  `δ_χ^(0) = ∑ (χ - z) ^ k δ_z^(k)` to the Dirac mass at `z + s (χ - z)`. For a block over `l` and
  `s = t ^ p ^ (n - 1)` the map moves the `x β χ / p ^ a` as the homothety
  `χ ↦ z + [t] (χ - z)`, where `[t]` is the Teichmüller lift. The exponent gives `s` the degree one
  when `t ^ p ^ j` is the Witt coordinate `(l, j)`. For digits, `x β` and `y β` are `p ^ a` times
  filtrations `ζ`: the grading is scaled, so that rounding to integer levels costs little, but the
  law holds for the unscaled `ζ` as argument (`orbitMap_slopeLine`). -/
  orbitMap_eq : ∀ β (z : ℕ) (t : Kˣ) χ,
    (splitting β z).orbitMap (t ^ p ^ (n - 1)) ((p ^ S.a : ℝ≥0)⁻¹ • x β χ) =
      (p ^ S.a : ℝ≥0)⁻¹ • x β (z + .teichmuller p (t : K) * (χ - z))

namespace DistributionModel

variable (X : DistributionModel M S) {v : M.Carrier} {T : Finset (WittIndex ι n)}
  {β γ : WittIndex ι n} {ξ : ι → WittVector p 𝔽̄_[p]} {χ χ' : WittVector p 𝔽̄_[p]} {c θ θ' s : ℝ}
  {z z' : ℕ} {k : Fin (p ^ (S.a + 1) + 1)} {u u' : Module.End 𝔽̄_[p] M.Carrier}
  {I J : WittIndex ι n →₀ ℕ}

/-- The same data with orders and weights counted from the corner `c`, as in
`DistributionFiltrations`: the values of the `x β χ` drop by `c (.inl β)` and those of the `y β` by
`c (.inr β)`. So below the corner is `0`. -/
@[simps x y]
def atCorner (c : WittIndex ι n ⊕ WittIndex ι n → ℝ) : DistributionModel M S where
  __ := X
  x β χ := (X.x β χ).shift (-c (.inl β))
  y β := (X.y β).shift (-c (.inr β))
  splitting β z := (X.splitting β z).shift (-c (.inr β))
  up_eq β z := X.up_eq β z ▸ rfl
  splits_y β z γ := shift_splits_iff.2 ((X.splits_y β z γ).shift _)
  splits_x β z γ χ fixed := shift_splits_iff.2 ((X.splits_x β z γ χ fixed).shift _)
  coneAdd_eq β z := by simp only [shift_coneAdd_shift, X.coneAdd_eq]
  periodic β _ _ dvd := X.periodic β dvd ▸ rfl
  orbitMap_eq := by simp [smul_shift, orbitMap_shift, X.orbitMap_eq]

/-- The filtration at a `p`-adic integer `w` is that at the natural number below `p ^ n` congruent
to `w`. -/
theorem x_ofPadicInt (w : ℤ_[p]) : X.x β (.ofPadicInt p K w) = X.x β (w.appr n) :=
  X.periodic β <| (pow_dvd_pow _ (blockDepth_le β)).trans <| by
    simpa using map_dvd (WittVector.ofPadicInt p K) (Ideal.mem_span_singleton.1 (w.appr_spec _))

/-! ### Distributions -/

local notation "wt" => Finsupp.weight (R := ℕ) (normalizedWeight p (ι := ι) (n := n) 1)
local notation "R" => p ^ (S.a + 1)

variable (T ξ θ) in
/-- The vectors that imitate distributions at the point `ξ` of order at most `θ` in the blocks of
`T`: all `y β ≥ 0` (the window), and `x β (ξ l) ≥ -θ` for each block `β ∈ T` over a variable `l`.
This subspace is one step of the filtration `DistributionFiltrations.distributionsAt`. -/
def distributionsAt : M.Sub Unit :=
  (⨅ β, (X.y β).step 0) ⊓ T.inf fun β => (X.x β (ξ β.1)).step (-θ)

/-- The sum of the filtrations at the origin and at infinity: the weight minus the order at the
origin, in a common adapted basis. It is the same at all integer centres (`coneAdd_eq`). In the
model it is the constant `0`, so there `{total ≥ c}` is zero for `c > 0`. In general a vector of
order at most `θ < k` at the centre need not have a zero component on the level `k`; the component
only has `total ≥ k - θ` (`level_mem_totalAtLeast`). -/
abbrev total (β : WittIndex ι n) : M.Filtration := X.x β 0 ∔ X.y β

theorem splits_total (β z γ) : (X.splitting β z).Splits (X.total γ) := by
  rw [total, ← X.coneAdd_eq γ z]
  exact (X.splits_x β z γ z fun _ => rfl).coneAdd (isOpposite _) (X.splits_y ..)

variable (β χ θ) in
/-- The vectors of order at most `θ` at `χ` in the block `β`, the step `{x β χ ≥ -θ}`. -/
abbrev orderAtMost : Submodule K M.Carrier := ((X.x β χ).step (-θ)).toSubmodule

variable (β c) in
/-- The vectors of weight at least `c` in the block `β`, the step `{y β ≥ c}`. -/
abbrev weightAtLeast : Submodule K M.Carrier := ((X.y β).step c).toSubmodule

variable (β c) in
/-- The vectors whose weight exceeds their order by `c`, the step `{total β ≥ c}`. -/
abbrev totalAtLeast : Submodule K M.Carrier := ((X.total β).step c).toSubmodule

theorem mem_distributionsAt : v ∈ (X.distributionsAt T ξ θ).toSubmodule ↔
    (∀ β, v ∈ X.weightAtLeast β 0) ∧ ∀ β ∈ T, v ∈ X.orderAtMost β (ξ β.1) θ := by
  simp [distributionsAt, mem_iInf, Sub.mem_finset_inf]

variable (β χ θ) in
/-- The distributions at `χ` of order at most `θ` in the block `β`, modulo those of weight at least
`R = p ^ (a + 1)`: the vectors with `y β ≥ 0` in `{x β χ ≥ -θ} + {y β ≥ R}`. The gradings below have
only the degrees `0, …, R`, so the operators made from them are controlled only modulo
`{y β ≥ R}`. -/
def distributionsUpTo : Submodule K M.Carrier :=
  X.weightAtLeast β 0 ⊓ (X.orderAtMost β χ θ ⊔ X.weightAtLeast β (R : ℕ))

theorem distributionsAt_le (hβ : β ∈ T) :
    (X.distributionsAt T ξ θ).toSubmodule ≤ X.distributionsUpTo β (ξ β.1) θ := fun _ hv =>
  have ⟨inside, order⟩ := X.mem_distributionsAt.1 hv
  ⟨inside β, Submodule.mem_sup_left (order β hβ)⟩

theorem distributionsUpTo_mono (le : θ ≤ θ') :
    X.distributionsUpTo β χ θ ≤ X.distributionsUpTo β χ θ' :=
  inf_le_inf_left _ (sup_le_sup_right (fun _ hv => (X.x β χ).antitone_step (neg_le_neg le) hv) _)

/-- Order at most `θ` at an integer centre and weight at least `c` give `total ≥ c - θ`. -/
theorem mem_totalAtLeast (order : v ∈ X.orderAtMost β z θ) (weight : v ∈ X.weightAtLeast β c)
    (le : s ≤ c - θ) : v ∈ X.totalAtLeast β s := by
  rw [totalAtLeast, total, ← X.coneAdd_eq β z]
  exact (X.x β z ∔ X.y β).antitone_step (by linarith)
    ((X.x β z).step_inf_step_le_step_coneAdd _ (-θ) c (Sub.mem_inf.2 ⟨order, weight⟩))

/-! ### Levels -/

variable (β z k) in
/-- The projection to the level `k` of the block `β`: in the grading at the centre `z` the summand
where `k ≤ y β < k + 1`; there is no lower bound if `k = 0` and no upper bound if `k = R`. -/
abbrev level : Module.End K M.Carrier := (X.splitting β z).level R k

theorem up_eq_up : (X.splitting β z).up = (X.splitting β z').up := by simp [X.up_eq]

/-- One has `y β ≥ k` on the level `k > 0`, and on the level `0` of a vector with `y β ≥ 0`. -/
theorem level_mem_weightAtLeast (hv : k = 0 → v ∈ X.weightAtLeast β 0) :
    X.level β z k v ∈ X.weightAtLeast β k := by
  rw [weightAtLeast, ← X.up_eq β z] at *
  exact level_apply_mem_step hv

/-- The last level lies in `{y β ≥ R}`. So for a subspace `B` that contains this step only the other
levels need a look. -/
theorem level_mem_of_ne_last {B} (top : X.weightAtLeast β (R : ℕ) ≤ B)
    (mem : k ≠ .last _ → X.level β z k v ∈ B) : X.level β z k v ∈ B := by
  obtain rfl | ne := eq_or_ne k (.last _)
  · exact top (X.level_mem_weightAtLeast (k := .last _) (by simp [NeZero.ne p]))
  · exact mem ne

/-- One has `y β < k + 1` on the level `k` unless `k = R`. -/
theorem weightAtLeast_le_ker (ne : k ≠ .last _) (le : k + 1 ≤ s) :
    X.weightAtLeast β s ≤ (X.level β z k).ker :=
  fun _ hv => (X.up_eq β z ▸ step_le_ker_level s ne le) hv

/-- If `k < R`, a bound for the order at the centre modulo `{y β ≥ s}`, `s ≥ k + 1`, holds exactly
on the level `k`. -/
theorem level_mem_orderAtMost (ne : k ≠ .last _) (le : k + 1 ≤ s)
    (hv : v ∈ X.orderAtMost β z θ ⊔ X.weightAtLeast β s) :
    X.level β z k v ∈ X.orderAtMost β z θ := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hv
  rw [map_add, X.weightAtLeast_le_ker ne le hb, add_zero]
  exact level_mem_stabilizer _ _ (X.splits_x β z β z fun _ => rfl) _ a ha

/-- If `k < R`, a distribution of order at most `θ` at the centre has `total ≥ k - θ` on the level
`k`. -/
theorem level_mem_totalAtLeast (ne : k ≠ .last _) (hv : v ∈ X.distributionsUpTo β z θ)
    (le : s ≤ k - θ) : X.level β z k v ∈ X.totalAtLeast β s :=
  X.mem_totalAtLeast (X.level_mem_orderAtMost ne (mod_cast Fin.val_lt_last ne) hv.2)
    (X.level_mem_weightAtLeast fun _ => hv.1) le

/-- Conversely, if `k < R`, then `total ≥ k + 1 - θ` gives the order at most `θ` on the level
`k`. -/
theorem level_mem_orderAtMost_of_total (ne : k ≠ .last _) (hv : v ∈ X.totalAtLeast β s)
    (le : k + 1 - θ ≤ s) : X.level β z k v ∈ X.orderAtMost β z θ := by
  -- A vector with `total ≥ k + 1 - θ` has order at most `θ` modulo `{y β ≥ k + 1}`.
  rw [totalAtLeast, total, ← X.coneAdd_eq β z] at hv
  have split : (X.x β z ∔ X.y β).step s ≤ (X.x β z).step (-θ) ⊔ (X.y β).step (k + 1) :=
    step_coneAdd_le le_sup_left le_sup_right (by linarith)
  exact X.level_mem_orderAtMost ne le_rfl ((Sub.toSubmodule_sup ..).le (split hv))

/-! ### The operators of a block -/

variable (β) in
/-- The operators of the block `β`: those that keep each step of each filtration that is graded for
all centres of the block, such as the `y γ`, the sums `total γ` and the `x γ χ` of other blocks. -/
def blockOperators : Subalgebra K (Module.End K M.Carrier) :=
  M.stabilizer {x | ∀ z, (X.splitting β z).Splits x}

theorem level_mem_blockOperators : X.level β z k ∈ X.blockOperators β :=
  fun x hx => level_mem_stabilizer _ x (hx z)

variable (β χ χ' c) in
/-- The operators of the block `β` that move its distributions from `χ` to `χ'` with the error `c`:
those at `χ` of order at most `θ` go to those at `χ'` of order at most `θ + c`. -/
def moving : Submodule K (Module.End K M.Carrier) where
  carrier := {u ∈ X.blockOperators β |
    ∀ ⦃θ v⦄, v ∈ X.distributionsUpTo β χ θ → u v ∈ X.distributionsUpTo β χ' (θ + c)}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun _ _ hv => add_mem (h.2 hv) (h'.2 hv)⟩
  zero_mem' := ⟨zero_mem _, fun _ _ _ => zero_mem _⟩
  smul_mem' a _ h := ⟨SMulMemClass.smul_mem a h.1, fun _ _ hv => Submodule.smul_mem _ a (h.2 hv)⟩

variable (β c) in
/-- The vectors without components on the levels `l ≤ c`, at all centres. In the model it is the
span of the `δ_χ^(k)` with `k > c`. It is everything for `c < 0` and zero for `c ≥ R`. -/
def levelsAbove : Submodule K M.Carrier where
  carrier := {v | ∀ ⦃l : Fin (R + 1)⦄, l ≤ c → ∀ z, X.level β z l v = 0}
  add_mem' h h' _ le := by simp [h le, h' le]
  zero_mem' := by simp
  smul_mem' a _ h _ le := by simp [h le]

theorem levelsAbove_anti : Antitone (X.levelsAbove β) := fun _ _ le _ hv _ low => hv (low.trans le)

/-- There are no negative levels. -/
theorem mem_levelsAbove_of_neg (neg : c < 0) : v ∈ X.levelsAbove β c :=
  fun l le => absurd (le.trans_lt neg) l.1.cast_nonneg.not_gt

variable (β I) in
/-- The operators that raise the level by at least the degree `r` of the monomial `ξ ^ I`: they take
the levels above `c` to the levels above `c + r`. If `ξ ^ I` has a coordinate outside the block, all
vectors go there for all `c`, so the operator is zero. -/
def weightRaising : Submodule K (Module.End K M.Carrier) where
  carrier := {u | ∀ ⦃v⦄ c, (↑I.support ⊆ Iic β → v ∈ X.levelsAbove β (c - wt I)) →
    u v ∈ X.levelsAbove β c}
  add_mem' h h' _ c hv := add_mem (h c hv) (h' c hv)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' a _ h _ c hv := Submodule.smul_mem _ a (h c hv)

variable (β χ χ' c I) in
/-- The operators that move distributions from `χ` to `χ'` and raise their order by at most `r + c`
and their level by at least `r`, where `r` is the degree of the monomial `ξ ^ I` in the coordinates
of the block. The model is the coefficient of `ξ ^ r` in the translation by `ξ`, which takes
`δ_χ^(k)` to a multiple of `δ_χ^(k + r)`. -/
abbrev raising : Submodule K (Module.End K M.Carrier) :=
  X.moving β χ χ' (wt I + c) ⊓ X.weightRaising β I

section

variable {X} {χ'' : WittVector p 𝔽̄_[p]} {c' c'' : ℝ}

theorem apply_mem_weightAtLeast (hu : u ∈ X.blockOperators β) :
    v ∈ X.weightAtLeast γ c → u v ∈ X.weightAtLeast γ c :=
  hu _ (X.splits_y β · γ) c v

theorem moving_mono (le : c ≤ c') : X.moving β χ χ' c ≤ X.moving β χ χ' c' :=
  fun _ hu => ⟨hu.1, fun _ _ hv => X.distributionsUpTo_mono (by linarith) (hu.2 hv)⟩

/-- Moves compose, and the errors add up. -/
theorem mul_mem_moving (hu : u ∈ X.moving β χ' χ'' c) (hu' : u' ∈ X.moving β χ χ' c')
    (le : c' + c ≤ c'') : u * u' ∈ X.moving β χ χ'' c'' :=
  moving_mono le ⟨mul_mem hu.1 hu'.1, fun _ _ hv => add_assoc _ c' c ▸ hu.2 (hu'.2 hv)⟩

/-- The rises of the level add up in a product. -/
theorem mul_mem_weightRaising (hu : u ∈ X.weightRaising β I) (hu' : u' ∈ X.weightRaising β J) :
    u * u' ∈ X.weightRaising β (I + J) := by
  -- The factor `u'` leads from above `c - wt I - wt J` to above `c - wt I`, and `u` to above `c`.
  refine fun v c high => hu c fun hI => hu' _ fun hJ => ?_
  simpa [sub_sub] using high ((Finsupp.supported ℕ ℕ _).add_mem hI hJ)

/-- A translation of the variables turns `ξ ^ I` into monomials `ξ ^ J` of the block of at most the
same degree. So an operator that raises the weight as `ξ ^ I` demands does so for `ξ ^ J`. -/
theorem weightRaising_le (hJ : J ∈ (WittJet.translate n ξ (monomial I (1 : K))).support) :
    X.weightRaising β I ≤ X.weightRaising β J := fun _ hu _ c high => hu c fun block =>
  have ⟨block', light⟩ :=
    mem_supportedWeightLE.1 (translate_monomial_mem_supportedWeightLE ξ ⟨block, le_rfl⟩) J hJ
  X.levelsAbove_anti (sub_le_sub_left light c) (high block')

end

/-- **Order and weight rise together.** Project to the level `l` at the centre `z` and then to the
level `k ≥ l` at `z'`. This moves distributions from `z` to `z'`, raises their level by `k - l` and
their order by at most `k - l + 1`; the one is lost in rounding. The monomial
`ξ ^ I`, in the coordinates of the block, only records the rise: it has the degree `k - l`. -/
theorem level_mul_level_mem_raising {l} (le : l ≤ k) (block : ↑I.support ⊆ Iic β)
    (rise : wt I = k - l) : X.level β z' k * X.level β z l ∈ X.raising β z z' 1 I := by
  have mem : X.level β z' k * X.level β z l ∈ X.blockOperators β :=
    mul_mem X.level_mem_blockOperators X.level_mem_blockOperators
  refine ⟨⟨mem, fun θ v hv => ⟨apply_mem_weightAtLeast mem hv.1, ?order⟩⟩,
    fun v c high j low _ => ?weight⟩
  case order =>
    -- On the level `l` one has `total ≥ l - θ`. On the level `k` this bounds the order.
    refine X.level_mem_of_ne_last le_sup_right fun ne => Submodule.mem_sup_left ?_
    have total : X.level β z l v ∈ X.totalAtLeast β (l - θ) :=
      X.level_mem_totalAtLeast (ne_top_of_le_ne_top ne le) hv le_rfl
    exact X.level_mem_orderAtMost_of_total ne total (by linarith)
  case weight =>
    -- Let `v` lie on the levels above `c - (k - l)`, and look at a level `j ≤ c` of the image.
    obtain below | above := lt_or_ge j k
    · -- The level `k` at one centre has no component on the lower levels at another.
      exact congr($(level_mul_level X.up_eq_up below) _)
    · -- Otherwise `l + (k - l) ≤ j ≤ c`, so `v` has no component on the level `l`.
      have small : l ≤ c - wt I := by linarith [(mod_cast above : (k : ℝ) ≤ j)]
      simp [high block small]

/-! ### Products over the blocks -/

variable (β) in
/-- The subspaces that the operators of all blocks other than `β` map into themselves, such as the
steps of `x β χ` and `y β`. In a product of operators, one for each block, only the factor of `β`
can move them (`projectedProduct_mem`). -/
def blockSubspaces : Sublattice (Submodule K M.Carrier) where
  carrier := {A | ∀ γ ≠ β, ∀ u ∈ X.blockOperators γ, A ∈ u.invtSubmodule}
  supClosed' _ h _ h' γ ne u hu := u.invtSubmodule.sup_mem (h γ ne u hu) (h' γ ne u hu)
  infClosed' _ h _ h' γ ne u hu := u.invtSubmodule.inf_mem (h γ ne u hu) (h' γ ne u hu)

theorem orderAtMost_mem : X.orderAtMost β χ θ ∈ X.blockSubspaces β :=
  fun γ ne _ hu => hu _ (X.splits_x γ · β χ (absurd · ne.symm)) _

theorem weightAtLeast_mem : X.weightAtLeast β c ∈ X.blockSubspaces β :=
  fun _ _ _ hu _ => apply_mem_weightAtLeast hu

theorem totalAtLeast_mem : X.totalAtLeast β c ∈ X.blockSubspaces β :=
  fun γ _ _ hu => hu _ (X.splits_total γ · β) c

theorem distributionsUpTo_mem : X.distributionsUpTo β χ θ ∈ X.blockSubspaces β :=
  Sublattice.inf_mem X.weightAtLeast_mem (Sublattice.sup_mem X.orderAtMost_mem X.weightAtLeast_mem)

section

variable (z : WittIndex ι n → ℕ) (ω : WittIndex ι n → Fin (p ^ (S.a + 1) + 1))
  {f : WittIndex ι n → Module.End 𝔽̄_[p] M.Carrier}

/-- The product over the blocks of operators `f β`, each followed by the projection to the level
`ω β` in the grading at the centre `z β`. It is multilinear in the `f β`. -/
def projectedProduct : (WittIndex ι n → Module.End K M.Carrier) →ₘₗ[K] Module.End K M.Carrier :=
  (orderedProduct K).compLinearMap fun β => .mulLeft K (X.level β (z β) (ω β))

/-- The levels of each block have the sum one. So a product is the sum of its projected products,
and a value of it lies in every submodule that contains theirs. -/
theorem mem_of_forall_projectedProduct_mem [DecidableEq ι] {A : Submodule K M.Carrier}
    (mem : ∀ ω, X.projectedProduct z ω f v ∈ A) : orderedProduct K f v ∈ A := by
  have sum : orderedProduct K f = ∑ ω, X.projectedProduct z ω f := by
    simp [projectedProduct, ← Finset.sum_mul, (completeOrthogonalIdempotents_level ..).complete,
      ← (orderedProduct K).map_sum fun β k => X.level β (z β) k * f β]
  rw [sum, LinearMap.sum_apply]
  exact sum_mem fun ω _ => mem ω

variable {X z ω}

/-- If a projected product is not zero, then the monomial of each factor lies in its block and
has degree at most `ω β`, since otherwise the factor has no values on the level `ω β`. -/
theorem weight_le_of_projectedProduct_ne_zero (hf : f β ∈ X.weightRaising β I)
    (ne : X.projectedProduct z ω f ≠ 0) : ↑I.support ⊆ Iic β ∧ wt I ≤ ω β := by
  -- Otherwise `f β` asks nothing of a vector to take it to the levels above `ω β`.
  by_contra! heavy
  have above (v) : f β v ∈ X.levelsAbove β (ω β) :=
    hf _ fun block => X.mem_levelsAbove_of_neg (sub_neg.2 (heavy block))
  have factor : X.level β (z β) (ω β) * f β = 0 := LinearMap.ext (above · le_rfl (z β))
  exact ne ((orderedProduct K).map_coord_zero (m := fun β => X.level β (z β) (ω β) * f β) β factor)

variable (hf : ∀ β, f β ∈ X.blockOperators β)
include hf

/-- Take one operator of each block. If the projected factor of `β` maps `A` into `B`, two subspaces
that the other blocks keep, then so does the projected product. -/
theorem projectedProduct_mem {A B} (hA : A ∈ X.blockSubspaces β) (hB : B ∈ X.blockSubspaces β)
    (maps : ∀ v ∈ A, X.level β (z β) (ω β) (f β v) ∈ B) (hv : v ∈ A) :
    X.projectedProduct z ω f v ∈ B :=
  have block (γ) := mul_mem (X.level_mem_blockOperators (z := z γ) (k := ω γ)) (hf γ)
  orderedProduct_apply_mem β (fun γ ne => ⟨hA γ ne _ (block γ), hB γ ne _ (block γ)⟩) maps hv

/-- A projected product of operators of the blocks (`blockOperators`) takes vectors of nonnegative
weight in a block `β` to vectors of weight at least `ω β`. -/
theorem projectedProduct_mem_weightAtLeast (hv : v ∈ X.weightAtLeast β 0) :
    X.projectedProduct z ω f v ∈ X.weightAtLeast β (ω β) :=
  projectedProduct_mem hf X.weightAtLeast_mem X.weightAtLeast_mem
    (fun _ hu => X.level_mem_weightAtLeast fun _ => apply_mem_weightAtLeast (hf β) hu) hv

end

/-- Let `w` be a point with entries in `ℤ_p`, and let each `f β` move the distributions of its block
from `ξ` to `w`, raising the order by at most `c` modulo large weight (`moving`). Project each
factor to a level other than the last, in the grading at the centre `w l` modulo `p ^ n`. Then the
product takes distributions at `ξ` of order at most `θ` to those at `w` of order at most `θ + c`. -/
theorem projectedProduct_mem_distributionsAt {w : ι → ℤ_[p]} {f ω}
    (moves : ∀ β, f β ∈ X.moving β (ξ β.1) (.ofPadicInt p K (w β.1)) c) (ne : ∀ β, ω β ≠ .last _)
    (hv : v ∈ (X.distributionsAt T ξ θ).toSubmodule) :
    X.projectedProduct (fun β => (w β.1).appr n) ω f v ∈
      (X.distributionsAt T (.ofPadicInt p K <| w ·) (θ + c)).toSubmodule := by
  -- Each condition concerns one block, on which the product acts through its own factor.
  have block (β) : f β ∈ X.blockOperators β := (moves β).1
  refine X.mem_distributionsAt.2 ⟨fun β => ?weight, fun β hβ => ?order⟩
  case weight =>
    exact (X.y β).antitone_step (by positivity)
      (projectedProduct_mem_weightAtLeast block ((X.mem_distributionsAt.1 hv).1 β))
  case order =>
    -- The factor bounds the order modulo weight `R`, and the projection removes that weight.
    refine projectedProduct_mem block X.distributionsUpTo_mem X.orderAtMost_mem (fun m hm => ?_)
      (X.distributionsAt_le hβ hv)
    have moved : f β m ∈ X.distributionsUpTo β (.ofPadicInt p K (w β.1)) (θ + c) := (moves β).2 hm
    simp only [distributionsUpTo, orderAtMost, x_ofPadicInt] at moved ⊢
    exact X.level_mem_orderAtMost (ne β) (mod_cast Fin.val_lt_last (ne β)) moved.2

/-! ### Vectors that polynomials do not detect -/

/-- The span of the vectors on which, in some block `β`, one of the filtrations `y β`, `x β π`,
`total β` is high, where `π = p ^ (d - 1)` (`lastPoint`) for a block of depth `d`: those of weight
at least `R`, those of order at most `N` at `π`, and those whose weight exceeds their order at `0`
by `Δ`. In the model the last step is zero, and the quotient is spanned by the `δ_π^(k)` with
`N < k < R`. `Annihilator` pairs a vector with polynomials of degree below `N` through its
coefficients at these `δ_π^(k)`, so it reads the pairing modulo this span. A point `π ≠ 0` is
needed, so that `δ_0^(0) = ∑ (-π) ^ k δ_π^(k)` has such coefficients; for digit filtrations see
`cellProbability_le_relVal_highSpan`. -/
abbrev highSpan : M.Sub Unit := ⨆ β, (X.y β).step (p ^ (S.a + 1)) ⊔
  ((X.x β (lastPoint p β)).step (-S.N) ⊔ (X.total β).step S.Δ)

end DistributionModel

end LocalComparison
