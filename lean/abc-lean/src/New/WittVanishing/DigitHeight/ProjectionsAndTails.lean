import New.Lift.Height.DigitPoints

/-!
# Projections and tails of digit points

This file bounds the tails of digit points, for the height bounds of step 6(b) (Lift). Let `A` be a
filtration cone over a number field `F`; its points behave like `L²` random variables, with a sum
`∔`. Weights `a` on the digits of a random vector `V` of integers give the digit point `ζ a V`
(`digitPoint`), and all vectors below have full norm (`HasFullNorm`). The projection `P_V`
(`condProj`) to the points that depend only on `V` imitates conditional expectation. The
*information point* `info A Z` has squared norm the entropy of `Z`. Adding `ϱ • info A Z` reveals
`Z`, so that a function of `Z` can be subtracted in weights `a ≤ ϱ`.

For bounded weights on finitely many digits and on `1 / 2 < μ ≤ 3 / 2`, the point `ζ a V` is
exponentially near its truncation (`HasFullNorm.dist_truncate_le`), which the pencil law needs, as
it is proved for bounded jumps. Take `E` uniform and independent. It hides `V`, so
`u = ζ a (V + E)` has `P_V u = 0`, while `P_V (u ∔ ϱ • info A E) = ζ a V`. As `info A E` has thin
tails and `P_V` is monotone, so has `ζ a V`.

The file is imported by `OneMoreDigit` and `DigitUniformTuple`.
-/

open NumberField Discrete CatZeroCone CatZeroCone.Ultralimit ModP Filter
  Topology ParabolicBundle Finset
open scoped NNReal RealInnerProductSpace

noncomputable section

/-! ### Projections of limits of filtrations -/

namespace ModP

/-- Let the local permutations of the sample space (those that involve finitely many coordinates)
act by monotone isometries on a CAT(0) cone with a lattice order in which replacing a pair by its
meet and join does not increase distances (`IsSortingLattice`). Then the projection given `Z` is
monotone, as conditional expectation is. -/
theorem monotone_condProj {X : Type*} {α : Type} [CatZeroCone X] [Lattice X]
    [IsSortingLattice X 2] [MulAction LocalPerm X] [IsIsometricSMul LocalPerm X]
    [SMulCommClass LocalPerm ℝ≥0 X] (mono : ∀ g : LocalPerm, Monotone (g • · : X → X))
    (Z : SampleSpace → α) : Monotone (condProj Z : X → X) := by
  -- For `u ≤ v` with projections `p`, `q`, the pair `(p ⊓ q, p ⊔ q)` depends only on `Z` and is at
  -- least as near to `(u, v)`. As `p ⊔ q` is no nearer to `v` than `q`, the point `p ⊓ q` is
  -- nearest to `u`.
  intro u v le
  set p := condProj Z u
  set q := condProj Z v
  obtain ⟨join, meet⟩ : DependsOnVar (p ⊔ q) Z ∧ DependsOnVar (p ⊓ q) Z :=
    forall₂_and.1 fun g hg => by
      simpa only [p, q, dependsOnVar_condProj Z _ g hg] using IsSortingLattice.map_sup_and_inf
        (mono g) (fun _ _ => (dist_smul ..).le) (dist_smul g p q).ge
  have sorted : dist u (p ⊓ q) ^ 2 + dist v (p ⊔ q) ^ 2 ≤ dist u p ^ 2 + dist v q ^ 2 := by
    simpa only [inf_of_le_left le, sup_of_le_right le] using
      IsSortingLattice.sort u p v q
  have nearer : dist u (p ⊓ q) ^ 2 ≤ dist u p ^ 2 := by
    grw [join.dist_condProj_le v] at sorted
    linarith
  exact inf_eq_left.1 (meet.eq_condProj_of_dist_le (le_of_sq_le_sq nearer dist_nonneg))

open RealFiltration in
/-- The projection given `Z` commutes with a shift of all jumps by `c`, the sum with a constant. -/
theorem condProj_shift {K α : Type} [Field K] {G : GaussianModel K} (Z : SampleSpace → α)
    (x : G.M.Filtration) (c : ℝ) : condProj Z (x.shift c) = (condProj Z x).shift c := by
  suffices condProj Z (x ∔ const c) = condProj Z x ∔ const c by simpa only [coneAdd_const]
  -- Constants depend only on `Z`, and `⟪·, -c⟫ = -⟪·, c⟫`. So they pass through the projection.
  have fixed (c) : DependsOnVar (const c : G.M.Filtration) Z := fun _ _ => map_const _ c
  exact (fixed c).condProj_coneAdd_of_inner_eq_neg (fixed (-c)) (by simp [inner_const_right])

end ModP

namespace FiltrationCone

variable {F α κ : Type} [Field F] [NumberField F] [Fintype κ] {A : FiltrationCone F}
  {a : κ → DigitProfile} {V : SampleSpace → κ → 𝓞 F} {Z : SampleSpace → α}

open RealFiltration

/-- Local permutations preserve inclusions of limits of filtrations. -/
theorem monotone_localPerm_smul (g : LocalPerm) : Monotone (g • · : A → A) :=
  monotone_of_represents (·.group_smul g) fun _ _ le i => map_mono _ (le i)

/-- Let `u` have the projection zero given `Z`, and let `f'` lie between the constants `-R` and `R`.
Then the projection of `u ∔ f` is within `2 d(f, f')` of its truncation at `R` (jumps moved into
`[-R, R]`). -/
theorem dist_condProj_coneAdd_truncate_le {u f f' : A} (zero : condProj Z u = 0) {R : ℝ≥0}
    (mem : f' ∈ Set.Icc (ofConst _ (const (-R))) (ofConst _ (const R))) :
    dist (condProj Z (u ∔ f)) ((condProj Z (u ∔ f)).truncate R) ≤ 2 * dist f f' := by
  -- The sum `u ∔ f'` lies between `u - R` and `u + R`, so its projection `y` lies between the
  -- constants `γ (-R)` and `γ R`.
  set x := condProj Z (u ∔ f)
  let y := condProj Z (u ∔ f')
  let γ (c) : A := ofConst _ (const c)
  have fixed (c) : DependsOnVar (γ c) Z := fun g _ => by
    rw [← ofConst_group_smul, show g • const c = const c from map_const _ c]
  have linear (w : A) (c) : ⟪w, γ c⟫ = c * w.mean := by
    simpa [Ultralimit.shift] using w.inner_shift 0 c
  have constant (c) : condProj Z (u ∔ γ c) = γ c := by
    rw [(fixed c).condProj_coneAdd_of_inner_eq_neg (fixed (-c)) (by simp [linear]), zero,
      zero_coneAdd]
  have between {g g' : A} (le : g ≤ g') : condProj Z (u ∔ g) ≤ condProj Z (u ∔ g') :=
    monotone_condProj monotone_localPerm_smul Z (Ultralimit.monotone_coneAdd u le)
  have upper : y ≤ γ R := constant R ▸ between mem.2
  have lower : γ (-R) ≤ y := constant (-R) ▸ between mem.1
  have bounded : y.truncate R = y := by
    rw [Ultralimit.truncate, inf_of_le_left upper, sup_of_le_left lower]
  -- Projection, sum and truncation do not increase distances.
  have near : dist x y ≤ dist f f' := by
    grw [dist_condProj_condProj_le, dist_coneAdd_coneAdd_le]
    simp
  calc dist x (x.truncate R) ≤ dist x y + dist (x.truncate R) (y.truncate R) := by
        grw [bounded, dist_triangle_right x _ y]
    _ ≤ _ := by grw [Ultralimit.dist_truncate_le, near, two_mul]

/-! ### Tails -/

/-- **Tails of information points.** Let `Z` be uniform on `α`, so that `info A Z` is a limit of
filtrations of squared norm `log |α|`. Its distance to its truncation at `r` (the levels at which
the filtrations jump are moved into `[-r, r]`) decays like `exp (-r / 2)`. The bound is the square
root of the tail bound for one filtration (`AdelicModel.dist_truncate_sq_le`). -/
theorem dist_info_truncate_le (hZ : Uniform Z) (r : ℝ≥0) :
    dist (info A Z) ((info A Z).truncate r) ≤
      Real.exp ((2 ^ 17 * Real.log (Nat.card α) + 5 - r) / 2) := by
  -- The point is the limit of a constant sequence, at a filtration `x` of the Gaussian model.
  obtain ⟨g, I, reads⟩ := hZ.exists_ker_eq_ker_smul
  let x := A.filtration (g • .block 1 I)
  have limit : Represents (fun _ => x) (info A Z) := info_eq_point (X := A) reads ▸ .const x
  have norm_eq : ‖x‖ ^ 2 = Real.log (Nat.card α) := by
    simpa [hZ.norm_info_sq] using limit.tendsto_norm.pow 2
  have tail : dist x (x.truncate r) ^ 2 ≤ Real.exp (2 ^ 17 * ‖x‖ ^ 2 + 5 - r) :=
    A.dist_truncate_sq_le _ r
  rw [← norm_eq, Real.exp_half]
  exact le_of_tendsto' (limit.tendsto_dist (limit.truncate r)) fun _ => Real.le_sqrt_of_sq_le tail

/-- **Tails of digit points.** Let `V` be a random vector of `|κ|` integers whose digits look
uniform to the weights `a` (`HasFullNorm`). A weight is a function of the digit and of a real
`μ > 0`; let each be at most `ϱ` times the indicator of `n` digits times `(1 / 2, 3 / 2]`
(`window`). The limit `ζ a V` of the filtrations by weighted digits (`digitPoint`) is then within
`2 ϱ exp (-t)` of its truncation at `R`, if `R ≥ ϱ (2 ^ 18 |κ| n + 5 + 2 t)`. This comes from
`dist_info_truncate_le` for a uniform vector of residues modulo `3 ^ n`, of entropy at most
`2 |κ| n`. -/
theorem HasFullNorm.dist_truncate_le (h : A.HasFullNorm a V) {n : ℕ} {ϱ R : ℝ≥0}
    (bounded : ∀ k, a k ≤ ϱ • .window n 2⁻¹ (3 / 2)) (t : ℕ)
    (le : ϱ * (2 ^ 18 * (Fintype.card κ * n) + 5 + 2 * t) ≤ (R : ℝ)) :
    dist (A.digitPoint a V) ((A.digitPoint a V).truncate R) ≤ 2 * ϱ * Real.exp (-t) := by
  -- Add the least representative `φ E` of an independent uniform residue `E`. The point `u` of the
  -- sum has the projection zero given `V`, and `u ∔ ϱ info E` has the projection `ζ a V`.
  classical
  obtain ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent (κ → ZMod (3 ^ n))
  let φ (e : κ → ZMod (3 ^ n)) (k) : 𝓞 F := (e k).val
  have noise : A.HasFullNorm a (φ ∘ E) :=
    ((isPeriodSum_period Nat.prime_three (t := 2⁻¹) (by simp) n).hasFullNorm_val hE).of_le_smul
      (by simpa using! bounded)
  have entropy_le := calc Real.log (Nat.card (κ → ZMod (3 ^ n)))
    _ = Fintype.card κ * (n * Real.log 3) := by simp
    _ ≤ Fintype.card κ * (n * (3 - 1)) := by grw [Real.log_le_sub_one_of_pos three_pos]
  let u := A.digitPoint a (φ ∘ E + V)
  let f := info A E
  have obtuse := calc ‖condProj V u‖ ^ 2
    _ = ⟪condProj V u, u⟫ := by rw [inner_comm, inner_condProj_self]
    _ ≤ 0 := noise.inner_digitPoint_add_nonpos (fresh.comp_left φ) .rfl (dependsOnVar_condProj V u)
  have hidden : condProj V u = 0 := by simpa [norm_def] using obtuse
  -- As `a ≤ ϱ`, the point `ϱ • f` reveals `E`, hence the summand `φ E`.
  have le_const : a ≤ ϱ • 1 := fun k => by
    grw [bounded, DigitProfile.window_le_one]
    rfl
  have recovered : condProj V (u ∔ ϱ • f) = A.digitPoint a V :=
    h.condProj_digitPoint_add_coneAdd_info fresh (.comp_left .rfl φ) .rfl le_const
  -- The point `f = info E` is exponentially near its truncation at `r`, and `ϱ r ≤ R`.
  let r : ℝ≥0 := 2 ^ 18 * (Fintype.card κ * n) + 5 + 2 * t
  have tail : dist f (f.truncate r) ≤ Real.exp (-t) :=
    (dist_info_truncate_le hE r).trans (Real.exp_le_exp.2 (by push_cast [r]; linarith))
  -- So `ϱ • f` is near a point between the constants `-R` and `R`.
  rw [← recovered]
  calc _ ≤ 2 * dist (ϱ • f) (ϱ • f.truncate r) :=
        dist_condProj_coneAdd_truncate_le hidden (f.smul_truncate_mem_Icc le)
    _ ≤ _ := by grw [dist_smul_smul, tail, mul_assoc]

end FiltrationCone
