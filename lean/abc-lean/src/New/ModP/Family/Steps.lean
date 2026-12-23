import New.ModP.Family.Indicator
import Lib.Analysis.RealVariable.Supergradient
import Lib.ValuedLattice.Closure
import Lib.ValuedLattice.RealFiltration.Basic

/-!
# Self-absorbing families are filtrations

This is the main file of the folder `Family`, in the step *Digits* (step 5 of the overview). It
shows that a self-absorbing family `x` is given by its *steps* `{x ≥ θ}`, as a bounded function
`≥ 0` is given by its superlevel sets. The steps are indicators (`Indicator`), which imitate
subgroups of characters; so `x` plays a filtration of the character group.
This is not the filtration
`x E` of `W`, whose jumps have both signs: a step is a family, and `θ ≥ 0` is a factor of it. For
`x = 2 𝓘` the step is `𝓘` for `θ ≤ 2` and zero above. `New.ModP.SpectralMeasure.Defs` defines the
digit filtrations `ζ(a)` by prescribing their steps.

Main result: `x ↦ ({x ≥ θ})` is a bijection onto the chains of indicators that decrease from `⊤`
(`step_le_step`), reach `⊥` (`step_eq_bot`) and are continuous from the left (`tendsto_step`). It is
injective by `eq_of_step` and onto by `exists_step_eq`. Inner products, order, meets and images are
computed step by step (`inner_eq_integral`, `leAlong_of_step`, `step_meetAlong`, `step_restrict`).
Idea: a nearest-point projection of `𝓘` shows that `x` is at most `θ` off its step
(`le_smul_step_coneAdd`), and then the meets of `x` with all `θ 𝓘` give the layer cake formula.

Notation: `1` is the family `𝓘`, and `val e = ⟪e, 𝓘⟫` the mass. `x ≤_g w` (`LeAlong`) means
`x (E + g D) ∔ w D = x E ∔ w D` for independent uniform `E`, `D`, and `≤` is the case `g = id`. From
the third section on `x`, `y`, `w` are self-absorbing (`x ≤ x ≤ ϱ 𝓘` for some `ϱ`).
-/

open Function Filter Topology Set Discrete CatZeroCone MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing Indicator

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [AddCommGroup Γ] [AddCommGroup Δ] {x y : CenteredFamily X Γ}
  {w : CenteredFamily X Δ} {e : Indicator X Γ} {g : Δ →+ Γ} {a b c θ ϱ : ℝ≥0}

/-! ### The steps of any family -/

/-- The step `{x ≥ θ}`, the analogue of a superlevel set and the step at `θ` of the filtration that
`x` defines: the greatest indicator `e` with `θ e ≤ x` (`le_step_iff`). Example: for an indicator
`e`, such as `𝓘(E mod H)`, the steps of `a e ∔ b 𝓘` are `⊤` for `θ ≤ b`, `e` for `b < θ ≤ a + b`,
and `⊥` for `θ > a + b`. -/
def step (x : CenteredFamily X Γ) (θ : ℝ≥0) : Indicator X Γ := sSup {e | θ • e.family ≤ x}

/-- The supremum that defines the step is attained: `θ {x ≥ θ} ≤ x`. -/
theorem smul_step_le : θ • (x.step θ).family ≤ x := by
  -- The indicators `e` with `θ e ≤ x` form a closed set that is directed upwards.
  let S := {e : Indicator X Γ | θ • e.family ≤ x}
  have closed : IsClosed S :=
    isClosed_leAlong (isUniformEmbedding_family.uniformContinuous.continuous.const_smul θ)
      continuous_const
  have joins : SupClosed S := fun e he e' he' =>
    show θ • e.family.joinAlong e'.family id ≤ x by
      rw [smul_joinAlong]
      exact joinAlong_leAlong (g := .id Γ) he he'
  have nonempty : S.Nonempty := ⟨⊥, by simp [S, zero_le]⟩
  exact closed.sInf_mem_of_directedOn (L := _ᵒᵈ) subset_rfl nonempty joins.directedOn

/-- The step at `θ` is the greatest indicator `e` with `θ e ≤ x`. -/
theorem le_step_iff : e ≤ x.step θ ↔ θ • e.family ≤ x :=
  ⟨fun le => le_trans (le.smul θ) smul_step_le, fun le => le_sSup le⟩

/-- The image of `e` along `g` lies in the step `{w ≥ θ}` iff `θ e ≤_g w`. -/
theorem restrict_le_step_iff : e.restrict g ≤ w.step θ ↔ LeAlong g (θ • e.family) w := by
  rw [le_step_iff, Indicator.restrict, smul_joinAlong, family_bot, smul_zero]
  exact restrict_leAlong_iff

/-- If `x ≤_g w` for a homomorphism `g`, then the image of `{x ≥ θ}` under `a ↦ a ∘ g`
(`Indicator.restrict`) lies in `{w ≥ θ}`. -/
theorem LeAlong.step (le : LeAlong g x w) (θ : ℝ≥0) : (x.step θ).restrict g ≤ w.step θ :=
  restrict_le_step_iff.2 (.of_le_left smul_step_le le)

/-- The step `{x ≥ θ}` increases with `x` and decreases with `θ`. -/
@[gcongr] theorem step_le_step (le : x ≤ y) (ge : b ≤ a) : x.step a ≤ y.step b :=
  le_step_iff.2 (le_trans (smul_mono ge le_self) (le_trans smul_step_le le))

/-- Scaling a family by `c ≠ 0` scales its levels: `{c x ≥ c θ} = {x ≥ θ}`. -/
theorem step_smul (ne : c ≠ 0) : (c • x).step (c * θ) = x.step θ :=
  eq_of_forall_le_iff fun _ => by
    simp only [le_step_iff, mul_smul]
    exact ⟨fun le => by simpa [ne] using! le.smul c⁻¹, (·.smul c)⟩

/-! ### Upper bounds for steps

The relation `x ≤ ϱ e ∔ a 𝓘`, for an indicator `e` and some `ϱ`, reads "`x` is at most `a` off `e`",
though no complement of `e` is meant. -/

/-- If `x ≤ ϱ e ∔ a 𝓘` for an indicator `e` and some `ϱ`, that is, `x` is at most `a` off `e`, then
`{x ≥ θ} ≤ e` for `θ > a`. -/
theorem step_le_of_le_coneAdd (le : x ≤ ϱ • e.family ∔ a • 1) (lt : a < θ) : x.step θ ≤ e := by
  -- Let `f = {x ≥ θ}`. The exchange of order says that self-absorbing `x ≤ y` and `p ≤ q ≤ q` give
  -- `⟪p, y⟫ + ⟪q, x⟫ ≤ ⟪p, x⟫ + ⟪q, y⟫`. Apply it to `θ f ≤ ϱ e ∔ a 𝓘` and `f ⊓ e ≤ f`; for
  -- functions this integrates the first inequality over the part of `f` outside `e`.
  set f := x.step θ
  have high : θ • f.family ≤ x := smul_step_le
  have outside : θ * relVal f e ≤ a * relVal f e := by
    have exchanged := exchange (le_trans high le) (family_mono (inf_le_left : f ⊓ e ≤ f)) le_self
    simp only [inner_add_smul_one, CatZeroCone.inner_smul_right, inner_family, inner_family_one,
      inf_idem, inf_right_idem, inf_of_le_left (inf_le_left (a := f))] at exchanged
    rw [relVal]
    linarith
  -- So the mass of `f` modulo `e` is zero.
  exact relVal_nonpos_iff.1 (by nlinarith [NNReal.coe_lt_coe.2 lt])

/-- If `x ≤ ϱ 𝓘`, then the steps `{x ≥ θ}` with `θ > ϱ` are `⊥`. -/
theorem step_eq_bot (le : x ≤ ϱ • 1) (lt : ϱ < θ) : x.step θ = ⊥ :=
  bot_unique (step_le_of_le_coneAdd (ϱ := 0) (le.coneAdd_left _) lt)

/-- If `x` is at most `a` off `s a` for all `a`, and `s a` tends to `e` as `a` rises to `θ > 0`,
then `{x ≥ θ} ≤ e`. -/
theorem step_le_of_tendsto {s : ℝ≥0 → Indicator X Γ} (pos : 0 < θ)
    (limit : Tendsto s (𝓝[<] θ) (𝓝 e)) (off : ∀ a, x ≤ ϱ • (s a).family ∔ a • 1) :
    x.step θ ≤ e :=
  have := nhdsLT_neBot_of_exists_lt ⟨0, pos⟩
  ge_of_tendsto limit (eventually_nhdsWithin_of_forall fun a => step_le_of_le_coneAdd (off a))

/-! ### A self-absorbing family is at most `θ` off its step -/

variable [x.IsSelfAbsorbing] [y.IsSelfAbsorbing] [w.IsSelfAbsorbing]

/-- If `y ≤ ϱ 𝓘` is self-absorbing and all its mass lies on the indicator `e`, then `y ≤ ϱ e`. -/
theorem le_smul_of_inner_one_le (le : y ≤ ϱ • 1) (mass : ⟪y, 1⟫ ≤ ⟪y, e.family⟫) :
    y ≤ ϱ • e.family :=
  le_of_inner_le le (e.le_one.smul ϱ) <| by
    grw [CatZeroCone.inner_smul_right, mass, CatZeroCone.inner_smul_right]

/-- If `x ≤ k ∔ θ 𝓘`, then `⟪y, x⟫ ≤ ⟪y, x ∧ θ 𝓘⟫ + ⟪y, k⟫`; for functions `x ≤ min x θ + k`. This
is supermodularity for `x` and `θ 𝓘`, in which the products with `θ 𝓘` cancel. -/
theorem inner_le_inner_meet_add {k} (le : x ≤ k ∔ θ • 1) :
    ⟪y, x⟫ ≤ ⟪y, x.meetAlong (θ • 1)⟫ + ⟪y, k⟫ := by
  simpa [inner_add_smul_one, CatZeroCone.inner_smul_right, ← add_assoc] using
    inner_add_inner_le_inner_meet_add le le_coneAdd_self le_self le_self

omit [x.IsSelfAbsorbing] in
/-- The families `u` with `⟪u, θ 𝓘⟫ ≤ ⟪u, x⟫` form a closed cone. For functions `u ≥ 0` and `x ≤ θ`
they are those that vanish wherever `x < θ`. -/
theorem isSubcone_inner_smul_one_le : IsSubcone {u | ⟪u, θ • 1⟫ ≤ ⟪u, x⟫} where
  isClosed := isClosed_le (by fun_prop) (by fun_prop)
  zero_mem := by simp
  smul_mem a u h := by
    grw [mem_ofPred_eq, CatZeroCone.inner_smul_left, h.out, CatZeroCone.inner_smul_left]
  -- The product with `θ 𝓘` is additive, and that with `x` is superadditive.
  coneAdd_mem u h u' h' := by
    have additive : ⟪θ • 1, u ∔ u'⟫ = ⟪θ • 1, u⟫ + ⟪θ • 1, u'⟫ := splits_smul_one ..
    grw [mem_ofPred_eq, inner_comm, additive, inner_comm _ x, ← inner_add_inner_le]
    simpa only [inner_comm u, inner_comm u'] using add_le_add h.out h'.out

/-- **Steps are large enough.** Let `x ≤ θ 𝓘` and `y ≤ ϱ 𝓘` be self-absorbing, and suppose
`⟪y, θ 𝓘⟫ ≤ ⟪y, x⟫`; for functions `≥ 0` this says that `y` vanishes wherever `x < θ`. Then `y` is
supported on the step: `y ≤ ϱ {x ≥ θ}`. -/
theorem le_smul_step_of_inner_le (hx : x ≤ θ • 1) (hy : y ≤ ϱ • 1)
    (vanishes : ⟪y, θ • 1⟫ ≤ ⟪y, x⟫) : y ≤ ϱ • (x.step θ).family := by
  -- Let `C` be the closed cone of all `u ≤ u`, bounded or not, that vanish in this sense, and `s`
  -- the projection of `𝓘` to `C`. For functions `s` is the indicator function of `{x ≥ θ}`.
  let C := {u | u ≤ u} ∩ {u | ⟪u, θ • 1⟫ ≤ ⟪u, x⟫}
  have cone : IsSubcone C := isSubcone_le_self.inter isSubcone_inner_smul_one_le
  let := cone.catZeroCone
  have j : IsConeEmbedding (Subtype.val : C → _) := ⟨fun _ _ => rfl⟩
  let s := (j.nearest 1).1
  obtain ⟨self, high⟩ : s ≤ s ∧ ⟪s, θ • 1⟫ ≤ ⟪s, x⟫ := (j.nearest 1).2
  have mass : ⟪1, s⟫ = ‖s‖ ^ 2 := j.inner_apply_nearest 1
  have carries (u) (hu : u ∈ C) : ⟪1, u⟫ ≤ ⟪s, u⟫ := j.inner_le_inner_nearest 1 ⟨u, hu⟩
  -- By the exchange of order the meet `m` of `s` with `𝓘` lies in `C`. As `s` is the point of `C`
  -- nearest to `𝓘`, this gives `s ≤ 𝓘`, so `s` is an indicator.
  let m := s.meetAlong 1
  have below : m ≤ s := meetAlong_le self
  have high' : ⟪m, θ • 1⟫ ≤ ⟪m, x⟫ := by linarith [exchange hx below self]
  have nearest : dist 1 s ^ 2 + dist s m ^ 2 ≤ dist 1 m ^ 2 :=
    j.dist_sq_add_le 1 ⟨m, meetAlong_mono self one_le_one, high'⟩
  have le_one : s ≤ 1 := le_of_dist_sq_add_le one_le_one nearest
  have : s.IsSelfAbsorbing := .of_le self le_one
  let e : Indicator X Γ := ⟨s, self, le_one, (inner_comm ..).trans mass⟩
  -- As `θ s` lies in `C`, it lies below `x`. So `s` lies in the step.
  have inside : e ≤ x.step θ :=
    le_step_iff.2 (le_of_inner_le (le_one.smul θ) hx (cone.smul_mem θ s ⟨self, high⟩).2)
  -- As `y` lies in `C`, all its mass lies on `s`.
  have seen : ⟪y, 1⟫ ≤ ⟪y, e.family⟫ := by
    simpa only [inner_comm y] using carries y ⟨le_self, vanishes⟩
  grw [le_smul_of_inner_one_le hy seen, inside]

/-- **Off its step at `θ` a self-absorbing family is at most `θ`**: if `x ≤ ϱ 𝓘 ∔ θ 𝓘`, then
`x ≤ ϱ {x ≥ θ} ∔ θ 𝓘`. -/
theorem le_smul_step_coneAdd (le : x ≤ ϱ • 1 ∔ θ • 1) : x ≤ ϱ • (x.step θ).family ∔ θ • 1 := by
  -- Write the join of `x` and `θ 𝓘` as `k ∔ θ 𝓘`, and let `m` be their meet. For functions `k` is
  -- the positive part of `x - θ`, and `x = m + k`. We show that `k` vanishes wherever `m < θ`.
  obtain ⟨k, join⟩ : ∃ k, k ∔ θ • 1 = x.joinAlong (θ • 1) (AddMonoidHom.id Γ) :=
    exists_coneAdd_smul_one_eq le_joinAlong_right
  let m := x.meetAlong (θ • 1)
  have x_le : x ≤ k ∔ θ • 1 := join ▸ leAlong_joinAlong_left
  have least {u} (le : x ≤ u ∔ θ • 1) : k ≤ u :=
    .of_add_smul_one (θ := θ) (join ▸ joinAlong_leAlong le le_coneAdd_self)
  have : k.IsSelfAbsorbing := ⟨least x_le, ϱ, least le⟩
  -- By supermodularity `‖x‖² ≤ ⟪x, m ∔ k⟫`, so `x` is no longer than `m ∔ k`.
  have parts : ‖x‖ ^ 2 ≤ ⟪x, m ∔ k⟫ := by
    grw [← inner_self, inner_le_inner_meet_add x_le, inner_add_inner_le]
  have shorter : ‖x‖ ^ 2 ≤ ‖m ∔ k‖ ^ 2 := by linarith [two_mul_inner_le x (m ∔ k)]
  -- Compare this with the modular law; only the cross terms differ.
  have modular : ‖m‖ ^ 2 + ‖k ∔ θ • 1‖ ^ 2 = ‖x‖ ^ 2 + ‖θ • (1 : CenteredFamily X Γ)‖ ^ 2 :=
    join ▸ norm_meetAlong_sq_add x (θ • 1) (.id Γ)
  have vanishes : ⟪k, θ • 1⟫ ≤ ⟪k, m⟫ := by
    linarith [norm_coneAdd_sq k (θ • 1), norm_coneAdd_sq m k, inner_comm m k]
  have supported : k ≤ ϱ • (m.step θ).family :=
    le_smul_step_of_inner_le meet_le_right (least le) vanishes
  exact le_trans x_le (by grw [supported, step_le_step meet_le_left le_rfl])

/-! ### The layer cake formula -/

/-- Cut `x` off at the height `θ`, by the meet `x ∧ θ 𝓘` with the constant `θ`. The inner product of
`y` with the step `{x ≥ a}` (`x.step a`) is a supergradient at `a` of `θ ↦ ⟪y, x ∧ θ 𝓘⟫`. For
functions: `min x b - min x a` is at most `b - a` on `{x ≥ a}` and at most `0` elsewhere. -/
theorem inner_meet_sub_le (a b : ℝ≥0) :
    ⟪y, x.meetAlong (b • 1)⟫ - ⟪y, x.meetAlong (a • 1)⟫ ≤ (b - a) * ⟪y, (x.step a).family⟫ := by
  -- Write `m θ = x ∧ θ 𝓘`. Both orders of `a` and `b` are cases of supermodularity.
  let m (θ : ℝ≥0) := x.meetAlong (θ • 1)
  set f := x.step a
  obtain le | le := le_total b a
  · -- Let `b ≤ a`, and let `u` be the meet of `m b` and `a f`. Exchange of `f ≤ 𝓘` and `u ≤ a f`
    -- gives `⟪u, 𝓘⟫ + ⟪a f, f⟫ ≤ ⟪u, f⟫ + ⟪a f, 𝓘⟫`, and `⟪f, f⟫ = ⟪f, 𝓘⟫`. So `u` vanishes off
    -- `f`; being at most `b`, it lies below `b f`.
    let u := (m b).meetAlong (a • f.family)
    have vanishes : ⟪u, 1⟫ ≤ ⟪u, f.family⟫ := by
      simpa [CatZeroCone.inner_smul_left, inner_family, inner_family_one] using
        exchange f.le_one (meet_le_right : u ≤ _) le_self
    have meet : u ≤ b • f.family := le_smul_of_inner_one_le (meetAlong_le meet_le_right) vanishes
    -- Both `m b` and `a f` lie below `m a`.
    have cut : m b ≤ m a := meetAlong_mono le_self (by grw [le])
    have high : a • f.family ≤ m a := leAlong_meetAlong smul_step_le (f.le_one.smul a)
    have super := calc ⟪y, m b⟫ + ⟪y, a • f.family⟫
      _ ≤ ⟪y, u⟫ + ⟪y, m a⟫ := inner_add_inner_le_inner_meet_add cut high le_self le_self
      _ ≤ ⟪y, b • f.family⟫ + ⟪y, m a⟫ := by grw [meet]
    simp only [CatZeroCone.inner_smul_right] at super
    linarith
  · -- Let `b = c + a`. Then `m b` lies below `c f ∔ a 𝓘`, and its meet with `a 𝓘` lies below `m a`.
    obtain ⟨c, eq⟩ := le_iff_exists_add'.1 le
    have bounded : m b ≤ c • 1 ∔ a • 1 := by
      rw [smul_coneAdd_smul, ← eq]
      exact meet_le_right
    have off : m b ≤ c • f.family ∔ a • 1 :=
      le_trans (le_smul_step_coneAdd bounded) (by grw [step_le_step meet_le_left le_rfl])
    have meet : (m b).meetAlong (a • 1) ≤ m a := meetAlong_mono meet_le_left le_self
    calc ⟪y, m b⟫ - ⟪y, m a⟫
      _ ≤ ⟪y, c • f.family⟫ := by grw [inner_le_inner_meet_add off, meet, add_sub_cancel_left]
      _ = _ := by simp [CatZeroCone.inner_smul_right, eq]

/-- **Layer cake formula**: for self-absorbing `x` and `y`, `⟪y, x⟫ = ∫ ⟪y, {x ≥ θ}⟫ dθ` over
`θ > 0`. -/
theorem inner_eq_integral_step : ⟪y, x⟫ = ∫ a in Ioi (0 : ℝ), ⟪y, (x.step a.toNNReal).family⟫ := by
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  let φ (a : ℝ) := ⟪y, x.meetAlong (a.toNNReal • 1)⟫
  let g (a : ℝ) := ⟪y, (x.step a.toNNReal).family⟫
  calc ⟪y, x⟫ = φ ϱ - φ 0 := by
        simp [φ, le.meetAlong_eq, meetAlong_zero]
    _ = ∫ a in Ioc (0 : ℝ) ϱ, g a := by
        rw [← intervalIntegral.integral_of_le ϱ.coe_nonneg,
          (integral_supergradient ϱ.coe_nonneg fun s hs t ht => ?_).2]
        simpa [hs.le, ht.le] using inner_meet_sub_le s.toNNReal t.toNNReal
    _ = ∫ a in Ioi (0 : ℝ), g a := by
        refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
          Ioc_subset_Ioi_self fun a mem => ?_).symm
        simp [g, step_eq_bot le (Real.lt_toNNReal_iff_coe_lt.2 (by grind : ↑ϱ < a))]

/-- The layer cake formula in both variables, in the form of Hoeffding's formula: `⟪x, y⟫` is the
integral over `a, b > 0` of the mass of `{x ≥ a} ⊓ {y ≥ b}`. -/
theorem inner_eq_integral : ⟪x, y⟫ =
    ∫ a in Ioi (0 : ℝ), ∫ b in Ioi (0 : ℝ), val (x.step a.toNNReal ⊓ y.step b.toNNReal) := by
  simp only [← inner_family, ← inner_eq_integral_step, inner_comm _ y]

/-! ### Meets and the order -/

/-- The step at `θ` of the meet of `x` and `w` along `g` is the meet of the step of `x` and the
preimage under `g` of the step of `w`. -/
theorem step_meetAlong : (x.meetAlong w g).step θ = x.step θ ⊓ (w.step θ).preimage g :=
  eq_of_forall_le_iff fun _ => by
    rw [le_inf_iff, ← gc_restrict_preimage X g, restrict_le_step_iff, le_step_iff, le_step_iff]
    exact leAlong_meetAlong_iff (f := .id Γ)

/-- A positive step of the kernel along `g` is the kernel of `a ↦ a ∘ g` on the step. -/
theorem step_kernel (pos : 0 < θ) : (x.kernel g).step θ = (x.step θ).kernel g := by
  rw [step_meetAlong, step_eq_bot (zero_le _) pos]

/-- For a self-absorbing family `z` of pairs of characters, the kernel of the first projection on a
positive step lies in the step of the kernel. -/
theorem ker_step_le {z : CenteredFamily X (Γ × Δ)} [z.IsSelfAbsorbing] (pos : 0 < θ) :
    (z.step θ).ker ≤ z.ker.step θ := by
  have read : LeAlong (AddMonoidHom.inr Γ Δ) (z.kernel (.inl Γ Δ)) z.ker :=
    z.kernel_inl ▸ .prod_left .zero_left le_self
  simpa only [step_kernel pos] using read.step θ

/-- **A self-absorbing family is determined by its positive steps.** -/
theorem eq_of_step (eq : ∀ θ > 0, x.step θ = y.step θ) : x = y := by
  -- By the layer cake formula `x` and `y` have the same inner product with `x` and with `y`.
  have same (u : CenteredFamily X Γ) [u.IsSelfAbsorbing] : ⟪u, x⟫ = ⟪u, y⟫ := by
    rw [inner_eq_integral_step, inner_eq_integral_step (x := y)]
    refine setIntegral_congr_fun measurableSet_Ioi fun a pos => ?_
    simp only [eq _ (Real.toNNReal_pos.2 pos)]
  exact eq_of_inner_self_le (same x).le (same y).ge

/-- **The order is read on steps.** Let `x`, `w` be self-absorbing and `g : Δ → Γ` a homomorphism.
If for all `θ > 0` the image of `{x ≥ θ}` under `a ↦ a ∘ g` (`Indicator.restrict`) lies in
`{w ≥ θ}`, then `x ≤_g w`, that is, `x (E + g D) ∔ w D = x E ∔ w D` for independent uniform `E`,
`D`. The converse is `LeAlong.step`. -/
theorem leAlong_of_step (le : ∀ θ > 0, (x.step θ).restrict g ≤ w.step θ) : LeAlong g x w :=
  -- The meet of `x` and `w` along `g` has the same steps as `x`.
  leAlong_of_meetAlong_eq <| eq_of_step fun θ pos => by
    rw [step_meetAlong, inf_eq_left.2 ((gc_restrict_preimage X g).le_u (le θ pos))]

/-! ### Steps of sums and of images -/

/-- Steps are continuous from the left: `{x ≥ a}` tends to `{x ≥ θ}` in the metric lattice of
indicators as `a` rises to `θ`. -/
theorem tendsto_step : Tendsto x.step (𝓝[<] θ) (𝓝 (x.step θ)) :=
  -- On the infimum of the earlier steps `x` is at least each `a < θ`.
  Antitone.continuousWithinAt_Iio_of_iInf_le (fun _ _ => step_le_step le_self) <|
    le_step_iff.2 <| smul_le_of_forall_lt fun a lt => le_step_iff.1 (iInf₂_le a lt)

/-- The step at `θ > 0` of the sum of `x` and a multiple of an indicator `e` lies in the join of
`{x ≥ θ}` and `e`. -/
theorem step_coneAdd_smul_le (pos : 0 < θ) : (x ∔ c • e.family).step θ ≤ x.step θ ⊔ e := by
  -- The sum is at most `a` off `f = {x ≥ a} ⊔ e`.
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  refine step_le_of_tendsto (ϱ := ϱ + c) pos (tendsto_step.sup_nhds tendsto_const_nhds) fun a => ?_
  let f := x.step a ⊔ e
  have off : x ≤ ϱ • f.family ∔ a • 1 :=
    le_trans (le_smul_step_coneAdd (le.coneAdd_right _)) (by grw [(le_sup_left : _ ≤ f)])
  have sum : x ∔ c • e.family ≤ ϱ • f.family ∔ a • 1 ∔ c • f.family :=
    coneAdd_le_coneAdd off ((family_mono le_sup_right).smul c)
  -- The summand `a 𝓘` moves past `c f`, as every pair splits it.
  have reorder : ϱ • f.family ∔ c • f.family ∔ a • 1 = ϱ • f.family ∔ a • 1 ∔ c • f.family :=
    (splits_smul_one ..).coneAdd_right_comm
  rwa [← reorder, smul_coneAdd_smul] at sum

/-- Let `x` be self-absorbing and `θ > 0`. The step at `θ` of the restriction of `x` along `g` (the
least `v` with `x ≤_g v`) is the image of the step `{x ≥ θ}` under `a ↦ a ∘ g`. -/
theorem step_restrict (pos : 0 < θ) : (x.restrict g).step θ = (x.step θ).restrict g := by
  -- The relation `x ≤_g x.restrict g` passes to the steps, which gives one inclusion. Conversely,
  -- `x` is at most `a` off `{x ≥ a}`, so the restriction is at most `a` off the image `s a`.
  obtain ⟨ϱ, le⟩ := exists_le (x := x)
  let s (a) := (x.step a).restrict g
  have off (a) : x.restrict g ≤ ϱ • (s a).family ∔ a • 1 := by
    have before : x ≤ ϱ • (x.step a).family ∔ a • 1 := le_smul_step_coneAdd (le.coneAdd_right _)
    exact restrict_leAlong_iff.2 <| .of_le_left before <|
      (leAlong_joinAlong_left.smul ϱ).leAlong_coneAdd (leAlong_smul_one le_self g)
  have limit : Tendsto s (𝓝[<] θ) (𝓝 (s θ)) := (continuous_restrict.tendsto _).comp tendsto_step
  exact le_antisymm (step_le_of_tendsto pos limit off) (leAlong_joinAlong_left.step θ)

/-! ### Families with given steps -/

/-- **Every bounded filtration occurs.** Let `s θ` be indicators that decrease in `θ` from `⊤` at
the level `0` to `⊥` at some level `ϱ`, and are continuous from the left. Then the `s θ` are the
steps `{x ≥ θ}` of one self-absorbing family `x`. -/
theorem exists_step_eq {s : ℝ≥0 → Indicator X Γ} (anti : Antitone s)
    (left : ∀ θ, Tendsto s (𝓝[<] θ) (𝓝 (s θ))) (top : s 0 = ⊤) (bot : s ϱ = ⊥) :
    ∃ (x : CenteredFamily X Γ) (_ : x.IsSelfAbsorbing), x.step = s := by
  -- The infimum `x` of the `ϱ s_a ∔ a 𝓘` lies above their lower bounds `θ s_θ`. So it is at most
  -- `a` off `s a`, and at least `θ` on `s θ`.
  let z (a) := ϱ • (s a).family ∔ a • 1
  have bound (θ a) : θ • (s θ).family ≤ z a := by
    obtain le | le := le_total θ a
    · grw [le, (s θ).le_one]
      exact le_coneAdd_self
    obtain le' | le' := le_total θ ϱ
    · grw [le', anti le]
      exact le_self.coneAdd_right _
    · simp [le_bot_iff.1 ((anti le').trans_eq bot), zero_le]
  obtain ⟨x, self, below, greatest⟩ :=
    exists_isGLB (mem_range_self (f := z) 0) (forall_mem_range.2 inferInstance)
  refine ⟨x, self, funext fun θ => le_antisymm ?_ ?_⟩
  · obtain rfl | pos := eq_zero_or_pos θ
    · exact le_top.trans_eq top.symm
    · exact step_le_of_tendsto pos (left θ) fun a => below (mem_range_self a)
  · exact le_step_iff.2 (greatest (forall_mem_range.2 (bound θ)))

end ModP.CenteredFamily
