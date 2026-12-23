import New.Foundations.Place.GenericFibre
import New.Model.Gaussian.LogVolume.Realization

/-!
# The steps of a convex log volume

This file belongs to step 3 of the overview (Gaussian model). It obtains subspaces, to serve as the
events `{X + β ≥ 0}`, as limits of the lattices of a log volume. A label `p = (x, β)` names `X + β`,
for the centred Gaussian variable `X` of the profile `x`. A convex log volume `J` on matrices over a
commutative ring `O` is, on the matrices that end with an identity block, the log volume `val` of
sums `∑ vᵢ U(pᵢ)` in an axiomatic system of lattices on which such matrices act
(`LogVolume.Realization`). The system has a base lattice `o`, like a valuation ring to which `O`
maps, and the powers `π ^ s` of a uniformiser.

Picture: `o` has a basis `eᵢ`, `X` takes the value `aᵢ` at `i`, and `U(t p)` is spanned by the
`π ^ (-t (aᵢ + β)) eᵢ` for `t ≥ 0`. Then `o ∩ U(t p) + π ^ n o` shrinks, as `t → ∞`, to
`V ∩ o + π ^ n o` for the span `V` of the `eᵢ` with `aᵢ + β ≥ 0`. In general there is no basis, and
convexity replaces it: an inclusion `A ≤ A'` is the equation `val (A + A') = val A'`, so convexity
of `J` in the labels forces inclusions (`LogVolume.Convexity`, `layer_mem_uIcc`).

Main results. The limits of `o ∩ U(t p) + π ^ n o`, the *step lattices*, behave like the
`V ∩ o + π ^ n o`, `n ∈ ℕ`, for a subspace `V` (`isRay_stepLattice`); this sequence is the *step*
`V(p)`. So "step" names a lattice (`stepLattice p n`), their sequence (`step p`), and, in
`Model.OfLogVolume`, the subspace `F(x)_(-β)` of the model; note the sign. In one frame
`V(p) ∩ V(q) ≤ V(p + q) ≤ V(p) + V(q)` (`step_add_mem_uIcc`). For congruences modulo at most
`π ^ n`, numbers of conditions on step lattices of depth `n` are limits of those on
`o ^ κ ∩ ∏ U(t pᵢ)` (`tendsto_conditions`), which are differences of values of `J`, up to shifts.
Read by `Model.OfLogVolume`, by `StepLattice` and `Hadamard` in `Adelic.Lattices`, and by
`Adelic.Main`.
-/

open ValuedModule RankModule PlaceModule MetricLattice Filter Topology Discrete
open scoped NNReal

noncomputable section

namespace Gaussian.ConvexLogVolume

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (J : ConvexLogVolume O)

local notation "U" => lattice J
local notation "B" => PlaceModule.ball (placeModule J)

/-! ### Notation

* `J.placeModule`: the system of lattices of `J`, and `J.action` the action of the symmetries on
  it. `J.placeModule.Sub ι`: the lattices of rank `ι`, a complete metric space for
  `val (A + A') - val (A ∩ A')`; limits are taken in it.
* `U p : J.placeModule.Sub Unit` is the lattice of the label `p`, and `B s ι` is the ball
  `π ^ s o ^ ι`, so that `U (0, -s) = B s Unit`.
* `layer s n A = o ∩ π ^ (-s) A + π ^ n o`, and `J.pairLogVolume p (-s) = val (U p + π ^ s o)`.
* `Sub.box A = ∏ Aᵢ`, `A.mapSup v D = v A + D`, and `(Sub.box V).map v = ∑ vᵢ Vᵢ` for the columns
  `vᵢ` of `v`.
* `J.placeModule.genericFibre`: the rank module whose subspaces are the rays, the sequences of
  lattices as in `isRay_stepLattice`.
* `Set.uIcc A A'`, in a lattice, is the set of all `S` with `A ⊓ A' ≤ S ≤ A ⊔ A'`. -/

/-! ### The step lattices -/

/-- The family of the lattices `o ∩ U(p) + π ^ n o`, `n ∈ ℕ`, where `U(p)` is the lattice of the
label `p` (`ConvexLogVolume.lattice`). These are the integral points of `U(p)`, read modulo `π ^ n`.
The step lattices are limits of such families, which are ordered, and converge, depth by depth. -/
def layers (p : Label) (n : ℕ) : J.placeModule.Sub Unit := layer 0 n (U p)

/-- The labels with the local permutation `g` have coordinates in a real vector space (`frame g`);
write `U[a]` for the lattice of its point `a`. If `c` lies on the segment from `a` to `b`, the
layer `o ∩ U[c] + π ^ n o` lies between the meet and the join of the layers for `a` and `b`. -/
theorem layer_mem_uIcc (g n) {a b c} (mem : c ∈ segment ℝ a b) :
    J.layers (frame g c) n ∈ Set.uIcc (J.layers (frame g a) n) (J.layers (frame g b) n) := by
  -- The balls `o` and `π ^ n o` are lattices of the frame.
  let W (a) := U (frame g a)
  have meet : (W a ⊔ B n Unit) ⊓ (W b ⊔ B n Unit) ≤ W c ⊔ B n Unit := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_natCast, sup_comm] using
      J.sup_inf_sup_le_of_mem_segment g (0, -n) mem
  have join : B 0 Unit ⊓ W c ≤ B 0 Unit ⊓ W a ⊔ B 0 Unit ⊓ W b := by
    simpa only [frame_zero, ball_eq_lattice, Int.cast_zero] using
      J.inf_le_inf_sup_inf_of_mem_segment g (0, -0) mem
  -- Cut `meet` down to `o`, by the modular law, and add `π ^ n o` to `join`.
  have modular (p) : J.layers p n = B 0 Unit ⊓ (U p ⊔ B n Unit) := by simp [layers, layer_eq]
  have sum (p) : J.layers p n = B 0 Unit ⊓ U p ⊔ B n Unit := by simp [layers, layer]
  constructor
  · simpa only [modular, ← inf_inf_distrib_left] using inf_le_inf_left _ meet
  · simpa only [sum, ← sup_sup_distrib_right] using sup_le_sup_right join _

/-- The layers of the label `0`, whose lattice is `o`, are `o`. -/
theorem layers_zero (n : ℕ) : J.layers 0 n = B 0 Unit := by
  simpa [J.ball_eq_lattice, Prod.zero_eq_mk] using!
    layer_ball (P := J.placeModule) (ι := Unit) 0 n 0

/-- The layers of `(x, β)` grow with the shift `β`. -/
theorem monotone_layers (x) : Monotone (J.layers ⟨x, ·⟩) :=
  fun _ _ le _ => (isLax_layer ..).monotone (J.lattice_mono x le)

/-- For each label `p` the layers of `t p` decrease as the real number `t ≥ 0` grows. -/
theorem antitone_layers (p) : Antitone fun t : ℝ≥0 => J.layers (t • p) := fun s t le n => by
  -- In a frame, the point `s a` lies between `0` and `t a`, and the layer for `0` is `o`, the
  -- largest one.
  obtain ⟨g, a, rfl⟩ := exists_frame p
  let V (a) := J.layers (frame g a) n
  suffices V (t • a) ≤ V (s • a) by simpa only [V, frame_smul]
  have mem : (s : ℝ) • a ∈ segment ℝ 0 ((t : ℝ) • a) := by
    rw [mem_segment_iff_sameRay, sub_zero, ← sub_smul]
    exact (SameRay.sameRay_nonneg_smul_left a s.2).nonneg_smul_right (sub_nonneg.2 le)
  have top : V 0 = B 0 Unit := by
    simpa only [V, Prod.zero_eq_mk, frame_zero] using J.layers_zero n
  calc V (t • a)
    _ ≤ V 0 ⊓ V (t • a) := le_inf ((layer_mem_Icc ..).2.trans top.ge) le_rfl
    _ ≤ V (s • a) := (J.layer_mem_uIcc g n mem).1

/-- The step lattices of `p = (x, β)`: that at the depth `n` is the limit of the layers
`o ∩ U(t p) + π ^ n o` as `t → ∞`. It stands for the integral points modulo `π ^ n` of the subspace
`{X + β ≥ 0}` (`step`). In the picture of the head it is spanned by `π ^ n o` and the `eᵢ` with
`aᵢ + β ≥ 0`. -/
def stepLattice (p : Label) : ℕ → J.placeModule.Sub Unit :=
  limUnder atTop fun t : ℝ≥0 => J.layers (t • p)

variable {n : ℕ}

/-- The layers of `t p` tend to the step lattices of `p` as `t → ∞`. -/
theorem tendsto_layers (p) :
    Tendsto (fun t : ℝ≥0 => J.layers (t • p)) atTop (𝓝 (J.stepLattice p)) :=
  tendsto_nhds_limUnder
    (exists_tendsto_of_mem_Icc (.inr (J.antitone_layers p)) fun _ _ => layer_mem_Icc ..)

/-- The step lattices do not change if the label is multiplied by `c > 0`. -/
theorem stepLattice_smul {c : ℝ≥0} (hc : c ≠ 0) (p) :
    J.stepLattice (c • p) = J.stepLattice p := Tendsto.limUnder_eq <| by
  simpa only [smul_smul, mul_comm c] using!
    (J.tendsto_layers p).comp (tendsto_id.const_mul_atTop hc.bot_lt)

/-- The step lattices of `p` lie in the layers of each `t p`. -/
theorem stepLattice_le (p) (t : ℝ≥0) : J.stepLattice p ≤ J.layers (t • p) :=
  (J.antitone_layers p).le_of_tendsto (J.tendsto_layers p) t

/-- Continuity from the right: a family of lattices that lies in the step lattices of `(x, β)` for
all `β > α` lies in those of `(x, α)`. -/
theorem le_stepLattice {S x α} (le : ∀ β > α, S ≤ J.stepLattice (x, β)) :
    S ≤ J.stepLattice (x, α) := by
  -- Each layer for `α` is the limit of the layers for `β > α`, which contain `S`.
  refine ge_of_tendsto' (J.tendsto_layers _) fun t n => ?_
  have lattice : Continuous fun β => U (t • (x, β)) :=
    (J.continuous_lattice (t • x)).comp (continuous_const_mul (t : ℝ))
  have limit : ContinuousWithinAt (fun β => J.layers (t • (x, β)) n) (Set.Ioi α) α :=
    ((continuous_layer 0 n).comp lattice).continuousWithinAt
  exact ge_of_tendsto limit
    (eventually_nhdsWithin_of_forall fun β lt => (le β lt).trans (J.stepLattice_le _ t) n)

/-- **Step lattices behave like half-spaces.** In one frame the step lattice of a sum of two labels
lies between the meet and the join of theirs, at each depth. This imitates
`{X ≥ 0} ∩ {Y ≥ 0} ⊆ {X + Y ≥ 0} ⊆ {X ≥ 0} ∪ {Y ≥ 0}`. -/
theorem stepLattice_add_mem_uIcc (g a b n) : J.stepLattice (frame g (a + b)) n ∈
    Set.uIcc (J.stepLattice (frame g a) n) (J.stepLattice (frame g b) n) := by
  -- The point `t (a + b) / 2` is the midpoint of `t a` and `t b`. So the layers obey the two
  -- inclusions, which pass to the limit.
  rw [← J.stepLattice_smul (c := 2⁻¹) (by simp) (frame g (a + b))]
  have between (t : ℝ≥0) : J.layers (t • (2⁻¹ : ℝ≥0) • frame g (a + b)) n ∈
      Set.uIcc (J.layers (t • frame g a) n) (J.layers (t • frame g b) n) := by
    simpa [← frame_smul, midpoint_eq_smul_add, smul_comm (t : ℝ), NNReal.smul_def] using
      J.layer_mem_uIcc g n (midpoint_mem_segment (t • a) (t • b))
  -- Meets and joins are continuous.
  have limit (p) := (J.tendsto_layers p).apply_nhds n
  constructor
  · exact le_of_tendsto_of_tendsto' ((limit _).inf_nhds (limit _)) (limit _) fun t => (between t).1
  · exact le_of_tendsto_of_tendsto' (limit _) ((limit _).sup_nhds (limit _)) fun t => (between t).2

/-- **The step lattices of a label form a ray** (`IsRay`). Write `Lₙ` for the one at the depth `n`.
Then `o ∩ π ^ (-s) L_(s + n + l) + π ^ n o = Lₙ` for all natural numbers `s`, `n`, `l`, as for
`Lₙ = V ∩ o + π ^ n o` with a subspace `V`. The case `s = 0` says that deeper lattices reduce to
`Lₙ` modulo `π ^ n`. The case `l = 0` says that the family is saturated: the points of `L_(s + n)`
that are divisible by `π ^ s` give `Lₙ` after division. -/
theorem isRay_stepLattice (p : Label) : IsRay (J.stepLattice p) := fun (s, l) => by
  obtain ⟨x, α⟩ := p
  let V (β) := J.stepLattice (x, β)
  have step (β) : Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * β)) atTop (𝓝 (V β)) :=
    J.tendsto_layers (x, β)
  -- Dividing by `π ^ s` raises shifts by `s`. So the shifted family is a limit of layers as well.
  have raised (y γ) : depthShift (s, l) (J.layers (y, γ)) = J.layers (y, γ + s) := by
    funext n
    rw [depthShift, layers, layer_layer _ le_self_add]
    simp [layers, layer, twist_lattice]
  have limit :
      Tendsto (fun t : ℝ≥0 => J.layers (t • x, t * α + s)) atTop (𝓝 (depthShift (s, l) (V α))) :=
    (((continuous_depthShift _).tendsto _).comp (step α)).congr fun _ => raised ..
  -- Compare the shifts: `t α ≤ t α + s ≤ t β` for `β > α` and large `t`.
  have lower : V α ≤ depthShift (s, l) (V α) := le_of_tendsto_of_tendsto' (step α) limit
    fun t => J.monotone_layers _ (le_add_of_nonneg_right s.cast_nonneg)
  have upper (β) (lt : β > α) : depthShift (s, l) (V α) ≤ V β := by
    have gap : Tendsto (fun t : ℝ≥0 => t * (β - α)) atTop atTop :=
      (NNReal.tendsto_coe_atTop.2 tendsto_id).atTop_mul_const (sub_pos.2 lt)
    exact le_of_tendsto_of_tendsto limit (step β) <|
      (gap.eventually_ge_atTop s).mono fun t far => J.monotone_layers _ (by linarith)
  exact (J.le_stepLattice upper).antisymm lower

/-! ### The steps -/

/-- The step of `p = (x, β)`, which plays the event `{X + β ≥ 0}` for the variable `X` of `x`. It is
the subspace `V` given by its lattices `V ∩ o + π ^ n o` (a ray, see `genericFibre`), namely the
limits of `o ∩ U(t p) + π ^ n o` as `t → ∞`. -/
def step (p : Label) : J.placeModule.genericFibre.Sub Unit :=
  ⟨_, J.isRay_stepLattice p⟩

/-- The step of `(x, β)` grows with the shift `β`. -/
theorem monotone_step (x) : Monotone (J.step ⟨x, ·⟩) := fun _ _ le => ray_le_iff.2 <|
  le_of_tendsto_of_tendsto' (J.tendsto_layers _) (J.tendsto_layers _) fun t =>
    J.monotone_layers _ (smul_le_smul_of_nonneg_left le t.2)

/-- Continuity from the right: a subspace that lies in the steps of `(x, β)` for all `β > α` lies in
that of `(x, α)`. -/
theorem le_step {S x α} (le : ∀ β > α, S ≤ J.step (x, β)) : S ≤ J.step (x, α) :=
  ray_le_iff.2 (J.le_stepLattice fun β lt => ray_le_iff.1 (le β lt))

/-- A symmetry `g` of profiles (a product of local permutations and rotations) takes the step of
`(x, β)` to that of `(g x, β)`. -/
theorem step_smul (g : PartitionProfile.Symmetry) (p : Label) :
    J.step (g • p) = (J.placeModule.rayAction (J.action g)).app (J.step p) := by
  -- The map `a` of lattices commutes with layers and takes `U(t p)` to `U(g t p) = U(t g p)`.
  let a := (J.action g).1
  have moves (t : ℝ≥0) : a.app ∘ J.layers (t • p) = J.layers (t • g • p) := by
    simp [funext_iff, a, layers, app_layer, action_lattice, smul_comm g]
  -- It is continuous, so the layers of `t g p` tend to the images of the step lattices of `p`.
  have limit : Tendsto (fun t : ℝ≥0 => a.app ∘ J.layers (t • p)) atTop
      (𝓝 (a.app ∘ J.stepLattice p)) :=
    ((Pi.continuous_postcomp a.continuous_app).tendsto _).comp (J.tendsto_layers p)
  exact Subtype.ext (limit.congr moves).limUnder_eq

/-- **The law of the steps.** In one frame the step of a sum of two labels lies between the meet and
the join of their steps. -/
theorem step_add_mem_uIcc (g a b) :
    J.step (frame g (a + b)) ∈ Set.uIcc (J.step (frame g a)) (J.step (frame g b)) :=
  Set.mem_uIcc_of_apply ray_le_iff.symm (forall_and.1 (J.stepLattice_add_mem_uIcc g a b))

/-! ### Dimensions of steps

The dimension of the step of `p = (x, β)` plays `ℙ (X + β ≥ 0)`. -/

/-- The steps of two opposite labels span the whole space, so their dimensions add up to at least
one. -/
theorem one_le_dim_step_add_dim_step (g a) :
    1 ≤ dim (J.step (frame g a)) + dim (J.step (frame g (-a))) := by
  -- All layers of the label `0` are `o`, so its step is the whole space. And `0 = a + -a`.
  have whole : ⊤ ≤ J.step 0 := ray_le_iff.2 <| ge_of_tendsto' (J.tendsto_layers 0)
    fun t n => by simpa using! (J.layers_zero n).ge
  have spans : J.step 0 ≤ J.step (frame g a) ⊔ J.step (frame g (-a)) := by
    simpa using (J.step_add_mem_uIcc g a (-a)).2
  simpa using
    (val_mono (whole.trans spans)).trans (CompleteMetricLattice.val_sup_le ..)

/-- **Markov's inequality** `ℙ (X + β ≥ 0) ≤ E max (X + β + 1, 0)` for the variable `X` of the
profile `x`. The left side is played by the dimension of the step of `(x, β)`, the right side by
`J.pairLogVolume (x, β + 1) 0`, the log volume of the sum of `o` and the lattice of `(x, β + 1)`. -/
theorem dim_step_le (x β) : dim (J.step (x, β)) ≤ J.pairLogVolume (x, β + 1) 0 := by
  -- Read the dimension at depth one, where the step lattice lies in `U(x, β) + π o`. Dividing by
  -- `π` raises the shift by one and turns `π o` into `o`.
  let S := U (x, β) ⊔ B 1 Unit
  have below : J.stepLattice (x, β) 1 ≤ S := by
    simpa using (J.stepLattice_le _ 1 1).trans (sup_le_sup_right inf_le_right _)
  calc val (J.stepLattice (x, β) 1) + Fintype.card Unit
    _ ≤ val ((J.placeModule.twist (-1)).app S) := by simpa [val_twist] using val_mono below
    _ = val (U (x, β + 1) ⊔ B 0 Unit) := by simp [S, Hom.app_sup, twist_ball, twist_lattice]
    _ = _ := by simp [val_lattice_sup_ball]

/-- The length of `U p + o` modulo `U p + π ^ n o`, which plays
`E max (X + β, 0) - E max (X + β, -n)`, is at most `n` times the codimension of the step of
`p = (x, β)`, which plays `ℙ (X + β < 0)`. This turns the lower bound of a Gaussian log volume into
a lower bound for a probability (`GaussianLogVolume.variance_le`). -/
theorem pairLogVolume_sub_le (p) (n : ℕ) :
    J.pairLogVolume p 0 - J.pairLogVolume p (-n) ≤ n * (1 - dim (J.step p)) := by
  -- The step lattice at the depth `n` lies in the layer at `t = 1`.
  have le := calc n * (dim (J.step p) - 1)
    _ = val (J.stepLattice p n) := by simpa using! (val_ray (J.step p) n).symm
    _ ≤ val (J.layers p n) := by simpa using val_mono (J.stepLattice_le p 1 n)
    _ = J.pairLogVolume p (-n) - J.pairLogVolume p 0 := by
      simp [layers, val_layer, val_lattice_sup_ball]
  linarith

/-! ### Images of step lattices -/

variable (v : Matrix ρ κ O) (p : κ → Label)

/-- **Conditions on steps are counted inside `o ^ κ`.** Let `v` be a `ρ × κ` matrix over `O` with
labels `pᵢ` on its columns, and `D` a lattice that contains the ball `B n ρ = π ^ n o ^ ρ`. The
number of conditions that `v x ∈ D` imposes on the points `x` of a lattice `X` is the length
`val (v X + D) - val D` (`Sub.conditions`). As `t → ∞`, this number for `X = o ^ κ ∩ ∏ U(t pᵢ)`
tends to that for `X = ∏ stepLattice pᵢ n`. For `D = ∏ U(qⱼ)` the former is a difference of values
of `J`, less the shifts of the `qⱼ` (`conditions_inf_box`, `conditions_ball`), so inequalities
between two log volumes pass to their steps (`Adelic.Lattices.StepLattice`). -/
theorem tendsto_conditions {D : J.placeModule.Sub ρ} (deep : B n ρ ≤ D) :
    Tendsto (fun t : ℝ≥0 => (B 0 κ ⊓ .box (U ∘ (t • p))).conditions v D) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v D)) := by
  -- Rays and layers keep products.
  have box : (Sub.box fun i => J.step (p i)).1 n = .box fun i => J.stepLattice (p i) n :=
    (isLax_ray n).map_box _
  have box' (q : κ → Label) : layer 0 n (.box (U ∘ q)) = .box fun i => J.layers (q i) n :=
    (isLax_layer ..).map_box _
  -- The products of the layers tend to that of the step lattices, and the count is continuous.
  have limit : Tendsto (fun t : ℝ≥0 => Sub.box fun i => J.layers (t • p i) n) atTop
      (𝓝 (.box fun i => J.stepLattice (p i) n)) :=
    (continuous_box.tendsto _).comp (tendsto_pi_nhds.2 fun _ => (J.tendsto_layers _).apply_nhds n)
  have continuous : Continuous fun X : J.placeModule.Sub κ => X.conditions v D := by
    unfold Sub.conditions
    fun_prop
  -- The layer of `X` is `o ^ κ ∩ X + π ^ n o ^ κ`, and `v` maps the ball into `D`.
  have same (X) : (layer 0 n X).conditions v D = (B 0 κ ⊓ X).conditions v D := by
    simp [layer, Sub.conditions, sup_ball_mapSup _ _ deep]
  simpa only [← same, box, box'] using! (continuous.tendsto _).comp limit

/-- For a Gaussian log volume, counts of conditions on `o ^ κ` are homogeneous in the labels. -/
theorem _root_.Gaussian.GaussianLogVolume.conditions_ball_smul (J : GaussianLogVolume O) {c : ℝ≥0}
    (pos : 0 < c) (q : ρ → Label) :
    (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ (c • q))) =
      c * (J.placeModule.ball 0 κ).conditions v (.box (J.lattice ∘ q)) := by
  classical
  have labels : Sum.elim (0 : κ → Label) (c • q) = c • Sum.elim (0 : κ → Label) q := by
    simp [funext_iff]
  simp [conditions_ball, labels, J.homogeneous v.bordered_mulVec_surjective c pos, mul_sub,
    Finset.mul_sum, NNReal.smul_def]

/-- Let `J (c p) = c J p` for `c > 0` (`GaussianLogVolume`). Let `N n` be the number of conditions
that `v x ≡ 0` modulo `π ^ n` imposes on the product of the lattices `stepLattice pᵢ n` of the depth
`n`, that is, the length of the product modulo the solutions in it. Then `N (m n) = m N n` for
`m ≠ 0`. -/
theorem _root_.Gaussian.GaussianLogVolume.conditions_mul_depth
    (J : GaussianLogVolume O) {m : ℕ} (ne : m ≠ 0) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 (m * n)).conditions v (J.placeModule.ball (m * n : ℕ) ρ) =
      m * ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) := by
  -- Both numbers are limits of counts on `o ^ κ ∩ ∏ U(t pᵢ)`.
  classical
  let count (n : ℕ) (t : ℝ≥0) :=
    (J.placeModule.ball 0 κ ⊓ .box (J.lattice ∘ (t • p))).conditions v (J.placeModule.ball n ρ)
  have limit (n : ℕ) : Tendsto (count n) atTop
      (𝓝 (((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ))) :=
    J.tendsto_conditions v p le_rfl
  -- The labels for the depth `m n` at `m t` are `m` times those for the depth `n` at `t`.
  have pos : (0 : ℝ≥0) < m := by positivity
  have labels (t : ℝ≥0) : Sum.elim ((m * t) • p) (fun _ : ρ => (0, -(m * n : ℕ))) =
      (m : ℝ≥0) • Sum.elim (t • p) fun _ => (0, -n) := by
    simp [funext_iff, mul_smul, NNReal.smul_def]
  -- A count is a difference of two counts on `o ^ κ`, and these are homogeneous in the labels.
  have scale (t) : m * count n t = count (m * n) (m * t) := by
    simp only [count, ball_eq_box (ι := ρ), ball_eq_lattice, Int.cast_natCast, conditions_inf_box,
      labels]
    simp [mul_smul, J.conditions_ball_smul _ pos, mul_sub]
  -- So the function `t ↦ count (m n) (m t)` tends to both sides.
  exact tendsto_nhds_unique ((limit _).comp (tendsto_id.const_mul_atTop pos))
    (((limit n).const_mul _).congr scale)

/-- **For a Gaussian log volume counts are multiples of dimensions.** Let `J` be Gaussian
(`GaussianLogVolume`), so that `J (c p) = c J p` for `c > 0`. Let `Vᵢ` be the subspace `step pᵢ` and
`vᵢ` the columns of `v`. Then `v x ≡ 0` modulo `π ^ n` imposes `n dim (∑ vᵢ Vᵢ)` conditions on the
product of the step lattices, as it does on the product of the lattices `Vᵢ ⊗ K⟦π⟧`. -/
theorem _root_.Gaussian.GaussianLogVolume.conditions_eq_mul (J : GaussianLogVolume O) (n : ℕ) :
    ((Sub.box fun i => J.step (p i)).1 n).conditions v (J.placeModule.ball n ρ) =
      n * dim ((Sub.box fun i => J.step (p i)).map v) := by
  -- The count is linear in the depth `m`, and its growth rate is the dimension.
  let A := Sub.box fun i => J.step (p i)
  let count (m : ℕ) := (A.1 m).conditions v (J.placeModule.ball m ρ)
  have linear {m : ℕ} (ne : m ≠ 0) : count m = m * count 1 := by
    simpa only [mul_one] using J.conditions_mul_depth v p ne 1
  have rate : Tendsto (fun m => count m / m) atTop (𝓝 (count 1)) := by
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [eventually_ne_atTop 0] with m ne
    simp [linear ne, ne]
  have dimension : count 1 = dim (A.map v) := tendsto_nhds_unique rate (tendsto_conditions_div A v)
  obtain rfl | ne := eq_or_ne n 0
  · -- At the depth zero the count is its own double.
    simpa [two_mul] using J.conditions_mul_depth v p two_ne_zero 0
  · exact (linear ne).trans (congrArg _ dimension)

end Gaussian.ConvexLogVolume
