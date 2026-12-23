import New.Foundations.Place.Ray
import New.Foundations.RankModule.Filtration

/-!
# The generic fibre of a place module

This file recovers subspaces, with their dimensions, from axiomatic lattices. In step 3 it supplies
the subspaces of the Gaussian model (`Model.Gaussian.Model.Steps`), and in step 4 the subspaces over
the completion at a prime (`Place.IntegralStructure`). Let `P` be a place module over a ring `O`,
modelled on the lattices in `K ^ ι` for a valued field `K` with valuation ring `o`. A *ray*
(`IsRay`) is a family of lattices `A n` (in Lean `A.1 n`) like `(V ∩ o ^ ι) + π ^ n o ^ ι` for a
subspace `V` over the completion of `K`; the line `K (1, 1)` gives `o (1, 1) + π ^ n o²`. The log
volume of `A n` is `n (r - |ι|)` for a real number `r`, the *rank* of `A`. In Lean `val (A.1 n)` is
that log volume, while `val A` and `dim A` are both the rank.

Main result: the rays form a rank module (`RankModule`: a complete system of subspaces with a real
dimension and rank–nullity), the *generic fibre* (`genericFibre`). Its scalars are still `O`. The
rays `t A + B` and `A ∩ t⁻¹ B` are limits of depth shifts (`Place.Ray`). Their ranks are growth
rates of log volumes, so rank–nullity follows from the modular law of lattices, and dimensions of
images are growth rates of counts (`tendsto_conditions_div`). Symmetries act on rays (`rayAction`).
The name is unrelated to `ParabolicBundle.GenericFibre`, over `ℙ¹`.
-/

open Filter Topology ValuedModule RankModule MetricLattice

noncomputable section

namespace PlaceModule

variable {O : Type} [CommRing O] {P : PlaceModule O} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (P) in
/-- The rays (`IsRay`: families like `(V ∩ o ^ ι) + π ^ n o ^ ι` for a subspace `V`) as a valued
module. It is `genericFibre` without its least and greatest subspaces, and `P.rayModule.Sub ι` is by
definition `P.genericFibre.Sub ι`. A matrix maps the ray `A` into the ray `B` if it maps `A n` into
`B n` for all `n`. The value is the rank `val (A 1) + |ι|`, the dimension modulo `π`. The rays
`t A + B` and `A ∩ t⁻¹ B` are the least ray above the family `t (A n) + B n` and the greatest ray
below the family `A n ∩ t⁻¹ (B n)` (`limitRay`, `mem_hom_limitRay_iff`).

The main axioms of a `ValuedModule` to check: a matrix `s` maps `t A + B` into a ray `Y` if and
only if `s t` maps `A` and `s` maps `B` into `Y` (`mem_mapSup`), dually for `A ∩ t⁻¹ B`
(`mem_infComap`), rank–nullity (`modular`), and rays `A ≤ B` of the same rank are equal
(`eq_of_val_le`). -/
def rayModule : ValuedModule O where
  Obj ι _ := {A : ℕ → P.Sub ι // IsRay A}
  hom A B := ⨅ n, (A.1 n).hom (B.1 n)
  mapSup A t B := ⟨_, isRay_limitRay (.inl (A.2.mapSup_le_depthShift t B.2))⟩
  infComap A t B := ⟨_, isRay_limitRay (.inr (A.2.depthShift_le_infComap t B.2))⟩
  val {ι} _ A := val (A.1 1) + Fintype.card ι
  nonempty _ _ := ⟨⟨_, isRay_ball⟩⟩
  one_mem := by simp [Sub.one_mem_hom_iff_le]
  mul_mem hs ht := by
    simp only [Submodule.mem_iInf] at *
    exact fun n => P.mul_mem (hs n) (ht n)
  mem_mapSup {_ _ _ _ _ _ A B Y s t} := by
    -- Depth shifts enlarge the sums and fix `Y`, which is its own limit ray.
    simpa only [Submodule.mem_iInf, ← forall_and, ← P.mem_mapSup, Y.2.limitRay_eq] using
      mem_hom_limitRay_iff (A.2.mapSup_le_depthShift t B.2) (Y.2 · |>.le)
  mem_infComap {_ _ _ _ _ _ A B X s t} := by
    -- Depth shifts shrink the preimages and fix `X`, which is its own limit ray.
    simpa only [Submodule.mem_iInf, ← forall_and, ← P.mem_infComap, X.2.limitRay_eq] using
      mem_hom_limitRay_iff (X.2 · |>.ge) (A.2.depthShift_le_infComap t B.2)
  modular A t B := by
    -- Divide the modular law at the depth `m` by `m`, and let `m` tend to infinity.
    have rates := (A.2.tendsto_val_mapSup_div t B.2).add (A.2.tendsto_val_infComap_div t B.2)
    have law (m : ℕ) : val (A.1 m) / m + val (B.1 m) / m =
        val ((A.1 m).mapSup t (B.1 m)) / m + val ((A.1 m).infComap t (B.1 m)) / m := by
      rw [← add_div, ← add_div, val_mapSup_add_val_infComap]
    linarith [tendsto_nhds_unique rates ((A.2.tendsto_val_div.add B.2.tendsto_val_div).congr law)]
  eq_of_val_le {_ _ _ A B} le ge := Subtype.ext <| funext fun n => by
    refine eq_of_le_of_val_le (Sub.one_mem_hom_iff_le.1 ((Submodule.mem_iInf _).1 le n)) ?_
    grw [A.2.val_eq, B.2.val_eq, le_of_add_le_add_right ge]

variable {A A' : P.rayModule.Sub ι} {t : Matrix κ ι O} {B : P.rayModule.Sub κ}

/-- A matrix maps a ray into another if and only if it does so at every depth. -/
theorem mem_hom_ray_iff : t ∈ A.hom B ↔ ∀ n, t ∈ (A.1 n).hom (B.1 n) :=
  Submodule.mem_iInf _

/-- For rays, `A ≤ A'` if and only if `A n ≤ A' n` at every depth `n`. -/
theorem ray_le_iff : A ≤ A' ↔ A.1 ≤ A'.1 := by
  classical simp only [← Sub.one_mem_hom_iff_le, mem_hom_ray_iff, Pi.le_def]

/-- The map from a ray to its lattice at the depth `n` is lax (`IsLax`): if a matrix `t` maps the
ray `A` into the ray `B`, then it maps `A n` into `B n`. -/
theorem isLax_ray (n : ℕ) : IsLax (.id O) fun {ι} _ (A : P.rayModule.Sub ι) => A.1 n :=
  ⟨fun _ _ _ maps => mem_hom_ray_iff.1 maps n⟩

variable (A t B)

/-- A ray of rank `r = val A` has the log volume `n (r - |ι|)` at the depth `n`. On the left `val`
is a log volume, on the right a rank. -/
theorem val_ray (n : ℕ) : val (A.1 n) = n * (val A - Fintype.card ι) :=
  (A.2.val_eq n).trans (congrArg _ (add_sub_cancel_right ..).symm)

/-- Cauchy sequences of rays converge, for the distance `rank (A + A') - rank (A ∩ A')`. -/
instance : CompleteSpace (P.rayModule.Sub ι) := by
  refine completeSpace_of_monotone_or_antitone fun {u} monotone _ => ?_
  -- A monotone sequence converges at each depth, and the limit is a ray.
  replace monotone : Monotone (u · |>.1) ∨ Antitone (u · |>.1) := by
    simpa only [Monotone, Antitone, ray_le_iff] using monotone
  obtain ⟨X, limit⟩ := exists_tendsto_of_mem_Icc monotone fun k => (u k).2.mem_Icc
  let A : P.rayModule.Sub ι :=
    ⟨X, isRay_of_tendsto limit fun q => limit.congr fun k => ((u k).2 q).symm⟩
  -- The terms are comparable with `A`, so they tend to it as soon as their ranks do.
  have comparable (k) : u k ≤ A ∨ A ≤ u k := by
    obtain mono | anti := monotone
    · exact .inl (ray_le_iff.2 (mono.ge_of_tendsto limit k))
    · exact .inr (ray_le_iff.2 (anti.le_of_tendsto limit k))
  have ranks : Tendsto (fun k => val (u k)) atTop (𝓝 (val A)) :=
    ((continuous_val.tendsto _).comp (tendsto_pi_nhds.1 limit 1)).add_const _
  exact ⟨A, (tendsto_iff_tendsto_val comparable).2 ranks⟩

variable (P) in
/-- **The generic fibre** of a place module: the rank module whose subspaces are the rays and whose
dimension is the rank. It imitates the passage from `o` to its field of fractions `K`, a subspace
`V` of `K ^ ι` being given by the lattices `(V ∩ o ^ ι) + π ^ n o ^ ι`; for a discrete valuation
such families are the subspaces over the completion of `K`. The scalars remain `O`, as only matrices
over `O` act on lattices. The ray of the balls `π ^ n o ^ ι` is the zero subspace, and the constant
family `o ^ ι` is the whole space. -/
def genericFibre : RankModule O where
  toValuedModule := P.rayModule
  boundedOrder ι _ :=
    { bot := ⟨_, isRay_ball⟩
      top := ⟨_, isRay_const⟩
      bot_le A := ray_le_iff.2 (A.2.mem_Icc · |>.1)
      le_top A := ray_le_iff.2 (A.2.mem_Icc · |>.2) }
  valuation_bot ι _ := show val (P.ball (1 : ℕ) ι) + _ = 0 by simp [val_ball]
  val_top ι _ := show val (P.ball 0 ι) + _ = _ by simp [val_ball]

/-- **Dimension as a growth rate.** The number of conditions that `t x ≡ 0` modulo `π ^ m` imposes
on the lattice `A m` of a ray, divided by `m`, tends to the dimension of `t A`. -/
theorem tendsto_conditions_div (A : P.genericFibre.Sub ι) (t : Matrix κ ι O) :
    Tendsto (fun m : ℕ => (A.1 m).conditions t (P.ball m κ) / m) atTop (𝓝 (dim (A.map t))) := by
  -- The image is the ray `t A + B`, for the ray `B` of the balls. Subtract the growth rates.
  simpa [Sub.conditions, val_ball, add_div, neg_div] using!
    (A.2.tendsto_val_mapSup_div t isRay_ball).sub
      (isRay_ball (P := P) (ι := κ)).tendsto_val_div

/-! ### Symmetries -/

variable (P) in
/-- The symmetries of a place module act on its generic fibre, by `(g A) n = g (A n)`. This is a
ray because `g` commutes with layers, and `g` commutes with `A ∩ t⁻¹ B` on rays by passage to the
limit. -/
def rayAction : P.symmetries →* P.genericFibre.Hom P.genericFibre where
  toFun g :=
    { app A := ⟨fun n => g.1.app (A.1 n), fun _ => funext fun n => by
        rw [depthShift, ← app_layer, A.2.layer_eq le_self_add]⟩
      app_infComap A t B := Subtype.ext <| .symm <| Tendsto.limUnder_eq <|
        tendsto_pi_nhds.2 fun n => by
          -- Both sides are the limit of the images under `g` of the layers of `A m ∩ t⁻¹ (B m)`.
          have limit := tendsto_limitRay (.inr (A.2.depthShift_le_infComap t B.2))
          simpa only [Function.comp_def, depthShift, app_layer, Hom.app_infComap] using!
            (g.1.continuous_app.tendsto _).comp (tendsto_pi_nhds.1 limit n)
      val_sub A B := congr($(val_app g (A.1 1)) + _ - ($(val_app g (B.1 1)) + _)) }
  map_one' := Hom.ext fun _ _ _ => Subtype.ext (by simp)
  map_mul' _ _ := Hom.ext fun _ _ _ => Subtype.ext (by simp)

end PlaceModule
