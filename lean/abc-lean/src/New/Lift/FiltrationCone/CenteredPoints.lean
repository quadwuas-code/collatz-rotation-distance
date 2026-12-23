import New.ModP.CenteredPoint.Main
import New.ModP.Family.Entropy
import New.Lift.FiltrationCone.GenericReduction

/-!
# Centered points: orthogonality and nearest lifts

This file, in step 6 (Lift) of the overview, shows that points of the filtration cone (here `G`, no
Galois group) over a number field `F` that come from independent random variables are orthogonal, as
variables of mean zero are in `L²`. This fails for general points: a filtration with one jump
`c ≠ 0` is fixed by all permutations of the sample space and is not orthogonal to itself. The
*centered* points exclude it. The given filtrations play Gaussian variables of mean zero, with jumps
of both signs, and `𝓘(Z)` plays one whose variance is the entropy of `Z`; weights `≥ 0` on digits
are factors of such variables, not jumps. Start from the given filtrations `G.filtration u` (`u` a
partition profile, real coefficients on finitely many sites), read as constant sequences
(`ofConst`); take multiples and values of Harder–Narasimhan filtrations on `ℙ¹` off the marked
points, among them sums, and pass to the closure. This set is
`centeredPoints (ofConst _ <| G.filtration ·)`, later `centered G`, and `IsCentered` is membership.

Main results: `G` is an `EntropyCone`, so it has information points `info G Z`, and centered points
that depend on independent `Z`, `Z'` are orthogonal (`EntropyCone.inner_eq_zero`); for such weights
Harder–Narasimhan values off the marked points add (`fibre_hnFiltration_coneAdd`); every limit
modulo large primes has a nearest centered lift (`nearestLift`). Idea: the sites
`(q, l)` with `l` even and with `l` odd are two copies of all sites, which identifies the sample
space `Ω` with `Ω × Ω`. One local permutation moves `Z` and `Z'` to different copies. A centered
point reduces to a limit of centered points modulo primes (`exists_isCentered_represents`), where
different copies are orthogonal (`inner_copy_zero_copy_one_eq_zero`). Used by
`DigitPoint.DigitFiltration` and `LocalPairing`.
-/

open Discrete CatZeroCone CatZeroCone.Ultralimit ModP ParabolicBundle
  PartitionProfile
open scoped NNReal

noncomputable section

namespace FiltrationCone

variable {F : Type} [Field F] [NumberField F] {G : FiltrationCone F}

/-- The symmetries (local permutations and rotations) act on the cone as `IsSymmetryAction` asks:
they move the points of the given filtrations like their profiles, and commute with
Harder–Narasimhan fibres, as they act by maps of the module. -/
theorem isSymmetryAction_ofConst : IsSymmetryAction (ofConst _ <| G.filtration · : _ → G) where
  ray g u := by
    -- `g` moves the filtration of `u` to that of `g • u`, and commutes with constants.
    rw [G.filtration_smul]
    exact (ofConst_group_smul ..).symm
  fibre g _ _ ν ξ s := by
    -- `g` acts through the map `G.action g`, and in `G` the limit fibre is the fibre.
    have converges : (hnFiltration ν ξ).fibre s = (hnFiltration ν ξ).limitFibre s :=
      LimitBundleFiltration.fibre_eq_limitFibre ..
    exact (fibre_hnFiltration_map ξ s (G.action g) (induced := fun _ => rfl) converges.symm).symm

/-- The reduction of the given filtration of a partition profile `u` is the limit of the points of
`u` modulo the primes. -/
theorem reduce_point (u) :
    Represents (fun _ => EntropyCone.point _ u) (G.reduce (ofConst _ (G.filtration u))) := by
  simpa only [EntropyCone.point, ← G.map_filtration] using
    represents_reduce (A := G) (.const _)

section Generated

variable {ξ : G} (mem : ξ ∈ centeredPoints (ofConst _ <| G.filtration · : _ → G))
include mem

/-- **Centered points reduce to limits of centered points.** The reduction of `ξ` modulo large
primes (`reduce`) is the limit of centered filtrations `u q` of the reduced models. -/
theorem exists_isCentered_represents :
    ∃ u : G.FiltrationsModP, Represents u (G.reduce ξ) ∧ ∀ q, IsCentered (u q) := by
  -- The set `S` of such limits is closed, so it suffices to treat generated points.
  let S := {τ : G.LimitFiltrationModP | ∃ u, Represents u τ ∧ ∀ q, IsCentered (u q)}
  have closed : IsClosed S := by
    -- Use the closedness of ultralimits of sets, with no extra data: the second factor is a point.
    have pairs := isClosed_setOf_exists_represents (𝒰 := stageUltrafilter F)
      (X := fun q => (G.fibre q.2.ideal).M.Filtration) (E := Unit) (S := fun _ u _ => IsCentered u)
      (tendsto_fst_stageUltrafilter.mono_right Nat.hyperfilter_le_atTop)
    simpa [S] using pairs.preimage (Continuous.prodMk_left ())
  have embeds := G.isConeEmbedding_reduce
  refine closure_minimal ?_ (closed.preimage embeds.isometry.continuous) mem
  -- Repeat the construction of such a point modulo primes.
  rintro _ ⟨x, hx, rfl⟩
  show G.reduce (x 1) ∈ S
  induction hx with
  | ray u => exact ⟨_, by simpa only [one_smul] using reduce_point u, inferInstance⟩
  | smul c _ ih =>
    obtain ⟨u, limit, centered⟩ := ih
    rw [Pi.smul_apply, embeds.map_smul]
    exact ⟨_, limit.smul c, inferInstance⟩
  | fibre off _ ih =>
    obtain ⟨_, _, fibres⟩ := exists_represents_fibre_hnFiltration (A := G) off
    choose u limit centered using ih
    -- Multiples and fibres of centered points modulo primes are centered.
    exact ⟨_, fibres limit, inferInstance⟩

/-- The `a`-th copy of a centered point `ξ`, `a = 0, 1`, reduces to a limit of `a`-th copies of
centered points; the symmetry `Symmetry.copy a` puts the coefficient of the site `(q, l)` at
`(q, 2 l + a)`. -/
theorem exists_represents_copy (a) : ∃ u : G.FiltrationsModP,
    Represents (Symmetry.copy a • u ·) (G.reduce (Symmetry.copy a • ξ)) ∧
      ∀ q, IsCentered (u q) := by
  rw [reduce_symmetry_smul]
  exact (exists_isCentered_represents mem).imp fun _ => .imp_left (·.group_smul _)

end Generated

/-- **The filtration cone is an entropy cone.** The point of a partition profile `u` is the constant
sequence at `G.filtration u`. These points are additive in the coefficients, and that of one uniform
bit has squared norm `log 2`. Centered points (`centeredPoints`) moved to the sites of even and of
odd index are orthogonal, as their reductions are limits of such points modulo large primes. So
the axioms hold (`IsSymmetryAction.entropyCone`), above all
**orthogonality**: centered points that depend on independent variables are orthogonal. -/
instance : EntropyCone G :=
  have const : IsConeEmbedding (ofConst _ : _ → G) := isConeEmbedding_ofConst
  isSymmetryAction_ofConst.entropyCone
    (add := fun _ _ => by rw [G.filtration_ofCoeffs_add, const.map_coneAdd])
    (bit := by rw [const.norm_map, G.norm_sq_eq])
    (copies := fun ξ mem η mem' => by
      obtain ⟨u, limit, hu⟩ := exists_represents_copy mem 0
      obtain ⟨u', limit', hu'⟩ := exists_represents_copy mem' 1
      simpa [G.isConeEmbedding_reduce.map_inner,
        inner_copy_zero_copy_one_eq_zero (hu _).mem (hu' _).mem,
        eq_comm] using limit.tendsto_inner limit')

/-! ### Harder–Narasimhan filtrations with centered weights -/

section Fibres

variable {ι : Type} [Fintype ι] {ν : ι ↪ OnePoint F} {s : OnePoint F} (off : s ∉ Set.range ν)
  {z z' : ι → G} [∀ i, IsCentered (z i)] [∀ i, IsCentered (z' i)]
include off

/-- For centered weights the fibre at a point off the marked points is centered. -/
theorem isCentered_fibre_hnFiltration : IsCentered ((hnFiltration ν z).fibre s) :=
  ⟨fibre_hnFiltration_mem_centeredPoints_of_notMem off fun _ => IsCentered.mem⟩

/-- Let the centered weights `z i` depend only on `Z` and `z' i` only on an independent `Z'`. Off
the marked points the fibre for the sums `z i ∔ z' i` is the sum of the two fibres. -/
theorem fibre_hnFiltration_coneAdd {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}
    (h : Independent Z Z') (hz : ∀ i, DependsOnVar (z i) Z)
    (hz' : ∀ i, DependsOnVar (z' i) Z') :
    (hnFiltration ν fun i => z i ∔ z' i).fibre s =
      (hnFiltration ν z).fibre s ∔ (hnFiltration ν z').fibre s := by
  -- It is enough to treat the two copies of the weights, and to reduce at a generic prime.
  have embeds := G.isConeEmbedding_reduce
  refine isSymmetryAction_ofConst.fibre_hnFiltration_coneAdd h (⟨IsCentered.mem, hz ·⟩)
    (⟨IsCentered.mem, hz' ·⟩) (embeds.isometry.injective ?_)
  -- The weights become limits of the copies `x`, `x'` of centered points modulo primes.
  choose u limit _ using fun i => exists_represents_copy (ξ := z i) IsCentered.mem 0
  choose u' limit' _ using fun i => exists_represents_copy (ξ := z' i) IsCentered.mem 1
  let x (i q) := Symmetry.copy 0 • u i q
  let x' (i q) := Symmetry.copy 1 • u' i q
  have sums (i) : Represents (fun q => x i q ∔ x' i q)
      (G.reduce (Symmetry.copy 0 • z i ∔ Symmetry.copy 1 • z' i)) :=
    embeds.map_coneAdd .. ▸ (limit i).coneAdd (limit' i)
  -- The three fibres are limits of fibres modulo primes, and these add, also after scaling.
  obtain ⟨ν', s', fibres⟩ := exists_represents_fibre_hnFiltration (A := G) off
  let fibre (x : ι → G.FiltrationsModP) (q : Stage F) :=
    hnFibreInUnit q.1.factorial (ν' q) (x · q) (s' q)
  have add (q) : fibre (fun i q => x i q ∔ x' i q) q = fibre x q ∔ fibre x' q := by
    simp only [fibre, hnFibreInUnit, x, x', smul_coneAdd, ← smul_comm _ (q.1.factorial : ℝ≥0),
      fibre_hnFiltration_copy_coneAdd]
  rw [embeds.map_coneAdd]
  exact (fibres sums).unique ((fibres limit).coneAdd (fibres limit')) add

end Fibres

/-! ### The cone of the centered points -/

open EntropyCone

instance : CatZeroCone (centered G) := isSubcone_centered.catZeroCone

instance (ξ : centered G) : IsCentered ξ.1 := ⟨ξ.2⟩

variable (G) in
/-- Reduction embeds the cone of the centered points. -/
theorem isConeEmbedding_reduce_centered : IsConeEmbedding fun ξ : centered G => G.reduce ξ.1 :=
  ⟨fun _ _ => G.isConeEmbedding_reduce.map_inner ..⟩

variable (G) in
/-- The *nearest lift* of a limit `τ` modulo primes: the centered point whose reduction is nearest
to `τ` (`IsConeEmbedding.nearest`), like an orthogonal projection onto the image of `reduce`. -/
def nearestLift (τ : G.LimitFiltrationModP) : G := (G.isConeEmbedding_reduce_centered.nearest τ).1

/-- A centered point is the nearest lift of its reduction. -/
theorem nearestLift_reduce (x : G) [IsCentered x] : G.nearestLift (G.reduce x) = x :=
  congr($(G.isConeEmbedding_reduce_centered.nearest_apply ⟨x, IsCentered.mem⟩).1)

/-- Passing to nearest lifts does not increase distances. -/
theorem dist_nearestLift_le (τ τ') : dist (G.nearestLift τ) (G.nearestLift τ') ≤ dist τ τ' :=
  G.isConeEmbedding_reduce_centered.dist_nearest_le ..

end FiltrationCone

