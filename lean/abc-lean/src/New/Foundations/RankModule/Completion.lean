import New.Foundations.RankModule.Continuity

/-!
# Completion of premodules and extension by continuity

This file supplies the two limit constructions by which step 3 (Gaussian model) turns numbers into
modules. Let `C` be a `Premodule` over a commutative ring `R`: objects with operations `t A + B`,
`A ∩ t⁻¹ B` and a monotone modular value `val`, with the pseudometric `val (A + A') - val (A ∩ A')`.
An example is the union, as `N` doubles, of the subspaces of the `(K ^ N) ^ ι`, with the dimension
divided by `N`; its dimensions are dyadic, and the completion fills in the real ones between.

First result (`Premodule.completion`, `toSub`): the objects map with dense range to the subspaces of
a complete valued module. The operations and `val` extend by uniform continuity; `t` maps `X` into
`Y` if `t X + Y = Y`, and the laws follow from identities that pass to the limit. Second result
(`exists_extension_of_denseRange`): let the formulas `p (∏ j, U (a j) ∩ ker k)` (`PPFormula`) name a
dense set of subspaces of one module, and also subspaces of a second, complete one, with the same
differences of values and compatibly with `A ∩ t⁻¹ B`. Then passing from the first subspace of a
formula to the second extends to all subspaces. So a function on subspaces can be given on formulas.
`RankModule.LogVolume`, `RankModule.GeneratedHom` and `Sections.Subbundle` use this file.
-/

open ValuedModule MetricLattice UniformSpace

variable {R : Type} [CommRing R] {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

/- The term `closed` proves that an equation of continuous functions is a closed condition. -/
local notation "closed" => isClosed_eq (by fun_prop) (by fun_prop)

namespace Premodule

variable {C : Premodule R} {A : C.Obj ι} {B : C.Obj κ} {t : Matrix κ ι R}

open Classical

attribute [local instance] preorder pseudoMetricSpace

/-! ### The completion -/

open Completion

variable {X X' : Completion (C.Obj ι)} {Y : Completion (C.Obj κ)} {Z : Completion (C.Obj μ)}

/- Local notation in the completion: `sup X t Y` is `t X + Y`, `inf X t Y` is `X ∩ t⁻¹ Y` and `v` is
`val`, each extended by continuity. These `sup` and `inf` take a matrix and are not the operations
of a lattice. -/
local notation "sup" X:max t:max Y:max => Completion.map₂ (mapSup C · t ·) X Y
local notation "inf" X:max t:max Y:max => Completion.map₂ (infComap C · t ·) X Y
local notation "v" => Completion.extension (val C)

attribute [local fun_prop] continuous_map₂ continuous_extension
attribute [local simp] map₂_coe_coe extension_coe uniformContinuous_mapSup
  uniformContinuous_infComap uniformContinuous_val

/-- Objects that lie in the same objects have the same image in the completion. -/
theorem coe_eq_of_forall_ge_iff {A' : C.Obj ι}
    (h : ∀ D : C.Obj ι, 1 ∈ C.hom A D ↔ 1 ∈ C.hom A' D) : (A : Completion (C.Obj ι)) = A' := by
  rw [← dist_le_zero, Completion.dist_eq, dist_def]
  linarith [val_mapSup_le ((h A').2 (le_refl A')) le_rfl,
    val_mapSup_le le_rfl ((h A).1 (le_refl A))]

/-- If `t` maps `A` into `B`, then `t A + B` and `B` have the same image in the completion. -/
@[local simp] theorem coe_mapSup (ht : t ∈ C.hom A B) :
    (C.mapSup A t B : Completion (C.Obj κ)) = B :=
  coe_eq_of_forall_ge_iff fun _ => C.mem_mapSup.trans (and_iff_right_of_imp (C.mul_mem · ht))

/-- The distance in the completion is `2 val (X + X') - val X - val X'`, as for objects. -/
theorem completion_dist : dist X X' = 2 * v (sup X 1 X') - v X - v X' :=
  induction_on₂ X X' closed (by simp [dist_def])

/-! An inclusion `t X ≤ Y` in the completion means `t X + Y = Y`. So the laws on inclusions follow
from identities between the operations, and these pass from objects to limits. -/

/-- The identity `s (t X + Y) + Z = s t X + (s Y + Z)`. -/
theorem mapSup_assoc (s : Matrix μ κ R) : sup (sup X t Y) s Z = sup X (s * t) (sup Y s Z) := by
  refine induction_on₃ X Y Z closed fun A B D => ?_
  simp only [map₂_coe_coe, uniformContinuous_mapSup]
  exact coe_eq_of_forall_ge_iff (by simp [C.mem_mapSup, and_assoc])

variable (X Y) in
/-- For `X` and `Y` in the metric completions, the module of the matrices `t` with `t X + Y = Y`.
They play the part of the matrices that map `X` into `Y`. -/
def completionHom : Submodule R (Matrix κ ι R) := by
  refine .ofLinearComb {t | sup X t Y = Y} ⟨0, induction_on₂ X Y closed (by simp)⟩
    fun s hs t ht a b => ?_
  -- The sum `s X + (t X + Y)` absorbs `(a s + b t) X`, and here it is `Y`.
  have absorbs : sup X (a • s + b • t) (sup X s (sup X t Y)) = sup X s (sup X t Y) := by
    refine induction_on₂ X Y closed fun A B => ?_
    simp only [map₂_coe_coe, uniformContinuous_mapSup]
    exact coe_eq_of_forall_ge_iff (by simp +contextual [C.mem_mapSup, add_mem, Submodule.smul_mem])
  rwa [ht.out, hs.out] at absorbs

@[local simp] theorem mem_completionHom : t ∈ completionHom X Y ↔ sup X t Y = Y := .rfl

/-- If `t` maps `X` into `Y` and `s` maps `Y` into `Z`, then `s t` maps `X` into `Z`. -/
theorem mul_mem_completionHom {s : Matrix μ κ R} (hs : s ∈ completionHom Y Z)
    (ht : t ∈ completionHom X Y) : s * t ∈ completionHom X Z :=
  calc sup X (s * t) Z = sup (sup X t Y) s Z := by rw [mapSup_assoc, hs.out]
    _ = Z := by rw [ht.out, hs.out]

/-- The universal property of `t X + Y` in the completion: `s` maps it into `Z` if and only if `s t`
maps `X` into `Z` and `s` maps `Y` into `Z`. -/
theorem mem_completionHom_mapSup {s : Matrix μ κ R} :
    s ∈ completionHom (sup X t Y) Z ↔ s * t ∈ completionHom X Z ∧ s ∈ completionHom Y Z := by
  refine ⟨fun hs => ?_, fun ⟨from_X, from_Y⟩ => ?_⟩
  · -- Compose with the two maps into the sum.
    have into : sup X t (sup X t Y) = sup X t Y ∧ sup Y 1 (sup X t Y) = sup X t Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_mapSup_self])
    simpa using into.imp (mul_mem_completionHom hs) (mul_mem_completionHom hs)
  · -- We have `s (t X + Y) + Z = s t X + (s Y + Z) = s t X + Z = Z`.
    rw [mem_completionHom, mapSup_assoc, from_Y.out, from_X.out]

/-- The universal property of `X ∩ t⁻¹ Y` in the completion: `s` maps `Z` into it if and only if `s`
maps `Z` into `X` and `t s` maps `Z` into `Y`. -/
theorem mem_completionHom_infComap {s : Matrix ι μ R} :
    s ∈ completionHom Z (inf X t Y) ↔ s ∈ completionHom Z X ∧ t * s ∈ completionHom Z Y := by
  refine ⟨fun hs => ?_, fun ⟨to_X, to_Y⟩ => ?_⟩
  · -- Compose with the two maps out of the preimage.
    have out : sup (inf X t Y) 1 X = X ∧ sup (inf X t Y) t Y = Y :=
      induction_on₂ X Y (.inter closed closed) (by simp [mem_infComap_self])
    simpa using out.imp (mul_mem_completionHom · hs) (mul_mem_completionHom · hs)
  · -- The matrix `s` always maps `Z` into `(s Z + X) ∩ t⁻¹ (t s Z + Y)`, as it does for objects.
    -- Here the two sums are `X` and `Y`.
    have maps : s ∈ completionHom Z (inf (sup Z s X) t (sup Z (t * s) Y)) :=
      induction_on₃ X Y Z closed (by simp [C.mem_infComap, mem_mapSup_self])
    rwa [to_X.out, to_Y.out] at maps

variable (C) in
/-- **The completion** of a premodule as a valued module: its objects are the elements of the metric
completions of the objects, with the continuous extensions of the two operations and of the value.
-/
noncomputable def completion : ValuedModule R where
  Obj ι _ := Completion (C.Obj ι)
  hom := completionHom
  mapSup X t Y := sup X t Y
  infComap X t Y := inf X t Y
  val := v
  nonempty ι _ := (C.nonempty ι).map (↑)
  one_mem X := induction_on X closed (by simp [C.one_mem])
  mul_mem := mul_mem_completionHom
  mem_mapSup := mem_completionHom_mapSup
  mem_infComap := mem_completionHom_infComap
  modular X t Y := induction_on₂ X Y closed (by simp [C.modular])
  eq_of_val_le {_ _ _ X X'} le ge := dist_le_zero.1 <| by
    -- As `X + X' = X'`, the distance is `val X' - val X`.
    rw [completion_dist, show sup X _ X' = X' by convert le.out]
    linarith

variable (ι) in
/-- The identity, as an isometry from the metric completion of the objects to the subspaces of
`C.completion` with their distance `val (X + X') - val (X ∩ X')`. -/
noncomputable def completionEquiv : Completion (C.Obj ι) ≃ᵢ C.completion.Sub ι :=
  ⟨.refl _, .of_dist_eq fun _ _ => completion_dist.symm⟩

/-- The completion of a premodule is complete. -/
instance : CompleteSpace (C.completion.Sub ι) := (completionEquiv ι).symm.completeSpace

variable (C) in
/-- The canonical map from the objects of `C` to the subspaces of `C.completion`: an object goes to
its image in the metric completion of the objects, read as a subspace (`completionEquiv`). -/
noncomputable def toSub (A : C.Obj ι) : C.completion.Sub ι := completionEquiv ι A

variable (C ι) in
/-- The subspaces of objects are dense among all subspaces of the completion. -/
theorem denseRange_toSub : DenseRange (C.toSub (ι := ι)) :=
  (completionEquiv ι).surjective.denseRange.comp denseRange_coe (completionEquiv ι).continuous

/-- If `t` maps the object `A` into the object `B`, it maps the subspace of `A` into that of `B`. -/
theorem mem_toSub_hom (ht : t ∈ C.hom A B) : t ∈ (C.toSub A).hom (C.toSub B) :=
  show sup ↑A t ↑B = B by simp [ht]

variable (A t B)

/-- The map to the completion commutes with `t A + B`. -/
theorem toSub_mapSup : C.toSub (C.mapSup A t B) = (C.toSub A).mapSup t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_mapSup).symm

/-- The map to the completion commutes with `A ∩ t⁻¹ B`. -/
theorem toSub_infComap : C.toSub (C.infComap A t B) = (C.toSub A).infComap t (C.toSub B) :=
  (map₂_coe_coe _ _ _ uniformContinuous_infComap).symm

/-- The map to the completion preserves the value. -/
theorem val_toSub : MetricLattice.val (C.toSub A) = C.val A := extension_coe uniformContinuous_val A

attribute [irreducible] completion

end Premodule

/-! ### Extension by continuity -/

/-- **The extension theorem.** Let `M` be a valued module over an `O`-algebra `K` (any commutative
ring; `t.mapAlgebraMap K` is `t` read over `K`) and `N` a complete one over `R`, on which matrices
over `O` act through `σ`. A formula (`PPFormula`) is a pair of matrices `k`, `p` over `O` with a
label in `T` for each column, and `w.infComap t w'` is the formula for `A ∩ t⁻¹ B`. Let `φ` and `ψ`
assign subspaces of `M` and of `N` to formulas, both taking `w.infComap t w'` to the relative
preimage of the subspaces of `w` and `w'`. Suppose that
`val (ψ w) - val (ψ w') = val (φ w) - val (φ w')` and that `φ` has dense range. Then `φ w ↦ ψ w`
extends to a function `r.app` on all subspaces that keeps differences of `val` and commutes with
relative preimages. So it is a `Reduction`: `t A ≤ B` implies `σ(t) (r A) ≤ r B`. Intersections
suffice to keep distances, as `dist A B = val A + val B - 2 val (A ∩ B)`. In step 4, `O` is the ring
of integers of a number field `K`, the functions `φ`, `ψ` evaluate formulas at given subspaces
(`PPFormula.eval`), and `r` plays `A ↦ A ∩ O_𝔭ⁿ` for a prime `𝔭`. -/
theorem ValuedModule.exists_extension_of_denseRange {O K T : Type} [CommRing O] [CommRing K]
    [Algebra O K] (σ : O →+* R) {M : ValuedModule K} {N : ValuedModule R}
    [∀ ι [Fintype ι], CompleteSpace (N.Sub ι)]
    {φ : ∀ {ι} [Fintype ι], PPFormula O T ι → M.Sub ι}
    {ψ : ∀ {ι} [Fintype ι], PPFormula O T ι → N.Sub ι}
    (dense : ∀ ι [Fintype ι], DenseRange (φ (ι := ι)))
    (φ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      φ (w.infComap t w') = (φ w).infComap (t.mapAlgebraMap K) (φ w'))
    (ψ_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] w (t : Matrix κ ι O) w',
      ψ (w.infComap t w') = (ψ w).infComap (t.map σ) (ψ w'))
    (val_sub : ∀ {ι} [Fintype ι] (w w' : PPFormula O T ι),
      val (ψ w) - val (ψ w') = val (φ w) - val (φ w')) :
    ∃ r : M.Reduction σ N, (∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
      r.app (A.infComap (t.mapAlgebraMap K) B) = (r.app A).infComap (t.map σ) (r.app B)) ∧
      ∀ {ι} [Fintype ι] (w : PPFormula O T ι), r.app (φ w) = ψ w := by
  -- Distances are read on meets, so `ψ` is an isometric function of `φ` and extends by continuity.
  classical
  have dist_le (ι : Type) [Fintype ι] (w w' : PPFormula O T ι) :
      dist (ψ w) (ψ w') ≤ dist (φ w) (φ w') := by
    let meet := w.infComap 1 w'
    obtain ⟨hφ, hψ⟩ : φ meet = φ w ⊓ φ w' ∧ ψ meet = ψ w ⊓ ψ w' := by
      simp [meet, φ_infComap, ψ_infComap]
    simp only [dist_eq_val_add_sub, ← hφ, ← hψ]
    linarith [val_sub w meet, val_sub w' meet]
  choose f continuous agree using fun ι [Fintype ι] =>
    (dense ι).exists_continuous_extension (dist_le ι)
  -- The two sides of each law depend continuously on `X`, `Y`, and agree at values of `φ`.
  have val_f {ι : Type} [Fintype ι] (X Y) : val (f ι X) - val (f ι Y) = val X - val Y :=
    (dense ι).induction_on₂ closed (by simp [agree, val_sub]) X Y
  have exact {ι κ : Type} [Fintype ι] [Fintype κ] (X) (t : Matrix κ ι O) (Y) :
      f ι (X.infComap (t.mapAlgebraMap K) Y) = (f ι X).infComap (t.map σ) (f κ Y) := by
    refine (dense ι).induction_on X closed fun w => ?_
    refine (dense κ).induction_on Y closed fun w' => ?_
    simp only [← φ_infComap, ← ψ_infComap, agree]
  exact ⟨⟨f _, .of_le_infComap fun X t Y => (exact X t Y).le, val_f⟩, exact, agree _⟩
