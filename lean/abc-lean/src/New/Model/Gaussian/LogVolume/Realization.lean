import New.Model.Gaussian.LogVolume.Convexity
import New.Model.Gaussian.LogVolume.Basic
import New.Foundations.Place.Basic

/-!
# The lattices of a convex log volume

This file, the main one of the folder `LogVolume` in step 3 (the Gaussian model), shows that a
function with the formal rules of a log volume of lattices is the log volume of lattices in an
axiomatic system. The subspaces of the Gaussian model (`Model.Steps`) and the lattices at the primes
(`Adelic.Lattices`) are limits of these lattices.

Let `f` be a convex log volume over a ring `O` (`ConvexLogVolume`; `LogVolume.Basic` has the rules
and the picture): a real function of matrices whose columns carry labels `(x, β)`, a profile and a
real shift. A `PlaceModule` is a system of abstract lattices with sums, intersections, images and
preimages under matrices over `O`, a strictly increasing modular log volume `val`, a base lattice
`o` that plays a valuation ring, and powers `π ^ s`, `s ∈ ℤ`, of a uniformiser. No place of a field
is involved, and `val` is not a valuation.

Main result (`placeModule`, `val_bordered`): some place module has lattices `U(x, β)`, with
`U(0, 0) = o` and `π U(x, β) = U(x, β - 1)`, such that `v (∏ U(pᵢ)) + ∏ U(qⱼ)` has the log volume
`f [v | 1] (p, q)`. Here `v` is any matrix over `O`, `[v | 1]` is `v` followed by the identity, and
`pᵢ`, `qⱼ` label the columns of the two blocks. Example: `U(0, β)` plays `π ^ (-β) o`, of log volume
`β`, and for `v = (1)` the sum `U(0, β) + U(0, γ)` has `max β γ`. The lattices come from
`RankModule.LogVolume`: expressions in generators `U(p)` get a value from `f`, and lattices are the
points of the completion (`premodule.completion`) for the distance `val (A + B) - val (A ∩ B)`.
Labels in one `frame` have lattices that behave like those diagonal in one basis
(`sup_inf_sup_le_of_mem_segment` and its dual).

Notation: `A.mapSup v B = v A + B`, `A.infComap v B = A ∩ v⁻¹ B`, `Sub.box U = ∏ U i`,
`(twist s).app A = π ^ s A`, `ball φ κ = π ^ φ o ^ κ`, `v.bordered = [v | 1]`, `v ∈ A.hom B` for
`v A ≤ B`, and `ψ.app A` for the image of `A` under a map `ψ` of systems of lattices.
-/

open ValuedModule Matrix PlaceModule MetricLattice Discrete PartitionProfile

noncomputable section

namespace Gaussian.ConvexLogVolume

variable {O ρ κ : Type} [CommRing O] [Fintype ρ] [Fintype κ] (f : ConvexLogVolume O)

/-! ### The system of lattices

In `labelAction_lattice` and `placeModule`, `f.lattice p` is `LogVolume.lattice`: the generator
`U(p)` in the completion, which has no base lattice or uniformiser yet. The definition `lattice`
below is the same element, seen in `placeModule`. -/

/-- Raising the shift of a label commutes with the symmetries of profiles. -/
local instance : SMulCommClass (Multiplicative ℝ) Symmetry Label := ⟨fun _ _ _ => rfl⟩

/-- A pair `(c, g)` of a real number and a symmetry of profiles moves the label `(x, β)` to
`(g x, β + c)`. The pairs `(-s, 1)`, `s ∈ ℤ`, will act on lattices as the powers `π ^ s`. -/
local instance : MulAction (Multiplicative ℝ × Symmetry) Label := .prodOfSMulCommClass ..

/-- Moving all labels of a surjective matrix by `(c, g)` raises the log volume by `c` for each
row. -/
theorem apply_smul (g : Multiplicative ℝ × Symmetry) {ρ κ} [Fintype ρ] [Fintype κ]
    {v : Matrix ρ κ O} (onto : v.mulVec.Surjective) (p) :
    f.vol v ((g • ·) ∘ p) = f.vol v p + Fintype.card ρ * g.1.toAdd := by
  rw [← f.invariant g.2 onto p, ← f.raise onto]
  rfl

/-- The pairs `(c, g)` of a real number and a symmetry of profiles act on the system of lattices
whose log volume is `f`. The pair takes the generator with the label `(x, β)` to that with the
label `(g x, β + c)` (`labelAction_lattice`). -/
def labelAction :
    Multiplicative ℝ × Symmetry →* f.premodule.completion.Hom f.premodule.completion :=
  (f.exists_action _ f.apply_smul).choose

/-- The pair `(c, g)` takes the lattice of `(x, β)` to that of `(g x, β + c)`. -/
theorem labelAction_lattice (c : ℝ) (g p) :
    (f.labelAction (.ofAdd c, g)).app (f.lattice p) = f.lattice (c +ᵥ g • p) :=
  (f.exists_action _ f.apply_smul).choose_spec (.ofAdd c, g) p

/-- **The system of lattices (`PlaceModule`) whose log volume is `f`.** It is the completion
of the expressions in one generator for each label `(x, β)`, a profile and a real shift
(`LogVolume.lattice`). The base lattice `o` has the label `(0, 0)`, and `π ^ s` is the action of the
pair `(-s, 1)` (`labelAction`), which lowers shifts by `s`. For the function `J` of step 3 picture
lattices over a ring of series in `π` over `K`, for `Δ 𝔭` lattices over a valuation ring above `𝔭`.
-/
def placeModule : PlaceModule O where
  toValuedModule := f.premodule.completion
  base := f.lattice (0, 0)
  twist := {
    toFun s := f.labelAction (.ofAdd (-s : ℝ), 1)
    map_zero_eq_one' := by simp [← Prod.one_eq_mk]
    map_add_eq_mul' s t := by simp [← map_mul, mul_comm] }
  twist_base_le := (f.labelAction_lattice (-(1 : ℤ)) 1 _).trans_le
    (f.lattice_mono ⟨one_smul .., by simp [Label.vadd_def]⟩)
  val_base_pow s ι _ := by
    classical
    let g := f.labelAction (.ofAdd (-s : ℝ), 1)
    calc val ((g.app (f.lattice (0, 0))).pow ι)
      _ = val (Sub.box (f.lattice ∘ fun _ : ι => (0, -s))) := by
          rw [labelAction_lattice, one_smul, Label.vadd_def, zero_add]
          rfl
      _ = _ := (f.val_box _).trans (by simp [f.one, mul_comm])

/-- The generator `U(x, β)` with the profile `x` and the shift `β`, as a lattice of `placeModule`.
It has the log volume `β` and grows with `β`; it plays `π ^ (-β) U(x, 0)`. -/
def lattice (p : Label) : f.placeModule.Sub Unit := f.toLogVolume.lattice p

/-- Multiplication by `π ^ s` lowers the shift of the label by `s`. -/
theorem twist_lattice (s : ℤ) (p) :
    (f.placeModule.twist s).app (f.lattice p) = f.lattice (p.1, p.2 - s) := by
  simpa [sub_eq_add_neg] using! f.labelAction_lattice (-s) 1 p

/-- The ball `π ^ φ o` is the lattice of the label `(0, -φ)`. -/
theorem ball_eq_lattice (φ : ℤ) : f.placeModule.ball φ Unit = f.lattice (0, -φ) := by
  simpa [ball, Sub.pow_unit] using! f.twist_lattice φ (0, 0)

/-- The symmetries of profiles act on the lattices; they fix `o` and commute with the `π ^ s`. -/
def action : Symmetry →* f.placeModule.symmetries :=
  (f.labelAction.comp (.inr ..)).codRestrict _ fun g =>
    ⟨by simpa using! f.labelAction_lattice 0 g (0, 0),
      fun s => ((MonoidHom.commute_inl_inr (.ofAdd (-s : ℝ)) g).map f.labelAction).symm⟩

/-- Symmetries act on the lattices of labels through the profiles: `g U(x, β) = U(g x, β)`. -/
theorem action_lattice (g p) : (f.action g).1.app (f.lattice p) = f.lattice (g • p) := by
  simpa using! f.labelAction_lattice 0 g p

/-- The log volume of `∏ U(xⱼ, βⱼ)` is `∑ βⱼ`. -/
theorem val_box (q : ρ → _) : val (Sub.box (f.lattice ∘ q)) = ∑ j, (q j).2 := by
  classical exact (f.toLogVolume.val_box q).trans (f.one q)

/-- **Realisation.** For every matrix `v` over `O`, the log volume of `v (∏ U(pᵢ)) + ∏ U(qⱼ)` is the
value of `f` on `[v | 1]` with the labels `p` on the columns of `v` and `q` on the unit columns. -/
theorem val_bordered [DecidableEq ρ] (v : Matrix ρ κ O) (p : κ → _) (q) :
    val ((Sub.box (f.lattice ∘ p)).mapSup v (.box (f.lattice ∘ q))) =
      f.vol v.bordered (Sum.elim p q) := f.val_mapSup_box q v p

/-- The lattice `U(x, β)` grows with the shift `β`. -/
theorem lattice_mono (x) : Monotone (f.lattice ⟨x, ·⟩) := fun _ _ le =>
  f.toLogVolume.lattice_mono ⟨rfl, le⟩

/-- The log volume of `U(p) + π ^ φ o` is `f.pairLogVolume p (-φ)`, the value of `f` on the row `(1
1)` with the labels `p`, `(0, -φ)`. -/
theorem val_lattice_sup_ball (p) (φ : ℤ) :
    val (f.lattice p ⊔ f.placeModule.ball φ Unit) = f.pairLogVolume p (-φ) := by
  simpa [f.ball_eq_lattice] using!
    f.val_bordered (1 : Matrix Unit Unit O) (fun _ => p) fun _ => (0, -φ)

/-- The log volume of `U(x, β)` is `β`. -/
theorem val_lattice (p) : val (f.lattice p) = p.2 := by
  simpa using f.val_box fun _ : Unit => p

/-- `U(x, β)` is continuous in `β`: it grows with `β` and has the log volume `β`, so the distance
from `U(x, β)` to `U(x, γ)` is `|β - γ|`. -/
theorem continuous_lattice (x) : Continuous (f.lattice ⟨x, ·⟩) := by
  rw [continuous_iff_continuous_dist]
  simp only [dist_eq, ← (f.lattice_mono x).map_inf, ← (f.lattice_mono x).map_sup, val_lattice]
  fun_prop

/-- The number of conditions that `vⱼ x ∈ U(qⱼ)` impose on `o ^ κ` is a value of `f`, less the
shifts. For `qⱼ = (0, -dⱼ)` these are the congruences `vⱼ x ≡ 0` modulo `π ^ dⱼ`. -/
theorem conditions_ball [DecidableEq ρ] (v : Matrix ρ κ O) (q) :
    (f.placeModule.ball 0 κ).conditions v (.box (f.lattice ∘ q)) =
      f.vol v.bordered (Sum.elim 0 q) - ∑ j, (q j).2 := by
  rw [Sub.conditions, val_box, ← f.val_bordered, ball_eq_box, ball_eq_lattice]
  simp [Function.comp_def, Prod.zero_eq_mk]

/-- Conditions on `X ∩ ∏ U(pᵢ)` are counted on `X`, by the chain rule: count the conditions
`xᵢ ∈ U(pᵢ)` and `vⱼ x ∈ U(qⱼ)` together, less the first ones alone. -/
theorem conditions_inf_box [DecidableEq κ] (X : f.placeModule.Sub κ) (v : Matrix ρ κ O) (p q) :
    (X ⊓ .box (f.lattice ∘ p)).conditions v (.box fun j => f.lattice (q j)) =
      X.conditions (fromRows 1 v) (.box (f.lattice ∘ Sum.elim p q)) -
        X.conditions 1 (.box (f.lattice ∘ p)) := by
  rw [Sub.box_sum (f.lattice ∘ Sum.elim p q), Sub.conditions_fromRows, Sub.infComap_one]
  exact (add_sub_cancel_left ..).symm

/-! ### The lattices of one frame

Fix a local permutation `g`. A point `a = (ξ, β)` of the vector space of coefficients and shifts has
the label `frame g a` and the lattice `U[a]`. Picture: `U[a]` is spanned by the `π ^ (-ℓᵢ(a)) eᵢ`,
for a basis `eᵢ` and linear forms `ℓᵢ`. -/

section Frame

variable (g : LocalPerm)

local notation "U[" a "]" => lattice f (frame g a)

/-- The log volume of `v (∏ U[pᵢ]) + ∏ U[qⱼ]` is convex in the points. Here they are chosen, by
maps `e`, `e'`, from four points `a`, as the next two lemmas need. -/
theorem convexOn_val_mapSup (v : Matrix ρ κ O) (e : κ → Fin 4) (e' : ρ → Fin 4) :
    ConvexOn ℝ .univ fun a => val ((Sub.box (f.lattice ∘ frame g ∘ a ∘ e)).mapSup v
      (.box (f.lattice ∘ frame g ∘ a ∘ e'))) := by
  classical
  simpa only [f.val_bordered, ← Sum.comp_elim] using!
    (f.convexOn v.bordered_mulVec_surjective fun _ => g).comp_linearMap
      (.funLeft _ _ (Sum.elim e e'))

/-- **Lattices along a segment.** Let `b`, `p`, `q`, `r` be pairs of coefficients and a shift, and
`U[a]` the lattice of the label `frame g a`, for the fixed local permutation `g`. If `r` lies on
the segment from `p` to `q`, then `(U[b] + U[p]) ∩ (U[b] + U[q]) ≤ U[b] + U[r]` for every `b`: the
lattice `U[r]` contains `U[p] ∩ U[q]`, also after `U[b]` is added to each of the three. -/
theorem sup_inf_sup_le_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    (U[b] ⊔ U[p]) ⊓ (U[b] ⊔ U[q]) ≤ U[b] ⊔ U[r] := by
  -- The log volume of `U[a]` is the shift, which is linear in `a`. So it is enough that the log
  -- volume of a sum of four lattices of the frame is convex in the four points.
  suffices convex : ConvexOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val (U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3])) from
    sup_inf_sup_le_of_convexOn (h := .snd ..) (fun a => f.val_lattice (frame g a)) convex b mem
  -- The sum is `v P + U[a 0]`, for `P = U[a 1] × U[a 2] × U[a 3]` and the row `v = (1 1 1)`.
  let v : Matrix Unit (Fin 3) O := of 1
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have column (i) : replicateCol Unit (v · i) = 1 := Matrix.ext (by simp [v])
  have join (a) : U[a 0] ⊔ U[a 1] ⊔ (U[a 2] ⊔ U[a 3]) = (P a).mapSup v U[a 0] := by
    -- A lattice contains either side if and only if it contains the four `U[a i]`.
    refine eq_of_forall_ge_iff fun _ => ?_
    simp [P, Sub.mapSup_le_iff, Sub.mem_box_hom, column, Sub.one_mem_hom_iff_le,
      Fin.forall_fin_succ]
    tauto
  simpa only [join, P, Sub.box_unit] using! f.convexOn_val_mapSup g v .succ 0

/-- The dual of `sup_inf_sup_le_of_mem_segment`, for pairs `b`, `p`, `q`, `r` of coefficients and a
shift, with `U[a]` the lattice of the label `frame g a`. If `r` lies on the segment from `p` to
`q`, then `U[b] ∩ U[r] ≤ U[b] ∩ U[p] + U[b] ∩ U[q]` for every `b`: the lattice `U[r]` lies in
`U[p] + U[q]`, also after each of the three is intersected with `U[b]`. -/
theorem inf_le_inf_sup_inf_of_mem_segment (b) {p q r} (mem : r ∈ segment ℝ p q) :
    U[b] ⊓ U[r] ≤ U[b] ⊓ U[p] ⊔ U[b] ⊓ U[q] := by
  -- Dually, it is enough that the log volume of an intersection of four lattices of the frame is
  -- concave in the four points.
  suffices concave : ConcaveOn ℝ .univ fun a : Fin 4 → (Site →₀ ℝ) × ℝ =>
      val (U[a 0] ⊓ U[a 1] ⊓ (U[a 2] ⊓ U[a 3])) from
    inf_le_inf_sup_inf_of_concaveOn (h := .snd ..) (fun a => f.val_lattice (frame g a)) concave b
      mem
  -- The intersection is `U[a 0] ∩ v⁻¹ P`, for `P = U[a 1] × U[a 2] × U[a 3]` and the diagonal map
  -- `v x = (x, x, x)`.
  let v : Matrix (Fin 3) Unit O := selectionMatrix O default
  let P (a : Fin 4 → _) := Sub.box (f.lattice ∘ frame g ∘ a ∘ .succ)
  have meet (a) : U[a 0] ⊓ U[a 1] ⊓ (U[a 2] ⊓ U[a 3]) = U[a 0].infComap v (P a) :=
    Sub.ext fun x => by simpa [v, P, Fin.forall_fin_succ] using! and_assoc
  -- By the modular law its log volume is the sum of the four shifts less that of `v U[a 0] + P`.
  let shifts : (Fin 4 → (Site →₀ ℝ) × ℝ) →ₗ[ℝ] ℝ := ∑ i, .snd .. ∘ₗ .proj i
  have modular (a) : val (U[a 0].infComap v (P a)) = shifts a - val (U[a 0].mapSup v (P a)) := by
    simpa [shifts, P, f.val_box, f.val_lattice, Fin.sum_univ_succ] using!
      eq_sub_of_add_eq' (val_mapSup_add_val_infComap U[a 0] v (P a))
  have convex : ConvexOn ℝ .univ fun a => val (U[a 0].mapSup v (P a)) := by
    simpa only [Sub.box_unit] using! f.convexOn_val_mapSup g v 0 .succ
  -- A linear function less a convex one is concave.
  simpa only [meet, modular] using! (shifts.concaveOn convex_univ).sub convex

end Frame

/-- If `f` gives the scalar `a` an order at least `e` (`HasOrderGE`), multiplication by `a` maps `o`
into `π ^ e o`: adding the image does not raise the log volume, which is strictly increasing. -/
theorem smul_mem_hom {a} {e : ℕ} (order : f.HasOrderGE a e) :
    a • 1 ∈ (f.placeModule.ball 0 Unit).hom (f.placeModule.ball e Unit) := by
  refine (Sub.mapSup_le_iff.1 (eq_of_le_of_val_le (Sub.right_le_mapSup ..) ?_).ge).1
  simpa [f.one, ← f.val_bordered, f.ball_eq_lattice, f.val_lattice] using! order.le

end Gaussian.ConvexLogVolume
