import New.Foundations.RankModule.Continuity

/-!
# Place modules: lattices over a valued field, axiomatically

**The folder** (*Basics* of the overview) gives the finite places of an Arakelov theory for modules
with a real dimension. Classically, over a valued field `K` with ring `o` and uniformiser `π`, a
subspace `V ⊆ K ^ ι` comes first and is measured by the lattice `V ∩ o ^ ι`. Here the lattices come
first, and a subspace is a compatible sequence of lattices modulo `π ^ n`. This is used twice. Step
3 (Gaussian model) knows only log volumes of lattices and gets its subspaces in this way; there `π`
is a formal variable, as in a ring of power series. Step 4 (adelic model) has a place module for
each prime, with `π` of order one at that prime, and matches its subspaces with such sequences. Read
`Basic`, `Ray`, `GenericFibre` (subspaces from lattices), `IntegralStructure`, `Reduction` (lattices
from subspaces), then `Pairing` (the main file).

**This file** gives the axioms. Keep in mind `O = ℤ`, `W = K = ℚ_p`, `o = ℤ_p`, `π = p` and the
lattices `S ⊆ K ^ ι` (`ι` finite), of *log volume* `val S = log_p [S : o ^ ι]`, the length relative
to `o ^ ι`.

A `PlaceModule` over a ring `O` has chosen submodules `P.Sub ι` of the powers of an
`O`-module `W`, again called lattices, and a base lattice `o ⊆ W`. The log volume is strictly
increasing and obeys `val (t S + T) + val (S ∩ t⁻¹ T) = val S + val T` for matrices `t` over `O`;
the distance is `val (S + T) - val (S ∩ T)`. The main tool is the *layer*, which recovers
`V ∩ o ^ ι` modulo `π ^ n` from a deeper approximation of `V`. Main results, for `Place.Ray`: layers
are respected by matrices (`isLax_layer`), compose (`layer_layer`) and have known log volumes
(`val_layer`).

In Lean `S.mapSup t T` is `t S + T`, `S.infComap t T` is `S ∩ t⁻¹ T`, `t ∈ S.hom T` says `t S ≤ T`,
`(P.twist s).app S` is `π ^ s S`, and `g.1.app S` is `g S` for a symmetry `g`.

## Glossary

* *place module* (`PlaceModule`): lattices with a log volume, a base lattice `o` and powers `π ^ s`.
* *twist* (`twist`): the homothety `S ↦ π ^ s S`.
* *ball* (`ball`): `B_φ = π ^ φ o ^ ι`; the integer `φ` is its *depth*. The lattice `S` *modulo*
  `π ^ φ` is `S + B_φ`.
* *layer* (`layer`): the points of a lattice that are divisible by `π ^ s`, divided by it and read
  modulo `π ^ n`.
* *number of conditions* (`Sub.conditions`): the length of `u X` modulo `D`.
* *lax* (`IsLax`): said of a map `f` on lattices such that `t S ≤ T` implies `t (f S) ≤ f T`.
-/

open Filter Topology Set ValuedModule MetricLattice

/-! ### Counting conditions -/

namespace ValuedModule.Sub

variable {R ι κ ρ : Type} [CommRing R] [Fintype ι] [Fintype κ] [Fintype ρ] {M : ValuedModule R}
  (X : M.Sub κ) (u : Matrix ρ κ R) (D : M.Sub ρ)

/-- The number of conditions that `u x ∈ D` imposes on the points `x` of `X`: the length of `u X`
modulo `D`. Example: `a x ≡ 0` modulo `p ^ d` imposes `d - min (ord a) d` conditions on `ℤ_p`. -/
noncomputable def conditions : ℝ := val (X.mapSup u D) - val D

/-- The number of conditions is the length of `X` modulo the solutions, by the modular law. -/
theorem conditions_eq : X.conditions u D = val X - val (X.infComap u D) := by
  rw [conditions, sub_eq_sub_iff_add_eq_add, val_mapSup_add_val_infComap]

/-- The solutions of two systems are the solutions of the second among those of the first. -/
theorem infComap_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.infComap (p.fromRows u) (E.directSum D) = (X.infComap p E).infComap u D := by
  simp [Sub.ext_iff, Matrix.onTuples_fromRows, and_assoc]

/-- **Chain rule.** Two systems may be imposed in turn, the second on the solutions of the first. -/
theorem conditions_fromRows (p : Matrix ι κ R) (E : M.Sub ι) :
    X.conditions (p.fromRows u) (E.directSum D) =
      X.conditions p E + (X.infComap p E).conditions u D := by
  simp only [conditions_eq, infComap_fromRows, sub_add_sub_cancel]

variable {X u D}

/-- If `u B ≤ D`, then `u (t Y + B) + D = u t Y + D`. -/
theorem mapSup_mapSup {B} (maps : u ∈ B.hom D) (Y : M.Sub ι) (t) :
    (Y.mapSup t B).mapSup u D = Y.mapSup (u * t) D := by
  -- The two sides lie in the same subspaces.
  refine eq_of_forall_ge_iff fun _ => ?_
  simp only [mapSup_le_iff]
  exact and_congr_left fun le => M.mem_mapSup.trans (and_iff_left (hom_mono le_rfl le maps))

/-- The number of conditions grows with `X`, and by no more than `X`. -/
theorem conditions_sub_mem_Icc {X'} (le : X ≤ X') :
    X'.conditions u D - X.conditions u D ∈ Icc 0 (val X' - val X) := by
  have images : val (X.mapSup u D) ≤ val (X'.mapSup u D) := val_mono (mapSup_mono le le_rfl)
  have solutions : val (X.infComap u D) ≤ val (X'.infComap u D) :=
    val_mono (infComap_mono le le_rfl)
  exact ⟨by simpa [conditions], by linarith [X.conditions_eq u D, X'.conditions_eq u D]⟩

end ValuedModule.Sub

/-- A place module over `O` imitates the lattices in the powers of a valued field with valuation
ring `o` and uniformiser `π`. It is a complete valued module (chosen submodules of the powers of a
module, with a strictly increasing modular function `val`) whose submodules are called lattices and
whose `val` is called the log volume, with a base lattice `o` and the powers `π ^ s`, `s ∈ ℤ`. The
log volume is a real length, in the unit in which `o / π o` has length one; the factor `log N𝔭`
enters in step 4. The valuation need not be discrete: a valuation ring `V` of `ℚ̄` above `p`, with
`π = p` and `V / a V` of the length `ord_p a`, is the picture in step 4 for the ground field `ℚ`. -/
structure PlaceModule (O : Type) [CommRing O] extends ValuedModule O where
  /-- Cauchy sequences of lattices converge, for the distance `val (S + T) - val (S ∩ T)`. -/
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  /-- The base lattice `o` in the first power (`ι = Unit`), which plays the valuation ring. -/
  base : toValuedModule.Sub Unit
  /-- The powers `π ^ s` of the uniformiser. No element `π` is given: `twist s` is the map
  `S ↦ π ^ s S` of valued modules, with `π ^ 0 = 1` and `π ^ (s + t) = π ^ s π ^ t` (`AddChar`). -/
  twist : AddChar ℤ (toValuedModule.Hom toValuedModule)
  /-- The lattice `π o` lies in `o`. -/
  twist_base_le : (twist 1).app base ≤ base
  /-- The lattice `(π ^ s o) ^ ι` has the log volume `-s |ι|`. -/
  val_base_pow : ∀ (s : ℤ) ι [Fintype ι],
    val (((twist s).app base).pow ι) = -(s * Fintype.card ι)

attribute [instance] PlaceModule.completeSpace

namespace PlaceModule

variable {O : Type} [CommRing O] (P : PlaceModule O) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The ball `B_φ = (π ^ φ o) ^ ι = π ^ φ o ^ ι` of depth `φ`, which imitates the ball of radius
`|π| ^ φ` for the sup norm. A lattice `S` is read modulo `π ^ φ` as `S + B_φ`. -/
noncomputable def ball (φ : ℤ) (ι : Type) [Fintype ι] : P.Sub ι := ((P.twist φ).app P.base).pow ι

variable {P} {φ : ℤ}

/-! ### Twists -/

/-- `π ^ (s + t) S = π ^ s (π ^ t S)`. -/
theorem twist_add (s t : ℤ) (S : P.Sub ι) :
    (P.twist (s + t)).app S = (P.twist s).app ((P.twist t).app S) := by
  rw [AddChar.map_add_eq_mul, Hom.mul_app]

/-- The ball `π ^ φ o ^ ι` has log volume `-φ |ι|`. -/
theorem val_ball (φ : ℤ) : val (P.ball φ ι) = -(φ * Fintype.card ι) := P.val_base_pow φ ι

/-- `π ^ s B_φ = B_(s + φ)`. -/
theorem twist_ball (s φ : ℤ) : (P.twist s).app (P.ball φ ι) = P.ball (s + φ) ι := by
  rw [ball, Reduction.app_pow, ← twist_add, ball]

/-- Multiplication by `π ^ s` lowers the log volume by `s` for each coordinate, as it does for
`o ^ ι`. -/
theorem val_twist (s : ℤ) (S : P.Sub ι) : val ((P.twist s).app S) = val S - s * Fintype.card ι := by
  have shift : val ((P.twist s).app S) - val (P.ball s ι) = val S - val (P.ball 0 ι) := by
    simpa [twist_ball] using (P.twist s).val_sub S (P.ball 0 ι)
  simpa [val_ball, eq_sub_iff_add_eq] using shift

/-! ### Balls -/

/-- Deeper balls are smaller: apply `π ^ φ` to `π o ≤ o`. -/
theorem ball_antitone : Antitone fun φ => P.ball φ ι := antitone_int_of_succ_le fun φ => by
  rw [ball, twist_add]
  exact Sub.box_mono fun _ => (P.twist φ).isLax.monotone P.twist_base_le

/-- A ball is the product of the balls of the same depth in arity one. -/
theorem ball_eq_box (φ : ℤ) : P.ball φ ι = Sub.box fun _ => P.ball φ Unit := by
  rw [ball, ball, Sub.pow_unit]

/-- The ball `π ^ n o ^ ι` lies in `∏ π ^ dᵢ o` if all `dᵢ ≤ n`. -/
theorem ball_le_box {n : ℕ} {d : ι → ℕ} (le : ∀ i, d i ≤ n) :
    P.ball n ι ≤ .box fun i => P.ball (d i) Unit :=
  (ball_eq_box _).trans_le (Sub.box_mono fun i => ball_antitone (Nat.cast_le.2 (le i)))

/-- A matrix over `O` maps the ball of depth `φ` into the ball of depth `φ`. So it maps smaller
lattices into larger ones. -/
theorem mem_hom_of_le_ball {X Y} (hX : X ≤ P.ball φ ι) (hY : P.ball φ κ ≤ Y) (g : Matrix κ ι O) :
    g ∈ X.hom Y :=
  Sub.hom_mono hX hY (Sub.mem_pow_hom_pow g _)

/-- If `T` contains the ball `B_φ`, then `g (S + B_φ) + T = g S + T`. -/
theorem sup_ball_mapSup (S : P.Sub ι) (g : Matrix κ ι O) {T : P.Sub κ} (le : P.ball φ κ ≤ T) :
    (S ⊔ P.ball φ ι).mapSup g T = S.mapSup g T := by
  classical simpa using Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl le g) S 1

/-- Cutting by balls of one depth commutes with preimages:
`(B_φ ∩ X) ∩ g⁻¹ (B_φ ∩ Y) = B_φ ∩ (X ∩ g⁻¹ Y)`. -/
theorem ball_inf_infComap (X : P.Sub ι) (g : Matrix κ ι O) (Y : P.Sub κ) (φ : ℤ) :
    (P.ball φ ι ⊓ X).infComap g (P.ball φ κ ⊓ Y) = P.ball φ ι ⊓ X.infComap g Y := by
  simp +contextual [Sub.ext_iff, iff_def, Sub.mem_hom.1 (mem_hom_of_le_ball le_rfl le_rfl g)]

/-- If `X` and `Y` contain the balls of depth `φ`, so does `X ∩ t⁻¹ Y`. -/
theorem ball_le_infComap (t : Matrix κ ι O) {X Y} (hX : P.ball φ ι ≤ X) (hY : P.ball φ κ ≤ Y) :
    P.ball φ ι ≤ X.infComap t Y :=
  Sub.le_infComap_iff.2 ⟨hX, mem_hom_of_le_ball le_rfl hY t⟩

/-- The points of `X` that are divisible by `π ^ s`, divided by it, have the log volume
`val X - val (X + B_s)`, by the modular law. -/
theorem val_ball_inf_twist (X : P.Sub ι) (s : ℤ) :
    val (P.ball 0 ι ⊓ (P.twist (-s)).app X) = val X - val (X ⊔ P.ball s ι) := by
  have meet : P.ball 0 ι ⊓ (P.twist (-s)).app X = (P.twist (-s)).app (X ⊓ P.ball s ι) := by
    rw [Hom.app_inf, twist_ball, neg_add_cancel, inf_comm]
  have modular := val_sup_add_val_inf X (P.ball s ι)
  rw [val_ball] at modular
  rw [meet, val_twist, Int.cast_neg]
  linarith

/-! ### Layers -/

section Layer

variable (s n : ℕ) (X : P.Sub ι)

/-- The layer `(π ^ (-s) X ∩ o ^ ι) + B_n` of a lattice `X` between the depths `s` and `s + n`, of
*thickness* `n`: the points of `X` that are divisible by `π ^ s`, divided by it and read modulo
`π ^ n`. In base `π` it takes the points whose first `s` digits vanish and moves the next `n` digits
to the front, so it lies between `B_n` and `B_0`. For `X = π ^ a o` it is `π ^ e o` with
`e = min (max (a - s) 0) n`.

Layers saturate. The lattice `X = o (π, π) + π³ o²` approximates the line `V = K (1, 1)`, but
through a vector that is not primitive. Its layer for `s = 1`, `n = 2` is `o (1, 1) + π² o²`, which
is `(V ∩ o²) + B_2`. -/
noncomputable def layer : P.Sub ι := P.ball 0 ι ⊓ (P.twist (-s)).app X ⊔ P.ball n ι

/-- One may reduce modulo `π ^ (s + n)` first and divide by `π ^ s` afterwards (modular law). -/
theorem layer_eq : layer s n X = P.ball 0 ι ⊓ (P.twist (-s)).app (X ⊔ P.ball (s + n : ℕ) ι) := by
  simp [layer, Hom.app_sup, twist_ball, inf_sup_assoc_of_le _ (ball_antitone n.cast_nonneg)]

/-- The layer of the ball `B_φ` is the ball of depth `φ - s`, moved into `[0, n]`. -/
theorem layer_ball (φ : ℤ) : layer s n (P.ball φ ι) = P.ball (min (max 0 (-s + φ)) n) ι := by
  simp [layer, twist_ball, ← ball_antitone.map_inf, ← ball_antitone.map_sup]

/-- A layer of thickness `n` lies between `B_n` and `B_0`. -/
theorem layer_mem_Icc : layer s n X ∈ Icc (P.ball n ι) (P.ball 0 ι) :=
  ⟨le_sup_right, (layer_eq ..).trans_le inf_le_left⟩

/-- **Layers are respected by matrices.** A matrix over `O` that maps one lattice into another does
the same to their layers (`IsLax`). The identity map of `O` says that the matrix acts with the same
entries before and after taking layers. -/
theorem isLax_layer : IsLax (.id O) (layer (P := P) s n) := .of_le_infComap fun X t Y => by
  rw [layer, Hom.app_infComap, ← ball_inf_infComap]
  exact sup_le (Sub.infComap_mono le_sup_left le_sup_left)
    (ball_le_infComap _ le_sup_right le_sup_right)

@[fun_prop] theorem continuous_layer : Continuous (layer s n : P.Sub ι → _) :=
  (continuous_const.inf (P.twist _).continuous_app).sup continuous_const

/-- **Log volume of a layer.** The layer between the depths `s` and `s + n` has the log volume
`val (X + B_(s + n)) - val (X + B_s)`. -/
theorem val_layer : val (layer s n X) = val (X ⊔ P.ball (s + n : ℕ) ι) - val (X ⊔ P.ball s ι) := by
  rw [layer_eq, val_ball_inf_twist, sup_assoc, sup_of_le_right (ball_antitone (by simp))]

variable {X} in
/-- The log volumes of the layers of thickness one add up to that of a lattice between `B_n` and
`B_0`: the sum telescopes. -/
theorem sum_val_layer (mem : X ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∑ j ∈ .range n, val (layer j 1 X) = val X := by
  simp only [val_layer, Finset.sum_range_sub fun j : ℕ => val (X ⊔ P.ball j ι)]
  simp [sup_of_le_left mem.1, sup_of_le_right mem.2, val_ball]

variable {s n} in
/-- **A layer of a layer is a layer.** Dropping `k` digits and then `s` digits drops `k + s`, if the
first layer has a thickness `m ≥ s + n`. -/
theorem layer_layer {m} (le : s + n ≤ m) (k : ℕ) : layer s n (layer k m X) = layer (k + s) n X :=
  calc _ = P.ball 0 ι ⊓ (P.twist (-s)).app (layer k (s + n) X) := by
        rw [layer_eq, layer, sup_assoc, sup_of_le_right (ball_antitone (by omega)), layer]
    _ = P.ball 0 ι ⊓ P.ball (-s) ι ⊓
          (P.twist (-(k + s : ℕ))).app (X ⊔ P.ball (k + s + n : ℕ) ι) := by
        simp [layer_eq, Hom.app_inf, twist_ball, ← twist_add, inf_assoc, add_assoc]
    _ = _ := by rw [inf_of_le_left (ball_antitone (by simp)), layer_eq]

end Layer

/-! ### Symmetries -/

variable (P) in
/-- The symmetries of a place module: the maps of the underlying valued module to itself that fix
`o` and commute with the powers of `π`. They imitate the isometric automorphisms of a valued
field. -/
def symmetries : Submonoid (P.toValuedModule.Hom P.toValuedModule) where
  carrier := {g | g.app P.base = P.base ∧ ∀ s, Commute g (P.twist s)}
  one_mem' := ⟨rfl, fun _ => .one_left _⟩
  mul_mem' hg hg' := ⟨by rw [Hom.mul_app, hg'.1, hg.1], fun s => (hg.2 s).mul_left (hg'.2 s)⟩

variable (g : P.symmetries)

/-- `g (π ^ s S) = π ^ s (g S)`. -/
theorem app_twist (s : ℤ) (S : P.Sub ι) :
    g.1.app ((P.twist s).app S) = (P.twist s).app (g.1.app S) :=
  have ⟨_, commutes⟩ := g.2
  congr($(commutes s).app S)

/-- A symmetry of a place module fixes the balls. -/
theorem app_ball (φ : ℤ) : g.1.app (P.ball φ ι) = P.ball φ ι := by
  have ⟨fixes, _⟩ := g.2
  rw [ball, Reduction.app_pow, app_twist, fixes]

/-- A symmetry of a place module commutes with layers. -/
theorem app_layer (s n : ℕ) (S : P.Sub ι) : g.1.app (layer s n S) = layer s n (g.1.app S) := by
  simp only [layer, Hom.app_sup, Hom.app_inf, app_ball, app_twist]

/-- A symmetry of a place module preserves log volumes, as it fixes `o ^ ι`. -/
theorem val_app (S : P.Sub ι) : val (g.1.app S) = val S := by
  simpa [app_ball] using g.1.val_sub S (P.ball 0 ι)

end PlaceModule

