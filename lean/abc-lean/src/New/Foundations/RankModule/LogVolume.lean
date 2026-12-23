import Lib.LinearAlgebra.Rank.Sylvester
import New.Foundations.RankModule.Completion

/-!
# Log volumes of labelled matrices come from lattices

This is the main file of the folder and the part of the overview's Basics that step 3 (Gaussian
model) starts from: a real function on matrices that behaves like the log volume of a sum of
lattices is the log volume of such a sum. Let `R` be a commutative ring and `T` a preordered set of
labels. Picture lattices `U a` that grow with `a`, like `p ^ (-a) ℤ_p`, and let `vol v a` be the log
volume (minus the logarithm of the covolume) of `∑ i, v i • U (a i)`, for a surjective matrix with
columns `v i` labelled `a i`. A *log volume* of matrices is any `vol` with three laws of this
example (`LogVolume`, in the third section).

Main result (`LogVolume.val_mapSup_box`, in the last section): a complete `ValuedModule` has
subspaces `U a` (`lattice`) such that `v (∏ U aᵢ) + ∏ U bⱼ` has the value `vol [v | 1]`. Symmetries
of `vol` act on it (`exists_action`). Idea: a formula (`PPFormula`) is a pair of matrices `k`, `p`
with `[k; p]`, `k` stacked on `p`, surjective. It names the lattice `{p x : k x = 0, xⱼ ∈ U aⱼ}`,
whose log volume should be `vol [k; p] - vol k`. This log volume is monotone and modular
(`logVolume_mapSup_add_logVolume_infComap`), so formulas form a `Premodule`; complete it. Thus the
log volume is `vol` for matrices, `PPFormula.logVolume` for formulas and `val` for subspaces.
`New.Model.Gaussian.LogVolume.Realization` applies this.
-/

open Matrix MetricLattice

variable {R T : Type} [CommRing R] {ι κ μ : Type}

/-! ### Matrices -/

/-- A block upper triangular matrix with surjective diagonal blocks is surjective. -/
theorem Matrix.mulVec_surjective_fromBlocks_zero₂₁ {κ' ι'} [Fintype ι] [Fintype ι']
    {v : Matrix κ ι R} {u}
    {v' : Matrix κ' ι' R} (h : v.mulVec.Surjective) (h' : v'.mulVec.Surjective) :
    (fromBlocks v u 0 v').mulVec.Surjective := by
  refine Sum.forall_fun_iff_forall_elim.2 fun y y' => ?_
  obtain ⟨x', rfl⟩ := h' y'
  obtain ⟨x, eq⟩ := h (y - u *ᵥ x')
  exact ⟨Sum.elim x x', by simp [fromBlocks_mulVec, eq]⟩

/-- A surjective matrix stays surjective under a change of rings. -/
theorem Matrix.mulVec_surjective_map {R' : Type} [CommRing R'] (τ : R →+* R') [Fintype ι]
    [Fintype κ] {v : Matrix κ ι R} (onto : v.mulVec.Surjective) : (v.map τ).mulVec.Surjective := by
  classical
  simp only [mulVec_surjective_iff_exists_right_inverse] at *
  exact onto.imp' (·.map τ) fun _ eq => by simp [← Matrix.map_mul, eq]

attribute [-simp] mulVec_mulVec
attribute [local simp ←] mulVec_mulVec
attribute [local simp] fromBlocks_mulVec Sum.elim_eq_zero_iff

/-!
### Formulas and their maps

A formula `w` has bound variables `w.Var` with labels `w.label`, equations `k = w.eqn`, an output
matrix `p = w.out`, and `w.rows = [k; p]`. For `w' = (k', p')` the formula `w.mapSup t w'` for
`t A + B` has the equations `diag(k, k')` and the output `(t p, p')`. The formula `w.infComap t w'`
for `A ∩ t⁻¹ B` has all these rows as equations and the output `(p, 0)`. A matrix `θ` *respects the
labels* `a` of its columns and `b` of its rows (`θ.RespectsLabels a b`) if `θ j i ≠ 0` implies
`a i ≤ b j`; it then maps `∏ U (a i)` into `∏ U (b j)`.
-/

namespace ValuedModule

namespace PPFormula

variable {w : PPFormula R T ι} {w' : PPFormula R T κ} {w'' : PPFormula R T μ}

variable [Fintype ι] [Preorder T] [Fintype κ]

/-- The matrices `t` from `w` to `w'` that come from a substitution `x' = θ x` of the bound
variables: `θ` respects the labels and takes each solution over `R` of the equations of `w`, with
output `y`, to a solution for `w'` with output `t y`. It imitates the module of the `t` that map the
lattice named by `w` into the one named by `w'`. -/
def hom (w : PPFormula R T ι) (w' : PPFormula R T κ) : Submodule R (Matrix κ ι R) where
  carrier := {t | ∃ θ : Matrix w'.Var w.Var R, θ.RespectsLabels w.label w'.label ∧
    ∀ x, w.eqn *ᵥ x = 0 → w'.eqn *ᵥ θ *ᵥ x = 0 ∧ w'.out *ᵥ θ *ᵥ x = t *ᵥ w.out *ᵥ x}
  zero_mem' := ⟨0, by simp [RespectsLabels]⟩
  add_mem' := fun ⟨θ, hθ, h⟩ ⟨θ', hθ', h'⟩ =>
    ⟨θ + θ', by grind [RespectsLabels, Matrix.add_apply],
      by simp +contextual [add_mulVec, mulVec_add, h, h']⟩
  smul_mem' c _ := fun ⟨θ, hθ, h⟩ => ⟨c • θ, fun k i ne => hθ k i (right_ne_zero_of_mul ne),
    by simp +contextual [smul_mulVec, mulVec_smul, h]⟩

/-- If `t` comes from a substitution from `w` to `w'` and `s` from one from `w'` to `w''`, then
`s t` comes from one from `w` to `w''`. -/
theorem mul_mem_hom {s : Matrix μ κ R} {t} : s ∈ w'.hom w'' → t ∈ w.hom w' → s * t ∈ w.hom w'' := by
  intro ⟨θ', hθ', h'⟩ ⟨θ, hθ, h⟩
  exact ⟨θ' * θ, hθ'.mul hθ, by simp +contextual [*]⟩

/-- The universal property of `t A + B` for formulas, where a matrix maps one formula to another if
it lies in `PPFormula.hom`: `s` maps `w.mapSup t w'` to `w''` iff `s t` maps `w` to `w''` and `s`
maps `w'` to `w''`. -/
theorem mem_mapSup_hom {s : Matrix μ κ R} {t} :
    s ∈ (w.mapSup t w').hom w'' ↔ s * t ∈ w.hom w'' ∧ s ∈ w'.hom w'' := by
  -- A substitution `(θ θ')` has a block of columns for each summand. The solutions for the sum are
  -- the pairs `(x, x')` of solutions, with the output `t p x + p' x'`.
  constructor
  · intro ⟨Θ, hΘ, solves⟩
    obtain ⟨θ, θ', rfl⟩ : ∃ θ θ', fromCols θ θ' = Θ := ⟨_, _, fromCols_toCols Θ⟩
    -- On the pairs `(x, 0)` the equations say that `θ` serves `s t`, on `(0, x')` that `θ'`
    -- serves `s`.
    exact ⟨⟨θ, (hΘ · <| .inl ·), fun x => by simpa using solves (Sum.elim x 0)⟩,
      ⟨θ', (hΘ · <| .inr ·), fun x' => by simpa using solves (Sum.elim 0 x')⟩⟩
  · intro ⟨⟨θ, hθ, left⟩, ⟨θ', hθ', right⟩⟩
    refine ⟨fromCols θ θ', fun j => Sum.rec (hθ j) (hθ' j), ?_⟩
    suffices ∀ x x', w.eqn *ᵥ x = 0 → w'.eqn *ᵥ x' = 0 → w''.eqn *ᵥ (θ *ᵥ x + θ' *ᵥ x') = 0 ∧
        w''.out *ᵥ (θ *ᵥ x + θ' *ᵥ x') = s *ᵥ (t *ᵥ w.out *ᵥ x + w'.out *ᵥ x') by
      simpa [Sum.forall_fun_iff_forall_elim]
    -- Add the equations for `x` and `x'`.
    simp +contextual [mulVec_add, left, right]

/-- The universal property of `A ∩ t⁻¹ B` for formulas: `s` maps `w''` to `w.infComap t w'` iff `s`
maps `w''` to `w` and `t s` maps `w''` to `w'`. -/
theorem mem_hom_infComap [Fintype μ] {s : Matrix ι μ R} {t} :
    s ∈ w''.hom (w.infComap t w') ↔ s ∈ w''.hom w ∧ t * s ∈ w''.hom w' := by
  -- The preimage has the variables `y`, `y'` of `w`, `w'`. It asks for `k y = 0`, `k' y' = 0` and
  -- `p' y' = -t p y`, and its output is `p y`.
  classical
  constructor
  · -- Compose with the projections to `y` and to `y'`, which give the maps `1` and `-t`.
    have left : 1 ∈ (w.infComap t w').hom w :=
      ⟨fromCols 1 0, by simp +contextual [RespectsLabels, Matrix.one_apply], by simp +contextual⟩
    have right : -t ∈ (w.infComap t w').hom w' :=
      ⟨fromCols 0 1, by simp +contextual [RespectsLabels, Matrix.one_apply],
        by simp +contextual [neg_mulVec, add_eq_zero_iff_eq_neg']⟩
    exact fun hs => ⟨by simpa using mul_mem_hom left hs, by simpa using mul_mem_hom right hs⟩
  · -- Stack the substitution for `s` on the one for `-t s`.
    intro ⟨⟨θ, hθ, left⟩, hts⟩
    obtain ⟨θ', hθ', right⟩ : -(t * s) ∈ w''.hom w' := neg_mem hts
    exact ⟨fromRows θ θ', Sum.rec hθ hθ', by simp +contextual [neg_mulVec, left, right]⟩

end PPFormula

open PPFormula

/-! ### Volumes and the premodule of formulas -/

variable [Preorder T]

variable (R T) in
/-- A log volume is a real function of matrices over `R` with a label in `T` on each column that
obeys three rules. On surjective matrices they imitate those of the log volume (minus the logarithm
of the covolume) of the lattice `∑ i, v i • U (a i)`, for columns `v i` and lattices `U a` that
increase with the label `a`. Example: for `R = ℤ_p`, integer labels, `U a = p ^ (-a) ℤ_p` and
`log p` as unit, the row `(1 p)` with labels `a`, `b` has the volume `max a (b - 1)`. -/
structure LogVolume where
  /-- The volume of a finite matrix with labelled columns. -/
  vol : ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ
  /-- The volume of `l v θ` is at most that of `v`, if both are surjective with the same number of
  rows and `θ` respects the labels: `θ i i' ≠ 0` implies `a' i' ≤ a i`. In the example `l` is
  invertible, so keeps log volumes, and `θ` maps `∏ U (a' i')` into `∏ U (a i)`. -/
  mul_mul_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] (l : Matrix κ' κ R)
    {v : Matrix κ ι R} (θ : Matrix ι ι' R) {a a'}, θ.RespectsLabels a' a →
    Fintype.card κ' = Fintype.card κ → v.mulVec.Surjective → (l * v * θ).mulVec.Surjective →
    vol (l * v * θ) a' ≤ vol v a
  /-- The volume of a block upper triangular matrix with surjective diagonal blocks is at least the
  sum of the volumes of these blocks. In the example the image lattice projects onto the image of
  the second block, with a kernel that contains the image of the first and may be larger. -/
  add_le : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R} u
    {v' : Matrix κ' ι' R} a a', v.mulVec.Surjective → v'.mulVec.Surjective →
    vol v a + vol v' a' ≤ vol (fromBlocks v u 0 v') (Sum.elim a a')
  /-- The volume of a block diagonal matrix is the sum of the volumes of its blocks. -/
  fromBlocks_eq : ∀ {κ ι κ' ι'} [Fintype κ] [Fintype ι] [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} a a', vol (fromBlocks v 0 0 v') (Sum.elim a a') = vol v a + vol v' a'

/-- A log volume is applied as its function `vol` of a matrix and the labels of its columns. -/
instance : CoeFun (LogVolume R T) fun _ =>
    ∀ ⦃κ ι : Type⦄ [Fintype κ] [Fintype ι], Matrix κ ι R → (ι → T) → ℝ := ⟨LogVolume.vol⟩

/-- The number `vol [k; p] - vol k`, for a formula with equations `k = w.eqn` and output matrix
`p = w.out`, where `[k; p] = w.rows` is `k` stacked on `p`. It imitates the log volume (minus the
logarithm of the covolume) of a lattice. Let `X = ∏ j, U (a j)` be the product of the lattices named
by the labels, and let `vol v` be the log volume of the image `v X`. The projection `[k; p] X → k X`
has kernel `p (X ∩ ker k)`, the lattice that the formula names, and log volumes add in exact
sequences. So the difference is the log volume of `p (X ∩ ker k)`. -/
def PPFormula.logVolume (vol : LogVolume R T) [Fintype ι] (w : PPFormula R T ι) : ℝ :=
  vol w.rows w.label - vol w.eqn w.label

namespace LogVolume

variable [Fintype ι] [Fintype κ] (vol : LogVolume R T)

/-- Let `θ` respect the labels. If `v θ` and `v'` are surjective with the same number of rows and
`v'` vanishes on the kernel of `v θ`, the volume of `v'` is at most that of `v`. -/
theorem vol_le_of_ker_mul_le_ker {κ' ι'} [Fintype κ'] [Fintype ι'] {v : Matrix κ ι R}
    {v' : Matrix κ' ι' R} (θ : Matrix ι ι' R) {a a'} (respects : θ.RespectsLabels a' a)
    (hv : (v * θ).mulVec.Surjective) (hv' : v'.mulVec.Surjective)
    (ker : ∀ x, v *ᵥ θ *ᵥ x = 0 → v' *ᵥ x = 0)
    (card : Fintype.card κ' = Fintype.card κ := by simp; ring) :
    vol v' a' ≤ vol v a := by
  -- Let `u` be a right inverse of `v θ`. Then `v θ` vanishes at `u v θ x - x`, hence so does `v'`;
  -- so `v'` comes from `v θ` by the row operation `v' u`.
  classical
  obtain ⟨u, hu⟩ := mulVec_surjective_iff_exists_right_inverse.1 hv
  have factor : v' * u * v * θ = v' := ext_iff_mulVec.2 fun x => by
    have inverse (y) : v *ᵥ θ *ᵥ u *ᵥ y = y := by simpa using congr($hu *ᵥ y)
    simpa [mulVec_sub, sub_eq_zero, inverse] using ker (u *ᵥ v *ᵥ θ *ᵥ x - x)
  have onto : v.mulVec.Surjective := fun y => (hv y).imp' θ.mulVec (by simp)
  simpa only [factor] using vol.mul_mul_le (v' * u) θ respects card onto (by rwa [factor])

/-- Surjective matrices with the same labels, kernel and number of rows have the same volume. -/
theorem eq_of_ker {κ'} [Fintype κ'] {v : Matrix κ ι R} {v' : Matrix κ' ι R} (a)
    (hv : v.mulVec.Surjective) (hv' : v'.mulVec.Surjective) (ker : ∀ x, v *ᵥ x = 0 ↔ v' *ᵥ x = 0)
    (card : Fintype.card κ = Fintype.card κ' := by simp; ring) : vol v a = vol v' a := by
  classical
  exact (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv (by simp [ker]) card).antisymm
    (vol.vol_le_of_ker_mul_le_ker 1 .one (by simpa) hv' (by simp [ker]) card.symm)

/-- A matrix without rows has the volume zero. -/
theorem of_isEmpty {_ : Fintype μ} [IsEmpty μ] (v : Matrix μ ι R) (a) : vol v a = 0 := by
  -- All such matrices have the same volume, and it is additive.
  have same : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a := by
    -- Compare both ways by `θ = 0`. Without rows, all maps are onto and vanish on all vectors.
    apply le_antisymm <;> exact vol.vol_le_of_ker_mul_le_ker (θ := 0)
      (respects := by simp [RespectsLabels]) (Function.surjective_to_subsingleton _)
      (Function.surjective_to_subsingleton _) (ker := by simp [funext_iff]) (card := by simp)
  have double : vol (fromBlocks v 0 0 v) (Sum.elim a a) = vol v a + vol v a := vol.fromBlocks_eq a a
  linarith

/-- The log volume of a formula without equations is the volume of its output matrix. -/
theorem logVolume_of_isEmpty (w : PPFormula R T ι) [IsEmpty w.Eqn] :
    w.logVolume vol = vol w.out w.label := by
  rw [logVolume, vol.of_isEmpty w.eqn, sub_zero]
  exact vol.eq_of_ker _ w.onto (Sum.inr_injective.surjective_comp_right.comp w.onto)
    (by simp [funext_iff]) (by simp)

/-- **The log volume is monotone.** If the identity matrix maps the formula `w` to the formula `w'`,
the log volume of `w` is at most that of `w'`. -/
theorem logVolume_le_logVolume_of_one_mem_hom [DecidableEq ι] {w w' : PPFormula R T ι}
    (le : 1 ∈ w.hom w') : w.logVolume vol ≤ w'.logVolume vol := by
  -- Let `k`, `k'` be the equations and `p`, `p'` the outputs. The block triangular matrix
  -- `[[k, 0], [p, p'], [0, k']]` comes from `diag(k, [k'; p'])` by adding the columns of `w'`,
  -- combined by the substitution `θ`, to those of `w`, and by row operations.
  classical
  obtain ⟨θ, hθ, solves⟩ := le
  let labels := Sum.elim w.label w'.label
  let triangular := fromBlocks w.rows (fromRows 0 w'.out) 0 w'.eqn
  let diagonal := fromBlocks w.eqn 0 0 w'.rows
  let Q : Matrix (w.Var ⊕ w'.Var) (w.Var ⊕ w'.Var) R := fromBlocks 1 0 θ 1
  have respects : Q.RespectsLabels labels labels := by
    simpa +contextual [Q, labels, RespectsLabels, Matrix.one_apply] using hθ
  have onto : (diagonal * Q).mulVec.Surjective := by
    simpa only [Function.comp_def, mulVec_mulVec] using
      (mulVec_surjective_fromBlocks_zero₂₁ surjective_eqn w'.onto).comp
        (mulVec_surjective_iff_isUnit.2 (by simp [Q] : IsUnit Q))
  -- If `k x = 0`, then `k' θ x = 0` and `p' θ x = p x`. So if `[k'; p']` vanishes at `θ x + x'`,
  -- then `k' x' = 0` and `p x + p' x' = 0`.
  have ker : ∀ x, diagonal *ᵥ Q *ᵥ x = 0 → triangular *ᵥ x = 0 := by
    simp +contextual [diagonal, Q, triangular, mulVec_add, solves, ← Sum.elim_add_add]
  refine sub_le_sub_iff.2 ?_
  calc vol w.rows w.label + vol w'.eqn w'.label ≤ vol triangular labels :=
        vol.add_le _ _ _ w.onto surjective_eqn
    _ ≤ vol diagonal labels := vol.vol_le_of_ker_mul_le_ker Q respects onto
      (mulVec_surjective_fromBlocks_zero₂₁ w.onto surjective_eqn) ker
    _ = vol w'.rows w'.label + vol w.eqn w.label := (vol.fromBlocks_eq ..).trans (add_comm ..)

/-- **The modular law.** The log volumes of the formulas for `t A + B` and `A ∩ t⁻¹ B` add up to the
sum of the log volumes of the formulas `w = (k, p)`, `w' = (k', p')` for `A`, `B`. The first has
equations `diag(k, k')` and output `(t p, p')`. The second has all these rows as equations and
output `(p, 0)`; together its rows have the kernel of `diag([k; p], [k'; p'])`. -/
theorem logVolume_mapSup_add_logVolume_infComap (w : PPFormula R T ι) (t : Matrix κ ι R)
    (w' : PPFormula R T κ) : (w.mapSup t w').logVolume vol + (w.infComap t w').logVolume vol =
      w.logVolume vol + w'.logVolume vol := by
  -- The rows of the relative image are the equations of the relative preimage, so the volumes
  -- telescope.
  have same_rows (a) : vol (w.infComap t w').rows a = vol (fromBlocks w.rows 0 0 w'.rows) a :=
    vol.eq_of_ker a (onto _) (mulVec_surjective_fromBlocks_zero₂₁ w.onto w'.onto)
      (by simp +contextual [fromCols_mulVec, and_comm, iff_def])
  simp only [logVolume, same_rows, vol.fromBlocks_eq]
  ring

variable [Nonempty T]

/-- **The premodule of a log volume.** A `Premodule` is a system of formal submodules of the powers
of a module not yet constructed: it has operations `t A + B` and `A ∩ t⁻¹ B`, a relation "`t` maps
`A` into `B`", and a monotone real `val` that satisfies the modular law. Here the objects are the
formulas, `t` maps one into another if it comes from a substitution of variables (`PPFormula.hom`),
and `val` is the log volume. -/
abbrev premodule : Premodule R where
  Obj ι _ := PPFormula R T ι
  hom := hom
  mapSup w t w' := w.mapSup t w'
  infComap w t w' := w.infComap t w'
  val := logVolume vol
  nonempty ι _ := by classical exact ⟨box (Classical.arbitrary _)⟩
  one_mem _ := by classical exact ⟨1, .one fun _ => le_rfl, by simp⟩
  mul_mem := mul_mem_hom
  mem_mapSup := mem_mapSup_hom
  mem_infComap := mem_hom_infComap
  val_mono := vol.logVolume_le_logVolume_of_one_mem_hom
  modular := vol.logVolume_mapSup_add_logVolume_infComap

/-! ### Lattices for a log volume -/

open Premodule (toSub mem_toSub_hom toSub_mapSup toSub_infComap val_toSub)

/- Below, `φ w` is the subspace of the completion that the formula `w` names. -/
local notation "φ" => toSub (premodule vol)

/-- The subspace `U a` that plays the lattice with the label `a`, in the completion of the formulas:
the image of the formula with one variable, labelled `a`, no equation and the output matrix `1`. -/
noncomputable def lattice (a : T) : vol.premodule.completion.Sub Unit := φ (box fun _ => a)

/-- A matrix that respects the labels is a substitution, so it maps boxes into boxes. -/
theorem mem_toSub_box_hom [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι R} {a b}
    (ht : t.RespectsLabels a b) : t ∈ (φ (box a)).hom (φ (box b)) :=
  mem_toSub_hom ⟨t, ht, by simp⟩

/-- The lattice `U a` grows with the label `a`. -/
theorem lattice_mono : Monotone vol.lattice := fun _ _ le =>
  Sub.one_mem_hom_iff_le.1 (vol.mem_toSub_box_hom (.one fun _ => le))

variable [DecidableEq κ] (b : κ → T)

/-- The formula for a box with labels `b j` goes to the box `∏ j, U (b j)`. -/
theorem toSub_box : φ (box b) = Sub.box fun j => vol.lattice (b j) :=
  -- The inclusions of the sides and the projections to the sides respect the labels.
  Sub.eq_pi_iff.2 fun j =>
    ⟨vol.mem_toSub_box_hom fun k _ => RespectsLabels.one le_rfl k j,
      vol.mem_toSub_box_hom (by simp +contextual [RespectsLabels, selectionMatrix])⟩

/-- The value of the box `∏ j, U (b j)` is the volume of the identity matrix. -/
theorem val_box : val (Sub.box fun j => vol.lattice (b j)) = vol (1 : Matrix κ κ R) b := by
  rw [← toSub_box, val_toSub]
  exact vol.logVolume_of_isEmpty (box b)

/-- **Log volumes of matrices come from lattices.** The value of `v (∏ U (a i)) + ∏ U (b j)` is the
volume of the matrix `[v | 1]`, the columns of `v` followed by those of the identity, with the
labels `a`, `b`. The second term makes the matrix surjective and the sum a subspace, as `0` need not
be one. -/
theorem val_mapSup_box (v : Matrix κ ι R) (a : ι → T) :
    val ((Sub.box fun i => vol.lattice (a i)).mapSup v (.box fun j => vol.lattice (b j))) =
      vol (v.fromCols 1) (Sum.elim a b) := by
  -- This is the image of a formula without equations.
  classical
  rw [← toSub_box, ← toSub_box, ← toSub_mapSup, val_toSub]
  simpa using! vol.logVolume_of_isEmpty ((box a).mapSup v (box b))

/-- **Symmetries of the volume act on the lattices.** Let a monoid `G` act on the labels. Suppose
that moving all labels of a surjective matrix with `n` rows by `g` raises its volume by `n d(g)`.
Then `G` acts on the completion of the formulas, with `g (U a) = U (g a)`. For `U a = p ^ (-a) ℤ_p`,
lowering all labels by `s` is multiplication by `p ^ s`, with `d = -s`. In step 3 a label is a
profile with a real number, its shift, and lowering the shifts gives the action of `π ^ s`. -/
theorem exists_action {G : Type} [Monoid G] [MulAction G T] (d : G → ℝ)
    (invariant : ∀ (g : G) {κ ι} [Fintype κ] [Fintype ι] {v : Matrix κ ι R}, v.mulVec.Surjective →
      ∀ a, vol v ((g • ·) ∘ a) = vol v a + Fintype.card κ * d g) :
    ∃ c : G →* Hom _ _, ∀ g a, (c g).app (vol.lattice a) = vol.lattice (g • a) := by
  -- Relabelling formulas by `g` changes log volumes by a constant and commutes with preimages, so
  -- by the extension theorem a map `r g` takes each `φ w` to `ψ g w`, the relabelled formula.
  classical
  let ψ (g : G) {ι : Type} [Fintype ι] (w : PPFormula R T ι) := φ (w.relabel (g • ·))
  have shift (g) {ι : Type} [Fintype ι] (w : PPFormula R T ι) :
      val (ψ g w) = val (φ w) + Fintype.card ι * d g := by
    rw [val_toSub, val_toSub]
    show vol w.rows ((g • ·) ∘ w.label) - vol w.eqn ((g • ·) ∘ w.label) = w.logVolume vol + _
    rw [invariant g w.onto, invariant g surjective_eqn, logVolume, Fintype.card_sum,
      Nat.cast_add]
    ring
  have commutes (g) {ι κ : Type} [Fintype ι] [Fintype κ] (w : PPFormula R T ι) (t w') :
      ψ g (w.infComap (κ := κ) t w') = (ψ g w).infComap t (ψ g w') := by
    simp only [ψ, ← toSub_infComap, relabel, Sum.comp_elim]
  have dense (ι) [Fintype ι] := vol.premodule.denseRange_toSub ι
  choose r exact agree using fun g => exists_extension_of_denseRange (ψ := ψ g) (.id R) dense
    (fun _ _ _ => toSub_infComap ..) (commutes g) (by simp [shift])
  -- Maps that agree on the dense range of `φ` are equal, and relabelling is an action.
  let M := vol.premodule.completion
  have ext {c c' : M.Hom M} (eq : ∀ ι [Fintype ι] w, c.app (φ w : M.Sub ι) = c'.app (φ w)) :
      c = c' :=
    Hom.ext fun ι _ S => (dense ι).induction_on S (isClosed_eq (by fun_prop) (by fun_prop)) (eq ι)
  let c : G →* M.Hom M :=
    { toFun g := ⟨r g, exact g⟩
      map_one' := ext fun _ _ w => by simpa only [ψ, one_smul] using! agree 1 w
      map_mul' g g' := ext fun _ _ w => by
        simp only [Hom.mul_app, agree, ψ, mul_smul]
        rfl }
  exact ⟨c, fun g a => agree g _⟩

end LogVolume

end ValuedModule
