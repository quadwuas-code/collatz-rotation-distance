import New.Foundations.RankModule.Points

/-!
# Subspaces of a valued module and rank modules

This file defines `RankModule`, in which steps 3 to 8 of the overview compute. A rank module over a
commutative ring `R` is an `R`-module `W` with chosen submodules of the powers `W ^ ι`, its
*subspaces*, each with a real dimension `val` (written `dim` from `RankModule.Dimension` on). They
include `0` and `W ^ ι`, of dimensions `0` and `|ι|`, are stable under `t A + B` and `A ∩ t⁻¹ B` for
matrices `t`, obey rank–nullity, and are complete for the distance `val (A + B) - val (A ∩ B)`. The
first example is the family of all `K`-subspaces of the `(K ^ N) ^ ι`, with the dimension divided by
`N`. An example fixes the subspaces and their values; the code then takes for `W` the larger module
`M.Carrier` of `RankModule.Points`, with the same inclusions and operations. So for `N = 1` this `W`
has many submodules, but only the subspaces `0` and `W`. A reader may keep `W = K ^ N` in mind.

The first two sections hold in any `ValuedModule` `M`, also for the lattices in `K ^ ι` over a
valuation ring, where `0` and `K ^ ι` are no subspaces. On the subspaces `M.Sub ι` of
`RankModule.Points`, with the operations `Sub.mapSup` and `Sub.infComap`, they define the lattice
structure, products (`Sub.pi`, `Sub.box`, `Sub.pow`) and the metric. Then come `RankModule`, images
and kernels.
-/

open Matrix

noncomputable section

namespace ValuedModule

variable {R : Type} [CommRing R] {M : ValuedModule R}
  {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

/-! ### The lattice of subspaces and products -/

instance : Nonempty (M.Sub ι) := M.nonempty ι

namespace Sub

open Classical in
/-- Subspaces are ordered by inclusion; join and meet are the two operations at `t = 1`, sum and
intersection. -/
instance : Lattice (M.Sub ι) :=
  let _ := PartialOrder.lift _ (points_injective (M := M) (ι := ι))
  let _ : Max (M.Sub ι) := ⟨(mapSup · 1 ·)⟩
  let _ : Min (M.Sub ι) := ⟨(infComap · 1 ·)⟩
  points_injective.lattice _ .rfl .rfl
    (fun _ _ => Submodule.ext fun _ => mem_mapSup.trans (by simpa using! Submodule.mem_sup.symm))
    fun _ _ => Submodule.ext fun _ => mem_infComap.trans <| by
      rw [onTuples_one]
      rfl

variable {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (A : ∀ j, M.Sub (μ j))

open Classical in
/-- The product `∏ j, A j` as a subspace of `W ^ ι`: the tuples whose `j`-th block of coordinates
lies in `A j` for all `j` (`mem_pi` in `RankModule.Operations`). The bijection `e` says which
coordinates form the block `μ j`, and in which order. -/
def pi : M.Sub ι := (M.exists_pi e A).choose

/-- The direct sum `A ⊕ B`, a subspace of `W ^ (ι ⊕ κ)`. -/
def directSum (A : M.Sub ι) (B : M.Sub κ) : M.Sub (ι ⊕ κ) :=
  pi (Equiv.sumEquivSigmaBool ι κ).symm (Bool.rec A B)

/-- The box `∏ i, U i` in `W ^ ι` whose sides `U i` are subspaces of `W`. -/
def box (U : ι → M.Sub Unit) : M.Sub ι := pi (.sigmaPUnit ι) U

/-- The power `U ^ ι` in `W ^ ι`: the box with all sides equal to the subspace `U` of `W`. -/
abbrev pow (U : M.Sub Unit) (ι : Type) [Fintype ι] : M.Sub ι := box fun _ => U

/-- A subspace `U` of the first power `W ^ Unit`, read as a submodule of `W`: the `w` such that the
tuple with the single entry `w` lies in `U`. -/
def toSubmodule (U : M.Sub Unit) : Submodule R M.Carrier :=
  (points U).comap (LinearMap.pi fun _ => LinearMap.id)

end Sub

/-! ### The metric -/

open Classical in
/-- The subspaces of `W ^ ι` form a metric lattice: `val` is strictly increasing and modular, and
the distance is `val (A + B) - val (A ∩ B)`. -/
instance : MetricLattice (M.Sub ι) where
  __ := M.pseudoMetricSpace
  val := M.val
  val_sup_add_val_inf A B := M.modular A 1 B
  dist_eq A B := by linarith! [M.dist_def A B, M.modular A 1 B]
  eq_of_dist_eq_zero {A B} zero := by
    -- Both have the value of their sum.
    obtain ⟨le, le'⟩ := M.mem_mapSup_self A 1 B
    refine (M.eq_of_val_le le ?_).trans (M.eq_of_val_le le' ?_).symm
    all_goals linarith! [M.dist_def A B, M.val_mono le, M.val_mono le']

open MetricLattice in
/-- **The modular law** for subspaces: `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`. -/
theorem val_mapSup_add_val_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    val (A.mapSup t B) + val (A.infComap t B) = val A + val B := M.modular A t B

/-! ### Rank modules -/

/-- A rank module is a complete valued module with least subspaces, of value zero, and greatest
subspaces; these are `0` and `W ^ ι`. So it is a module whose subspaces have a real-valued dimension
(`RankModule.dim`) that obeys rank–nullity, normalised by `dim (W ^ ι) = |ι|`. Examples: all
`K`-subspaces of the `(K ^ N) ^ ι` with the dimension divided by `N`, matrices over `K` acting on
the index `ι` only; and all subgroups of the `(ℤ / p ^ n) ^ ι` with the length divided by `n`. We
write `W = K ^ N` and `W = ℤ / p ^ n` for these, although `Carrier` is larger. As `N` doubles again
and again, the completed limit has subspaces of every dimension in `[0, 1]`, as in von Neumann's
continuous geometry: subspaces of `W` play events, and `dim` their probability. -/
structure _root_.RankModule (R : Type) [CommRing R] extends ValuedModule R where
  /-- Each power has a least and a greatest subspace. -/
  [boundedOrder : ∀ ι [Fintype ι], BoundedOrder (toValuedModule.Sub ι)]
  /-- Cauchy sequences of subspaces converge, for the distance `val (A + B) - val (A ∩ B)`. -/
  [completeSpace : ∀ ι [Fintype ι], CompleteSpace (toValuedModule.Sub ι)]
  /-- The least subspace has the value `val` zero (no valuation of a ring is meant). -/
  valuation_bot : ∀ ι [Fintype ι], MetricLattice.val (⊥ : toValuedModule.Sub ι) = 0
  /-- The power `W ^ ι` has the value `|ι|`. So `W` has the value one, like the total mass of a
  probability measure. -/
  val_top : ∀ ι [Fintype ι], MetricLattice.val (⊤ : toValuedModule.Sub ι) = Fintype.card ι

attribute [instance] RankModule.boundedOrder RankModule.completeSpace

instance : CoeOut (RankModule R) (ValuedModule R) := ⟨RankModule.toValuedModule⟩

/-- In a rank module arbitrary joins and meets of subspaces exist, as limits of finite ones. -/
instance (M : RankModule R) : CompleteMetricLattice (M.Sub ι) where
  val_bot := M.valuation_bot ι

namespace Sub

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

/-- The image `t A` of a subspace under a matrix, that is, `t A + 0`. -/
def map (t : Matrix κ ι R) (A : M.Sub ι) : M.Sub κ := A.mapSup t ⊥

/-- The relative kernel `A ∩ ker t`, that is, `A ∩ t⁻¹ 0`. -/
def infKer (A : M.Sub ι) (t : Matrix κ ι R) : M.Sub ι := A.infComap t ⊥

/-- The preimage `t⁻¹ B` of a subspace under a matrix, that is, `W ^ ι ∩ t⁻¹ B`. -/
def comap (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := infComap ⊤ t B

end Sub

end ValuedModule
