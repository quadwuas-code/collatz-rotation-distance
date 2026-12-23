import Lib.NumberField.House.RowNorm
import New.Model.Adelic.Lattices.Defs

/-!
# Prices for building subspaces

This file lists the inequalities that a height on subspaces must obey, the first move towards the
degree of the adelic model (step 4). For `S ⊆ ℚ ^ κ`, Schmidt's height `H(S) ≥ 1` is the covolume of
`S ∩ ℤ ^ κ`. If integral forms `pⱼ` map `S ∩ ℤ ^ κ` onto a lattice of index `i` in its saturation,
then `H(S ∩ ker p) ≤ H(S) ∏ (|pⱼ| + 1) / i` by Hadamard's inequality. Here `K` is a number field,
`W` is the module of a Gaussian model `G`, a subspace `S ⊆ W ^ κ` has lattices `lat S` at all primes
(`Lattices.Defs`), `|pⱼ|` sums the houses of the coefficients, and `∑ log (|pⱼ| + 1)` is the *size*
of `p`.

The height is a function on the definable subspaces of all powers of `W` (`Definable`), those
obtained from the steps of the Gaussian model by direct sums, images and kernels. From one such
subspace another is *built* (`Builds`) by adding steps as summands, imposing equations and selecting
coordinates; each move has a price, by which it may raise a logarithmic height. The steps include
`0` and `W`, and prices add up along chains of moves. Main results: prices persist beside a summand
(`directSum`), and local permutations keep them (`smul`). `Lattices.Hadamard` proves, for the
lattices of `Lattices.StepLattice`, that zero is not built from zero at a negative price, and
`Degree.Existence` derives the height from this.
-/

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset Filter
  MetricLattice Discrete
open Tensor (mass mass_nonneg)
open scoped House

noncomputable section

variable {K : Type} [Field K] {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- A definable subspace of some finite power `W ^ ι`, bundled with `ι` so that a height is one
function. -/
structure GaussianModel.Definable (G : GaussianModel K) where
  /-- The set of coordinates. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The subspace of `W ^ ι`. -/
  sub : G.M.Sub ι
  mem : IsDefinableFrom G.steps sub

namespace GaussianModel.Definable

attribute [instance] fintype

variable {G : GaussianModel K} (A B : G.Definable) (g : LocalPerm)

/-- Zero, the one subspace of `W ^ ∅`. -/
abbrev zero : G.Definable := ⟨(⊥ : G.M.Sub Empty), .bot⟩

/-- The direct sum `A ⊕ B`. -/
abbrev directSum : G.Definable := ⟨_, A.mem.directSum B.mem⟩

/-- The solutions in `A` of the integral equations `p x = 0`. -/
abbrev infKer (p : Matrix κ A.ι (𝓞 K)) : G.Definable :=
  ⟨_, A.mem.infKer (p.mapAlgebraMap K)⟩

/-- The product `∏ U i ⊆ W ^ κ` (`Sub.box`) of finitely many steps `U i` of the model `G`, that is,
members of its filtrations (`GaussianModel.steps`). -/
abbrev box (U : κ → G.steps) : G.Definable := ⟨.box (U ·), .box fun i => .of_mem (U i).2⟩

/-- Equal subspaces of the same power give equal bundled subspaces. -/
theorem mk_congr {S T : G.M.Sub ι} {hS hT} (eq : S = T) : mk S hS = mk T hT := by simp only [eq]

/-- The group of local permutations, those of the sample space that involve finitely many sites,
acts on definable subspaces through the symmetries of `G`; the set of coordinates is kept. -/
instance : MulAction LocalPerm G.Definable where
  smul g A := ⟨_, G.isDefinableFrom_smul g A.mem⟩
  one_smul A := mk_congr (one_smul _ A.sub)
  mul_smul g h A := mk_congr (mul_smul g h A.sub)

theorem smul_directSum : g • A.directSum B = (g • A).directSum (g • B) :=
  mk_congr ((G.action _).isLax.map_directSum ..)

theorem smul_infKer (p : Matrix κ A.ι (𝓞 K)) : g • A.infKer p = (g • A).infKer p :=
  mk_congr ((G.action _).app_infKer ..)

theorem smul_box (U : κ → G.steps) :
    g • box U = box fun i => ⟨_, G.smul_mem_steps (.ofLocalPerm g) _ (U i).2⟩ :=
  mk_congr ((G.action _).isLax.map_box _)

end GaussianModel.Definable

variable [NumberField K]

namespace GlobalLattices

variable {G : GaussianModel K} {L : GlobalLattices G} {A B : G.Definable} {x : ℝ}

variable (L) in
/-- `Builds L A B x` says that from the definable subspace `A` one *builds* `B` at the *price* `x`:
a chain of one or more of the moves below leads from `A` to `B`, and `x` is the sum of their
prices. Indices are taken for the lattices `L` at the primes. Prices bound the growth of a
logarithmic height: the height `η` to be constructed (`AdelicModel.η`) shall have `η B ≤ η A + x`.
* `B → B ⊕ U₁ ⊕ ⋯ ⊕ Uₖ` with steps `Uᵢ` costs `k log 2`, the size of the `k × k` identity matrix.
* `B → B ∩ ker p` costs the size `∑ log (|pⱼ| + 1)` of `p` less the logarithmic index of
  the image of the integral points of `B` among those of `p B` (`index`).
* `B → {x ∘ f | x ∈ B}` costs nothing.

Example of the second move: on the line `A` in `ℚ ^ 2` through a primitive vector `(a, b)`, `a ≠ 0`,
the row `(1 0)` has size `log 2`, logarithmic index `log |a|` and kernel zero. So from `A` one
builds zero at the price `log 2 - log |a|`, which asks a height `η A ≥ log |a| - log 2`. -/
inductive Builds : G.Definable → G.Definable → ℝ → Prop
  /-- Add the product `∏ U i` of `k` steps, for `k log 2`. -/
  | box {μ : Type} [Fintype μ] {B} (U : μ → G.steps) :
    Builds B (B.directSum (.box U)) (Fintype.card μ * Real.log 2)
  /-- Impose integral equations `p x = 0` on `B`, for the size of `p` less the logarithmic index of
  `p (lat B)` in `lat (p B)`, read modulo the `n`-th power of the uniformiser `π` at the primes of
  the finite set `s`; any `s` and `n` are allowed. -/
  | infKer {ρ : Type} [Fintype ρ] {B} (p : Matrix ρ B.ι (𝓞 K)) (s n) :
    Builds B (B.infKer p) (p.hadamardSize - L.index s n p B.sub)
  /-- Pass to the image of `B` under `x ↦ x ∘ f`, which selects coordinates, for nothing. -/
  | map {B C : G.Definable} (f : C.ι → B.ι) :
    C.sub = B.sub.map (selectionMatrix K f) → Builds B C 0
  /-- Prices add up along a chain of moves. -/
  | trans {A B C x y} : Builds A B x → Builds B C y → Builds A C (y + x)

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix selectionMatrix_map onTuples_mul Sum.elim_eq_iff

open GaussianModel.Definable

/-- The forms `p (x ∘ f)` are no larger than the forms `p y`, as the rows of the matrix of `f` have
mass at most one. -/
theorem _root_.Matrix.hadamardSize_mul_selectionMatrix_le (p : Matrix ρ ι (𝓞 K)) (f : ι → κ) :
    (p * selectionMatrix (𝓞 K) f).hadamardSize ≤ p.hadamardSize := by
  have rows_le (i) : mass (selectionMatrix (𝓞 K) f i) ≤ 1 := by
    simp [mass, selectionMatrix, apply_ite, card_le_one]
  refine sum_le_sum fun j _ => Real.log_le_log (by grind [mass_nonneg]) ?_
  simpa [mass] using p.mass_mul_le rows_le j

omit [NumberField K] in
/-- The equations `p x = 0` on `B` are the equations `(p 0) (x, y) = 0` on `B ⊕ E`. -/
theorem infKer_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (E) :
    (B.directSum E).infKer (p.fromCols 0) = (B.infKer p).directSum E :=
  mk_congr (by simp [fromCols_map, onTuples_fromCols, and_right_comm])

/-- The rows `(p 0)` on `B ⊕ E` have the price, size less index, of the rows `p` on `B`. -/
theorem price_fromCols_zero (p : Matrix ρ B.ι (𝓞 K)) (s n) (E : G.Definable) :
    (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize -
      L.index s n (p.fromCols 0) (B.directSum E).sub = p.hadamardSize - L.index s n p B.sub := by
  -- Zero columns change neither the size nor the index at any prime.
  have size : (p.fromCols (0 : Matrix ρ E.ι _)).hadamardSize = p.hadamardSize := by
    simp [hadamardSize]
  -- For subspaces and for lattices, `(t 0) (X ⊕ Y) + D = t X + D`.
  have image {R} [CommRing R] {M : ValuedModule R} (X : M.Sub B.ι) (Y : M.Sub E.ι)
      (t : Matrix ρ B.ι R) (D) : (X.directSum Y).mapSup (t.fromCols 0) D = X.mapSup t D := by
    simpa [Sub.mem_mapSup, onTuples_fromCols, and_right_comm]
      using fun _ _ _ _ _ _ => ⟨0, zero_mem _⟩
  -- The lattice of `B ⊕ E` is the sum of the lattices, so the images agree in both terms.
  have at_prime (𝔭) : (L 𝔭).truncatedIndex (p.fromCols 0) (B.sub.directSum E.sub) n =
      (L 𝔭).truncatedIndex p B.sub n := by
    simp [IntegralStructure.truncatedIndex, ((L 𝔭).isLax_lattice n).map_directSum, Sub.map,
      fromCols_map, image]
  simp only [size, index, at_prime]

omit [NumberField K] in
/-- If `C` is the image of `B` under `x ↦ x ∘ f`, then `C ⊕ E` is the image of `B ⊕ E` under the map
that also keeps the coordinates of `E`. -/
theorem directSum_eq_map {C : G.Definable} {f : C.ι → B.ι}
    (eq : C.sub = B.sub.map (selectionMatrix K f)) (E : G.Definable) :
    (C.directSum E).sub = (B.directSum E).sub.map (selectionMatrix K (Sum.map f id)) := by
  simp [eq, Sum.elim_comp_map, and_right_comm (b := _ ∈ E.sub)]

omit [NumberField K] in
/-- The subspace `0 ⊕ B` is `B` with its coordinates relabelled. -/
theorem zero_directSum_eq_map (B : G.Definable) :
    (zero.directSum B).sub = B.sub.map (selectionMatrix K (Sum.elim Empty.elim id)) := by
  simp [Sum.comp_elim, eq_iff_true_of_subsingleton]

namespace Builds

/-- Two summands may be exchanged for nothing. -/
theorem swap {D E} : L.Builds ((B.directSum D).directSum E) ((B.directSum E).directSum D) 0 :=
  map (Sum.elim (Sum.map Sum.inl id) (Sum.inl ∘ Sum.inr))
    (by simp [Sum.comp_elim, Sum.elim_comp_map, ← Function.comp_assoc, and_right_comm])

/-- What builds `B` from `A` builds `B ⊕ E` from `A ⊕ E`, at the same price. -/
theorem directSum (h : L.Builds A B x) (E) : L.Builds (A.directSum E) (B.directSum E) x := by
  induction h with
  | box U => simpa using (box U).trans swap
  | infKer p s n =>
    rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n E]
    exact infKer ..
  | map f eq => exact map _ (directSum_eq_map eq E)
  | trans _ _ first second => exact first.trans second

/-- A local permutation keeps prices, as it moves steps to steps, commutes with the moves and keeps
indices. -/
theorem smul (h : L.Builds A B x) (g : LocalPerm) : L.Builds (g • A) (g • B) x := by
  induction h with
  | box U =>
    rw [smul_directSum, smul_box]
    exact box _
  | @infKer _ _ B p s n =>
    rw [smul_infKer, ← L.index_app (.ofLocalPerm g)]
    exact infKer (B := g • B) p s n
  | @map B C f eq =>
    exact map (B := g • B) (C := g • C) f ((congrArg (g • ·) eq).trans (Hom.app_map ..))
  | trans _ _ first second => exact first.trans second

end Builds

end GlobalLattices
