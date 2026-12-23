import Lib.LinearAlgebra.MatrixOnTuples
import Lib.ValuedLattice.Basic

/-!
# Premodules and valued modules

This file opens the part `Foundations` (the *Basics* of the overview). Its central notion is in
`RankModule.Defs`, whose short head may be read first; the present file is its technical base.

**The part** is read in the order `RankModule`, `Place`, `Filtration` (its `BusemannPairing` and
`FiltrationPairing` before `Place.Pairing`), `Sections`. It rests on `Lib` alone. `RankModule` is
linear algebra in which subspaces have a real dimension. `Place` describes lattices at a place by
axioms, recovers subspaces as compatible sequences of lattices modulo `π ^ n`, and proves the local
term of the slope inequality (`pair_indicator_add_index_le`). `Filtration` treats flags with real
jumps as random variables and gives the rules of the local pairing `b (y, x)` of two flags
(`FiltrationPairing`). `Sections` interpolates flags along `ℙ¹` by the Harder–Narasimhan filtration
(`harderNarasimhanFiltration_eq`).

One function `val` occurs throughout. On subspaces it is the *dimension* (`dim`), on lattices the
*log volume*, a length relative to the base lattice, and on subbundles and rays the *rank*. In the
comments *degree* is kept for polynomials, gradings, bundles on `ℙ¹` and the Arakelov degree of
step 4.

**The folder.** Steps 3 to 8 of the overview compute with subspaces and filtrations in a rank
module. The Gaussian model (step 3) starts from numbers alone, real functions of matrices that
behave like log volumes of sums of lattices, and the folder builds a module that has such lattices
(main file `RankModule.LogVolume`). Its submodules begin as formulas, pairs of matrices with a
number attached. Formulas have no elements, and this is why the first notion below has none. There
are four layers:

* `Premodule` (this file): objects without elements, two operations and a real value.
* `ValuedModule` (this file): the value is strictly increasing; then the objects are submodules of
  the powers `W ^ ι` of a module `W` (`RankModule.Points`).
* `RankModule` (`RankModule.Defs`): complete, with `0` and `W ^ ι` among the objects, and the value
  a dimension. Think of the subspaces of `(K ^ N) ^ ι`, dimensions divided by `N`.
* `PlaceModule` (next folder): complete, with objects like lattices over a valuation ring.

Read `Premodule`, `Points` (its proofs can be skipped), `Defs`, `Operations`, `Products`, `Hom`,
`Definable`, `Continuity`, `Dimension`, `Filtration`, `Subquotient`, `Completion`, `GeneratedHom`
and `LogVolume`; `Levels` is first read in step 5.

**This file.** Let `R` be a commutative ring, `ι`, `κ` finite types and `t` a matrix over `R`. An
*object* of *arity* `ι` (`Premodule.Obj`) stands for a submodule of `W ^ ι`. The set `hom A B`
stands for the `t` with `t A ⊆ B`, and `A ≤ B` means `1 ∈ hom A B`. The *two operations* are the
*relative image* `t A + B` (`mapSup`) and the *relative preimage* `A ∩ t⁻¹ B` (`infComap`). The
*value* `val` is a monotone real function of objects, not a valuation of a field, with the *modular
law* `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`. One model is subspaces with their dimension.
The other is `O`-lattices in `K ^ ι`, for a discrete valuation ring `O`, with their log volume,
`val (π ^ a O) = -a`; here `0` is no object. For `A = O`, `t = (π)`, `B = π ^ 2 O` both operations
give `π O`, and the law reads `-1 - 1 = 0 - 2`. Main result
(`Premodule.dist_mapSup_add_dist_infComap_le`): the two operations contract the pseudometric
`2 val (A + A') - val A - val A'`, so they pass to the completion.

## Glossary

These words of the later files of the folder are not needed in this one.

* *points* (`ValuedModule.points`): the submodule of `W ^ ι` that an object stands for.
* *subspace* (`ValuedModule.Sub`): an object of a valued module, read as its points; not every
  submodule is one.
* *box*, *power* (`Sub.box`, `Sub.pow`): `∏ i, U i` and `U ^ ι`, for subspaces `U i`, `U` of `W`.
  The image of a box under a matrix with columns `v i` is the *span* `∑ i, v i • U i`.
* *lax* (`IsLax`): said of a function `f` on subspaces if `t A ≤ B` implies `t (f A) ≤ f B`.
* *reduction* (`ValuedModule.Reduction`): a lax function along a change of scalars that preserves
  differences of values, like `A ↦ A ∩ Oⁿ` modulo a prime.
* *map of valued modules* (`ValuedModule.Hom`): a reduction without change of scalars that commutes
  with the two operations.
* *definable subspace* (`IsDefinableFrom`): one built from given subspaces, `0` and `W` by the two
  operations. The given subspaces *generate* if their definable subspaces are dense.
* *formula* (`PPFormula`): a positive primitive formula `∃ x, x j ∈ U (a j) ∧ k x = 0 ∧ p x = y`,
  given by matrices `k`, `p` with labelled columns, `k` stacked on `p` surjective.
* *filtration* (`RankModule.Filtration`): a decreasing left-continuous family of subspaces of `W`
  with real index and finite second moment; its members are its *steps*.
* *subquotient* (`Subquotient`): a topologically closed family of subspaces, stable under the two
  operations, with least and greatest members `b`, `a`; it imitates the submodules of `a / b`.
* *log volume* (`LogVolume`): a function of matrices with labelled columns that on surjective ones
  imitates the log volume of `∑ i, v i • U i`.
-/

/-- Linear algebra without elements: objects that stand for submodules of the finite powers `W ^ ι`
of an `R`-module, the matrices that map one object into another, the operations `t A + B` and
`A ∩ t⁻¹ B` given by their universal properties, and a monotone modular real function `val`. The
simplest example is the family of all subspaces of the powers of a finite-dimensional vector space,
with the dimension. For the lattices in the powers of the fraction field of a discrete valuation
ring, with `val B - val A` the length of `B / A` when `A ≤ B`, the modular law comes from
`A / (A ∩ t⁻¹ B) ≃ (t A + B) / B`. The notion needs no module, so it passes to formulas and to
completions. -/
structure Premodule (R : Type) [CommRing R] where
  /-- The objects of arity `ι`, which stand for submodules of `W ^ ι`. -/
  Obj : ∀ (ι : Type) [Fintype ι], Type 1
  /-- The `R`-module of the matrices `t` that map the object `A` into the object `B`, that is
  `t A ≤ B`. -/
  hom : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Obj κ → Submodule R (Matrix κ ι R)
  /-- The relative image `t A + B`. -/
  mapSup : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj κ
  /-- The relative preimage `A ∩ t⁻¹ B`. -/
  infComap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], Obj ι → Matrix κ ι R → Obj κ → Obj ι
  /-- The value, a real number for each object; it imitates the dimension of a subspace or the log
  volume (minus the logarithm of the covolume) of an `O`-lattice. -/
  val : ∀ {ι : Type} [Fintype ι], Obj ι → ℝ
  /-- There is an object of every arity. -/
  nonempty : ∀ ι [Fintype ι], Nonempty (Obj ι)
  /-- The identity maps each object into itself. -/
  one_mem : ∀ {ι} [Fintype ι] [DecidableEq ι] (A : Obj ι), 1 ∈ hom A A
  /-- If `t` maps `A` into `B` and `s` maps `B` into `C`, then `s * t` maps `A` into `C`. -/
  mul_mem : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {C : Obj μ} {s t},
    s ∈ hom B C → t ∈ hom A B → s * t ∈ hom A C
  /-- The universal property of `t A + B`: a matrix `s` maps it into `Y` if and only if `s * t` maps
  `A` into `Y` and `s` maps `B` into `Y`. -/
  mem_mapSup : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {Y : Obj μ}
    {s t}, s ∈ hom (mapSup A t B) Y ↔ s * t ∈ hom A Y ∧ s ∈ hom B Y
  /-- The universal property of `A ∩ t⁻¹ B`: a matrix `s` maps `X` into it if and only if `s` maps
  `X` into `A` and `t * s` maps `X` into `B`. -/
  mem_infComap : ∀ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] {A : Obj ι} {B : Obj κ} {X : Obj μ}
    {s t}, s ∈ hom X (infComap A t B) ↔ s ∈ hom X A ∧ t * s ∈ hom X B
  /-- The value is monotone for the preorder in which `A ≤ B` means that `1` maps `A` into `B`. -/
  val_mono : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B → val A ≤ val B
  /-- The modular law `val (t A + B) + val (A ∩ t⁻¹ B) = val A + val B`, a form of rank–nullity. -/
  modular : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : Obj ι) (t) (B : Obj κ),
    val (mapSup A t B) + val (infComap A t B) = val A + val B

/-- A premodule whose value `val` is strictly increasing: a module with a dimension or log volume
function on chosen submodules. Its objects are submodules of the powers of a module `W` (see
`ValuedModule.points`); those of one arity are closed under sum and intersection and form a
`MetricLattice`. The value is a function of these submodules, not of vectors, and has nothing to do
with Mathlib's `Valued`. The field `val_mono` is filled in by default: if `A ≤ B` had
`val B < val A`, the two objects would be equal. -/
structure ValuedModule (R : Type) [CommRing R] extends Premodule R where
  /-- An object contained in another of no greater value is equal to it. -/
  eq_of_val_le : ∀ {ι} [Fintype ι] [DecidableEq ι] {A B : Obj ι}, 1 ∈ hom A B →
    val B ≤ val A → A = B
  val_mono := fun le => not_lt.1 fun lt => lt.ne' (congrArg val (eq_of_val_le le lt.le))

noncomputable section

namespace Premodule

variable {R : Type} [CommRing R] {C : Premodule R} {ι κ : Type} [Fintype ι] [Fintype κ]
  {A A' : C.Obj ι} {B B' : C.Obj κ} {t : Matrix κ ι R}

/-- The matrix `t` maps `A` into `t A + B`, and `B` is contained in `t A + B`. -/
theorem mem_mapSup_self [DecidableEq κ] (A : C.Obj ι) (t) (B : C.Obj κ) :
    t ∈ C.hom A (C.mapSup A t B) ∧ 1 ∈ C.hom B (C.mapSup A t B) := by
  simpa using C.mem_mapSup.1 (C.one_mem (C.mapSup A t B))

/-- The object `A ∩ t⁻¹ B` is contained in `A`, and `t` maps it into `B`. -/
theorem mem_infComap_self [DecidableEq ι] (A : C.Obj ι) (t) (B : C.Obj κ) :
    1 ∈ C.hom (C.infComap A t B) A ∧ t ∈ C.hom (C.infComap A t B) B := by
  simpa using C.mem_infComap.1 (C.one_mem (C.infComap A t B))

open Matrix in
/-- **Products exist**, like `A × B` in `W ^ 3` for `A` in `W ^ 2` and `B` in `W`. Let `e` split the
coordinates `ι` into blocks `μ j`, so that `e ∘ .mk j` lists the coordinates of the block `j`, and
let `A j` be an object of arity `μ j`. The first matrix below is the inclusion of the block `j`, and
the second (`selectionMatrix`) is the projection to it. For some object `S` of arity `ι` each
inclusion maps `A j` into `S` and each projection maps `S` into `A j`. -/
theorem exists_pi [DecidableEq ι] {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, C.Obj (μ j)) :
    ∃ S, ∀ j, (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ C.hom (A j) S ∧
      selectionMatrix R (e ∘ .mk j) ∈ C.hom S (A j) := by
  -- A projection after an inclusion is a block of the identity, so it is the identity or zero.
  classical
  let i j := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
  let p j := selectionMatrix R (e ∘ .mk j)
  have blocks j k : p k * i j ∈ C.hom (A j) (A k) := by
    rw [selectionMatrix_mul, submatrix_submatrix]
    obtain rfl | ne := eq_or_ne k j
    · simpa [submatrix_one _ (e.injective.comp sigma_mk_injective)] using C.one_mem _
    · have zero : (1 : Matrix ι ι R).submatrix (e ∘ .mk k) (e ∘ .mk j) = 0 := by
        simp [← Matrix.ext_iff, ne]
      simp [zero]
  -- Add the images of the `A j` one by one. This gives an object that contains them all.
  have large (s : Finset κ) : ∃ S, ∀ j ∈ s, i j ∈ C.hom (A j) S := by
    induction s using Finset.cons_induction with
    | empty => simpa using C.nonempty ι
    | cons j s _ ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨includes, add⟩ := mem_mapSup_self (A j) (i j) S
      exact ⟨_, (Finset.forall_mem_cons ..).2
        ⟨includes, fun k hk => by simpa using C.mul_mem add (hS k hk)⟩⟩
  -- Cut it down to the preimages of the `A j` one by one. All images lie in each preimage.
  have small (s : Finset κ) : ∃ S, (∀ j, i j ∈ C.hom (A j) S) ∧ ∀ j ∈ s, p j ∈ C.hom S (A j) := by
    induction s using Finset.cons_induction with
    | empty => simpa using large .univ
    | cons j s _ ih =>
      obtain ⟨S, includes, hS⟩ := ih
      obtain ⟨cut, projects⟩ := mem_infComap_self S (p j) (A j)
      exact ⟨_, fun k => C.mem_infComap.2 ⟨includes k, blocks k j⟩, (Finset.forall_mem_cons ..).2
        ⟨projects, fun k hk => by simpa using C.mul_mem (hS k hk) cut⟩⟩
  simpa only [Finset.mem_univ, forall_const, forall_and] using small .univ

/-- Two finite types as a family indexed by `Bool`, so that a direct sum of two objects is a case of
a finite product. -/
instance (b : Bool) : Fintype (bif b then κ else ι) := b.rec ‹Fintype ι› ‹Fintype κ›

/-! ### The distance of objects -/

open Classical

/-- The preorder on objects in which `A ≤ A'` means that the identity matrix maps `A` into `A'`. -/
@[reducible] def preorder : Preorder (C.Obj ι) where
  le A A' := 1 ∈ C.hom A A'
  le_refl := C.one_mem
  le_trans _ _ _ h h' := by simpa using C.mul_mem h' h

attribute [local instance] preorder

theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : C.mapSup A t B ≤ C.mapSup A' t B' :=
  C.mem_mapSup.2
    ⟨by simpa using C.mul_mem (mem_mapSup_self ..).1 hA, hB.trans (mem_mapSup_self ..).2⟩

theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') : C.infComap A t B ≤ C.infComap A' t B' :=
  C.mem_infComap.2 ⟨le_trans (mem_infComap_self ..).1 hA,
    by simpa using C.mul_mem hB (mem_infComap_self ..).2⟩

/-- If `A` and `A'` are contained in `D`, the value of `A + A'` is at most that of `D`. -/
theorem val_mapSup_le {D : C.Obj ι} (h : A ≤ D) (h' : A' ≤ D) : C.val (C.mapSup A 1 A') ≤ C.val D :=
  C.val_mono (C.mem_mapSup.2 ⟨by simpa, h'⟩)

/-- The pseudometric `2 val (A + A') - val A - val A'` on the objects of one arity. By the modular
law it equals `val (A + A') - val (A ∩ A')`. -/
@[reducible] def pseudoMetricSpace : PseudoMetricSpace (C.Obj ι) where
  dist A A' := 2 * C.val (C.mapSup A 1 A') - C.val A - C.val A'
  dist_self A := by
    linarith [val_mapSup_le (le_refl A) le_rfl, C.val_mono (mem_mapSup_self A 1 A).1]
  dist_comm A A' := by
    have le (A A' : C.Obj ι) : C.val (C.mapSup A' 1 A) ≤ C.val (C.mapSup A 1 A') :=
      val_mapSup_le (mem_mapSup_self ..).2 (mem_mapSup_self ..).1
    linarith [le A A', le A' A]
  dist_triangle A B D := by
    -- The sums `A + B` and `B + D` meet at least in `B`, and their sum contains `A + D`.
    obtain ⟨hA, hB⟩ := mem_mapSup_self A 1 B
    obtain ⟨hB', hD⟩ := mem_mapSup_self B 1 D
    have meet : B ≤ C.infComap (C.mapSup A 1 B) 1 (C.mapSup B 1 D) :=
      C.mem_infComap.2 ⟨hB, by simpa⟩
    have sum : C.mapSup A 1 D ≤ C.mapSup (C.mapSup A 1 B) 1 (C.mapSup B 1 D) := mapSup_mono hA hD
    linarith [C.val_mono meet, C.val_mono sum, C.modular (C.mapSup A 1 B) 1 (C.mapSup B 1 D)]

attribute [local instance] pseudoMetricSpace

/-- The distance of `A` and `A'` is `2 val (A + A') - val A - val A'`. -/
theorem dist_def (A A' : C.Obj ι) : dist A A' =
    2 * C.val (C.mapSup A 1 A') - C.val A - C.val A' := rfl

/-- **The operations contract.** The distance from `t A + B` to `t A' + B'` plus the distance from
`A ∩ t⁻¹ B` to `A' ∩ t⁻¹ B'` is at most `d(A, A') + d(B, B')`. -/
theorem dist_mapSup_add_dist_infComap_le : dist (C.mapSup A t B) (C.mapSup A' t B') +
    dist (C.infComap A t B) (C.infComap A' t B') ≤ dist A A' + dist B B' := by
  -- Compare the sums on the left with the operations on `A + A'` and `B + B'`.
  obtain ⟨hA, hA'⟩ := mem_mapSup_self A 1 A'
  obtain ⟨hB, hB'⟩ := mem_mapSup_self B 1 B'
  have image := val_mapSup_le (mapSup_mono (t := t) hA hB) (mapSup_mono hA' hB')
  have preimage := val_mapSup_le (infComap_mono (t := t) hA hB) (infComap_mono hA' hB')
  simp only [dist_def]
  linarith [C.modular A t B, C.modular A' t B', C.modular (C.mapSup A 1 A') t (C.mapSup B 1 B')]

/-- The map `(A, B) ↦ t A + B` is uniformly continuous. -/
theorem uniformContinuous_mapSup : UniformContinuous₂ (C.mapSup · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_left dist_mapSup_add_dist_infComap_le dist_nonneg

/-- The map `(A, B) ↦ A ∩ t⁻¹ B` is uniformly continuous. -/
theorem uniformContinuous_infComap : UniformContinuous₂ (C.infComap · t ·) :=
  uniformContinuous_uncurry_of_dist_le fun _ _ _ _ =>
    le_of_add_le_of_nonneg_right dist_mapSup_add_dist_infComap_le dist_nonneg

/-- The value is uniformly continuous, being 1-Lipschitz. -/
theorem uniformContinuous_val : UniformContinuous (C.val (ι := ι)) :=
  (LipschitzWith.of_le_add fun A A' => by
    linarith [C.val_mono (mem_mapSup_self A 1 A').1, dist_def A A']).uniformContinuous

end Premodule
