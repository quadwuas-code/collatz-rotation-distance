import New.Foundations.RankModule.Premodule

/-!
# The points of a valued module

This file represents the abstract objects of a valued module as submodules, in the manner of the
Freyd–Mitchell embedding, so that later files can argue with elements. Its proofs can be skipped;
later files read the last two sections. For a `ValuedModule` `M` over a commutative ring
`R` we build an `R`-module `W` (`Carrier`) and for each object `A` of arity `ι` a submodule
`points A` of `W ^ ι`; objects read in this way are the *subspaces* `M.Sub ι`. A matrix maps `A`
into `B` if and only if it maps vectors to vectors (`Sub.mem_hom`), and `t A + B`, `A ∩ t⁻¹ B` are
the usual operations (`Sub.mem_mapSup`, `Sub.mem_infComap`). This `W` is only a device: for the
subspaces of the `K ^ ι` it is much larger than `K`, but has the same inclusions and operations.

Think of a matrix from an object `X` into `A` as a point of `A` with parameters in `X`; the identity
of `A` is its general point. A point of `t A + B` need not be of the form `t x + z`, but it is after
pulling back to a *cover* of `X`, an object that maps onto `X` (`exists_cover_sub_mem`). So we take
all finite chains of covers. They form a forest, not a directed set, so "eventually" is replaced by
"from some extension of each chain on". A vector of `W` is a row vector for each chain, a linear
form on its last object, that is pulled back along further covers (`CompatibleRows`).
-/

open Matrix Filter

noncomputable section

/-- The filter of the sets `S` such that above every element there is one from which on all elements
lie in `S`. On a directed order this is `atTop`. -/
def Filter.generic (α : Type*) [Preorder α] : Filter α where
  sets := {S | ∀ a, ∃ b ≥ a, Set.Ici b ⊆ S}
  univ_sets a := ⟨a, by simp⟩
  sets_of_superset hS le a := (hS a).imp fun _ => .imp_right (·.trans le)
  inter_sets hS hT a := by
    -- Go up first for `S`, and from there for `T`.
    obtain ⟨b, _, _⟩ := hS a
    obtain ⟨c, _, _⟩ := hT b
    exact ⟨c, by grind⟩

/-- Such a set is nonempty, so what holds generically holds somewhere. -/
instance {α : Type*} [Preorder α] [Nonempty α] : (generic α).NeBot :=
  forall_mem_nonempty_iff_neBot.1 fun _ h => (h (Classical.arbitrary α)).imp fun _ h => h.2 le_rfl

namespace ValuedModule

open Premodule

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ : Type} [Fintype ι] [Fintype κ]
  [Fintype μ] {A : M.Obj ι} {B : M.Obj κ} {X : M.Obj μ} {t : Matrix κ ι R}

/-! ### Covers -/

variable (X) in
/-- A cover of `X`: an object `Y` with a matrix `p` that maps it onto `X`, that is `p Y = X` said
without elements. The projection from `X ⊕ A` to `X` is an example. -/
structure Cover where
  /-- The arity of `Y`. -/
  {ν : Type}
  [fintype : Fintype ν]
  /-- The object `Y`. -/
  obj : M.Obj ν
  /-- The matrix `p`. -/
  map : Matrix μ ν R
  /-- The matrix `u * p` maps `Y` into `D` if and only if `u` maps `X` into `D`. For `u = 1` this
  says that `p Y` lies in `X` and in no smaller object, which is surjectivity without elements. -/
  onto : ∀ {ι} [Fintype ι] {u : Matrix ι μ R} {D}, u * map ∈ M.hom obj D ↔ u ∈ M.hom X D

attribute [instance] Cover.fintype

variable (X A) in
/-- Some cover `p : S → X` has matrices `a : S → A` and `j : A → S` with `a j = 1` and `p j = 0`.
The proof takes the direct sum `S = X ⊕ A`, its two projections and the inclusion of `A`. -/
theorem exists_cover_directSum [DecidableEq ι] :
    ∃ S : Cover X, ∃ a ∈ M.hom S.obj A, ∃ j ∈ M.hom A S.obj, a * j = 1 ∧ S.map * j = 0 := by
  -- Take the product `S` of the two blocks, with its inclusions and projections.
  classical
  obtain ⟨S, hS⟩ := M.exists_pi (Equiv.sumEquivSigmaBool μ ι).symm (Bool.rec X A)
  obtain ⟨hi, hp⟩ : submatrix 1 id Sum.inl ∈ M.hom X S ∧ selectionMatrix R .inl ∈ M.hom S X :=
    hS false
  obtain ⟨hj, ha⟩ : submatrix 1 id Sum.inr ∈ M.hom A S ∧ selectionMatrix R .inr ∈ M.hom S A :=
    hS true
  -- The first projection is onto, as the inclusion of `X` is a right inverse.
  refine ⟨⟨S, _, fun hu => ?_, (M.mul_mem · hp)⟩, _, ha, _, hj, ?_⟩
  · simpa [Matrix.mul_assoc, selectionMatrix_mul, submatrix_one _ Sum.inl_injective] using
      M.mul_mem hu hi
  · simp [selectionMatrix_mul, ← Matrix.ext_iff, Matrix.one_apply]

/-- **Sums split on a cover.** If `s` maps `X` into `t A + B`, then on some cover `p : Y → X` the
matrix `s * p` splits as `t a + b`, where `a` maps `Y` into `A` and `b` maps `Y` into `B`. Here `Y`
consists of the pairs `(x, a)` in `X ⊕ A` with `s x - t a ∈ B`; three modular laws and strict
monotonicity give `Y + (0 ⊕ A) = X ⊕ A`, so `Y` maps onto `X`. -/
theorem exists_cover_sub_mem {s : Matrix κ μ R} (hs : s ∈ M.hom X (M.mapSup A t B)) :
    ∃ Y : Cover X, ∃ a ∈ M.hom Y.obj A, s * Y.map - t * a ∈ M.hom Y.obj B := by
  -- Let `S` be the sum of `X` and `A`, with projections `p`, `a` and the inclusion `j` of `A`.
  classical
  obtain ⟨⟨S, p, onto⟩, a, ha, j, hj, aj, pj⟩ := exists_cover_directSum A X
  -- Let `Y` be the pairs `(x, a)` in `S` with `d (x, a) = s x - t a ∈ B`.
  let d := s * p - t * a
  let Y := M.infComap S d B
  obtain ⟨le, maps⟩ : 1 ∈ M.hom Y S ∧ d ∈ M.hom Y B := mem_infComap_self ..
  -- We have `d S + B ≤ t A + B` and `A ∩ j⁻¹ Y ≤ A ∩ t⁻¹ B`. So `Y` lacks in `S` at most the gain
  -- from `B` to `t A + B`, and adding `j A` to `Y` gains at least that: `j A + Y = S`.
  have image : 1 ∈ M.hom (M.mapSup S d B) (M.mapSup A t B) := by
    simpa [M.mem_mapSup, mem_mapSup_self] using
      sub_mem (onto.2 hs) (M.mul_mem (mem_mapSup_self ..).1 ha)
  have kernel : 1 ∈ M.hom (M.infComap A j Y) (M.infComap A t B) := by
    simpa [M.mem_infComap, mem_infComap_self, d, Matrix.sub_mul, Matrix.mul_assoc, aj, pj] using
      M.mul_mem maps (mem_infComap_self A j Y).2
  have all : M.mapSup A j Y = S := M.eq_of_val_le (by simp [M.mem_mapSup, hj, le]) <| by
    linarith [M.modular A j Y, M.modular S d B, M.modular A t B, M.val_mono image,
      M.val_mono kernel]
  -- As `p` vanishes on `j A`, it maps `Y` onto `X`.
  refine ⟨⟨Y, p, ?_⟩, a, by simpa using M.mul_mem ha le, maps⟩
  intros
  rw [← onto, ← all, M.mem_mapSup, Matrix.mul_assoc, pj]
  simp

/-! ### The forest of chains of covers -/

/-- The finite chains `Y₀ ← Y₁ ← ⋯ ← Yₙ`, each object a cover of the one before, with a given last
object. The first object `Y₀` is arbitrary, so that every object occurs. -/
inductive ChainTo : ∀ {ν : Type} [Fintype ν], M.Obj ν → Type 1
  | nil {ν : Type} [Fintype ν] (Y : M.Obj ν) : ChainTo Y
  | cons {ν : Type} [Fintype ν] {Y : M.Obj ν} : ChainTo Y → (c : Cover Y) → ChainTo c.obj

variable (M) in
/-- A finite chain `Y₀ ← Y₁ ← ⋯ ← Yₙ` of objects, each a cover of the one before. -/
structure Chain where
  /-- The arity of the last object. -/
  {ν : Type}
  [fintype : Fintype ν]
  /-- The last object. -/
  {obj : M.Obj ν}
  /-- The covers that lead to the last object. -/
  links : ChainTo obj

attribute [instance] Chain.fintype

/-- The chain extended by a cover of its last object. -/
abbrev Chain.extend (σ : M.Chain) (c : Cover σ.obj) : M.Chain := ⟨σ.links.cons c⟩

/-- A chain lies below its extensions by finitely many covers. -/
instance : Preorder M.Chain where
  le := Relation.ReflTransGen fun σ τ => ∃ c, σ.extend c = τ
  le_refl _ := .refl
  le_trans _ _ _ := .trans

instance : Nonempty M.Chain := ⟨⟨.nil (M.nonempty Unit).some⟩⟩

/- A property holds for *almost all* chains (`∀ᶠ σ in generic`) if every chain has an extension from
which on it holds. No measure is involved. -/
local notation "generic" => generic (Chain M)

/-- Suppose that at almost every chain (in the sense of `generic`) the property `P` passes to all
extensions by a cover and holds for one of them. Then `P` holds for almost all chains. -/
theorem eventually_of_extend {P : M.Chain → Prop}
    (h : ∀ᶠ σ in generic, (P σ → ∀ c, P (σ.extend c)) ∧ ∃ c, P (σ.extend c)) :
    ∀ᶠ σ in generic, P σ := by
  -- Extend a given `σ` to `τ` from which on the hypothesis holds, then by a cover `c` that gives
  -- `P`.
  show ∀ σ, ∃ τ ≥ σ, ∀ υ ≥ τ, P υ
  intro σ
  obtain ⟨τ, above, beyond⟩ := h σ
  obtain ⟨c, holds⟩ := (beyond Set.self_mem_Ici).2
  refine ⟨τ.extend c, above.tail ⟨c, rfl⟩, fun υ later => ?_⟩
  -- From there `P` passes along the further covers, one at a time.
  induction later with
  | refl => exact holds
  | tail earlier extend ih =>
    obtain ⟨c', rfl⟩ := extend
    exact (beyond (earlier.head ⟨c, rfl⟩)).1 ih c'

attribute [irreducible] Filter.generic

/-! ### Compatible families of rows -/

variable (M) in
/-- The compatible families of rows, from which the vectors of `W` are made. A family assigns to
each chain `σ` a row vector `w σ`, read as a linear form on the last object of `σ`. It is compatible
if, from some extension of each chain on, the extension of `σ` by a cover `p` has the row `w σ * p`,
the pull-back of the form. -/
def CompatibleRows : Submodule R (∀ σ : M.Chain, σ.ν → R) where
  carrier := {w | ∀ᶠ σ in generic, ∀ c, w (σ.extend c) = w σ ᵥ* c.map}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_vecMul]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, smul_vecMul]

/-- The matrix of a tuple `x` of compatible families at the chain `σ`: its `i`-th row is the value
of `x i` at `σ`. -/
def Chain.eval (σ : M.Chain) : (ι → M.CompatibleRows) →ₗ[R] Matrix ι σ.ν R :=
  (ofLinearEquiv R).toLinearMap ∘ₗ (LinearMap.proj σ ∘ₗ M.CompatibleRows.subtype).compLeft ι

omit [Fintype κ] in
/-- The action `t.onTuples` of a matrix on tuples of families, `x ↦ (∑ i, t k i • x i)ₖ`, is
multiplication by `t` at each chain. -/
theorem Chain.eval_onTuples (σ : M.Chain) (t : Matrix κ ι R) (x) :
    σ.eval (t.onTuples x) = t * σ.eval x := by
  ext
  simp [eval, onTuples_apply, Matrix.mul_apply]

omit [Fintype ι] in
/-- **Compatible choice.** Let `Q σ` be a property of matrices out of the last object of `σ`.
Suppose that at almost every `σ` a solution `a` gives the solution `a * p` at the extension by any
cover `p`, and that some extension has a solution. Then the matrices of some tuple of compatible
families are solutions at almost all chains. -/
theorem exists_eventually_eval {Q : ∀ σ : M.Chain, Matrix ι σ.ν R → Prop}
    (h : ∀ᶠ σ in generic,
      (∀ a c, Q σ a → Q (σ.extend c) (a * c.map)) ∧ ∃ c a, Q (σ.extend c) a) :
    ∃ x, ∀ᶠ σ in generic, Q σ (σ.eval x) := by
  -- Define `a σ` by recursion along the chain: keep a solution once it is found, and until then
  -- choose one if there is one.
  classical
  obtain ⟨a, a_extend⟩ : ∃ a : ∀ σ : M.Chain, Matrix ι σ.ν R, ∀ (σ : M.Chain) c, a (σ.extend c) =
      if Q σ (a σ) then a σ * c.map else Classical.epsilon (Q (σ.extend c)) :=
    ⟨fun σ => σ.links.rec (motive := fun {ν} _ _ _ => Matrix ι ν R) 0 fun σ c a =>
      if Q ⟨σ⟩ a then a * c.map else Classical.epsilon (Q ⟨σ.cons c⟩), fun _ _ => rfl⟩
  have solved : ∀ᶠ σ in generic, Q σ (a σ) := by
    refine eventually_of_extend (h.mono fun σ ⟨persists, c, solvable⟩ => ⟨?kept, c, ?found⟩)
    case kept => simp +contextual [a_extend, persists]
    case found =>
      rw [a_extend]
      exact iteInduction (persists _ c) fun _ => Classical.epsilon_spec solvable
  have compatible (i) : (a · i) ∈ M.CompatibleRows :=
    solved.mono fun σ h c => by simp [a_extend, h, mul_apply_eq_vecMul]
  exact ⟨fun i => ⟨_, compatible i⟩, solved⟩

variable (A) in
/-- The tuples of compatible families whose matrix at `σ` maps the last object of `σ` into `A`, for
almost all chains `σ`. Their classes in `W ^ ι` are the points of `A` (`points`). -/
def tuplesInto : Submodule R (ι → M.CompatibleRows) where
  carrier := {x | ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A}
  zero_mem' := by simp
  add_mem' h h' := (h.and h').mono fun _ h => by simp [h, add_mem]
  smul_mem' _ _ h := h.mono fun _ h => by simp [h, Submodule.smul_mem]

/-- **Matrices act on tuples of families.** A matrix `t` maps the object `A` into `B` if and only if
`x ↦ t x` takes `tuplesInto A` into `tuplesInto B`. -/
theorem mem_hom_iff_mapsTo : t ∈ M.hom A B ↔ ∀ x ∈ tuplesInto A, t.onTuples x ∈ tuplesInto B := by
  refine ⟨fun ht x hx => hx.mono fun σ mem => ?_, fun maps => by_contra fun fails => ?_⟩
  · simpa only [Chain.eval_onTuples] using M.mul_mem ht mem
  -- Let `t` fail to map `A` into `B`. A witness is a matrix `a` into `A` such that `t a` does not
  -- map into `B`. Some tuple `x` is a witness at almost all chains.
  classical
  let Witness (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ t * a ∉ M.hom σ.obj B
  obtain ⟨x, witness⟩ : ∃ x, ∀ᶠ σ in generic, Witness σ (σ.eval x) := by
    refine exists_eventually_eval (.of_forall fun σ => ⟨?persists, ?solvable⟩)
    -- As `p` is onto, `t * (a * p) = (t * a) * p` maps into `B` if and only if `t * a` does.
    case persists => simp [Witness, ← Matrix.mul_assoc, Cover.onto]
    -- The projection `a : Y ⊕ A → A` is a witness, since `t = t * a * j`.
    obtain ⟨S, a, ha, j, hj, aj, -⟩ := exists_cover_directSum A σ.obj
    exact ⟨S, a, ha, fun mem => fails (by simpa [Matrix.mul_assoc, aj] using M.mul_mem mem hj)⟩
  -- But at some of these chains `t x` maps into `B`.
  obtain ⟨σ, ⟨-, notMem⟩, mem⟩ := (witness.and (maps x (witness.mono fun _ => And.left))).exists
  exact notMem (by rwa [← σ.eval_onTuples])

/-! ### Points -/

variable (M) in
/-- The `R`-module `W` that represents `M`: each object of arity `ι` becomes a submodule of `W ^ ι`
(`points`). A vector is given by a family of rows, one for each chain of covers `Y₀ ← ⋯ ← Yₙ`
(`Chain`): a linear form on `Yₙ`, compatible with pull-back (`CompatibleRows`). A family is *null*
if it maps into each object of arity one (`tuplesInto`). Null families are set to zero, so that a
least object stands for `0`. For the subspaces of the `K ^ ι`, null means that at almost all chains
the form vanishes on `Yₙ`, which a nonzero row can do. For the lattices in the `K ^ ι` over a
discrete valuation ring, it means that the row is zero at almost all chains. In both cases `W` is
much larger than `K`, but inclusions and the two operations are the same. -/
def Carrier := M.CompatibleRows ⧸ ⨅ U : M.Obj Unit, (tuplesInto U).comap (.pi fun _ => .id)
deriving AddCommGroup, Module R

/-- The quotient map to `W = Carrier`: the vector of `W` that a compatible family of rows
represents. -/
def toCarrier : M.CompatibleRows →ₗ[R] M.Carrier := Submodule.mkQ _

omit [Fintype ι] in
theorem surjective_toCarrier :
    Function.Surjective fun x : ι → M.CompatibleRows => toCarrier ∘ x :=
  (Submodule.mkQ_surjective _).comp_left

/-- A family has the class zero if and only if it is null. -/
theorem toCarrier_eq_zero_iff {w} :
    toCarrier w = 0 ↔ ∀ U : M.Obj Unit, (fun _ => w) ∈ tuplesInto U :=
  (Submodule.Quotient.mk_eq_zero _).trans (Submodule.mem_iInf _)

/-- The submodule of `W ^ ι` that represents the object `A` of arity `ι`: the image of
`tuplesInto A` under the quotient map `toCarrier` by the null families. So a vector of `W ^ ι` is
given by one matrix for each chain `Y₀ ← ⋯ ← Yₙ` (`Chain`), with rows indexed by `ι`, and it lies in
`points A` if this matrix maps `Yₙ` into `A` for almost all chains (`Filter.generic`). For example,
if `Y₀ = A` take the composite `Yₙ → A`, and otherwise `0`. This is a general point of `A`: a matrix
`t` takes it to a point of `B` only if `t` maps `A` into `B`. -/
@[irreducible] def points (A : M.Obj ι) : Submodule R (ι → M.Carrier) :=
  (tuplesInto A).map (toCarrier.compLeft ι)

/-- The preimage of `points A` under the quotient map to `W ^ ι` is `tuplesInto A`: membership does
not depend on the representative. -/
theorem comap_points : (points A).comap (toCarrier.compLeft ι) = tuplesInto A := by
  -- It is enough that a tuple `z` of null families lies in `tuplesInto A`. It is the sum of the
  -- unit columns `e i` times its entries, and `e i` maps `U i = U ∩ (e i)⁻¹ A` into `A`, for any
  -- `U`.
  classical
  rw [points]
  refine Submodule.comap_map_eq_self fun z zero => ?_
  let e (i) := (1 : Matrix ι ι R).submatrix id fun _ : Unit => i
  let U (i) := M.infComap (M.nonempty Unit).some (e i) A
  have term (i) : (e i).onTuples (fun _ => z i) ∈ tuplesInto A :=
    mem_hom_iff_mapsTo.1 (mem_infComap_self ..).2 _
      (toCarrier_eq_zero_iff.1 (congrFun zero i) (U i))
  rw [← onTuples_one (R := R) z, onTuples_eq_sum_onTuples_submatrix (.sigmaPUnit ι)]
  exact sum_mem fun i _ => term i

/-! ### The embedding theorem -/

variable (M) in
/-- The subspaces of `W ^ ι`: the objects of `M` of arity `ι`, each read as the submodule `points A`
that it stands for. Not every submodule of `W ^ ι` is a subspace. -/
@[implicit_reducible] def Sub (ι : Type) [Fintype ι] : Type 1 := M.Obj ι

/-- An object is determined by the submodule of `W ^ ι` that it stands for: if `A` and `B` have the
same points, then the identity maps `A` into `B`. -/
theorem points_injective : Function.Injective (α := M.Sub ι) points := fun A B eq => by
  classical
  have le {A B : M.Sub ι} (eq : points A = points B) : 1 ∈ M.hom A B :=
    mem_hom_iff_mapsTo.2 (by simp [← comap_points, eq])
  exact M.eq_of_val_le (le eq) (M.val_mono (le eq.symm))

instance : SetLike (M.Sub ι) (ι → M.Carrier) where
  coe A := points A
  coe_injective := SetLike.coe_injective.comp points_injective

instance : AddSubgroupClass (M.Sub ι) (ι → M.Carrier) where
  add_mem {A} := (points A).add_mem
  zero_mem A := (points A).zero_mem
  neg_mem {A} := (points A).neg_mem

namespace Sub

/-- The relative image: the subspace `t A + B` of `W ^ κ`, for a matrix `t`. It replaces the image
`t A`, which need not be a subspace if `0` is not. -/
abbrev mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub κ := M.mapSup A t B

/-- The relative preimage: the subspace `A ∩ t⁻¹ B` of `W ^ ι`, for a matrix `t` (`mem_infComap`).
It replaces the preimage `t⁻¹ B`, which need not be a member of `M.Sub ι`: for `t = 0` it is all of
`W ^ ι`, and a family of lattices, say, has no largest member. -/
abbrev infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : M.Sub ι := M.infComap A t B

/-- The `R`-module of the matrices that map every vector of `A` into `B` (`mem_hom`). -/
abbrev hom (A : M.Sub ι) (B : M.Sub κ) : Submodule R (Matrix κ ι R) := M.hom A B

variable {A : M.Sub ι} {B : M.Sub κ}

/-- The class of a tuple `x` of compatible families lies in `A` if and only if, for almost all
chains `σ`, the matrix of `x` at `σ` maps the last object `σ.obj` into `A`. So the test does not
depend on the representative. -/
theorem toCarrier_comp_mem {x} :
    toCarrier ∘ x ∈ A ↔ ∀ᶠ σ in generic, σ.eval x ∈ M.hom σ.obj A :=
  SetLike.ext_iff.1 comap_points x

/-- **Matrices act on points.** A matrix lies in `A.hom B` if and only if it maps every vector of
`A` into `B`. It acts on tuples by `t.onTuples`, that is `x ↦ (∑ i, t k i • x i)ₖ`. -/
theorem mem_hom : t ∈ A.hom B ↔ ∀ x ∈ A, t.onTuples x ∈ B := by
  simpa only [surjective_toCarrier.forall, onTuples_comp, toCarrier_comp_mem]
    using! mem_hom_iff_mapsTo

/-- The vectors of `A ∩ t⁻¹ B` are the vectors of `A` that `t` maps into `B`. -/
@[simp] theorem mem_infComap {x} : x ∈ A.infComap t B ↔ x ∈ A ∧ t.onTuples x ∈ B := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  simp only [onTuples_comp, toCarrier_comp_mem, Chain.eval_onTuples, M.mem_infComap, eventually_and]

/-- The vectors of `t A + B` are the `t x + z` with `x ∈ A` and `z ∈ B`. -/
theorem mem_mapSup {y} : y ∈ A.mapSup t B ↔ ∃ x ∈ A, ∃ z ∈ B, t.onTuples x + z = y := by
  classical
  refine ⟨fun hy => ?_, ?sums⟩
  case sums =>
    -- The matrices `t` and `1` map `A` and `B` into `t A + B`.
    rintro ⟨x, hx, z, hz, rfl⟩
    obtain ⟨left, right⟩ := mem_mapSup_self A t B
    exact add_mem (mem_hom.1 left x hx) (by simpa using mem_hom.1 right z hz)
  -- Conversely, the matrix of a point `y` splits as `t a + b` on a cover, and the first terms `a`
  -- can be chosen compatibly.
  obtain ⟨y, rfl⟩ := surjective_toCarrier y
  let Splits (σ : M.Chain) (a) := a ∈ M.hom σ.obj A ∧ σ.eval y - t * a ∈ M.hom σ.obj B
  obtain ⟨x, splits⟩ : ∃ x, ∀ᶠ σ in generic, Splits σ (σ.eval x) := by
    apply exists_eventually_eval
    filter_upwards [eventually_all.2 fun k => (y k).2, toCarrier_comp_mem.1 hy] with σ rows mem
    have compatible (c) : (σ.extend c).eval y = σ.eval y * c.map := funext (rows · c)
    -- A splitting `a` pulls back along a cover `p`, as `y p - t (a p) = (y - t a) p`.
    have persists (a c) : Splits σ a → Splits (σ.extend c) (a * c.map) := by
      simp [Splits, compatible, ← Matrix.mul_assoc, ← Matrix.sub_mul, Cover.onto]
    have solvable : ∃ c a, Splits (σ.extend c) a := by
      simpa only [Splits, compatible] using exists_cover_sub_mem mem
    exact ⟨persists, solvable⟩
  -- So `x` is a point of `A` and `y - t x` is a point of `B`.
  obtain ⟨hx, hz⟩ : toCarrier ∘ x ∈ A ∧ toCarrier ∘ (y - t.onTuples x) ∈ B := by
    simpa only [toCarrier_comp_mem, map_sub, Chain.eval_onTuples, ← eventually_and] using splits
  exact ⟨_, hx, _, hz, by simp [onTuples_comp]⟩

end Sub

end ValuedModule
