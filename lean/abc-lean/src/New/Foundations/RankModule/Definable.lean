import New.Foundations.RankModule.Hom

/-!
# Definable subspaces and positive primitive formulas

This file names subspaces by matrices; steps 3 and 4 build and compare modules through these names.
Let `M` be a `RankModule` over a commutative ring `R`, with subspaces `U a` of `W`. A positive
primitive formula (`PPFormula`) is a pair of matrices `k`, `p` with a label `a j` for each column,
such that `[k; p]`, that is `k` stacked on `p`, is surjective. It defines `p (X ∩ ker k)` for the
box `X = ∏ j, U (a j)`; thus `k = (1 1)`, `p = (1 0)` define `U a ∩ U b`. Block matrices give
formulas for the two operations `t A + B` and `A ∩ t⁻¹ B` (`eval_mapSup`, `eval_infComap`).

A subspace of a power `W ^ ι` is *definable* from the `U a` (`IsDefinableFrom`) if the two
operations build it from them, `0` and the powers of `W`. Images, preimages, sums, intersections and
products of definable subspaces are definable. Main result (`PPFormula.exists_eval_eq`): over the
field of fractions of a domain, each definable subspace is defined by a formula over the domain, if
`0` and `W` are among the `U a`. The dimension of `p (X ∩ ker k)` is `dim [k; p] X - dim k X`
(`RankModule.dim_map_infKer`). So the dimensions of the *spans* `∑ j, v j • U (a j)`, the images of
boxes, determine those of all definable subspaces. `RankModule.GeneratedHom` and
`RankModule.LogVolume` use formulas.

Reference: pp formulas are closed under sums, meets, images and preimages: Prest, Purity, Spectra
and Localisation, 2009, §1.1 (pp conditions); Ziegler, Model theory of modules, 1984.
-/

namespace ValuedModule

variable {R : Type} [CommRing R] {M : RankModule R} {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ### Formulas -/

open Matrix in
/-- A positive primitive formula, as in the model theory of modules:
`∃ x, (∀ j, x j ∈ U (label j)) ∧ k x = 0 ∧ p x = y` in free variables `y` indexed by `ι`, where `k`
and `p` are matrices over `R` and the unary predicates `U a` are named by labels `a : T`. It is
given by `k`, `p` and a label for each of their columns. For example, `k = (1 1)` and `p = (1 0)`
with the labels `a`, `b` define `U a ∩ U b`. The matrix `[k; p]`, that is `k` stacked on `p`, is to
be surjective. The reason is that a formula will get a log volume from the covolumes of the images
of a lattice under `k` and `[k; p]` (`PPFormula.logVolume`), and these images must have full rank.
This is no restriction if some `U z` is zero: replace `[k; p]` by `[k 1 0; p 0 1]`, with the label
`z` on the new columns. -/
structure PPFormula (R : Type) [CommRing R] (T : Type*) (ι : Type) where
  /-- The index type of the bound variables `x j`, the columns of both matrices. -/
  {Var : Type}
  /-- The index type of the equations, the rows of `k`. -/
  {Eqn : Type}
  [fintypeVar : Fintype Var]
  [fintypeEqn : Fintype Eqn]
  /-- The label of each bound variable; it names the subspace over which the variable ranges. -/
  label : Var → T
  /-- The matrix `k` of the equations `k x = 0`. -/
  eqn : Matrix Eqn Var R
  /-- The matrix `p` that gives the free variables as `y = p x`. -/
  out : Matrix ι Var R
  /-- The matrix `[k; p]` is surjective over `R`. -/
  onto : (eqn.fromRows out).mulVec.Surjective

attribute [instance] PPFormula.fintypeVar PPFormula.fintypeEqn

namespace PPFormula

open Matrix

variable {T : Type*} (w : PPFormula R T ι) (t : Matrix κ ι R) (w' : PPFormula R T κ)

/-- The formula for the box `∏ i, U (a i)`: no equations, and the identity as output matrix `p`. -/
abbrev box [DecidableEq ι] (a : ι → T) : PPFormula R T ι where
  Eqn := Empty
  label := a
  eqn := 0
  out := 1
  onto y := ⟨y ∘ .inr, by simp [funext_iff]⟩

omit [Fintype ι] in
/-- The formula with the same matrices and the labels changed by `f`. -/
abbrev relabel {T'} (f : T → T') : PPFormula R T' ι := { w with label := f ∘ w.label }

/-- The matrix `[k; p]`: the equations `k` stacked on the output matrix `p`. -/
abbrev rows : Matrix (w.Eqn ⊕ ι) w.Var R := w.eqn.fromRows w.out

omit [Fintype ι] in
variable {w} in
/-- The matrix of the equations of a formula is surjective. -/
theorem surjective_eqn : w.eqn.mulVec.Surjective :=
  Sum.inl_injective.surjective_comp_right.comp w.onto

/-- The formula for the relative preimage `A ∩ t⁻¹ B`, where `w = (k, p)` defines `A` and
`w' = (k', p')` defines `B`: the equations are `k x = 0`, `k' x' = 0` and `t p x + p' x' = 0`, and
the output is `p x`. The sign of `x'` does not matter; with this sign the equations are the `rows`
of the formula for `t A + B`. -/
abbrev infComap : PPFormula R T ι where
  label := Sum.elim w.label w'.label
  eqn := (fromBlocks w.eqn 0 0 w'.eqn).fromRows (fromCols (t * w.out) w'.out)
  out := fromCols w.out 0
  onto := by
    -- Solve `k x = e`, `p x = y` first, then `k' x' = e'`, `t p x + p' x' = z`.
    simp only [Function.Surjective, Sum.forall_fun_iff_forall_elim]
    intro e e' z y
    obtain ⟨x, eq⟩ := w.onto (Sum.elim e y)
    obtain ⟨x', eq'⟩ := w'.onto (Sum.elim e' (z - (t * w.out) *ᵥ x))
    exact ⟨Sum.elim x x', by simp_all [Sum.elim_eq_iff, fromBlocks_mulVec]⟩

/-- The formula for the relative image `t A + B`, where `w = (k, p)` defines `A` and `w' = (k', p')`
defines `B`: the equations are `k x = 0` and `k' x' = 0`, and the output is `t p x + p' x'`. Its
`rows` are the equations of the formula for `A ∩ t⁻¹ B`, so they are surjective. -/
abbrev mapSup : PPFormula R T κ where
  label := Sum.elim w.label w'.label
  eqn := fromBlocks w.eqn 0 0 w'.eqn
  out := fromCols (t * w.out) w'.out
  onto := (w.infComap t w').surjective_eqn

variable {S : Type} [CommRing S] (σ : R →+* S) {N : RankModule S} (U : T → N.Sub Unit)

/-- The subspace `p (X ∩ ker k)` of `W ^ ι` that a formula `w` over `R` defines in a rank module
over `S`, along a ring map `σ : R → S`. Here `k = w.eqn`, `p = w.out`, and `X = ∏ j, U (w.label j)`:
each label `a` is read as the subspace `U a` of `W`. -/
noncomputable def eval : N.Sub ι :=
  ((Sub.box fun j => U (w.label j)).infKer (w.eqn.map σ)).map (w.out.map σ)

/-- The formula of a box defines the subspace `∏ i, U (a i)`. -/
theorem eval_box [DecidableEq ι] (a : ι → T) : (box a).eval σ U = Sub.box fun i => U (a i) := by
  simp [eval, Sub.infKer]

/-- If `w` defines `A` and `w'` defines `B`, then `w.mapSup t w'` defines `t A + B`. -/
theorem eval_mapSup : (w.mapSup t w').eval σ U = (w.eval σ U).mapSup (t.map σ) (w'.eval σ U) := by
  -- Let `A = p (X ∩ ker k)` and `B = p' (X' ∩ ker k')`. Then `t A + B` is the image under
  -- `(t p, p')` of `(X ∩ ker k) × (X' ∩ ker k')`, which is `(X × X') ∩ ker [k 0; 0 k']`.
  unfold eval
  rw [← Sub.map_directSum_mul_fromCols, ← Sub.infKer_directSum_fromBlocks]
  -- These are the box and the matrices of `w.mapSup t w'`, as `σ` acts block by block.
  simp [Sub.box_sum, Function.comp_def, fromBlocks_map, fromCols_map, Matrix.map_mul]

/-- If `w` defines `A` and `w'` defines `B`, then `w.infComap t w'` defines `A ∩ t⁻¹ B`. -/
theorem eval_infComap :
    (w.infComap t w').eval σ U = (w.eval σ U).infComap (t.map σ) (w'.eval σ U) := by
  -- Let `A = p (X ∩ ker k)` and `B = p' (X' ∩ ker k')`. Then `A ∩ t⁻¹ B` is the image under
  -- `(p, 0)` of the kernel of `(t p, p')` on
  -- `(X ∩ ker k) × (X' ∩ ker k') = (X × X') ∩ ker [k 0; 0 k']`. The two kernels meet in the kernel
  -- of the stacked matrix.
  unfold eval
  rw [← Sub.map_infKer_directSum, ← Sub.infKer_directSum_fromBlocks, ← Sub.infKer_fromRows]
  -- These are the box and the matrices of `w.infComap t w'`, as `σ` acts block by block.
  simp [Sub.box_sum, Function.comp_def, fromRows_map, fromBlocks_map, fromCols_map, Matrix.map_mul]

end PPFormula

/-! ### Definable subspaces -/

/-- The subspaces *definable* from a set `𝒰` of subspaces of `W`: those that the operations
`t A + B` and `A ∩ t⁻¹ B` build from members of `𝒰`, zero subspaces and whole powers `W ^ ι`.
Examples are `U ∩ (U' + U'')` in `W` and `{(x, x + y) : x ∈ U, y ∈ U'}` in `W ^ 2`, for `U`, `U'`,
`U''` in `𝒰`. The set `𝒰` *generates* the rank module when these subspaces are dense. -/
inductive IsDefinableFrom (𝒰 : Set (M.Sub Unit)) : ∀ {ι : Type} [Fintype ι], M.Sub ι → Prop
  | of_mem {U} : U ∈ 𝒰 → IsDefinableFrom 𝒰 U
  | bot {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊥ : M.Sub ι)
  | top {ι : Type} [Fintype ι] : IsDefinableFrom 𝒰 (⊤ : M.Sub ι)
  | mapSup {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.mapSup t B)
  | infComap {ι κ : Type} [Fintype ι] [Fintype κ] {A : M.Sub ι} {B : M.Sub κ} :
    IsDefinableFrom 𝒰 A → ∀ t, IsDefinableFrom 𝒰 B → IsDefinableFrom 𝒰 (A.infComap t B)

namespace IsDefinableFrom

variable {𝒰 : Set (M.Sub Unit)} {A B : M.Sub ι}

theorem map (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.map t) :=
  hA.mapSup t bot

theorem infKer (hA : IsDefinableFrom 𝒰 A) (t : Matrix κ ι R) : IsDefinableFrom 𝒰 (A.infKer t) :=
  hA.infComap t bot

theorem comap (hA : IsDefinableFrom 𝒰 A) (t : Matrix ι κ R) : IsDefinableFrom 𝒰 (A.comap t) :=
  top.infComap t hA

theorem sup (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) : IsDefinableFrom 𝒰 (A ⊔ B) :=
  hA.mapSup _ hB

theorem inf (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) : IsDefinableFrom 𝒰 (A ⊓ B) :=
  hA.infComap _ hB

/-- Finite intersections of definable subspaces are definable, the empty one included. -/
theorem iInf {J : Type*} [Finite J] {A : J → M.Sub ι} (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) :
    IsDefinableFrom 𝒰 (⨅ j, A j) :=
  InfClosed.iInf_mem (s := {B | IsDefinableFrom 𝒰 B}) (fun _ hB _ => inf hB) top hA

/-- A product of finitely many definable subspaces is definable, as it is the intersection of their
preimages under the projections to the blocks. -/
theorem pi {μ : κ → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι} {A : ∀ j, M.Sub (μ j)}
    (hA : ∀ j, IsDefinableFrom 𝒰 (A j)) : IsDefinableFrom 𝒰 (Sub.pi e A) := by
  convert iInf fun j => (hA j).comap (.selectionMatrix R (e ∘ .mk j))
  simp [Sub.ext_iff, RankModule.mem_iInf]

theorem directSum {B : M.Sub κ} (hA : IsDefinableFrom 𝒰 A) (hB : IsDefinableFrom 𝒰 B) :
    IsDefinableFrom 𝒰 (A.directSum B) := pi (Bool.rec hA hB)

theorem box {U : ι → M.Sub Unit} (hU : ∀ i, IsDefinableFrom 𝒰 (U i)) :
    IsDefinableFrom 𝒰 (Sub.box U) := pi hU

end IsDefinableFrom

/-- **Clearing denominators.** In a rank module over the field of fractions of `R`, let `0`,
`W` and the members of `𝒰` be among the subspaces `U a`. Then every subspace definable from `𝒰` is
defined from the `U a` by a formula over `R`. -/
theorem PPFormula.exists_eval_eq {K : Type} {T : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {N : RankModule K} {U : T → N.Sub Unit} {𝒰}
    (among : 𝒰 ∪ {⊥, ⊤} ⊆ Set.range U) {A : N.Sub ι} (definable : IsDefinableFrom 𝒰 A) :
    ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = A := by
  -- Powers of the `U a` are boxes.
  classical
  have pow {ι : Type} [Fintype ι] {V} (mem : V ∈ 𝒰 ∪ {⊥, ⊤}) :
      ∃ w : PPFormula R T ι, w.eval (algebraMap R K) U = V.pow ι := by
    obtain ⟨a, rfl⟩ := among mem
    exact ⟨box fun _ => a, eval_box ..⟩
  -- For an operation along `t` take a multiple `t' = c t` with entries in `R`; the unit `c` does
  -- not change the result.
  induction definable with
  | of_mem mem => simpa using pow (ι := Unit) (.inl mem)
  | bot => simpa using pow (V := ⊥) (by simp)
  | top => simpa using pow (V := ⊤) (by simp)
  | mapSup _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.mapSup t' w', by rw [eval_mapSup, eq, Sub.mapSup_smul_of_isUnit unit]⟩
  | infComap _ t _ hA hB =>
    obtain ⟨⟨w, rfl⟩, w', rfl⟩ := And.intro hA hB
    obtain ⟨c, t', unit, eq : t'.map _ = c • t⟩ := t.exists_mapAlgebraMap_eq_smul (O := R)
    exact ⟨w.infComap t' w', by rw [eval_infComap, eq, Sub.infComap_smul_of_isUnit unit]⟩

end ValuedModule
