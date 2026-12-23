import New.Foundations.RankModule.Operations

/-!
# Direct sums, products, boxes and powers of subspaces

This file gives the rules for products of subspaces. They matter because a sum `∑ i, v i • U i`, for
the columns `v i` of a matrix `v`, is the image `v (∏ i, U i)` of a product, and the Gaussian model
(step 3) is built from the dimensions and log volumes of such sums. Let `M` be a `ValuedModule` over
a commutative ring `R`, whose subspaces `M.Sub ι` are chosen submodules of the powers `W ^ ι`. When
`e` splits the coordinates `ι` into blocks, `pi e S` is the product of subspaces `S j` of the
blocks, and `directSum` is the case of two blocks. A *box* is a product `∏ i, U i` of subspaces of
`W` itself, and a *power* `U ^ ι` is a box with equal sides. Statements that mention `0`, `W ^ ι` or
an image declare `M` anew as a `RankModule`, where these are subspaces.

The main fact is that a matrix maps a product into `B` if and only if each block of its columns maps
the corresponding factor into `B` (`mem_pi_hom`). So a product is characterised by its inclusions
and projections (`eq_pi_iff`), which `RankModule.Hom` uses. The first section, three lemmas on
direct sums, is independent of the rest.
-/

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ ν J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] [Fintype J]
  {B : M.Sub κ}

/- With these lemmas `simp` turns an identity of subspaces into a statement about the blocks of a
tuple. -/
attribute [local simp] mem_hom mem_mapSup mem_map onTuples_fromCols Sum.exists_fun_iff_exists_elim

/-! ### Direct sums -/

section Sum

/- The first two lemmas write the two operations on images `p X` and `q Y` again as images, of
`X ⊕ Y` and of the kernel of the block row `(t p, q)` on it. They are used for formulas
(`RankModule.Definable`) and for the degree of a subspace in step 4
(`Model.Adelic.Degree.SlopeInequality`, `Place.Pairing`). -/
variable {M : RankModule R} (X : M.Sub μ) (p : Matrix ι μ R) (t : Matrix κ ι R) (Y : M.Sub ν)
  (q : Matrix κ ν R)

/-- We have `(t p, q) (X ⊕ Y) = t (p X) + q Y`. -/
theorem map_directSum_mul_fromCols :
    (X.directSum Y).map ((t * p).fromCols q) = (X.map p).mapSup t (Y.map q) := by
  simp [Sub.ext_iff, onTuples_mul, and_assoc]

/-- The subspace `p X ∩ t⁻¹ (q Y)` is the set of the `p x` for the pairs `(x, y)` in `X ⊕ Y` with
`t p x + q y = 0`. -/
theorem map_infKer_directSum :
    ((X.directSum Y).infKer ((t * p).fromCols q)).map (p.fromCols 0) =
      (X.map p).infComap t (Y.map q) := by
  -- As `q Y = (-q) Y`, both sides consist of the `p x` with `x ∈ X`, `y ∈ Y`, `-(q y) = t p x`.
  rw [← map_smul_of_isUnit isUnit_one.neg q Y]
  simp [Sub.ext_iff, onTuples_mul, add_eq_zero_iff_neg_eq']
  grind

/-- The solutions of `p x = 0`, `q y = 0` in `X ⊕ Y` are the pairs of a solution in `X` and a
solution in `Y`. -/
theorem infKer_directSum_fromBlocks :
    (X.directSum Y).infKer (fromBlocks p 0 0 q) = (X.infKer p).directSum (Y.infKer q) := by
  simp [Sub.ext_iff, ← fromRows_fromCols_eq_fromBlocks, onTuples_fromRows, Sum.elim_eq_zero_iff,
    and_and_and_comm]

end Sum

/-! ### Products -/

section Pi

variable {τ : J → Type} [∀ j, Fintype (τ j)] {e : (Σ j, τ j) ≃ ι} {S S' : ∀ j, M.Sub (τ j)}

@[gcongr] theorem pi_mono (h : ∀ j, S j ≤ S' j) : pi e S ≤ pi e S' := by
  simp_all [le_def]

/-- Products are intersected factor by factor. -/
theorem pi_inf_pi : pi e S ⊓ pi e S' = pi e fun j => S j ⊓ S' j := by
  simp [Sub.ext_iff, forall_and]

@[simp] theorem pi_bot {M : RankModule R} : pi e (fun _ => ⊥) = (⊥ : M.Sub ι) := by
  simp [Sub.ext_iff, funext_iff, e.surjective.forall, Sigma.forall]

@[simp] theorem pi_top {M : RankModule R} : pi e (fun _ => ⊤) = (⊤ : M.Sub ι) := by
  simp [Sub.ext_iff]

/-- A matrix maps a product into `B` if and only if each block of its columns,
`t.submatrix id (e ∘ .mk j)`, maps the corresponding factor `S j` into `B`. For two blocks:
`(t₁ t₂)` maps `A × A'` into `B` if and only if `t₁ A ≤ B` and `t₂ A' ≤ B`. -/
theorem mem_pi_hom {t : Matrix κ ι R} :
    t ∈ (pi e S).hom B ↔ ∀ j, t.submatrix id (e ∘ .mk j) ∈ (S j).hom B := by
  classical
  refine ⟨fun h j => ?_, fun h => mem_hom.2 fun x hx => ?_⟩
  · -- A block of `t` is `t` after the inclusion of a factor.
    let inclusion := (1 : Matrix ι ι R).submatrix id (e ∘ .mk j)
    have includes : inclusion ∈ (S j).hom (pi e S) := ((M.exists_pi e S).choose_spec j).1
    have block : t * inclusion = t.submatrix id (e ∘ .mk j) := mul_submatrix_one (.refl _) ..
    exact block ▸ M.mul_mem h includes
  · rw [onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (h j) _ (mem_pi.1 hx j)

/-- A subspace `P` is the product of the `S j` if and only if the inclusion of each block of
coordinates maps `S j` into `P` and the projection to it maps `P` into `S j`. The inclusion is the
first matrix below, the columns of the identity that belong to the block; the projection is the
second. -/
theorem eq_pi_iff [DecidableEq ι] {P : M.Sub ι} : P = pi e S ↔ ∀ j,
    (1 : Matrix ι ι R).submatrix id (e ∘ .mk j) ∈ (S j).hom P ∧
      selectionMatrix R (e ∘ .mk j) ∈ P.hom (S j) := by
  rw [forall_and, ← mem_pi_hom, one_mem_hom_iff_le, le_antisymm_iff, and_comm]
  simp [le_def, forall_comm (α := J)]

end Pi

/-! ### Boxes and powers -/

section Box

variable {S S' : ι → M.Sub Unit}

@[gcongr] theorem box_mono (h : ∀ i, S i ≤ S' i) : box S ≤ box S' := pi_mono h

/-- A box over two sets of coordinates is the direct sum of two boxes. -/
theorem box_sum (S : ι ⊕ κ → M.Sub Unit) : box S = (box (S ∘ .inl)).directSum (box (S ∘ .inr)) := by
  simp [Sub.ext_iff]

@[simp] theorem box_unit (S : Unit → M.Sub Unit) : box S = S () :=
  ext fun _ => mem_box.trans Unique.forall_iff

/-- A matrix maps a box into `B` if and only if its `i`-th column maps the side `S i` into `B` for
all `i`. -/
theorem mem_box_hom {t : Matrix κ ι R} :
    t ∈ (box S).hom B ↔ ∀ i, replicateCol Unit (t · i) ∈ (S i).hom B := mem_pi_hom

@[simp] theorem pow_unit (U : M.Sub Unit) : U.pow Unit = U := box_unit _

/-- Every matrix maps `U ^ ι` into `U ^ κ`. -/
theorem mem_pow_hom_pow (t : Matrix κ ι R) (U : M.Sub Unit) : t ∈ (U.pow ι).hom (U.pow κ) :=
  mem_hom.2 fun _ hx => mem_box.2 fun _ => Submodule.sum_smul_mem _ _ fun i _ => mem_box.1 hx i

variable {M : RankModule R}

@[simp] theorem bot_pow : (⊥ : M.Sub Unit).pow ι = ⊥ := pi_bot

@[simp] theorem top_pow : (⊤ : M.Sub Unit).pow ι = ⊤ := pi_top

/-- We have `t (U ^ ι) ≤ U ^ κ` for every matrix `t`. -/
theorem map_pow_le (t : Matrix κ ι R) (U : M.Sub Unit) : (U.pow ι).map t ≤ U.pow κ :=
  map_le_iff_mem_hom.2 (mem_pow_hom_pow t U)

end Box

end ValuedModule.Sub
