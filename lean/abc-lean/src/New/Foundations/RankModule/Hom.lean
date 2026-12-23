import New.Foundations.RankModule.Products
import Lib.LinearAlgebra.Denominator.FractionField

/-!
# Lax functions, reductions and maps of valued modules

This file defines the morphisms of the folder; they are functions on subspaces and need not come
from linear maps. Reductions model reduction modulo a prime (step 4); maps of valued modules carry
the symmetries of the Gaussian model (step 3). Let `M`, `N` be valued modules over rings `R`, `S`,
with ring maps `R ← O → S`. Their subspaces are chosen submodules of the powers `W ^ ι`, stable
under the two operations `t A + B` and `A ∩ t⁻¹ B`, each with a real value `val`.

A function `f` on subspaces is *lax* (`IsLax`) if `t A ≤ B` implies `t (f A) ≤ f B` for all matrices
`t` over `O`. It then commutes with finite products (`IsLax.map_pi`), and with the two operations up
to an inclusion. A `Reduction` is a lax function that preserves differences of values. The example
is `A ↦ (A ∩ Oⁿ) mod π` on the subspaces of `Kⁿ`, for a discrete valuation ring `O` with fraction
field `K`. It does not keep the operations: `t = (π)` maps `K` onto `K` but is zero modulo `π`. A
*map of valued modules* (`Hom`) is a reduction without change of scalars that commutes with
`A ∩ t⁻¹ B`, hence with `t A + B` (`Hom.app_mapSup`); it is not the image `A.map t`, nor the set of
matrices `A.hom B`. A monoid `G` acts by a homomorphism `G →* M.Hom M`.
-/

namespace ValuedModule

variable {R : Type} [CommRing R] {M N : ValuedModule R} {ι κ J : Type}
  [Fintype ι] [Fintype κ] [Fintype J] {O S : Type} [CommRing O] [CommRing S] [Algebra O R]

/-! ### Lax functions -/

section Lax

variable {N : ValuedModule S} (σ : O →+* S) (f : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι)

/-- A function `f` on subspaces of all powers is lax if `t A ≤ B` implies `t (f A) ≤ f B` for every
matrix `t` over `O`, which acts on the source as `R` is an `O`-algebra and through `σ : O → S` on
the target. Such a function commutes with `t A + B` and `A ∩ t⁻¹ B` up to an inclusion. An example
is `A ↦ A ∩ Oⁿ` modulo a prime of `O`, for subspaces `A` of `Kⁿ` over the field of fractions
`R = K`. -/
structure IsLax : Prop where
  /-- A matrix over `O` that maps `A` into `B` maps `f A` into `f B`. -/
  mem_hom : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι O) {A : M.Sub ι} {B : M.Sub κ},
    t.mapAlgebraMap R ∈ A.hom B → t.map σ ∈ (f A).hom (f B)

variable {σ f}

/-- A function with `f (A ∩ t⁻¹ B) ≤ f A ∩ t⁻¹ (f B)` for all `A`, `t`, `B` is lax, since `t A ≤ B`
gives `A = A ∩ t⁻¹ B`. -/
theorem IsLax.of_le_infComap
    (le : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι O) B,
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B)) : IsLax σ f where
  mem_hom t A B maps := by
    rw [← Sub.infComap_eq_left maps]
    exact (Sub.le_infComap_iff.1 (le A t B)).2

variable (h : IsLax σ f)
include h

open Matrix

/-- A lax function is monotone. -/
theorem IsLax.monotone : Monotone (f (ι := ι)) := fun A B => by
  classical
  simpa [Sub.one_mem_hom_iff_le] using h.mem_hom (1 : Matrix ι ι O) (A := A) (B := B)

/-- A lax function satisfies `t (f A) + f B ≤ f (t A + B)`. -/
theorem IsLax.mapSup_le (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    (f A).mapSup (t.map σ) (f B) ≤ f (A.mapSup (t.mapAlgebraMap R) B) :=
  Sub.mapSup_le_iff.2 ⟨h.mem_hom t (Sub.mem_hom_mapSup _ _ _), h.monotone (Sub.right_le_mapSup ..)⟩

/-- A lax function satisfies `f (A ∩ t⁻¹ B) ≤ f A ∩ t⁻¹ (f B)`. -/
theorem IsLax.le_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    f (A.infComap (t.mapAlgebraMap R) B) ≤ (f A).infComap (t.map σ) (f B) :=
  Sub.le_infComap_iff.2 ⟨h.monotone (Sub.infComap_le_left ..),
    h.mem_hom t (Sub.mem_hom_infComap _ _ _)⟩

/-- A lax function commutes with finite products of subspaces. -/
theorem IsLax.map_pi {μ : J → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι)
    (A : ∀ j, M.Sub (μ j)) :
    f (Sub.pi e A) = Sub.pi e fun j => f (A j) := by
  -- Apply laxness to the inclusions of the factors and to the projections.
  classical
  refine Sub.eq_pi_iff.2 fun j => ?_
  obtain ⟨into, onto⟩ := (Sub.eq_pi_iff (P := Sub.pi e A)).1 rfl j
  constructor
  · -- The inclusion maps `A j` into the product, so `f (A j)` into `f` of the product.
    simpa [← submatrix_map] using h.mem_hom ((1 : Matrix ι ι O).submatrix id (e ∘ .mk j))
      (by simpa [← submatrix_map] using into)
  · -- The projection maps the product into `A j`.
    simpa [selectionMatrix_map] using h.mem_hom (selectionMatrix O (e ∘ .mk j))
      (by simpa [selectionMatrix_map] using onto)

/-- A lax function commutes with direct sums `A ⊕ B`. -/
theorem IsLax.map_directSum (A : M.Sub ι) (B : M.Sub κ) :
    f (A.directSum B) = (f A).directSum (f B) :=
  (h.map_pi ..).trans (congrArg _ (funext (Bool.rec rfl rfl)))

/-- A lax function commutes with boxes `∏ i, U i`. -/
theorem IsLax.map_box (U : ι → M.Sub Unit) : f (Sub.box U) = Sub.box fun i => f (U i) :=
  h.map_pi _ U

end Lax

/-! ### Reductions -/

open MetricLattice

variable (M) in
/-- A reduction of `M` (over the `O`-algebra `R`) to `N` (over `S`) along `σ : O →+* S`: a lax
function on subspaces that preserves differences of values in each power. It imitates
`A ↦ (A ∩ Oⁿ) mod 𝔭` for subspaces `A` of `Kⁿ`, with `O` a discrete valuation ring, `R = K` its
fraction field and `𝔭` its maximal ideal. It need not come from a linear map. Only differences are
kept, so that `A ↦ π A` on `O`-lattices, which lowers all log volumes in `K ^ ι` by `|ι|`, is
covered too. The name comes from the example: the notion also covers the passage from `K` to its
completion (`PlaceModule.IntegralStructure`) and all maps of valued modules (`Hom`). -/
structure Reduction (σ : O →+* S) (N : ValuedModule S) where
  /-- The function on subspaces: `app A` is the reduction of `A`. -/
  app : ∀ {ι : Type} [Fintype ι], M.Sub ι → N.Sub ι
  /-- If a matrix `t` over `O` maps `A` into `B`, then `σ(t)` maps `app A` into `app B`. -/
  isLax : IsLax σ app
  /-- All values in `W ^ ι` change by one constant. -/
  val_sub : ∀ {ι} [Fintype ι] (A B : M.Sub ι), val (app A) - val (app B) = val A - val B

namespace Reduction

variable {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)

/-- A reduction does not increase distances. -/
theorem dist_app_le (A B : M.Sub ι) : dist (r.app A) (r.app B) ≤ dist A B :=
  dist_apply_le_of_val_sub_le r.isLax.monotone (r.val_sub ..).le

@[fun_prop] theorem continuous_app : Continuous (r.app (ι := ι)) :=
  (LipschitzWith.mk_one r.dist_app_le).continuous

/-- A reduction misses `A ∩ t⁻¹ B` and `t A + B` by the same amount, for a matrix `t` over `O`. For
`t = (p)`, `A = W` and `B = 0` over `ℚ`, modulo `p` the kernel gains the dimension that the image
loses. -/
theorem dist_app_infComap (A : M.Sub ι) (t : Matrix κ ι O) (B) :
    dist (r.app (A.infComap (t.mapAlgebraMap R) B)) ((r.app A).infComap (t.map σ) (r.app B)) =
      dist (r.app (A.mapSup (t.mapAlgebraMap R) B)) ((r.app A).mapSup (t.map σ) (r.app B)) := by
  -- Both pairs are comparable by laxness. Use the modular law before and after the reduction.
  have before := val_mapSup_add_val_infComap A (t.mapAlgebraMap R) B
  have after := val_mapSup_add_val_infComap (r.app A) (t.map σ) (r.app B)
  rw [dist_of_le (r.isLax.le_infComap A t B), dist_comm, dist_of_le (r.isLax.mapSup_le A t B)]
  linarith [r.val_sub A (A.infComap (t.mapAlgebraMap R) B),
    r.val_sub (A.mapSup (t.mapAlgebraMap R) B) B]

/-- A reduction commutes with powers `U ^ ι`. -/
theorem app_pow (U : M.Sub Unit) : r.app (U.pow ι) = (r.app U).pow ι := r.isLax.map_box _

end Reduction

/-! ### Maps of valued modules -/

variable (M N) in
/-- A map of valued modules over `R`: a reduction along the identity of `R` that commutes with
`A ∩ t⁻¹ B`. So it commutes with `t A + B` and keeps the distance `val (A + B) - val (A ∩ B)` of
subspaces. An example is `A ↦ A ⊕ A`, from `W = K ^ d` to `W = K ^ (2 d)`; it keeps values, which
are the dimensions divided by `d` and by `2 d` (`RankModule`). -/
structure Hom extends M.Reduction (.id R) N where
  /-- The function commutes with relative preimages `A ∩ t⁻¹ B`; this makes it lax. -/
  app_infComap : ∀ {ι κ} [Fintype ι] [Fintype κ] (A : M.Sub ι) (t : Matrix κ ι R) B,
    app (A.infComap t B) = (app A).infComap t (app B)
  isLax := .of_le_infComap fun A t B => (app_infComap A t B).le

namespace Hom

@[ext] theorem ext {φ ψ : M.Hom N} (h : ∀ ι [Fintype ι] (A : M.Sub ι), φ.app A = ψ.app A) :
    φ = ψ := by
  obtain ⟨⟨⟩⟩ := φ
  obtain ⟨⟨⟩⟩ := ψ
  congr
  exact funext₃ h

/-- The maps from a valued module to itself form a monoid under composition. -/
instance : Monoid (M.Hom M) where
  one :=
    { app A := A
      app_infComap _ _ _ := rfl
      val_sub _ _ := rfl }
  mul φ ψ :=
    { app A := φ.app (ψ.app A)
      app_infComap A t B := by rw [ψ.app_infComap, φ.app_infComap]
      val_sub A B := by rw [φ.val_sub, ψ.val_sub] }
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

@[simp] theorem one_app (A : M.Sub ι) : (1 : M.Hom M).app A = A := rfl

@[simp] theorem mul_app (φ ψ : M.Hom M) (A : M.Sub ι) : (φ * ψ).app A = φ.app (ψ.app A) := rfl

variable (φ : Hom M N)

/-- A map of valued modules commutes with relative images `t A + B`, since it misses them by as much
as it misses `A ∩ t⁻¹ B`. -/
theorem app_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B) :
    φ.app (A.mapSup t B) = (φ.app A).mapSup t (φ.app B) :=
  dist_eq_zero.1 <| (φ.dist_app_infComap A t B).symm.trans (dist_eq_zero.2 (φ.app_infComap A t B))

/-- A map of valued modules preserves intersections. -/
theorem app_inf (A B : M.Sub ι) : φ.app (A ⊓ B) = φ.app A ⊓ φ.app B := φ.app_infComap ..

/-- A map of valued modules preserves sums. -/
theorem app_sup (A B : M.Sub ι) : φ.app (A ⊔ B) = φ.app A ⊔ φ.app B := φ.app_mapSup ..

end Hom

/-- The reduction `r` is equivariant for the maps `φ` of `M` and `ψ` of `N` to themselves:
`r (φ A) = ψ (r A)` for all subspaces `A` of all powers. In use `φ` and `ψ` are the maps by which
one symmetry acts on `M` and on `N`. -/
def Reduction.IsEquivariant {σ : O →+* S} {N : ValuedModule S} (r : M.Reduction σ N)
    (φ : M.Hom M) (ψ : N.Hom N) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : M.Sub ι), r.app (φ.app A) = ψ.app (r.app A)

end ValuedModule
