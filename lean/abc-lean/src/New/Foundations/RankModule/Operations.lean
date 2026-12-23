import New.Foundations.RankModule.Defs

/-!
# Rules for images and preimages of subspaces

This file collects the elementary rules of calculation with subspaces, used without comment in steps
3 to 8. Let `M` be a `ValuedModule` over a commutative ring `R`. Its subspaces `M.Sub ι` are chosen
submodules of `W ^ ι`, where `W = M.Carrier`; those of `W` itself are `M.Sub Unit`, read as
submodules of `W` by `toSubmodule`. A matrix `t` acts by `t.onTuples`, that is
`x ↦ (∑ i, t k i • x i)ₖ`.

* `A.mapSup t B` is the *relative image* `t A + B`, `A.infComap t B` the *relative preimage*
  `A ∩ t⁻¹ B`, and `A.hom B` the module of the `t` with `t A ≤ B`.
* `pi e A`, `A.directSum B`, `box U` and `U.pow ι` are `∏ j, A j`, `A ⊕ B`, `∏ i, U i` and `U ^ ι`.
* `A.map t`, `B.comap t` and `A.infKer t` are `t A`, `t⁻¹ B` and `A ∩ ker t`.

The last three need least and greatest subspaces, which are then `0` and `W ^ ι` (`mem_bot`,
`mem_top`). Among the lattices in `K ^ ι` over a valuation ring there are none, which is why the
relative operations are the basic ones. After the membership lemmas come the known identities
between submodules, such as `mapSup_le_iff`, `gc_map_comap` and `infComap_map`.
-/

namespace ValuedModule.Sub

open Matrix

variable {R : Type} [CommRing R] {M : ValuedModule R} {ι κ μ J : Type}
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
  {A A' : M.Sub ι} {B B' : M.Sub κ} {U V : M.Sub Unit} {t : Matrix κ ι R}

/-! ### Membership -/

section Membership

@[ext] theorem ext (h : ∀ x, x ∈ A ↔ x ∈ A') : A = A' := SetLike.ext h

theorem le_def : A ≤ A' ↔ ∀ x ∈ A, x ∈ A' := Iff.rfl

/-- The meet of two subspaces is their intersection. -/
@[simp] theorem mem_inf {x} : x ∈ A ⊓ A' ↔ x ∈ A ∧ x ∈ A' := mem_infComap.trans (by simp)

/-- The join of two subspaces is their sum as submodules. -/
theorem mem_sup {x} : x ∈ A ⊔ A' ↔ ∃ y ∈ A, ∃ z ∈ A', y + z = x := mem_mapSup.trans (by simp)

/-- A tuple lies in a product of subspaces if and only if each block of coordinates lies in its
factor. Here `e` cuts the coordinates into blocks, and `x ∘ e ∘ .mk j` is the block `j` of `x`. For
blocks of sizes two and one: `(x₀, x₁, x₂) ∈ A × B` if and only if `(x₀, x₁) ∈ A` and `x₂ ∈ B`. -/
@[simp] theorem mem_pi {μ : J → Type} [∀ j, Fintype (μ j)] {e : (Σ j, μ j) ≃ ι}
    {A : ∀ j, M.Sub (μ j)} {x} :
    x ∈ pi e A ↔ ∀ j, x ∘ e ∘ .mk j ∈ A j := by
  classical
  have maps := (M.exists_pi e A).choose_spec
  refine ⟨fun hx j => ?_, fun hx => ?_⟩
  · -- The projection to the block `j` maps the product into `A j`.
    simpa using! mem_hom.1 (maps j).2 x hx
  · -- The tuple is the sum of its blocks, and their inclusions map the `A j` into the product.
    rw [← onTuples_one (R := R) x, onTuples_eq_sum_onTuples_submatrix e]
    exact sum_mem fun j _ => mem_hom.1 (maps j).1 _ (hx j)

@[simp] theorem mem_directSum {x} :
    x ∈ A.directSum B ↔ x ∘ Sum.inl ∈ A ∧ x ∘ Sum.inr ∈ B := mem_pi.trans Bool.forall_bool

@[simp] theorem mem_toSubmodule {w} : w ∈ U.toSubmodule ↔ (fun _ => w) ∈ U := Iff.rfl

theorem mem_iff_toSubmodule {x : Unit → M.Carrier} : x ∈ U ↔ x () ∈ U.toSubmodule := Iff.rfl

/-- A tuple lies in the box `∏ i, U i` if and only if `x i ∈ U i` for all `i`. -/
@[simp] theorem mem_box {U : ι → M.Sub Unit} {x} : x ∈ box U ↔ ∀ i, x i ∈ (U i).toSubmodule :=
  mem_pi

theorem toSubmodule_le_toSubmodule : U.toSubmodule ≤ V.toSubmodule ↔ U ≤ V :=
  ⟨fun hUV x hx => hUV (x := x ()) hx, fun hUV _ hw => hUV hw⟩

theorem toSubmodule_sup (U V : M.Sub Unit) :
    (U ⊔ V).toSubmodule = U.toSubmodule ⊔ V.toSubmodule := by
  ext
  simp [mem_sup, Submodule.mem_sup, (Equiv.funUnique Unit M.Carrier).symm.surjective.exists,
    funext_iff]
  rfl

theorem toSubmodule_inf (U V : M.Sub Unit) :
    (U ⊓ V).toSubmodule = U.toSubmodule ⊓ V.toSubmodule := Submodule.ext fun _ => mem_inf

instance [IsEmpty ι] : Subsingleton (M.Sub ι) :=
  ⟨fun _ _ => ext fun x => by simp [Subsingleton.elim x 0]⟩

end Membership

attribute [local simp] mem_hom mem_mapSup mem_sup onTuples_mul

/-! ### Relative images and preimages -/

section Relative

/-- The identity matrix maps `A` into `A'` if and only if `A ≤ A'`. -/
theorem one_mem_hom_iff_le [DecidableEq ι] : 1 ∈ A.hom A' ↔ A ≤ A' := by simp [le_def]

/-- The module `A.hom B` grows when `A` shrinks and `B` grows. -/
@[gcongr] theorem hom_mono (hA : A' ≤ A) (hB : B ≤ B') : A.hom B ≤ A'.hom B' :=
  fun _ ht => mem_hom.2 fun x hx => hB (mem_hom.1 ht x (hA hx))

/-- We have `t A + B ≤ B'` if and only if `t A ≤ B'` and `B ≤ B'`. -/
theorem mapSup_le_iff : A.mapSup t B ≤ B' ↔ t ∈ A.hom B' ∧ B ≤ B' := by
  classical simp only [← one_mem_hom_iff_le, M.mem_mapSup, Matrix.one_mul]

/-- We have `A' ≤ A ∩ t⁻¹ B` if and only if `A' ≤ A` and `t A' ≤ B`. -/
theorem le_infComap_iff : A' ≤ A.infComap t B ↔ A' ≤ A ∧ t ∈ A'.hom B := by
    simp [le_def, forall_and]

/-- The matrix `t` maps `A` into `t A + B`. -/
theorem mem_hom_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : t ∈ A.hom (A.mapSup t B) :=
  (mapSup_le_iff.1 le_rfl).1

/-- We have `B ≤ t A + B`. -/
theorem right_le_mapSup (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : B ≤ A.mapSup t B :=
  (mapSup_le_iff.1 le_rfl).2

/-- We have `A ∩ t⁻¹ B ≤ A`. -/
theorem infComap_le_left (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.infComap t B ≤ A :=
  (le_infComap_iff.1 le_rfl).1

/-- The matrix `t` maps `A ∩ t⁻¹ B` into `B`. -/
theorem mem_hom_infComap (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) :
    t ∈ (A.infComap t B).hom B :=
  (le_infComap_iff.1 le_rfl).2

/-- If `t` maps `A` into `B`, then `A ∩ t⁻¹ B = A`. -/
theorem infComap_eq_left (h : t ∈ A.hom B) : A.infComap t B = A :=
  (infComap_le_left ..).antisymm (le_infComap_iff.2 ⟨le_rfl, h⟩)

/-- If `t - t'` maps `A` into `B`, then `t A + B = t' A + B`. -/
theorem mapSup_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.mapSup t B = A.mapSup t' B :=
  eq_of_forall_ge_iff fun C => by
    simpa only [mapSup_le_iff, sub_add_cancel] using
      and_congr_left fun le => (A.hom C).add_mem_iff_right (y := t') (hom_mono le_rfl le h)

/-- Multiplying `t` by a unit does not change `t A + B`. -/
theorem mapSup_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.mapSup (c • t) B = A.mapSup t B :=
  eq_of_forall_ge_iff fun _ => by simp only [mapSup_le_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

/-- Multiplying `t` by a unit does not change `A ∩ t⁻¹ B`. -/
theorem infComap_smul_of_isUnit {c : R} (hc : IsUnit c) (A : M.Sub ι)
    (t : Matrix κ ι R) (B : M.Sub κ) :
    A.infComap (c • t) B = A.infComap t B :=
  eq_of_forall_le_iff fun _ => by simp only [le_infComap_iff, Submodule.smul_mem_iff_of_isUnit _ hc]

/-- If `t - t'` maps `A` into `B`, then `A ∩ t⁻¹ B = A ∩ t'⁻¹ B`. -/
theorem infComap_eq_of_sub_mem_hom {t' : Matrix κ ι R} (h : t - t' ∈ A.hom B) :
    A.infComap t B = A.infComap t' B :=
  eq_of_forall_le_iff fun C => by
    simpa only [le_infComap_iff, sub_add_cancel] using
      and_congr_right fun le => (C.hom B).add_mem_iff_right (y := t') (hom_mono le le_rfl h)

@[gcongr] theorem mapSup_mono (hA : A ≤ A') (hB : B ≤ B') : A.mapSup t B ≤ A'.mapSup t B' :=
  mapSup_le_iff.2 ⟨hom_mono hA le_rfl (mem_hom_mapSup A' t B'), hB.trans (right_le_mapSup A' t B')⟩

@[gcongr] theorem infComap_mono (hA : A ≤ A') (hB : B ≤ B') :
    A.infComap t B ≤ A'.infComap t B' :=
  le_infComap_iff.2 ⟨(infComap_le_left ..).trans hA, hom_mono le_rfl hB (mem_hom_infComap A t B)⟩

/-- For the identity matrix the relative image is the sum. -/
@[simp] theorem mapSup_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.mapSup (1 : Matrix ι ι R) A' = A ⊔ A' := by
  simp [Sub.ext_iff]

/-- For the identity matrix the relative preimage is the intersection. -/
@[simp] theorem infComap_one [DecidableEq ι] (A A' : M.Sub ι) :
    A.infComap (1 : Matrix ι ι R) A' = A ⊓ A' := by
  simp [Sub.ext_iff]

/-- For the zero matrix the relative preimage is `A`. -/
@[simp] theorem infComap_zero (A : M.Sub ι) (B : M.Sub κ) :
    A.infComap (0 : Matrix κ ι R) B = A := infComap_eq_left (zero_mem _)

end Relative

/-! ### Least and greatest subspaces -/

variable [∀ ι [Fintype ι], BoundedOrder (M.Sub ι)]

/-- The least subspace is the zero submodule: it lies in `U ^ ι` for every subspace `U` of `W`, and
`W` is built so that only `0` lies in all `U` (`toCarrier_eq_zero_iff`). -/
@[simp] theorem mem_bot {x} : x ∈ (⊥ : M.Sub ι) ↔ x = 0 := by
  refine ⟨fun hx => funext fun i => ?_, fun zero => by simp [zero]⟩
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_eq_zero_iff.2 fun U =>
    toCarrier_comp_mem.1 (mem_box.1 (bot_le (a := pow U ι) hx) i)

/-- The greatest subspace is all of `W ^ ι`: it contains `s X + ⊤`, so every matrix `s` maps every
subspace `X` into it. -/
@[simp] theorem mem_top (x) : x ∈ (⊤ : M.Sub ι) := by
  obtain ⟨x, rfl⟩ := surjective_toCarrier x
  exact toCarrier_comp_mem.2 (.of_forall fun σ => hom_mono le_rfl le_top (mem_hom_mapSup σ.obj _ ⊤))

/-- The subspace `A.map t` is the image of `A` under `t`. -/
theorem mem_map {y} : y ∈ A.map t ↔ ∃ x ∈ A, t.onTuples x = y :=
  mem_mapSup.trans (by simp)

/-- The subspace `A.infKer t` is `A ∩ ker t`. -/
@[simp] theorem mem_infKer {x} : x ∈ A.infKer t ↔ x ∈ A ∧ t.onTuples x = 0 :=
  mem_infComap.trans (by simp)

/-- The subspace `B.comap t` is the preimage of `B` under `t`. -/
@[simp] theorem mem_comap {x} : x ∈ B.comap t ↔ t.onTuples x ∈ B :=
  mem_infComap.trans (by simp)

/-- The image of `A` under the matrix that selects the coordinates `f k` consists of the `x ∘ f`
with `x ∈ A`. -/
theorem mem_map_selectionMatrix {f : κ → ι} {y} :
    y ∈ A.map (selectionMatrix R f) ↔ ∃ x ∈ A, x ∘ f = y := by
  simp [mem_map]

/-- A finite meet of subspaces is their intersection. -/
theorem mem_finset_inf {I : Type*} {s : Finset I} {A : I → M.Sub ι} {x} :
    x ∈ s.inf A ↔ ∀ j ∈ s, x ∈ A j := by
  induction s using Finset.cons_induction <;> simp [*]

/-- The infimum of finitely many subspaces is their intersection as sets of vectors. -/
theorem _root_.RankModule.mem_iInf {M : RankModule R} {I : Type*} [Finite I] {A : I → M.Sub ι}
    {x} : x ∈ ⨅ j, A j ↔ ∀ j, x ∈ A j := by
  have := Fintype.ofFinite I
  simpa [Finset.inf_univ_eq_iInf] using mem_finset_inf (s := .univ) (A := A) (x := x)

@[simp] theorem toSubmodule_bot : (⊥ : M.Sub Unit).toSubmodule = ⊥ := by
  simp [SetLike.ext_iff, funext_iff]

attribute [local simp] mem_map

/-! ### Images -/

section Map

/-- The relative image is the sum of the image `t A` and `B`. -/
theorem mapSup_eq (A : M.Sub ι) (t : Matrix κ ι R) (B : M.Sub κ) : A.mapSup t B = A.map t ⊔ B := by
  simp [Sub.ext_iff]

@[gcongr] theorem map_mono (t : Matrix κ ι R) (h : A ≤ A') : A.map t ≤ A'.map t :=
  mapSup_mono h le_rfl

/-- We have `t A ≤ B` if and only if `t` lies in `A.hom B`. -/
theorem map_le_iff_mem_hom : A.map t ≤ B ↔ t ∈ A.hom B := mapSup_le_iff.trans (and_iff_left bot_le)

/-- We have `t A ≤ B` if and only if `t x ∈ B` for all `x ∈ A`. -/
theorem map_le_iff_forall_onTuples_mem : A.map t ≤ B ↔ ∀ x ∈ A, t.onTuples x ∈ B :=
  map_le_iff_mem_hom.trans mem_hom

/-- We have `t A ≤ B` if and only if `A ≤ t⁻¹ B`. -/
theorem map_le_iff_le_comap : A.map t ≤ B ↔ A ≤ B.comap t := by
  simp [le_def]

/-- Image and preimage under a matrix form a Galois connection. -/
theorem gc_map_comap (t : Matrix κ ι R) : GaloisConnection (map (M := M) t) (comap t) :=
  fun _ _ => map_le_iff_le_comap

@[simp] theorem map_bot (t : Matrix κ ι R) : (⊥ : M.Sub ι).map t = ⊥ := (gc_map_comap t).l_bot

/-- We have `t (A ∩ A') ≤ t A ∩ t A'`. -/
theorem map_inf_le (t : Matrix κ ι R) (A A' : M.Sub ι) : (A ⊓ A').map t ≤ A.map t ⊓ A'.map t :=
  (gc_map_comap t).monotone_l.map_inf_le A A'

/-- We have `s (t A) = (s t) A`. -/
theorem map_map (s : Matrix μ κ R) (t : Matrix κ ι R) (A : M.Sub ι) :
    (A.map t).map s = A.map (s * t) := by
  simp [Sub.ext_iff]

/-- We have `t A ∩ s⁻¹ C = t (A ∩ (s t)⁻¹ C)`. -/
theorem infComap_map (A : M.Sub ι) (t : Matrix κ ι R) (s : Matrix μ κ R) (C : M.Sub μ) :
    (A.map t).infComap s C = (A.infComap (s * t) C).map t := by
  -- Both sides consist of the `t x` with `x ∈ A` and `s t x ∈ C`.
  ext y
  simp
  grind

@[simp] theorem map_one [DecidableEq ι] (A : M.Sub ι) : A.map (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]

@[simp] theorem map_zero (A : M.Sub ι) : A.map (0 : Matrix κ ι R) = ⊥ :=
  bot_unique (map_le_iff_mem_hom.2 (zero_mem _))

/-- Multiplying `t` by a unit does not change `t A`. -/
theorem map_smul_of_isUnit {c : R} (hc : IsUnit c) (t : Matrix κ ι R) (A : M.Sub ι) :
    A.map (c • t) = A.map t := mapSup_smul_of_isUnit hc ..

/-- A matrix with a right inverse maps `W ^ ι` onto `W ^ κ`. -/
theorem map_top_of_mul_eq_one [DecidableEq κ] {s : Matrix ι κ R} (h : t * s = 1) :
    (⊤ : M.Sub ι).map t = ⊤ :=
  top_unique fun y _ => mem_map.2
    ⟨s.onTuples y, mem_top _, by rw [← onTuples_mul, h, onTuples_one]⟩

end Map

/-! ### Kernels and preimages -/

section Preimage

/-- The kernel of `k` stacked on `p` is the intersection of the kernels. -/
theorem infKer_fromRows (A : M.Sub ι) (k : Matrix μ ι R) (p : Matrix κ ι R) :
    A.infKer (k.fromRows p) = (A.infKer k).infKer p := by
  simp [Sub.ext_iff, onTuples_fromRows, Sum.elim_eq_zero_iff, and_assoc]

@[gcongr] theorem comap_mono (t : Matrix κ ι R) (h : B ≤ B') : B.comap t ≤ B'.comap t :=
  infComap_mono le_rfl h

/-- We have `t⁻¹ (B ∩ B') = t⁻¹ B ∩ t⁻¹ B'`. -/
theorem comap_inf (t : Matrix κ ι R) (B B' : M.Sub κ) :
    (B ⊓ B').comap t = B.comap t ⊓ B'.comap t := (gc_map_comap t).u_inf

@[simp] theorem comap_top (t : Matrix κ ι R) : (⊤ : M.Sub κ).comap t = ⊤ := (gc_map_comap t).u_top

@[simp] theorem comap_one [DecidableEq ι] (A : M.Sub ι) : A.comap (1 : Matrix ι ι R) = A := by
  simp [Sub.ext_iff]

end Preimage

end ValuedModule.Sub
