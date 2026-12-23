import Mathlib

/-!
# Ordered products as a multilinear map

This file treats the product of finitely many elements of a noncommutative algebra as a multilinear
map. Let `A` be an algebra over a commutative ring `K`, and `ι` a finite index type. One order on
`ι` is chosen. The product of a family `f : ι → A` in this order is multilinear in the family
(`orderedProduct`). If one factor of a product of endomorphisms maps a submodule `C` into a
submodule `D`, and the others keep both, then the product maps `C` into `D`
(`orderedProduct_apply_mem`). `New.WittVanishing.JetDuality.DistributionModel` uses this for
products of operators, one from each of several algebras.
-/

variable (K : Type*) {ι A : Type*} [CommRing K] [Fintype ι] [Ring A] [Algebra K A]

/-- The product of a finite family in an algebra, as a multilinear map of the factors. They are
multiplied in an arbitrary fixed order, given by `Fintype.equivFin`. -/
noncomputable def orderedProduct : (ι → A) →ₘₗ[K] A :=
  (MultilinearMap.mkPiAlgebraFin K _ A).domDomCongr (Fintype.equivFin ι).symm

@[simp] theorem orderedProduct_one : orderedProduct K (fun _ : ι => (1 : A)) = 1 := by
  simp [orderedProduct]

variable {K}

/-- If `f i` maps a submodule `C` into a submodule `D`, and all the other `f j` map `C` into `C`
and `D` into `D`, then their product maps `C` into `D`. -/
theorem orderedProduct_apply_mem {W : Type*} [AddCommGroup W] [Module K W] {f : ι → Module.End K W}
    {C D : Submodule K W} (i : ι) (keeps : ∀ j ≠ i, C ≤ C.comap (f j) ∧ D ≤ D.comap (f j))
    (maps : C ≤ D.comap (f i)) : C ≤ D.comap (orderedProduct K f) := by
  -- A product of distinct factors maps `C` into `D` if `f i` is among them, and into `C` if not.
  classical
  let target (l : List ι) := if i ∈ l then D else C
  have product {l : List ι} (nodup : l.Nodup) : C ≤ (target l).comap (l.map f).prod := by
    induction l with
    | nil => exact le_rfl
    | cons j l ih =>
      -- The new factor is `f i`, for the first time, or it keeps the target.
      have step : target l ≤ (target (j :: l)).comap (f j) := by grind
      exact fun v hv ↦ step (ih nodup.of_cons hv)
  simpa [target, List.map_ofFn, Equiv.symm_apply_eq] using!
    product (List.nodup_ofFn.2 (Fintype.equivFin ι).symm.injective)
