import Lib.CatZero.Associativity

/-!
# Flat subsets of a CAT(0) cone

This file treats sets of points of a CAT(0) cone that add like vectors. A CAT(0) cone `X`
(`CatZeroCone`) is a complete CAT(0) space with an apex `0`, multiples `t • x` for `t ≥ 0`, an inner
product given by the law of cosines, and a sum `x ∔ y`, twice the midpoint. Examples are Hilbert
spaces and the real filtrations of a finite-dimensional vector space. In general only
`⟪z, x⟫ + ⟪z, y⟫ ≤ ⟪z, x ∔ y⟫` is true. A set that contains the apex and is closed under sums
is *flat* (`IsFlat`) if this is an equality (`Splits x y z`) for all its members, as for the
filtrations adapted to one basis.

Flat sets arise from families `P a` whose inner product is additive in the parameter
(`isFlat_range`), and by adjoining to a flat set a point whose inner product is additive on it
(`IsFlat.adjoin`). So three points on which the inner product is additive lie in a flat set
(`Splits.exists_isFlat`). Main result (`IsFlat.exists_maximal`): a flat set lies in a maximal
one, which holds all such points, as a maximal commutative algebra of operators holds all that
commute with it. `New.Foundations.Filtration.Split` deduces that the subspaces of the members of a
flat set of filtrations lie in a distributive lattice.

Reference: cf. Bridson–Haefliger, Metric Spaces of Non-Positive Curvature, 1999.
-/

open Set
open scoped NNReal RealInnerProductSpace

namespace CatZeroCone

variable {X : Type*} [CatZeroCone X] {K : Set X}

variable (K) in
/-- A subset of a CAT(0) cone is *flat* if it contains the apex, is closed under sums, and the inner
product is additive on it, as on a convex cone in a Hilbert space. Closure under multiples is not
asked. The filtrations of a vector space that are adapted to one basis form a flat set. -/
structure IsFlat : Prop where
  zero_mem : 0 ∈ K
  coneAdd_mem ⦃x y⦄ : x ∈ K → y ∈ K → x ∔ y ∈ K
  /-- The inner product with each member is additive on `K`. -/
  additive ⦃z x y⦄ : z ∈ K → x ∈ K → y ∈ K → Splits x y z

/-- **Adjoining a point.** If `⟪z, ·⟫` is additive on a flat set `K`, the points `x ∔ c • z` with
`x ∈ K` and `c ≥ 0` form a flat set. -/
theorem IsFlat.adjoin (hK : IsFlat K) {z : X} (hz : ∀ x ∈ K, ∀ y ∈ K, Splits x y z) :
    IsFlat {x ∔ c • z | (x ∈ K) (c : ℝ≥0)} where
  zero_mem := ⟨0, hK.zero_mem, 0, by simp [zero_smul]⟩
  coneAdd_mem := by
    rintro _ _ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    rw [coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy)]
    exact ⟨_, hK.coneAdd_mem hx hy, _, rfl⟩
  additive := by
    -- Regroup the sum, and multiply out the three inner products.
    rintro _ _ _ ⟨w, hw, r, rfl⟩ ⟨x, hx, s, rfl⟩ ⟨y, hy, t, rfl⟩
    simp only [Splits, coneAdd_smul_coneAdd_coneAdd_smul (hz x hx y hy),
      inner_coneAdd_smul_coneAdd_smul (hz w hw _ _), hx, hy, hK.coneAdd_mem, hK.additive hw hx hy,
      hz x hx y hy, NNReal.coe_add]
    ring

/-- The points `x ∔ c • z` with `x ∈ K` and `c ≥ 0` include `z` and the points of `K`. -/
theorem IsFlat.insert_subset_adjoin (hK : IsFlat K) (z : X) :
    insert z K ⊆ {x ∔ c • z | (x ∈ K) (c : ℝ≥0)} :=
  insert_subset ⟨0, hK.zero_mem, 1, by simp⟩ fun x hx => ⟨x, hx, 0, by simp⟩

/-- **Maximal flat sets.** A flat set `K` lies in a flat set `M` that consists of all points `z`
with `⟪z, ·⟫` additive on `M`. For filtrations of a finite-dimensional space, `M` is the set of
those that are adapted to one basis. -/
theorem IsFlat.exists_maximal (hK : IsFlat K) :
    ∃ M ⊇ K, IsFlat M ∧ ∀ z, z ∈ M ↔ ∀ x ∈ M, ∀ y ∈ M, Splits x y z := by
  -- By Zorn's lemma `K` lies in a maximal flat set `M`: the union of a chain of flat sets is flat,
  -- as any three of its points lie in one of them.
  obtain ⟨M, sub, max⟩ : ∃ M ⊇ K, Maximal IsFlat M := by
    refine zorn_subset_nonempty {M | IsFlat M}
      (fun c flat chain ne => ⟨⋃₀ c, ?_, fun _ => subset_sUnion_of_mem⟩) K hK
    refine ⟨ne.imp fun M hM => ⟨hM, (flat hM).zero_mem⟩, ?_, ?_⟩
    · rintro x y ⟨A, hA, hx⟩ ⟨B, hB, hy⟩
      obtain ⟨M, hM, subA, subB⟩ := chain.directedOn A hA B hB
      exact ⟨M, hM, (flat hM).coneAdd_mem (subA hx) (subB hy)⟩
    · rintro z x y ⟨A, hA, hz⟩ ⟨B, hB, hx⟩ ⟨C, hC, hy⟩
      obtain ⟨M, hM, subA, subB, subC⟩ := chain.exists3 hA hB hC
      exact (flat hM).additive (subA hz) (subB hx) (subC hy)
  -- Adjoining `z` does not enlarge `M`.
  have flat : IsFlat M := max.prop
  refine ⟨M, sub, flat, fun z => ⟨fun hz _ hx _ hy => flat.additive hz hx hy, fun hz => ?_⟩⟩
  obtain ⟨mem, larger⟩ := insert_subset_iff.1 (flat.insert_subset_adjoin z)
  exact max.eq_of_subset (flat.adjoin hz) larger ▸ mem

/-- **Flat families.** Let the apex be one of the points `P a`. If the inner product `⟪P a, P b⟫` is
additive in `b` for some operation `add` on the parameters, the points `P a` form a flat set. -/
theorem isFlat_range {A : Type*} {P : A → X} (zero_mem : 0 ∈ range P) (add : A → A → A)
    (additive : ∀ a b c, ⟪P a, P (add b c)⟫ = ⟪P a, P b⟫ + ⟪P a, P c⟫) : IsFlat (range P) := by
  have sum (b c) : P b ∔ P c = P (add b c) :=
    (eq_coneAdd_of_inner_eq_add (additive ..) (additive ..) (additive ..)).symm
  -- So the set is closed under sums, and `additive` is the law for `P b ∔ P c`.
  exact ⟨zero_mem, by grind, by grind⟩

/-- **Three points.** If `x, y` split `z`, then `x`, `y`, `z` lie in a flat set. -/
theorem Splits.exists_isFlat {x y z : X} (h : Splits x y z) :
    ∃ K, IsFlat K ∧ x ∈ K ∧ y ∈ K ∧ z ∈ K := by
  -- Every inner product is additive on the ray `R` through `x`. So `R` is flat; adjoin `y` to it.
  let R := range fun a : ℝ≥0 => a • x
  have on_ray (w) (a a' : ℝ≥0) : Splits (a • x) (a' • x) w := by
    simp [Splits, smul_coneAdd_smul, inner_smul_right, add_mul]
  have ray : IsFlat R := isFlat_range ⟨0, by simp⟩ (· + ·) (by simp [← smul_coneAdd_smul, on_ray])
  let K := {r ∔ b • y | (r ∈ R) (b : ℝ≥0)}
  have plane : IsFlat K := ray.adjoin (by simp [R, Splits, on_ray])
  -- All multiples of `x` and `y` split `z`. So `⟪z, ·⟫` is additive on `K`, where coefficients add,
  -- and `z` can be adjoined.
  have on_plane : ∀ u ∈ K, ∀ v ∈ K, Splits u v z := by
    rintro _ ⟨_, ⟨a, rfl⟩, b, rfl⟩ _ ⟨_, ⟨a', rfl⟩, b', rfl⟩
    simp only [Splits, coneAdd_smul_coneAdd_coneAdd_smul (on_ray ..), smul_coneAdd_smul,
      h.smul_pair, inner_smul_right, NNReal.coe_add]
    ring
  have mem : x ∈ R := ⟨1, by simp⟩
  have both : insert y R ⊆ K := ray.insert_subset_adjoin y
  exact ⟨_, plane.adjoin on_plane, by grind [plane.insert_subset_adjoin z]⟩

end CatZeroCone
