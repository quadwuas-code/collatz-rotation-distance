import Lib.GeometryOfNumbers.Minkowski
import Lib.Group.Macbeath

/-!
# Kronecker's theorem and transference

This file proves an effective form of Kronecker's approximation theorem. Let `L` be a subgroup, not
necessarily discrete, of a Euclidean space of dimension `m`, and let `ρ > 0`. If every vector of
norm at most `m / ρ` that has integer products with `L` has an integer product with `y`, then `y`
is within `m ^ 2 ρ` of `L` (`AddSubgroup.exists_norm_sub_le`; in coordinates,
`AddSubgroup.exists_pi_norm_sub_le`; for the torus,
`AddSubgroup.exists_norm_sub_le_of_intCast_mem`). It follows that a member orthogonal to all short
vectors of the dual is a sum of short members (`AddMonoidHom.mem_closure_of_dual`).

The group or its dual has a short vector (`AddSubgroup.exists_inner_eq_one_mul_norm_le_one`). The
proof inducts on `m`: it projects `L` along a member to a hyperplane, where the member is short in
the first case and the normal vector in the second. The theorem is applied to lattices over number
fields, to orbits and closed subgroups of tori, and, at the end of this file, to linear congruences
modulo `q` with an error whose bound does not depend on `q` (`exists_abs_sub_le_of_orthogonal`).

Reference: Lagarias, Lenstra, Schnorr, *Korkin-Zolotarev bases and successive minima of a lattice
and its reciprocal lattice*, 1990, Theorem 2.2; for transference Mahler and Banaszczyk, as (1) in
Thiel, *Adelic geometry and polarity*, arXiv 1111.4097; for congruences Cassels, An Introduction to
Diophantine Approximation, 1957, ch. V, Thm XVII, and Kronecker, Näherungsweise ganzzahlige
Auflösung linearer Gleichungen, 1884.
-/

open Finset Module Submodule Matrix
open scoped RealInnerProductSpace

/-- The integers among the real numbers. -/
local notation "𝐙" => AddSubgroup.zmultiples (1 : ℝ)

universe u

theorem Real.inv_two_notMem_zmultiples_one : 2⁻¹ ∉ 𝐙 := fun ⟨k, eq⟩ ↦ by
  have double : 2 * k = 1 := Int.cast_injective (α := ℝ) (by simp_all)
  omega

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (L : AddSubgroup E)

variable [FiniteDimensional ℝ E] {ρ : ℝ} {m : ℕ} (hρ : 0 < ρ) (hm : finrank ℝ E = m)
include hρ hm

/-- **Transference for the first minima.** Let `L ≠ 0` be a subgroup of a Euclidean space of
dimension `m` whose nonzero members have norm at least `2 m ρ`. Then some vector of norm at most
`1 / ρ` has integer products with `L`, one of which is one. -/
theorem AddSubgroup.exists_inner_eq_one_mul_norm_le_one [NeZero m] [Nontrivial L]
    (long : ∀ z ∈ L, z ≠ 0 → 2 * m * ρ ≤ ‖z‖) :
    ∃ a, ∃ v ∈ L, ⟪a, v⟫ = 1 ∧ ρ * ‖a‖ ≤ 1 ∧ ∀ z ∈ L, ⟪a, z⟫ ∈ 𝐙 := by
  -- The group is discrete, so it has a basis `b`. Let `e` and `f` form its integer and its real
  -- combinations, and let `G` be its Gram matrix.
  have pos : (0 : ℝ) < m := mod_cast NeZero.pos m
  have : DiscreteTopology L.toIntSubmodule :=
    .of_forall_le_norm (by positivity) fun z ne ↦ long z z.2 (Subtype.coe_ne_coe.2 ne)
  let b : Basis _ ℤ L := finBasis ℤ L.toIntSubmodule
  have := b.index_nonempty
  let e := b.equivFun.symm
  let f := Fintype.linearCombination ℝ fun i ↦ (b i : E)
  let G := gram ℝ fun i ↦ (b i : E)
  have inner_eq (x y) : x ⬝ᵥ G *ᵥ y = ⟪f x, f y⟫ := star_dotProduct_gram_mulVec _ x y
  have f_eq (x) : f ((↑) ∘ x) = e x := by
    simp [e, f, Fintype.linearCombination_apply, Int.cast_smul_eq_zsmul]
  -- So `G` is large at the integer vectors, and `G⁻¹` is small at a primitive one `x`.
  have large (x : _ → ℤ) (ne : x ≠ 0) : 1 ≤ (2 * m * ρ)⁻¹ ^ 2 * ((↑) ∘ x ⬝ᵥ G *ᵥ (↑) ∘ x) := by
    have le := long _ (e x).2 (by simpa)
    grw [inner_eq, real_inner_self_eq_norm_sq, f_eq, ← le]
    simp [field]
  have posDef : G.PosDef := (posSemidef_gram ℝ _).posDef_of_one_le_mul (by positivity) large
  have rank_le := (linearIndependent_of_posDef_gram posDef).fintype_card_le_finrank.trans_eq hm
  obtain ⟨x, u, one, short : ρ ^ 2 * ((↑) ∘ x ⬝ᵥ G⁻¹ *ᵥ (↑) ∘ x) < 1⟩ :=
    posDef.exists_dotProduct_eq_one_inv_lt (c' := ρ ^ 2) (by positivity) (by positivity)
      (by grw [rank_le, rank_le]; simp [field]) large
  -- Let `a` be the vector whose products with the basis are the entries of `x`.
  let a := f (G⁻¹ *ᵥ (↑) ∘ x)
  have product (y) : ⟪a, f y⟫ = (↑) ∘ x ⬝ᵥ y := by
    rw [real_inner_comm, ← inner_eq]
    simp [posDef.det_pos.ne', dotProduct_comm]
  have integer (y) : ⟪a, e y⟫ = (x ⬝ᵥ y : ℤ) := by simp [← f_eq, product, dotProduct]
  refine ⟨a, e u, (e u).2, by simp [integer, one], ?_, fun z hz ↦ ?_⟩
  · grw [← sq_le_one_iff₀ (by positivity), mul_pow, ← real_inner_self_eq_norm_sq, product, short]
  · exact ⟨x ⬝ᵥ e.symm ⟨z, hz⟩, by simp [← integer]⟩

/-- **Kronecker's theorem**, effective form. Let `L` be a subgroup of a Euclidean space of dimension
`m`, and let each vector of norm at most `m / ρ` that has integer products with `L` have an integer
product with `y`. Then some member of `L` is at distance at most `m² ρ` from `y`. -/
theorem AddSubgroup.exists_norm_sub_le {y : E}
    (hy : ∀ c, ρ * ‖c‖ ≤ m → (∀ z ∈ L, ⟪c, z⟫ ∈ 𝐙) → ⟪c, y⟫ ∈ 𝐙) :
    ∃ z ∈ L, ‖y - z‖ ≤ m ^ 2 * ρ := by
  -- Induct on `m`, projecting to the hyperplane orthogonal to a short vector of `L` or of its dual.
  induction m generalizing E with
  | zero => exact ⟨0, L.zero_mem, by simp [finrank_zero_iff_forall_zero.1 hm y]⟩
  | succ m ih =>
  have : Fact (finrank ℝ E = m + 1) := ⟨hm⟩
  rw [Nat.cast_succ] at hy ⊢
  obtain rfl | _ := L.bot_or_nontrivial
  · -- If `L = 0`, then `y` is short: otherwise a short vector has the product `1 / 2` with it.
    suffices ‖y‖ ≤ ρ from ⟨0, zero_mem _, by grw [sub_zero, this, ← m.cast_nonneg]; simp⟩
    refine le_of_not_gt fun long ↦ Real.inv_two_notMem_zmultiples_one ?_
    have pos : 0 < ‖y‖ := hρ.trans long
    have half : ⟪(2 * ‖y‖ ^ 2)⁻¹ • y, y⟫ = 2⁻¹ := by simp [inner_smul_left, field]
    refine half ▸ hy _ ?_ (by simp)
    grw [long, ← m.cast_nonneg]
    simp [norm_smul, field]
  -- Let `⟪a, v⟫ = 1`. Induct with the projection `p x = x - ⟪a, x⟫ v` along `v` to the hyperplane
  -- orthogonal to `a`. Its adjoint takes `c` to `c - ⟪c, v⟫ a`, so `dual` is the hypothesis for
  -- the projections of `L` and `y`.
  have project {a v} (one : ⟪a, v⟫ = 1)
      (dual : ∀ c, ⟪c, a⟫ = 0 → ρ * ‖c‖ ≤ m →
        (∀ z ∈ L, ⟪c - ⟪c, v⟫ • a, z⟫ ∈ 𝐙) → ⟪c - ⟪c, v⟫ • a, y⟫ ∈ 𝐙) :
      ∃ z ∈ L, ‖y - z - ⟪a, y - z⟫ • v‖ ≤ m ^ 2 * ρ := by
    let p : E →ₗ[ℝ] (ℝ ∙ a)ᗮ := (LinearMap.id - (innerₗ E a).smulRight v).codRestrict _ fun x ↦
      mem_orthogonal_singleton_iff_inner_right.2 (by simp [inner_sub_right, inner_smul_right, one])
    have adjoint (c : (ℝ ∙ a)ᗮ) (x) : ⟪c.1, p x⟫ = ⟪c - ⟪c.1, v⟫ • a, x⟫ := by
      simp [p, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, mul_comm]
    obtain ⟨_, ⟨z, hz, rfl⟩, near⟩ := ih (L.map p.toAddMonoidHom)
      (finrank_orthogonal_span_singleton fun zero ↦ by simp [zero] at one) (y := p y) fun c le ↦ by
        simpa [adjoint] using dual c (mem_orthogonal_singleton_iff_inner_left.1 c.2) le
    exact ⟨z, hz, (congrArg norm (map_sub p y z)).trans_le near⟩
  by_cases! short : ∃ v ∈ L, v ≠ 0 ∧ ‖v‖ < 2 * (m + 1) * ρ
  · -- Project orthogonally along a short member `v`, and round the coefficient `t` of `v`.
    obtain ⟨v, hv, ne, short⟩ := short
    let a := (‖v‖ ^ 2)⁻¹ • v
    obtain ⟨z, hz, near⟩ := project (show ⟪a, v⟫ = 1 by simp [a, inner_smul_left, ne])
      fun c zero le ↦ by
        have orthogonal : ⟪c, v⟫ = 0 := by simpa [a, inner_smul_right, ne] using zero
        simpa [orthogonal] using hy c (le.trans (by simp))
    set t := ⟪a, y - z⟫
    refine ⟨z + round t • v, add_mem hz (zsmul_mem hv _), ?_⟩
    calc _ = ‖y - z - t • v + (t - round t) • v‖ := congrArg norm (by module)
      _ ≤ m ^ 2 * ρ + 1 / 2 * (2 * (m + 1) * ρ) := by
          grw [norm_add_le, near, norm_smul, Real.norm_eq_abs, abs_sub_round, short]
      _ ≤ _ := by linarith [show 0 ≤ m * ρ by positivity]
  -- Otherwise the dual has a short vector `a`, with `⟪a, v⟫ = 1` for a member `v`.
  obtain ⟨a, v, hv, one, a_le, integer⟩ :=
    L.exists_inner_eq_one_mul_norm_le_one hρ hm (mod_cast short)
  have at_y : ⟪a, y⟫ ∈ 𝐙 := hy a (a_le.trans (by simp)) integer
  obtain ⟨z, hz, near⟩ := project one fun c _ le hc ↦ by
    -- Rounding `t = ⟪c, v⟫` gives a short vector, `c - t a` plus an integer multiple of `a`.
    set t := ⟪c, v⟫
    have short : ρ * ‖c - (t - round t) • a‖ ≤ m + 1 := by
      grw [norm_sub_le, norm_smul, Real.norm_eq_abs, abs_sub_round]
      linarith
    have shift {x} (hx : ⟪a, x⟫ ∈ 𝐙) : ⟪c - (t - round t) • a, x⟫ ∈ 𝐙 ↔ ⟪c - t • a, x⟫ ∈ 𝐙 := by
      rw [sub_smul, ← sub_add, inner_add_left, Int.cast_smul_eq_zsmul, inner_smul_left_eq_smul]
      exact AddSubgroup.add_mem_cancel_right _ (zsmul_mem hx _)
    rw [← shift at_y]
    exact hy _ short fun z hz ↦ (shift (integer z hz)).2 (hc z hz)
  -- The coefficient of `v` is an integer `k`.
  obtain ⟨k, hk⟩ := sub_mem at_y (integer z hz)
  refine ⟨z + k • v, add_mem hz (zsmul_mem hv k), ?_⟩
  calc _ = ‖y - z - ⟪a, y - z⟫ • v‖ := by
        simp [inner_sub_right, ← hk, sub_sub, Int.cast_smul_eq_zsmul]
    _ ≤ m ^ 2 * ρ := near
    _ ≤ _ := by gcongr; simp

omit hρ hm in
/-- **Transference.** Let `f` be a homomorphism from a group to a Euclidean space of dimension at
most `D`. Let each vector of norm at most `R` that has integer products with the values of `f`
be orthogonal to `f g`. Then `g` is a sum of elements `h` with `‖f h‖ ≤ 3 D ^ 3 / R`. -/
theorem AddMonoidHom.mem_closure_of_dual {G : Type*} [AddCommGroup G] (f : G →+ E) {D R : ℝ}
    (hD : finrank ℝ E ≤ D) (D_pos : 0 < D) (hR : 0 < R) {g : G}
    (dual : ∀ c, ‖c‖ ≤ R → (∀ h, ⟪c, f h⟫ ∈ 𝐙) → ⟪c, f g⟫ = 0) :
    g ∈ AddSubgroup.closure {h | ‖f h‖ ≤ 3 * (D ^ 3 / R)} := by
  -- By Kronecker's theorem the line through `f g` stays within `D ^ 3 / R` of the values of `f`.
  -- Apply Macbeath's theorem to this line.
  have dense (t : ℝ) : ∃ h, dist (t • f g) (f h) < 3 / 2 * (D ^ 3 / R) := by
    obtain ⟨_, ⟨h, rfl⟩, near⟩ := f.range.exists_norm_sub_le (ρ := D / R) (by positivity) rfl
      (y := t • f g) fun c short integer ↦ by
        have le : ‖c‖ ≤ R := by simpa [field] using short.trans hD
        simp [inner_smul_right, dual c le fun h ↦ integer _ ⟨h, rfl⟩]
    refine ⟨h, ?_⟩
    grw [dist_eq_norm, near, hD]
    exact (lt_mul_left (by positivity) (by norm_num)).trans_eq' (by ring)
  refine AddSubgroup.mem_of_isPreconnected f
    (isPreconnected_range (f := fun t : ℝ ↦ t • f g) (by fun_prop)) (Set.forall_mem_range.2 dense)
    (fun a b lt ↦ AddSubgroup.subset_closure ?_) ⟨0, by simp⟩ ⟨1, by simp⟩
  show ‖f (-a + b)‖ ≤ _
  rw [map_add, map_neg, ← dist_eq_norm_neg_add]
  linarith

end

section

variable {ι : Type} [Fintype ι] {H : AddSubgroup (ι → ℝ)}

variable (H) in
/-- **Kronecker's theorem**, effective form in coordinates. Let `H` be a subgroup of `ℝ ^ n`.
Suppose that every vector with entries at most `R` in absolute value whose dot products with `H` are
integers also has an integer dot product with `y`. Then `y` is within `n ^ 3 / R` of `H`, in the sup
norm. -/
theorem AddSubgroup.exists_pi_norm_sub_le {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ c : ι → ℝ, (∀ i, |c i| ≤ R) → (∀ x ∈ H, c ⬝ᵥ x ∈ 𝐙) → c ⬝ᵥ y ∈ 𝐙) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  obtain _ | _ := isEmpty_or_nonempty ι
  · exact ⟨0, H.zero_mem, by simp [Subsingleton.elim y 0]⟩
  -- Let `L` be `H` with the Euclidean norm, which bounds the entries, and take `ρ = n / R`.
  let L := H.comap (WithLp.addEquiv 2 _).toAddMonoidHom
  have dual (c) (short : ‖c‖ ≤ R) (integer : ∀ z ∈ L, ⟪c, z⟫ ∈ 𝐙) : ⟪c, .toLp 2 y⟫ ∈ 𝐙 := by
    have value (z) : ⟪c, z⟫ = c ⬝ᵥ z := by simp [PiLp.inner_apply, dotProduct, mul_comm]
    have entry_le (i) : |c i| ≤ ‖c‖ := PiLp.norm_apply_le c i
    simp only [value] at integer ⊢
    exact hy c (fun i ↦ (entry_le i).trans short) fun x ↦ integer (.toLp 2 x)
  obtain ⟨x, hx, near⟩ := L.exists_norm_sub_le (ρ := Fintype.card ι / R) (by positivity)
    finrank_euclideanSpace fun c short ↦ dual c (by simpa [field] using short)
  exact ⟨_, hx, (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i ↦
    (PiLp.norm_apply_le _ i).trans (near.trans_eq (by ring))⟩

variable (lattice : ∀ a : ι → ℤ, (↑) ∘ a ∈ H)
include lattice

/-- **Kronecker's theorem** on the torus `ℝ ^ n / ℤ ^ n`, effective form. Let `H` be a subgroup of
`ℝ ^ n` that contains `ℤ ^ n`. Suppose that every integer vector with entries at most `R` in
absolute value whose dot products with `H` are integers also has an integer dot product with `y`.
Then `y` is within `n ^ 3 / R` of `H`, in the sup norm. -/
theorem AddSubgroup.exists_norm_sub_le_of_intCast_mem {R : ℝ} (hR : 0 < R) {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ i, |(l i : ℝ)| ≤ R) → (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ 𝐙) → (↑) ∘ l ⬝ᵥ y ∈ 𝐙) :
    ∃ x ∈ H, ‖y - x‖ ≤ Fintype.card ι ^ 3 / R := by
  -- As `H` has the unit vectors, the vectors with integer products are integral.
  classical
  refine H.exists_pi_norm_sub_le hR fun c short integer ↦ ?_
  choose l hl using fun i ↦ integer _ (lattice (Pi.single i 1))
  obtain rfl : (↑) ∘ l = c := funext fun i ↦ by simpa [dotProduct, Pi.single_apply] using hl i
  exact hy l short integer

/-- **Kronecker's theorem** on the torus. Let `H` be a subgroup of `ℝ ^ n` that contains `ℤ ^ n`. If
every integer vector whose dot products with `H` are integers has an integer dot product with `y`,
then `y` lies in the closure of `H`. -/
theorem AddSubgroup.mem_closure_of_intCast_mem {y : ι → ℝ}
    (hy : ∀ l : ι → ℤ, (∀ x ∈ H, (↑) ∘ l ⬝ᵥ x ∈ 𝐙) → (↑) ∘ l ⬝ᵥ y ∈ 𝐙) :
    y ∈ _root_.closure (H : Set (ι → ℝ)) := by
  refine Metric.mem_closure_iff.2 fun ε pos ↦ ?_
  obtain ⟨ρ, hρ, small⟩ := exists_pos_mul_lt pos (Fintype.card ι ^ 3)
  obtain ⟨x, hx, near⟩ := exists_norm_sub_le_of_intCast_mem lattice (inv_pos.2 hρ) fun l _ ↦ hy l
  rw [div_inv_eq_mul] at near
  exact ⟨x, hx, (dist_eq_norm ..).trans_lt (near.trans_lt small)⟩

end

/-! ### Linear congruences with bounded errors -/

open Fintype (card)

variable {X J : Type} [Fintype X] [Fintype J] {R : J → X → ℤ} {S : X → ℤ} {q : ℕ}
  (hq : 0 < q) (h : ∀ y : X → ℤ, (∀ x, |y x| ≤ q) → (∀ j, y ⬝ᵥ R j = 0) → y ⬝ᵥ S = 0)
include hq h

/-- A congruence that no short vector obstructs is solvable up to a bounded error. Let every integer
vector of supremum norm at most `q` that is orthogonal to the `R j ∈ ℤ ^ n` be orthogonal to `S`.
Then there are integers `k j` and an integer vector `Z` such that the entry of
`S - (∑ k j * R j + q Z)` at `x` is at most `n ^ 3 + ∑ j, |R j x|` in absolute value. -/
theorem exists_abs_sub_le_of_orthogonal : ∃ (k : J → ℤ) (Z : X → ℤ),
    ∀ x, |S x - (∑ j, k j * R j x + Z x * q)| ≤ card X ^ 3 + ∑ j, |R j x| := by
  -- Apply Kronecker's theorem to `S / q` and the group `H` of the real combinations of the `R j`
  -- plus integer vectors.
  classical
  let φ := Fintype.linearCombination ℝ fun j ↦ ((↑) ∘ R j : X → ℝ)
  let H := (φ.toAddMonoidHom.coprod ((Int.castAddHom ℝ).compLeft X)).range
  let s : X → ℝ := (q : ℝ)⁻¹ • (↑) ∘ S
  have value (y u : X → ℤ) : (↑) ∘ y ⬝ᵥ (↑) ∘ u = ((y ⬝ᵥ u : ℤ) : ℝ) := by simp [dotProduct]
  -- A short vector `y` with integer products with `H` is orthogonal to the `R j`, so to `S`.
  have relations (y : X → ℤ) (short : ∀ x, |(y x : ℝ)| ≤ q)
      (integer : ∀ x ∈ H, (↑) ∘ y ⬝ᵥ x ∈ 𝐙) : y ⬝ᵥ S = 0 := by
    refine h y (mod_cast short ·) fun j ↦ ?_
    -- All real multiples of `y ⬝ᵥ R j` are integers. If it is not zero, one of them is `1 / 2`.
    have multiple (c : ℝ) : c * (y ⬝ᵥ R j : ℤ) ∈ 𝐙 := by
      simpa [φ, value] using integer _ ⟨(Pi.single j c, 0), rfl⟩
    by_contra ne
    exact Real.inv_two_notMem_zmultiples_one (by simpa [ne] using multiple (2⁻¹ / (y ⬝ᵥ R j : ℤ)))
  have lattice (Z : X → ℤ) : (↑) ∘ Z ∈ H := ⟨(0, Z), by simp [funext_iff]⟩
  obtain ⟨_, ⟨⟨g, Z⟩, rfl⟩, near⟩ : ∃ x ∈ H, ‖s - x‖ ≤ card X ^ 3 / q :=
    H.exists_norm_sub_le_of_intCast_mem lattice (by positivity) fun y short integer ↦ by
      have orthogonal : (↑) ∘ y ⬝ᵥ s = 0 := by simp [s, value, relations y short integer]
      exact orthogonal ▸ zero_mem _
  -- Multiply the coordinate `x` by `q`, and round the coefficients.
  refine ⟨fun j ↦ round (q * g j), Z, fun x ↦ ?_⟩
  have le : |s x - (φ g x + Z x)| ≤ card X ^ 3 / q := (norm_le_pi_norm _ x).trans near
  rify
  calc _ = |q * (s x - (φ g x + Z x)) + ∑ j, (q * g j - round (q * g j)) * R j x| := by
        congr 1
        simp [s, φ, Fintype.linearCombination_apply, sub_mul, mul_assoc, ← mul_sum, field]
        ring
    _ ≤ q * |s x - (φ g x + Z x)| + ∑ j, |q * g j - round (q * g j)| * |(R j x : ℝ)| := by
      grw [abs_add_le, abs_sum_le_sum_abs]
      simp
    _ ≤ card X ^ 3 + ∑ j, |(R j x : ℝ)| := by
      grw [le, abs_sub_round, one_half_lt_one]
      simp [field]
