import New.ModP.Family.SubtractInfo

/-!
# The lattice of self-absorbing families

This file of the step *Digits* (step 5 of the overview) shows that some families obey the laws of
subgroups, with inner products in place of dimensions. `x` is a family `E ↦ x E` on a finite abelian
group `Γ`, with values in an entropy cone with sum `∔`; `1` is `𝓘`, and `⟪x, 𝓘⟫` is the mass. For
`g : Δ → Γ` write `x ≤_g w` if `x (E + g D) ∔ w D = x E ∔ w D` for independent `E`, `D` (`LeAlong`),
and `≤` for `g = id`. A family is self-absorbing if `x ≤ x ≤ ϱ 𝓘` for some `ϱ`; `𝓘(E mod H)` is one,
and stands for the group of the characters of `Γ` that are trivial on `H`. An additive `g` acts on
characters the other way, by `g* : a ↦ a ∘ g`, and `x ≤_g w` stands for `g* x ⊆ w`.

For self-absorbing `x` on `Γ` and `w` on `Δ`, the meet `m`, like `x ∩ (g*)⁻¹ w`, is greatest with
`m ≤ x`, `m ≤_g w`; the join `j`, like `g* x + w`, is least with `x ≤_g j`, `w ≤ j`. Main results:
the mass and `‖·‖²` are modular, with the same sum at `m`, `j` as at `x`, `w`
(`mass_meetAlong_add_mass_joinAlong`, `norm_meetAlong_sq_add`), and for `g = id` inner products with
families `p ≤ q ≤ q` are supermodular (`inner_add_inner_le_inner_meet_add`); all three come from one
identity (`shear_add_eq_meet_prod_join`). Nonempty sets of self-absorbing families have greatest
lower bounds (`exists_isGLB`).
-/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ : Type}
  [Finite Γ] [Finite Δ] [AddCommGroup Γ] [AddCommGroup Δ]
  {p q u v x y : CenteredFamily X Γ} {w : CenteredFamily X Δ} {θ : ℝ≥0}

/-! ### Self-absorbing families -/

/-- The families on which the relation `≤` is a lattice order. For families `E ↦ x E` of points
indexed by uniform `Γ`-valued variables, `x ≤ y` means `x (E + D) ∔ y D = x E ∔ y D` for independent
`E`, `D`, with `∔` the sum of the cone; this is not reflexive in general. So ask that `x ≤ x`, and
that `x ≤ ϱ 𝓘` for some `ϱ`, where `𝓘`, written `1`, is the family of information points `𝓘(E)`. The
example `E ↦ 𝓘(ψ E)`, `ψ` a homomorphism, stands for the characters of `Γ` that factor through `ψ`.
-/
class IsSelfAbsorbing (x : CenteredFamily X Γ) : Prop where
  /-- For independent uniform `E` and `D`, `x (E + D) ∔ x D = x E ∔ x D`. -/
  le_self : x ≤ x
  /-- The family lies below a multiple of `𝓘`. -/
  exists_le : ∃ ϱ : ℝ≥0, x ≤ ϱ • 1

attribute [refl] IsSelfAbsorbing.le_self

instance isSelfAbsorbing_zero :
    (0 : CenteredFamily X Γ).IsSelfAbsorbing := ⟨zero_le _, 0, zero_le _⟩

instance isSelfAbsorbing_one : (1 : CenteredFamily X Γ).IsSelfAbsorbing :=
  ⟨one_le_one, 1, by simp [one_le_one]⟩

namespace IsSelfAbsorbing

variable [hx : x.IsSelfAbsorbing]

omit hx in
/-- A family `x ≤ x` below a self-absorbing family is self-absorbing. -/
theorem of_le [hy : y.IsSelfAbsorbing] (self : x ≤ x) (le : x ≤ y) : x.IsSelfAbsorbing :=
  ⟨self, hy.exists_le.imp fun _ => le_trans le⟩

theorem le_coneAdd_self : x ≤ y ∔ x := hx.le_self.coneAdd_left y

instance smul (c : ℝ≥0) : (c • x).IsSelfAbsorbing :=
  ⟨by gcongr, hx.exists_le.elim fun ϱ le => ⟨c * ϱ, by simpa only [mul_smul] using! le.smul c⟩⟩

instance add [hy : y.IsSelfAbsorbing] : (x ∔ y).IsSelfAbsorbing := by
  obtain ⟨⟨ϱ, le⟩, θ, le'⟩ := And.intro hx.exists_le hy.exists_le
  exact ⟨by gcongr, ϱ + θ, by grw [le, le', smul_coneAdd_smul]⟩

/-- The pull-back of a self-absorbing family along an onto homomorphism is self-absorbing. -/
instance comap (f : Δ →+ Γ) (hf : IsBalanced f) : (x.comap f hf).IsSelfAbsorbing :=
  ⟨hx.le_self.comap f hf hf rfl, hx.exists_le.imp fun _ le =>
    (leAlong_smul_one le f).comap_left f hf rfl⟩

/-- The push-forward of a self-absorbing family along an onto homomorphism is self-absorbing. -/
instance map (f : Γ →+ Δ) (hf : IsBalanced f) : (x.map f hf).IsSelfAbsorbing :=
  ⟨hx.le_self.map f hf hf rfl, hx.exists_le.imp fun _ le => by
    simpa only [map_smul, one_map] using! le.map (F := id) f hf hf rfl⟩

/-- The independent sum `x E ∔ w D` is a sum of two pull-backs, so it is self-absorbing. -/
instance prod [w.IsSelfAbsorbing] : (x.prod w).IsSelfAbsorbing :=
  add (hx := comap (.fst Γ Δ) _) (hy := comap (.snd Γ Δ) _)

/-- The sheared sum `x (E + g D) ∔ w D` is a pull-back of the independent sum. -/
instance shear [w.IsSelfAbsorbing] (g : Δ →+ Γ) : (x ⊗[g] w).IsSelfAbsorbing :=
  comap (shearHom g) _

/-- The meet along `g` is the push-forward of `x (E + g D) ∔ w D` to `E`. -/
instance meetAlong [w.IsSelfAbsorbing] (g : Δ →+ Γ) : (x.meetAlong w g).IsSelfAbsorbing :=
  map (.fst Γ Δ) _

/-- If a self-absorbing `x` has `x ≤_f x` for a bijection `f` of `Γ`, then `x ∘ f = x`. -/
theorem comap_eq_self_of_leAlong {f : Γ → Γ} (h : LeAlong f x x) (hf : IsBalanced f) :
    x.comap f hf = x :=
  eq_of_norm_le_of_sq_le_inner (norm_comap ..).le le_rfl
    (by grw [← h.inner_le_inner_comap hx.le_self hf, inner_self])

/-- The inner product with a self-absorbing family is monotone. -/
@[gcongr] theorem inner_le_inner (le : p ≤ q) : ⟪x, p⟫ ≤ ⟪x, q⟫ := inner_le_inner_of_le le_self le

end IsSelfAbsorbing

open IsSelfAbsorbing

/-- The order is antisymmetric: `⟪x, x⟫ ≤ ⟪x, y⟫` and `⟪y, y⟫ ≤ ⟪y, x⟫`. -/
theorem eq_of_le_of_ge (le : x ≤ y) (ge : y ≤ x) : x = y :=
  eq_of_inner_self_le (inner_le_inner_of_le le le) (inner_le_inner_of_le ge ge)

/-- The families `u ≤ u`, bounded or not, form a closed cone, as comparisons may be scaled and
added. -/
theorem isSubcone_le_self : IsSubcone {u : CenteredFamily X Γ | u ≤ u} where
  isClosed := isClosed_leAlong continuous_id continuous_id
  zero_mem := zero_le _
  smul_mem c _ h := h.smul c
  coneAdd_mem _ h _ := h.leAlong_coneAdd

/-- The order is Archimedean: if `a u ≤ x` for all `a < θ`, then `θ u ≤ x`. -/
theorem smul_le_of_forall_lt (le : ∀ a < θ, a • u ≤ x) : θ • u ≤ x := by
  obtain rfl | pos := eq_zero_or_pos θ
  · simp [zero_le]
  have closed : IsClosed {a : ℝ≥0 | a • u ≤ x} := isClosed_leAlong (by fun_prop) continuous_const
  exact closed.closure_subset_iff.2 (show Set.Iio θ ⊆ _ from le) (isLUB_Iio.mem_closure ⟨0, pos⟩)

/-! ### The meet

The meet along a homomorphism `g : Δ → Γ`, `x.meetAlong w g`, is the family on `Γ` whose value
at `E` is the projection of `x (E + g D) ∔ w D` to the points that depend only on `E`. For the
default `g = id` it is written `x ∧ w` in the comments; for self-absorbing families this is the
greatest lower bound. -/

section Along

variable {Θ : Type} [Finite Θ] [AddCommGroup Θ] {v : CenteredFamily X Θ} {g : Δ →+ Γ}

/-- If `v ≤_f x`, with `f` additive, and `v ≤ w` along `f ∘ g`, then `v` lies below the meet of `x`
and `w` along `f`. -/
theorem leAlong_meetAlong {f : Γ →+ Θ} (h : LeAlong f v x) (h' : LeAlong (f ∘ g) v w) :
    LeAlong f v (x.meetAlong w g) :=
  -- The sheared sum absorbs `f (E + g D)` and `f (g D)` in `v`, hence `f E`.
  .map_right (h.shear_right h'.neg)

/-- The meet lies below each upper bound of its first term. -/
theorem meetAlong_le (h : x ≤ y) : x.meetAlong w g ≤ y :=
  (h.shear_left .zero (F := (·, 0))).map_left (.fst Γ Δ) _

/-- The meet increases with both terms. -/
theorem meetAlong_mono {w'} (h : x ≤ y) (h' : w ≤ w') : x.meetAlong w g ≤ y.meetAlong w' g :=
  leAlong_meetAlong (meetAlong_le h) h'.meetAlong

theorem meet_le_left [x.IsSelfAbsorbing] : x.meetAlong w g ≤ x := meetAlong_le le_self

/-- For self-absorbing `w`, the meet of `x` and `w` along `g` lies below `w`, along `g`. -/
theorem meet_le_right [w.IsSelfAbsorbing] : LeAlong g (x.meetAlong w g) w := le_self.meetAlong

/-- If `x` is its meet with a self-absorbing `w` along `g`, then `x ≤_g w`. The converse is
`LeAlong.meetAlong_eq`. -/
theorem leAlong_of_meetAlong_eq [w.IsSelfAbsorbing] (eq : x.meetAlong w g = x) : LeAlong g x w :=
  eq ▸ meet_le_right

/-- **The meet is greatest.** For self-absorbing `x`, `w` and additive `f`, a family `v` lies below
the meet along `f` iff `v ≤_f x` and `v ≤ w` along `f ∘ g`. -/
theorem leAlong_meetAlong_iff [x.IsSelfAbsorbing] [w.IsSelfAbsorbing] {f : Γ →+ Θ} :
    LeAlong f v (x.meetAlong w g) ↔ LeAlong f v x ∧ LeAlong (f ∘ g) v w :=
  ⟨fun h => ⟨h.trans meet_le_left, h.trans meet_le_right⟩,
    fun h => leAlong_meetAlong h.1 h.2⟩

variable (x g) in
/-- The kernel along `g`, the meet with `0`: for self-absorbing `x` the greatest family below `x`
that is invariant under the translations by `g D`, and for a group of characters the kernel of
`a ↦ a ∘ g`. The image is `restrict`. -/
abbrev kernel : CenteredFamily X Γ := x.meetAlong 0 g

/-- **Exactness.** Let `π : Γ → Θ` be an onto homomorphism, so that its fibres have equal size
(`IsBalanced`), and let its kernel be the range of `g : Δ → Γ`. Let the family `E ↦ x E` have
`x ≤ x ≤ ϱ 𝓘`. The greatest family below `x` that is invariant under translations of `E` by values
of `g` is the projection of `x E` to the points that depend only on `π E`. For characters of `Γ`:
those that vanish on the range of `g` are those that factor through `π`. -/
theorem kernel_eq_comap_map [x.IsSelfAbsorbing] {π : Γ →+ Θ} (hπ : IsBalanced π)
    (exact : Exact g π) : x.kernel g = (x.map π hπ).comap π hπ := by
  -- Write each `e` as `σ (π e) + g (q e)`. The kernel `k` does not see the second term. So `x`
  -- absorbs the first term in `k`, and then so does its projection.
  obtain ⟨σ, lifts⟩ := hπ.surjective.hasRightInverse
  choose q eq using fun e => (exact (e - σ (π e))).1 (by simp [lifts _])
  set k := x.kernel g
  set m := (x.map π hπ).comap π hπ
  have unseen {y} : LeAlong (g ∘ q) k y := meet_le_right.trans .zero_left
  have lifted : LeAlong (σ ∘ π) k x := (meet_le_left.sub unseen).congr (by simp [eq])
  have le : k ≤ m := ((lifted.map_right.comap_right hπ).add unseen).congr (by simp [eq])
  -- Conversely the projection lies below `x`, and `π ∘ g = 0`.
  have below : m ≤ x := (le_self.map_left π hπ).comap_left π hπ rfl
  exact eq_of_le_of_ge le
    (leAlong_meetAlong below (LeAlong.zero.comap_left π hπ exact.comp_eq_zero))

end Along

/-- Let `x ≤ y` with `y` self-absorbing, and suppose `d(x, s)² + d(s, s ∧ y)² ≤ d(x, s ∧ y)²`. Then
`s ≤ y`, as `s ∧ y` is no farther than `s` from `x = x ∧ y`. The hypothesis holds if `s` is the
point nearest to `x` in a closed convex set that contains `s ∧ y`. -/
theorem le_of_dist_sq_add_le [y.IsSelfAbsorbing] {s} (le : x ≤ y)
    (nearest : dist x s ^ 2 + dist s (s.meetAlong y) ^ 2 ≤ dist x (s.meetAlong y) ^ 2) : s ≤ y := by
  have near : dist x (s.meetAlong y) ^ 2 ≤ dist x s ^ 2 := by
    simpa [le.meetAlong_eq] using dist_meetAlong_sq_le (g := .id Γ) x s y y
  exact leAlong_of_meetAlong_eq (by simpa [eq_comm] using nearest.trans near)

/-- **Completeness.** A nonempty set `S` of self-absorbing families has a greatest lower bound, and
this is self-absorbing. -/
theorem exists_isGLB {S : Set (CenteredFamily X Γ)} (mem : y ∈ S)
    (self : ∀ v ∈ S, v.IsSelfAbsorbing) : ∃ x, x.IsSelfAbsorbing ∧ IsGLB S x := by
  -- Among the families above all lower bounds take the one of least norm. It lies below each
  -- `v ∈ S`, since its meet with `v` is again such a family, and meets do not increase the norm.
  let C := upperBounds (lowerBounds S)
  have closed : IsClosed C := by
    simpa only [C, upperBounds, Set.ofPred_forall] using!
      isClosed_biInter fun z _ => isClosed_leAlong (f := id) continuous_const continuous_id
  -- Comparisons may be scaled and added.
  have convex : IsConvex C := fun u hu v hv a b sum z hz => by
    simpa [smul_coneAdd_smul, sum] using! ((hu hz).smul a).leAlong_coneAdd ((hv hz).smul b)
  obtain ⟨x, above, shortest⟩ := convex.exists_nearest closed ⟨y, fun _ hz => hz mem⟩ 0
  have below : x ∈ lowerBounds S := fun v hv =>
    have := self v hv
    have meet : x.meetAlong v ∈ C := fun _ hz => leAlong_meetAlong (above hz) (hz hv)
    le_of_dist_sq_add_le (zero_le v) (shortest _ meet)
  -- A lower bound that lies above all lower bounds lies below itself.
  have le_self : x ≤ x := above below
  have := self y mem
  exact ⟨x, .of_le le_self (below mem), below, above⟩

/-! ### Marginals -/

/-- A projection formula: for self-absorbing `u` and `x`, the first marginal of `u (E, D) ∔ x E` is
the first marginal of `u` plus `x`. -/
theorem map_fst_coneAdd_prod_zero {u : CenteredFamily X (Γ × Δ)} [u.IsSelfAbsorbing]
    [x.IsSelfAbsorbing] : (u ∔ x.prod 0).map _ isBalanced_fst = u.map _ isBalanced_fst ∔ x := by
  rw [prod, comap_zero, coneAdd_zero]
  exact (isConeEmbedding_comap _ isBalanced_fst).nearest_coneAdd
    ((le_self.map_left (.fst Γ Δ) _).inner_le_inner_comap le_self _)

/-- Let `u` on `Γ × Δ` be self-absorbing, below `w` along `d ↦ (0, d)` and above `w` along the
second projection. Then `u` is the independent sum of its first marginal and `w`. In the same way a
subgroup of `A × W` that contains `0 × W` is the product of a subgroup of `A` and `W`. -/
theorem eq_prod_of_leAlong {u : CenteredFamily X (Γ × Δ)} [u.IsSelfAbsorbing]
    (below : LeAlong (0, ·) u w) (above : LeAlong Prod.snd w u) :
    u = (u.map _ isBalanced_fst).prod w := by
  -- In itself `u` absorbs the projection to the second factor, hence that to the first.
  have second : LeAlong (fun q => (0, q.2)) u u := below.trans (g := .inr Γ Δ) above
  have first : LeAlong (fun q => (q.1, 0)) u u := (le_self.sub second).congr (by simp)
  have marginal : LeAlong (·, 0) u (u.map _ isBalanced_fst) := .map_right first
  exact eq_of_le_of_ge ((marginal.prod_right below).congr (by simp))
    ((le_self.map_left (.fst Γ Δ) _).prod_left above)

/-! ### The join -/

section Join

variable {Θ : Type} [Finite Θ] [Nonempty Θ] {g : Δ →+ Γ}
  {z : CenteredFamily X Θ} {φ : Θ → Δ} {ψ : Θ → Γ}

variable (x z ψ) in
/-- The join along `ψ`: its value at `D` is the projection of `x (E + ψ D) ∔ z D ∔ x E` to the
points that depend only on `D` (the push-forward `map`). The first and last terms together record
what `x` reads of `ψ D`. For example, for `x = 𝓘(· mod H)`, `z = 0` and `ψ = id` the sum is
`𝓘((E + D) mod H, E mod H) = 𝓘(E mod H) ∔ 𝓘(D mod H)`, and its projection is `𝓘(D mod H)`.

For self-absorbing families and additive `ψ` the join is the least `v` with `z ≤ v` and `x ≤_ψ v`;
for groups of characters it is the sum of `z` and the image of `x` under `a ↦ a ∘ ψ`. Along the
identity it is the least upper bound `x ∨ z`; the join of `𝓘(E mod H)` and `𝓘(E mod H')` is
`𝓘(E mod (H ∩ H'))`. -/
def joinAlong : CenteredFamily X Θ := (x ⊗[ψ] z ∔ x.prod 0).map _ isBalanced_snd

variable (x ψ) in
/-- The restriction along `ψ`, the join with `0`: for self-absorbing `x` and additive `ψ` the least
`v` with `x ≤_ψ v`, and for a group of characters the image under `a ↦ a ∘ ψ`. It plays the role of
the pull-back `x ∘ ψ` when the fibres of `ψ` do not have equal size. -/
abbrev restrict : CenteredFamily X Θ := x.joinAlong 0 ψ

/-- The join commutes with scaling. -/
theorem smul_joinAlong : θ • x.joinAlong z ψ = (θ • x).joinAlong (θ • z) ψ := by
  simp [joinAlong, ← map_smul, smul_coneAdd, ← comap_smul, smul_prod]

/-- **Distance from a join.** Let `B`, `T` be independent and uniform, and `S = B + ψ T` for any map
`ψ`. The join `j` of `v` and `z` along `ψ` is the projection of `v S ∔ z T ∔ v B` to the points that
depend only on `T`. If `y` absorbs `ψ` in `m`, then `d(j, y)² ≤ d(v, m)² + d(z, y)²`. -/
theorem LeAlong.dist_joinAlong_sq_le (v : CenteredFamily X Γ) (z : CenteredFamily X Θ) {m y}
    (le : LeAlong ψ m y) :
    dist (v.joinAlong z ψ) y ^ 2 ≤ dist v m ^ 2 + dist z y ^ 2 := by
  -- Add `v B` to `m S ∔ y T = m B ∔ y T` and project. As `B` is independent of `T`, this gives `y`.
  have value : (m ⊗[ψ] y ∔ v.prod 0).map _ isBalanced_snd = y := by
    rw [leAlong_iff_comap_shear_prod_eq.1 le, prod_add_prod, map_snd_prod, coneAdd_zero]
  nth_rw 1 [← value]
  grw [joinAlong, dist_map_le, dist_coneAdd_right_le, dist_comap, dist_prod_sq]

/-- If `y` absorbs `ψ` in `m`, then its join with `v` along `ψ` is within `d(v, m)` of `y`. -/
theorem LeAlong.dist_joinAlong_le (v : CenteredFamily X Γ) {m y} (le : LeAlong ψ m y) :
    dist (v.joinAlong y ψ) y ≤ dist v m :=
  le_of_sq_le_sq (by simpa using le.dist_joinAlong_sq_le v y) dist_nonneg

/-- The restriction of a family along any map is no longer than the family. -/
theorem norm_restrict_le : ‖x.restrict ψ‖ ≤ ‖x‖ := LeAlong.zero_left.dist_joinAlong_le x

/-- A self-absorbing `x` lies below its join with `z` along any map `ψ`. -/
theorem leAlong_joinAlong_left [x.IsSelfAbsorbing] : LeAlong ψ x (x.joinAlong z ψ) :=
  -- The sum `x (E + ψ D) ∔ z D ∔ x E` absorbs `E + ψ D` and `E` in `x`, hence `ψ D`.
  have sheared : LeAlong (fun q => q.1 + ψ q.2) x (x ⊗[ψ] z) := le_self.shear_right .zero
  .map_right ((sheared.add_coneAdd le_self.prod_fst.neg).congr (by simp))

/-- What lies below `z` along `φ` lies below every join with `z`. -/
theorem LeAlong.joinAlong_right (h : LeAlong φ w z) : LeAlong φ w (x.joinAlong z ψ) :=
  .map_right (.coneAdd_right (zero.shear_right h) _)

/-- If `x ≤ z` along `g ∘ φ` and `w ≤_φ z`, then `z` absorbs the translation of `D` by `φ` in
`x (E + g D) ∔ w D ∔ v E`, for any `v`. -/
theorem shear_add_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong (fun a => (0, φ a)) (x ⊗[g] w ∔ v.prod 0) z := by
  have fixed : LeAlong (fun a => (0, φ a)) (v.prod 0) 0 := LeAlong.zero.prod_left .zero_left
  simpa using (left.shear_left right (g := g)).leAlong_coneAdd fixed

/-- If `x ≤ z` along `g ∘ φ` and `w ≤_φ z`, then the join along `g` lies below `z` along `φ`. -/
theorem joinAlong_leAlong (left : LeAlong (g ∘ φ) x z) (right : LeAlong φ w z) :
    LeAlong φ (x.joinAlong w g) z :=
  (shear_add_leAlong left right).map_left (.snd Γ Δ) _

variable [hx : x.IsSelfAbsorbing] [hw : w.IsSelfAbsorbing]

omit hx in
/-- A self-absorbing `w` lies below the join of `x` and `w`. -/
theorem le_joinAlong_right : w ≤ x.joinAlong w g := hw.le_self.joinAlong_right

/-- **The join is least.** For self-absorbing `x`, `w`, the join along `g` lies below `z` along `φ`
iff `x ≤ z` along `g ∘ φ` and `w ≤_φ z`. -/
theorem joinAlong_leAlong_iff :
    LeAlong φ (x.joinAlong w g) z ↔ LeAlong (g ∘ φ) x z ∧ LeAlong φ w z :=
  ⟨fun h => ⟨leAlong_joinAlong_left.trans h, .of_le_left le_joinAlong_right h⟩,
    fun h => joinAlong_leAlong h.1 h.2⟩

omit hw in
/-- For self-absorbing `x` and additive `g`, the restriction along `g` lies below `z` along `φ` iff
`x` does along `g ∘ φ`. -/
theorem restrict_leAlong_iff : LeAlong φ (x.restrict g) z ↔ LeAlong (g ∘ φ) x z :=
  joinAlong_leAlong_iff.trans (and_iff_left .zero_left)

omit hw in
/-- For self-absorbing `x`, the restriction along an onto homomorphism `g` is the pull-back
`E ↦ x (g E)`. -/
theorem restrict_eq_comap (hg : IsBalanced g) : x.restrict g = x.comap g hg :=
  (eq_of_le_of_ge (leAlong_joinAlong_left.comap_left g hg rfl)
    (restrict_leAlong_iff.2 (le_self.comap_right hg))).symm

/-- The join along `g` of self-absorbing `x`, `w` is self-absorbing, being the push-forward of
`x (E + g D) ∔ w D ∔ x E` to `D`. -/
instance IsSelfAbsorbing.joinAlong : (x.joinAlong w g).IsSelfAbsorbing := .map (.snd Γ Δ) _

-- `m x w` is the meet and `j x w` the join of `x` and `w` along `g`.
local notation "m" x:max w:max => meetAlong x w g
local notation "j" x:max w:max => joinAlong x w g

/-- **Splitting.** Let `g : Δ → Γ` be additive, let `x ≤ v` on `Γ` and `w` on `Δ` be self-absorbing,
and let `m`, `j` be the meet and the join of `x`, `w` along `g` (`meetAlong`, `joinAlong`). Then
`x (E + g D) ∔ w D ∔ v E = (m ∔ v) E ∔ j D` for independent uniform `E`, `D`. That is, once `v E` is
added, the sum `x (E + g D) ∔ w D` falls apart into the meet, which depends only on `E`, and the
join, which depends only on `D`. In the statement both sides are families of `(E, D)`.

For `g = id`, `v = x = 𝓘(· mod H)` and `w = 𝓘(· mod H')` the right side is
`𝓘(E mod (H + H')) ∔ 𝓘(E mod H) ∔ 𝓘(D mod (H ∩ H'))`. -/
theorem shear_add_eq_meet_prod_join [v.IsSelfAbsorbing] (le : x ≤ v) :
    x ⊗[g] w ∔ v.prod 0 = (m x w ∔ v).prod (j x w) := by
  -- The left side `u` has the first marginal `m ∔ v`. The join lies above `x` and `w`, hence above
  -- `u`; and it lies below `u`, being the second marginal of a smaller family.
  set u := x ⊗[g] w ∔ v.prod 0
  have first : u.map _ isBalanced_fst = m x w ∔ v := map_fst_coneAdd_prod_zero
  have below : LeAlong (0, ·) u (j x w) :=
    shear_add_leAlong leAlong_joinAlong_left le_joinAlong_right
  have smaller : x ⊗[g] w ∔ x.prod 0 ≤ u := coneAdd_le_coneAdd le_self (le.prod (zero_le 0))
  exact first ▸ eq_prod_of_leAlong below (smaller.map_left (.snd Γ Δ) _)

variable (x w g) in
/-- **The squared norm is modular**: `‖m‖² + ‖j‖² = ‖x‖² + ‖w‖²` for the meet `m` and the join `j`
along `g` of self-absorbing `x`, `w`. -/
theorem norm_meetAlong_sq_add : ‖m x w‖ ^ 2 + ‖j x w‖ ^ 2 = ‖x‖ ^ 2 + ‖w‖ ^ 2 := by
  -- Measure both sides of the splitting from `x E`.
  calc _ = dist ((m x w ∔ x).prod (j x w)) (x.prod 0) ^ 2 := by
        rw [dist_prod_sq, dist_coneAdd_self, ← norm_def]
    _ = _ := by
        rw [← shear_add_eq_meet_prod_join le_self, dist_coneAdd_self, norm_comap, norm_prod_sq]

variable (x w g) in
/-- **The mass is modular**: the meet and the join along `g` of self-absorbing `x`, `w` have the
same total mass as `x` and `w`, as `|A ∩ B| |A + B| = |A| |B|` for finite subgroups. -/
theorem mass_meetAlong_add_mass_joinAlong : ⟪m x w, 1⟫ + ⟪j x w, 1⟫ = ⟪x, 1⟫ + ⟪w, 1⟫ := by
  have split : ⟪(m x w ∔ x).prod (j x w), 1⟫ = ⟪x ⊗[g] w ∔ x.prod 0, 1⟫ := by
    rw [shear_add_eq_meet_prod_join le_self]
  simp only [inner_coneAdd_one, inner_comap_one, inner_prod_one,
    CatZeroCone.inner_zero_left] at split
  linarith

end Join

/-! ### Families of pairs

A self-absorbing family `z (E, D)` on `Γ × Δ` stands for a group of pairs `(a, a')` of characters.
For example `𝓘(E + g D)` is the group of the `(a, a ∘ g)`, with image `𝓘` and kernel `0`. -/

section Pairs

variable (z : CenteredFamily X (Γ × Δ))

/-- The image of a family `z` on `Γ × Δ`: the family on `Γ` that is the restriction (`restrict`) of
`z` along `E ↦ (E, 0)`. If `z` stands for a group of pairs `(a, a')` of characters of `Γ` and `Δ`,
it stands for the image of this group under `(a, a') ↦ a`. -/
abbrev im : CenteredFamily X Γ := z.restrict (AddMonoidHom.inl Γ Δ)

/-- The kernel of a family `z` on `Γ × Δ`: the family on `Δ` whose value at `D` is the projection of
`z (E, D)` to the points that depend only on `D`. If `z` stands for a group of pairs of characters,
it stands for the `a'` with `(0, a')` in this group, the kernel of `(a, a') ↦ a` (`kernel_inl`). -/
abbrev ker : CenteredFamily X Δ := z.map (AddMonoidHom.snd Γ Δ) isBalanced_snd

instance [z.IsSelfAbsorbing] : z.ker.IsSelfAbsorbing := .map ..

/-- For self-absorbing `z`, the greatest family below `z` that is invariant under translations of
`E` (`kernel`) is `z.ker`, read at `D`. So masses and squared norms add over `z.ker` and `z.im`. -/
theorem kernel_inl [z.IsSelfAbsorbing] : z.kernel (.inl Γ Δ) = prod 0 z.ker := by
  simpa [prod] using! kernel_eq_comap_map (π := .snd Γ Δ) isBalanced_snd (Exact.inl_snd (R := ℤ))

end Pairs

/-! ### Inner products and the order

Picture a self-absorbing family as a filtration of the group of characters, that is, as a bounded
function `≥ 0` on this group whose superlevel sets are subgroups; "for functions" refers to this
picture, which `New.ModP.Family.Steps` justifies. Then `θ 𝓘` is the constant `θ` and the meet is
the minimum. -/

variable [hx : x.IsSelfAbsorbing] [hy : y.IsSelfAbsorbing]

/-- **Inner products are supermodular.** Let `x`, `y` be self-absorbing and below `v`, for example
their join. If `p ≤ q ≤ q`, then `⟪p, x⟫ + ⟪q, y⟫ ≤ ⟪p, x ∧ y⟫ + ⟪q, v⟫`. For subgroups and `p = q`
this is `|U ∩ A| |U ∩ B| ≤ |U ∩ A ∩ B| |U ∩ (A + B)|`. -/
theorem inner_add_inner_le_inner_meet_add (left : x ≤ v) (right : y ≤ v) (le : p ≤ q)
    (self : q ≤ q) : ⟪p, x⟫ + ⟪q, y⟫ ≤ ⟪p, x.meetAlong y⟫ + ⟪q, v⟫ := by
  -- Up to a term `ϱ 𝓘(E)`, the point `x (E + D) ∔ y D` is `(x ∧ y) E ∔ (x ∨ y) D`. Take inner
  -- products with `p (E + D) ∔ q D = p E ∔ q D`; the products with `ϱ 𝓘(E)` cancel.
  obtain ⟨ϱ, bounded : x ≤ ϱ • 1⟩ := hx.exists_le
  let ι := AddMonoidHom.id Γ
  have split : x ⊗[ι] y ∔ prod (ϱ • 1) 0 = (x.meetAlong y ∔ ϱ • 1).prod (x.joinAlong y ι) :=
    shear_add_eq_meet_prod_join bounded
  have fixed : p ⊗[ι] q = p.prod q := leAlong_iff_comap_shear_prod_eq.1 le
  calc ⟪p, x⟫ + ⟪q, y⟫ = ⟪p.prod q, x ⊗[ι] y⟫ := by rw [← fixed, inner_comap, inner_prod]
    _ ≤ ⟪p, x.meetAlong y⟫ + ⟪q, x.joinAlong y ι⟫ :=
        inner_prod_le_of_add_smul_one_eq (c' := 0) (by simpa using split)
    _ ≤ _ := by grw [inner_le_inner_of_le self (joinAlong_leAlong left right)]

/-- **Exchange of order**: for self-absorbing `x ≤ y` and for `p ≤ q ≤ q`,
`⟪p, y⟫ + ⟪q, x⟫ ≤ ⟪p, x⟫ + ⟪q, y⟫`. In a Hilbert space this reads `⟪q - p, y - x⟫ ≥ 0`. -/
theorem IsSelfAbsorbing.exchange (le : x ≤ y) (le' : p ≤ q) (self : q ≤ q) :
    ⟪p, y⟫ + ⟪q, x⟫ ≤ ⟪p, x⟫ + ⟪q, y⟫ := by
  grw [inner_add_inner_le_inner_meet_add le_self le le' self,
    inner_le_inner_of_le le' meet_le_right]

omit hx in
/-- If `x ≤ y` with `y` self-absorbing, and the mass of `y` is at most that of `x`, then `x = y`. -/
theorem IsSelfAbsorbing.eq_of_le_of_inner_one_le (le : x ≤ y) (mass : ⟪y, 1⟫ ≤ ⟪x, 1⟫) :
    x = y := by
  -- If `y ≤ ϱ 𝓘`, the squared distance is at most `2 ϱ` times the difference of the masses.
  obtain ⟨ϱ, bounded⟩ := hy.exists_le
  have rigid := bounded.dist_sq_le le
  grw [mass] at rigid
  simpa using rigid

/-- **The order read on inner products.** Let `x`, `y` be self-absorbing and below `v`. If `x` has
no larger product with `v` than with `y`, then `x ≤ y`. For functions: `y = v` wherever `x` is not
zero, and `x ≤ v`. -/
theorem le_of_inner_le (left : x ≤ v) (right : y ≤ v) (le : ⟪x, v⟫ ≤ ⟪x, y⟫) : x ≤ y := by
  -- The meet `m ≤ x` has `‖m‖² ≤ ⟪m, x⟫`, and `‖x‖² ≤ ⟪x, m⟫` by supermodularity. So it is `x`.
  have full : ⟪x, x⟫ ≤ ⟪x, x.meetAlong y⟫ := by
    linarith [inner_add_inner_le_inner_meet_add left right le_self hx.le_self]
  exact leAlong_of_meetAlong_eq (eq_of_inner_self_le (inner_le_inner meet_le_left) full)

end ModP.CenteredFamily
