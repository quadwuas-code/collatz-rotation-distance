import New.ModP.Family.Basic

/-!
# The order of families

This file defines the relation by which the step *Digits* compares families. `X` is an entropy cone,
with sum `∔` and information points `𝓘(Z)`; a family is an equivariant map `E ↦ x E` from uniform
variables to the centered points of `X` (`CenteredFamily`), and `1` is the family `𝓘`.
Let `x` be a family on a finite
abelian group `Γ`, `y` one on `Δ`, and `f : Δ → Γ`. Then `x ≤_f y`, or `y` *absorbs* `f` in `x`, if
`x (E + f D) ∔ y D = x E ∔ y D` for independent uniform `E`, `D` (`LeAlong f x y`: the map, then the
family that is translated, then the one that absorbs); `x ≤ y` is the case `f = id`. The picture is
that `y D` records what `x` reads of `f D`: for subgroups `H`, `H'`, `𝓘(E mod H) ≤ 𝓘(E mod H')` iff
`H' ⊆ H`, and `a 𝓘 ≤ b 𝓘` for numbers `a ≤ b`. Despite its sign the relation is not reflexive, so
`x ≤ x` is a real hypothesis. On the *self-absorbing* families, those with `x ≤ x ≤ ϱ 𝓘` for some
`ϱ`, it is a lattice order (`New.ModP.Family.Lattice`).

Main results: the relation is transitive (`LeAlong.trans`), and the inner product with a family
`u ≤ u` is monotone (`LeAlong.inner_le_inner_comap`), as is that with any family if `y` is a
multiple of `𝓘` (`LeAlong.inner_le_add`). `Lattice` gets from it that the order is antisymmetric,
and so the modular laws. The mass `⟪x, 1⟫` is monotone, and strictly so below a multiple of `𝓘`
(`LeAlong.dist_sq_le`).
-/

open Function Discrete CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace ModP.CenteredFamily

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ α : Type}
  [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ]
  {x x' y y' z u : CenteredFamily X Γ} {ϱ : ℝ≥0} {δ δ' : ℝ}

/-! ### The order along a map -/

section Nonempty

variable [Nonempty Δ] [Nonempty Θ]

/-- The order of families along `f`, written `x ≤_f y`: for independent uniform `E` and `D`, the sum
`x E ∔ y D` moves by at most `δ` (by default not at all) when `E` is translated by `f D`. We say
that `y` absorbs `f` in `x`. For example `𝓘` absorbs every `f` in `𝓘`, as `𝓘(E) ∔ 𝓘(D) = 𝓘(E, D)`
and the pairs `(E + f D, D)` and `(E, D)` determine each other. Likewise `𝓘(D mod H')` absorbs the
identity in `𝓘(E mod H)` iff `H' ⊆ H`, that is, iff `D mod H'` determines `D mod H`. -/
def LeAlong (f : Δ → Γ) (x : CenteredFamily X Γ) (y : CenteredFamily X Δ) (δ : ℝ := 0) : Prop :=
  ∀ ⦃E D⦄, Uniform (pair E D) → dist (x (E + f ∘ D) ∔ y D) (x E ∔ y D) ≤ δ

/-- The order along the identity. It is transitive, but in general not reflexive. For the top binary
digit `κ` on `ℤ/4` the family `x = 𝓘(κ E)` has `¬ x ≤ x`: because of the carry, `κ E` and `κ D` do
not determine `κ (E + D)`. -/
instance : LE (CenteredFamily X Γ) := ⟨(LeAlong (AddMonoidHom.id Γ) · ·)⟩

section Along

variable {f f' : Δ → Γ} {y y' : CenteredFamily X Δ}

omit [Finite Γ] [Finite Δ] [Nonempty Δ] in
/-- The shear `(e, d) ↦ (e + f d, d)` takes uniform variables to uniform variables. -/
theorem isBalanced_shear (f : Δ → Γ) : IsBalanced fun q : Γ × Δ => (q.1 + f q.2, q.2) :=
  .of_bijective (bijective_shear f)

/-- The sheared sum `x ⊗[f] y` is the family `(E, D) ↦ x (E + f D) ∔ y D`, the pull-back of the
independent sum `x.prod y` by the shear. It is a sum, not a tensor product. -/
scoped notation:70 x " ⊗[" f "] " y:71 => comap (prod x y) _ (isBalanced_shear f)

theorem shear_pair {E D} (h : Uniform (pair E D)) :
    (x ⊗[f] y) (pair E D) = x (E + f ∘ D) ∔ y D :=
  (comap_apply _ _ _ h).trans (prod_pair (h.shear f))

/-- `x ≤_f y` holds up to `δ` iff the shear moves the independent sum `x.prod y`, the family
`(E, D) ↦ x E ∔ y D`, by at most `δ`. -/
theorem leAlong_iff_dist : LeAlong f x y δ ↔ dist (x ⊗[f] y) (x.prod y) ≤ δ := by
  have eval {E D} (h : Uniform (pair E D)) :
      dist (x (E + f ∘ D) ∔ y D) (x E ∔ y D) = dist (x ⊗[f] y) (x.prod y) := by
    rw [← dist_apply _ _ (pair E D), shear_pair h, prod_pair h]
  obtain ⟨E, D, h⟩ := exists_uniform_pair Γ Δ
  exact ⟨fun le => (eval h).ge.trans (le h), fun le _ _ h => (eval h).le.trans le⟩

/-- `x ≤_f y` iff the shear `(e, d) ↦ (e + f d, d)` fixes `x.prod y`. -/
theorem leAlong_iff_comap_shear_prod_eq : LeAlong f x y ↔ x ⊗[f] y = x.prod y :=
  leAlong_iff_dist.trans dist_le_zero

/-- The order is closed: if `x t`, `y t` depend continuously on `t`, the `t` with `x t ≤_f y t` form
a closed set. -/
theorem isClosed_leAlong {τ : Type*} [TopologicalSpace τ] {x : τ → CenteredFamily X Γ}
    {y : τ → CenteredFamily X Δ} (hx : Continuous x) (hy : Continuous y) :
    IsClosed {t | LeAlong f (x t) (y t)} := by
  simp only [leAlong_iff_comap_shear_prod_eq, prod]
  exact isClosed_eq (by fun_prop) (by fun_prop)

namespace LeAlong

theorem eq (h : LeAlong f x y) {E D} (hED : Uniform (pair E D)) : x (E + f ∘ D) ∔ y D = x E ∔ y D :=
  dist_le_zero.1 (h hED)

/-- Two shears that differ by an absorbed map give the same sum. -/
theorem shear_eq (h : LeAlong (f - f') x y) : x ⊗[f] y = x ⊗[f'] y := by
  conv_rhs => rw [← leAlong_iff_comap_shear_prod_eq.1 h]
  simp [comap_comap, comp_def]

/-! #### The absorbed maps form a group -/

/-- Every family absorbs the zero map. -/
theorem zero : LeAlong 0 x y := fun _ _ _ => by simp

/-- The zero family lies below every family, along every map. -/
theorem zero_left : LeAlong f 0 y := fun _ _ _ => by simp

/-- The difference of two absorbed maps is absorbed. -/
theorem sub (h : LeAlong f x y) (h' : LeAlong f' x y) : LeAlong (f - f') x y := by
  -- The shears by `f` and by `f - f'` differ by the absorbed map `f'`.
  have same : x ⊗[f] y = x ⊗[f - f'] y := shear_eq (by rwa [sub_sub_cancel])
  rwa [leAlong_iff_comap_shear_prod_eq, ← same, ← leAlong_iff_comap_shear_prod_eq]

/-- The negative of an absorbed map is absorbed. -/
theorem neg (h : LeAlong f x y) : LeAlong (-f) x y := by simpa using zero.sub h

/-- The sum of two absorbed maps is absorbed. -/
theorem add (h : LeAlong f x y) (h' : LeAlong f' x y) : LeAlong (f + f') x y := by
  simpa using h.sub h'.neg

/-- The sum of finitely many absorbed maps is absorbed. -/
theorem sum {σ : Type} [Fintype σ] {f : σ → Δ → Γ} (h : ∀ s, LeAlong (f s) x y) :
    LeAlong (∑ s, f s) x y :=
  Finset.sum_induction f (LeAlong · x y) (fun _ _ => add) zero fun s _ => h s

/-- Integer multiples of an absorbed map are absorbed. -/
theorem zsmul (h : LeAlong f x y) (m : ℤ) : LeAlong (m • f) x y :=
  (AddSubgroup.ofSub {f | LeAlong f x y} ⟨0, zero⟩ fun _ hf _ hf' => add hf (neg hf')).zsmul_mem h m

section

variable {Γ' : Type} [Finite Γ'] [AddCommGroup Γ'] (h : LeAlong f x y δ)
include h

/-! #### Sums, pull-backs and push-forwards of comparisons

The standing hypothesis `h` is `x ≤_f y` up to the error `δ`; "`x` lies below `y` along `f`" and
"`y` absorbs `f` in `x`" both say this. The errors are carried along for
`New.Zeta.HeightUpperBound`, and a first reading can take `δ = 0`. -/

theorem nonneg : 0 ≤ δ := dist_nonneg.trans (leAlong_iff_dist.1 h)

theorem mono (le : δ ≤ δ') : LeAlong f x y δ' := fun _ _ hED => (h hED).trans le

theorem congr (eq : ∀ d, f d = f' d) : LeAlong f' x y δ := funext eq ▸ h

/-- Scaling both families by `c` scales the error by `c`. -/
theorem smul_mul (c : ℝ≥0) : LeAlong f (c • x) (c • y) (c * δ) := fun E D hED => by
  simp only [nnreal_smul_apply, ← smul_coneAdd]
  grw [dist_smul_smul, h hED]

/-- Comparisons may be pulled back. If `x ≤_f y`, and the map `F` has
`π ∘ F = f ∘ π'` for a homomorphism `π`, then `x ∘ π` lies below `y ∘ π'` along `F`. -/
theorem comap {F : Θ → Γ'} {π' : Θ → Δ} (π : Γ' →+ Γ) (hπ : IsBalanced π) (hπ' : IsBalanced π')
    (comm : π ∘ F = f ∘ π') :
    LeAlong F (x.comap π hπ) (y.comap π' hπ') δ := fun E D hED => by
  rw [comap_apply _ _ _ (hED.shear F).fst, comap_apply _ _ _ hED.fst, comap_apply _ _ _ hED.snd,
    map_comp_add, ← comp_assoc, comm]
  exact h (hED.comp (hπ.prodMap hπ'))

/-- If `x ≤_f y`, then `x` lies below the pull-back `y ∘ π` along `f ∘ π`. -/
theorem comap_right {π : Θ → Δ} (hπ : IsBalanced π) : LeAlong (f ∘ π) x (y.comap π hπ) δ := by
  simpa using h.comap (F := f ∘ π) (.id Γ) isBalanced_id hπ rfl

/-- If `x ≤_f y` and the map `F` lifts `f` through the homomorphism
`π`, then the pull-back `x ∘ π` lies below `y` along this lift. -/
theorem comap_left {F : Δ → Γ'} (π : Γ' →+ Γ) (hπ : IsBalanced π) (comm : π ∘ F = f) :
    LeAlong F (x.comap π hπ) y δ := by
  simpa using h.comap π hπ isBalanced_id comm

/-- Comparisons along the same map add, and so do their errors. -/
theorem coneAdd (h' : LeAlong f x' y' δ') : LeAlong f (x ∔ x') (y ∔ y') (δ + δ') := by
  rw [leAlong_iff_dist] at *
  grw [← prod_add_prod, comap_add, dist_coneAdd_coneAdd_le, h, h']

/-- Comparisons along the same map add. This is the case of `LeAlong.coneAdd` in which the second
comparison is exact, so that the error stays `δ`. -/
theorem leAlong_coneAdd (h' : LeAlong f x' y') : LeAlong f (x ∔ x') (y ∔ y') δ := by
  simpa using h.coneAdd h'

/-- A term may be added to the upper family. -/
theorem coneAdd_right (y' : CenteredFamily X Δ) : LeAlong f x (y ∔ y') δ := by
  simpa using h.coneAdd zero_left

theorem coneAdd_left (y' : CenteredFamily X Δ) : LeAlong f x (y' ∔ y) δ :=
  coneAdd_comm y y' ▸ h.coneAdd_right y'

/-- If `x ≤_f y`, then `(D, D') ↦ y D ∔ w D'` absorbs `f D` in `x`. -/
theorem prod_fst {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.fst) x (y.prod w) δ := (h.comap_right _).coneAdd_right _

/-- If `x ≤_f y`, then `(D', D) ↦ w D' ∔ y D` absorbs `f D` in `x`. -/
theorem prod_snd {w : CenteredFamily X Θ} :
    LeAlong (f ∘ Prod.snd) x (w.prod y) δ := (h.comap_right _).coneAdd_left _

/-- Comparisons may be pushed forward. If `x ≤_f y`, and the map `F`
has `F ∘ π' = π ∘ f` for a homomorphism `π`, then the push-forward `π_* x` lies below `π'_* y` along
`F`. -/
theorem map {F : Θ → Γ'} {π' : Δ → Θ} (π : Γ →+ Γ') (hπ : IsBalanced π) (hπ' : IsBalanced π')
    (comm : F ∘ π' = π ∘ f) :
    LeAlong F (x.map π hπ) (y.map π' hπ') δ := by
  -- The push-forward along `π × π'` takes the shear by `f` to the shear by `F`.
  grw [leAlong_iff_dist, ← map_prod,
    ← map_comap_comm_of_bijective (hf' := hπ.prodMap hπ') _ (isBalanced_shear f)
    (bijective_shear F) (funext (by simpa using congrFun comm.symm)), dist_map_le,
    leAlong_iff_dist.1 h]

/-- If `x ≤_f y`, then the push-forward of `x` along a homomorphism `π` lies below `y` along
`π ∘ f`. -/
theorem map_left (π : Γ →+ Γ') (hπ : IsBalanced π) : LeAlong (π ∘ f) (x.map π hπ) y δ := by
  simpa using h.map π hπ isBalanced_id rfl

end

/-- If `x ≤ y` along `f ∘ π`, then `x` lies below the push-forward of `y` by `π` along `f`. -/
theorem map_right {f : Θ → Γ} {π : Δ → Θ} {hπ : IsBalanced π} (h : LeAlong (f ∘ π) x y δ) :
    LeAlong f x (y.map π hπ) δ := by
  simpa using h.map (.id Γ) isBalanced_id hπ rfl

/-- If `y` absorbs `f` and `y'` absorbs `f'` in `x`, then `y ∔ y'` absorbs `f + f'`. -/
theorem add_coneAdd (h : LeAlong f x y) (h' : LeAlong f' x y') : LeAlong (f + f') x (y ∔ y') :=
  (h.coneAdd_right y').add (h'.coneAdd_left y)

/-- Finitely many comparisons along the same map add. -/
theorem coneSum_coneSum {σ : Type} {x : σ → CenteredFamily X Γ} {y : σ → CenteredFamily X Δ}
    (s : Finset σ) (h : ∀ i, LeAlong f (x i) (y i)) : LeAlong f (coneSum s x) (coneSum s y) :=
  coneSum_induction_on₂ (P := fun _ => (LeAlong f · ·)) s zero_left fun i _ _ _ _ _ =>
    (h i).leAlong_coneAdd

/-- An exact comparison may be scaled: the case `δ = 0` of `LeAlong.smul_mul`. -/
theorem smul (h : LeAlong f x y) (c : ℝ≥0) : LeAlong f (c • x) (c • y) := by
  simpa using h.smul_mul c

end LeAlong

end Along

theorem zero_le (x : CenteredFamily X Γ) : 0 ≤ x := .zero_left

/-- For any map `ζ` (not the digit filtration of later files), the family `D ↦ 𝓘(ζ D)` absorbs in
`𝓘` every function of `ζ D`. -/
theorem one_leAlong_infoComp (κ : α → Γ) (ζ : Θ → α) : LeAlong (κ ∘ ζ) 1 (infoComp X ζ) :=
  fun E D hED => by
    simpa [hED.fst, (hED.shear _).fst, infoComp_apply _ hED.snd] using!
      info_add_comp_coneAdd_info hED.fst (hED.independent.comp id ζ) κ

/-- The family `𝓘` lies below itself: `𝓘(E + D) ∔ 𝓘(D) = 𝓘(E) ∔ 𝓘(D)`. -/
theorem one_le_one : (1 : CenteredFamily X Γ) ≤ 1 := one_leAlong_infoComp id id

/-- On `ℤ/q`, `x ≤ y` implies the order along multiplication by any `c`. -/
theorem leAlong_const_mul_of_le {q : ℕ} [NeZero q] {x y : CenteredFamily X (ZMod q)} (h : x ≤ y)
    (c : ZMod q) :
    LeAlong (c * ·) x y := by
  simpa [Pi.smul_def] using h.zsmul c.val

/-- If `x ≤ y` and `a ≤ b`, then `a x ≤ b y`: scale by `a`, and add `(b - a) y` to the upper family.
For example `a 𝓘 ≤ b 𝓘`. -/
@[gcongr] theorem smul_mono {a b : ℝ≥0} (hab : a ≤ b) (h : x ≤ y) : a • x ≤ b • y := by
  obtain ⟨t, rfl⟩ := exists_add_of_le hab
  exact smul_coneAdd_smul a t y ▸ (h.smul a).coneAdd_right _

@[gcongr] theorem coneAdd_le_coneAdd (h : x ≤ y) (h' : x' ≤ y') : x ∔ x' ≤ y ∔ y' :=
  h.leAlong_coneAdd h'

end Nonempty

variable [AddCommGroup Δ] [Nonempty Θ]

/-! ### Sums over independent variables -/

section Prod

variable {y : CenteredFamily X Δ} {w : CenteredFamily X Θ} {f : Θ → Γ} {g : Θ → Δ}

/-- If `x ≤_f w` and `y ≤_g w`, then `x.prod y` lies below `w` along `(f, g)`. -/
theorem LeAlong.prod_left (h : LeAlong f x w) (h' : LeAlong g y w) :
    LeAlong (fun d => (f d, g d)) (x.prod y) w := by
  -- Each of the translations `(f, 0)` and `(0, g)` moves one term and fixes the other.
  have left : LeAlong (f ·, 0) (x.prod y) (w ∔ 0) :=
    (h.comap_left (.fst Γ Δ) _ rfl).leAlong_coneAdd (zero.comap_left (.snd Γ Δ) _ rfl)
  have right : LeAlong (0, g ·) (x.prod y) (0 ∔ w) :=
    (zero.comap_left (.fst Γ Δ) _ rfl).leAlong_coneAdd (h'.comap_left (.snd Γ Δ) _ rfl)
  simp only [coneAdd_zero, zero_coneAdd] at left right
  exact (left.add right).congr (by simp)

omit [AddCommGroup Δ] in
/-- If `x ≤_g y` and `x ≤_f w`, then `x` lies below `y.prod w` along `(d, d') ↦ g d + f d'`. -/
theorem LeAlong.prod_right [Nonempty Δ] {y : CenteredFamily X Δ} {g : Δ → Γ} (h : LeAlong g x y)
    (h' : LeAlong f x w) :
    LeAlong (fun d => g d.1 + f d.2) x (y.prod w) :=
  h.prod_fst.add h'.prod_snd

/-- If `x ≤_f w` and `y ≤_g w'`, then `x.prod y` lies below `w.prod w'` along `f × g`. -/
theorem LeAlong.prod {Θ' : Type} [Finite Θ'] [Nonempty Θ'] {w' : CenteredFamily X Θ'} {g : Θ' → Δ}
    (h : LeAlong f x w) (h' : LeAlong g y w') : LeAlong (Prod.map f g) (x.prod y) (w.prod w') :=
  h.prod_fst.prod_left h'.prod_snd

end Prod

/-! ### The sheared sum, the meet and transitivity

Two lemmas say what lies above the sheared sum (`LeAlong.shear_left`) and what lies below it
(`LeAlong.shear_right`). Pushed forward, they give the bounds of the meet and of the join. -/

section

variable {y : CenteredFamily X Δ} {z : CenteredFamily X Θ} {g : Δ →+ Γ} {f : Θ → Δ}

/-- The shear `(e, d) ↦ (e + g d, d)` along a homomorphism `g`. -/
abbrev shearHom (g : Δ →+ Γ) : Γ × Δ →+ Γ × Δ := ((AddMonoidHom.id Γ).coprod g).prod (.snd Γ Δ)

/-- Let a translation `F` of `(E, D)` move `E + g D` by `φ` and `D` by `f`. If `x ≤_φ z` and
`y ≤_f z`, then `z` absorbs `F` in `x (E + g D) ∔ y D`. -/
theorem LeAlong.shear_left {φ F} (h : LeAlong φ x z) (h' : LeAlong f y z)
    (comm : ∀ a, shearHom g (F a) = (φ a, f a) := by simp) : LeAlong F (x ⊗[g] y) z :=
  (h.prod_left h').comap_left (shearHom g) _ (funext comm)

/-- If `y ≤_φ x` and `y ≤_f z`, then `x (E + ψ D) ∔ z D` absorbs `φ (E + ψ D) + f D` in `y`. -/
theorem LeAlong.shear_right {ψ φ F} (h : LeAlong φ y x) (h' : LeAlong f y z)
    (comm : ∀ e d, φ (e + ψ d) + f d = F (e, d) := by simp) :
    LeAlong F y (x ⊗[ψ] z) :=
  ((h.prod_right h').comap_right _).congr fun _ => comm ..

variable (x y) in
/-- The meet of `x` and `y` along `g`, the first marginal of the sheared sum: its value at `E` is
the projection of `x (E + g D) ∔ y D` to the points that depend only on `E`. If `x ≤ x` and `y ≤ y`,
it is the greatest `u` with `u ≤ x` and `u ≤_g y` (`leAlong_meetAlong` and `meetAlong_le` in
`Lattice`, and `LeAlong.meetAlong` below).
Example, for the default `g = id`: `(E + D) mod H` and `D mod H'`
determine only the class of `E` mod `H + H'`, and the meet of `𝓘(E mod H)` and `𝓘(E mod H')` is
`𝓘(E mod (H + H'))`. -/
noncomputable def meetAlong (g : Δ →+ Γ := by exact .id _) : CenteredFamily X Γ :=
  (x ⊗[g] y).map _ isBalanced_fst

/-- The meet depends on the pair `(x, y)` in a `1`-Lipschitz way. -/
theorem dist_meetAlong_sq_le (x x' : CenteredFamily X Γ) (y y' : CenteredFamily X Δ) :
    dist (x.meetAlong y g) (x'.meetAlong y' g) ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  grw [meetAlong, meetAlong, dist_map_le, dist_comap, dist_prod_sq]

/-- If `x ≤_g y` up to `δ`, then `x` is within `δ` of its meet with `y` along `g`. -/
theorem LeAlong.dist_meetAlong_le (h : LeAlong g x y δ) : dist (x.meetAlong y g) x ≤ δ :=
  calc _ = dist (x.meetAlong y g) ((x.prod y).map _ isBalanced_fst) := by rw [map_fst_prod]
    _ ≤ δ := (dist_map_le ..).trans (leAlong_iff_dist.1 h)

/-- If `x ≤_g y`, then `x` is its meet with `y` along `g`. -/
theorem LeAlong.meetAlong_eq (h : LeAlong g x y) : x.meetAlong y g = x :=
  dist_le_zero.1 h.dist_meetAlong_le

/-- If `y ≤_f z`, then the meet of any `x` with `y` along `g` lies below `z` along `g ∘ f`. -/
theorem LeAlong.meetAlong (h : LeAlong f y z) : LeAlong (g ∘ f) (x.meetAlong y g) z :=
  -- The translation `(g f, -f)` of `(E, D)` fixes `E + g D`.
  (zero.shear_left h.neg (F := fun a => (g (f a), -f a))).map_left (.fst Γ Δ) _

/-- **The order is transitive**: `x ≤_g y`, with `g` additive, and `y ≤_f z` give `x ≤ z` along
`g ∘ f`. For `x` equals its meet with `y` along `g`, and this meet lies below whatever lies above
`y`. -/
theorem LeAlong.trans (h : LeAlong g x y) (h' : LeAlong f y z) : LeAlong (g ∘ f) x z :=
  h.meetAlong_eq ▸ h'.meetAlong

end

omit [AddCommGroup Δ] in
@[gcongr] theorem LeAlong.of_le_left {f : Θ → Γ} {w : CenteredFamily X Θ} (h : x ≤ y) :
    LeAlong f y w → LeAlong f x w :=
  LeAlong.trans (g := .id Γ) h

@[gcongr] theorem le_trans (h : x ≤ y) : y ≤ z → x ≤ z := LeAlong.of_le_left h

@[gcongr] theorem le_trans' (h : y ≤ z) : x ≤ y → x ≤ z := (le_trans · h)

/-! ### Families below a multiple of `𝓘` -/

/-- If `x ≤ ϱ 𝓘`, then the family `D ↦ ϱ 𝓘(ζ D)` absorbs in `x` every function of `ζ D`. -/
theorem leAlong_infoComp (h : x ≤ ϱ • 1) (κ : α → Γ) (ζ : Θ → α) :
    LeAlong (κ ∘ ζ) x (ϱ • infoComp X ζ) :=
  .of_le_left h ((one_leAlong_infoComp κ ζ).smul ϱ)

/-- If `x ≤ ϱ 𝓘` on `Γ`, then `x` lies below `ϱ 𝓘` on `Θ` along every map `Θ → Γ`. -/
theorem leAlong_smul_one (h : x ≤ ϱ • 1) (κ : Θ → Γ) : LeAlong κ x (ϱ • 1) :=
  leAlong_infoComp h κ id

/-! ### Inner products and norms -/

section

variable {f : Θ → Γ} {y : CenteredFamily X Θ}

/-- Let `u ≤ z` up to `δ`, and let the fibres of `f` have equal size. For independent uniform `E`,
`D` the point `z E` absorbs the summand `E`: `u (E + f D) ∔ z E` is within `δ` of
`z E ∔ u (f D)`. -/
theorem LeAlong.dist_prod_comap_le (hu : LeAlong id u z δ) (hf : IsBalanced f) :
    dist (u ⊗[f] 0 ∔ z.prod 0) (z.prod (u.comap f hf)) ≤ δ := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Θ
  have independent : Uniform (pair (f ∘ D) E) := (hED.comp (isBalanced_id.prodMap hf)).swap
  have absorbed : dist (u (f ∘ D + E) ∔ z E) (u (f ∘ D) ∔ z E) ≤ δ := hu independent
  rw [← dist_apply _ _ (pair E D)]
  simpa [shear_pair hED, prod_pair hED, hED.snd, add_comm E, coneAdd_comm (z E)] using absorbed

/-- **Inner products are monotone along a map.** Let `x ≤_f y`, where the fibres of `f` have equal
size, and let `u` lie below some family `z`, for example `u ≤ u` (the relation is not reflexive, so
this is a real hypothesis). Then `⟪u, x⟫ ≤ ⟪u ∘ f, y⟫`. -/
theorem LeAlong.inner_le_inner_comap (h : LeAlong f x y) (hu : u ≤ z) (hf : IsBalanced f) :
    ⟪u, x⟫ ≤ ⟪u.comap f hf, y⟫ := by
  -- Let `S = E + f D`. Pair `x S ∔ y D = x E ∔ y D` with `u S ∔ z E = z E ∔ u (f D)`.
  have moved : x ⊗[f] y = x.prod y := leAlong_iff_comap_shear_prod_eq.1 h
  have absorbed : u ⊗[f] 0 ∔ z.prod 0 = z.prod (u.comap f hf) :=
    dist_le_zero.1 (hu.dist_prod_comap_le hf)
  have paired := calc ⟪x, u⟫ + ⟪x, z⟫
    _ = ⟪x ⊗[f] y, u ⊗[f] 0⟫ + ⟪x.prod y, z.prod 0⟫ := by simp
    _ ≤ ⟪x.prod y, u ⊗[f] 0 ∔ z.prod 0⟫ := by grw [moved, inner_add_inner_le]
    _ = ⟪x, z⟫ + ⟪y, u.comap f hf⟫ := by rw [absorbed, inner_prod]
  -- The term `⟪x, z⟫` cancels.
  linarith [inner_comm u x, inner_comm y (u.comap f hf)]

end

/-- The inner product with a family `u` that lies below some family is monotone. -/
theorem inner_le_inner_of_le (hu : u ≤ z) (le : x ≤ y) : ⟪u, x⟫ ≤ ⟪u, y⟫ := by
  simpa using le.inner_le_inner_comap hu isBalanced_id

/-- If `x ≤ y`, then `‖x‖² ≤ ⟪x, y⟫`. -/
theorem norm_sq_le_inner_of_le (le : x ≤ y) : ‖x‖ ^ 2 ≤ ⟪x, y⟫ :=
  inner_self x ▸ inner_le_inner_of_le le le

/-- If `x ≤ y`, then `‖x‖² ≤ ‖y‖²`. -/
theorem norm_sq_le (le : x ≤ y) : ‖x‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  linarith [norm_sq_le_inner_of_le le, two_mul_inner_le x y]

/-- The meet of `x` and `0` lies below `0`, so it is `0`. -/
theorem meetAlong_zero : x.meetAlong (0 : CenteredFamily X Γ) = 0 := by
  have below : x.meetAlong 0 ≤ 0 := (zero_le 0).meetAlong
  simpa using norm_sq_le below

/-- If `x ≤ y` up to `δ`, then `‖x‖ ≤ ‖y‖ + δ`. -/
theorem LeAlong.norm_le (h : LeAlong id x y δ) : ‖x‖ ≤ ‖y‖ + δ := by
  -- The meet `m` is within `δ` of `x`, and within `‖y‖` of the meet of `x` and `0`, which is `0`.
  set m := x.meetAlong y
  have near : dist m x ≤ δ := LeAlong.dist_meetAlong_le (g := .id Γ) h
  have short : dist m (x.meetAlong 0) ^ 2 ≤ ‖y‖ ^ 2 := by
    simpa [norm_def] using dist_meetAlong_sq_le (g := .id Γ) x x y 0
  rw [meetAlong_zero] at short
  calc ‖x‖ ≤ dist m x + dist m 0 := dist_triangle_left x 0 m
    _ ≤ ‖y‖ + δ := by linarith [le_of_sq_le_sq short (CatZeroCone.norm_nonneg y)]

namespace LeAlong

variable {p : CenteredFamily X Γ} {θ : ℝ≥0} (h : LeAlong id p (θ • 1) δ)
include h

local notation "𝓘" => (1 : CenteredFamily X Γ)

/-- **Exchange with a bounded family.** Let `p ≤ θ 𝓘` up to `δ` (the hypothesis `h`; `θ ≥ 0`) and
`x ≤ y` up to `δ'`. Then `⟪y, p⟫ - ⟪x, p⟫ ≤ θ (⟪y, 𝓘⟫ - ⟪x, 𝓘⟫) + δ ‖x.prod y‖ + δ' ‖(θ 𝓘).prod p‖`,
where `x.prod y` is the independent sum `(E, D) ↦ x E ∔ y D`. For functions and `δ = δ' = 0` this
reads `∫ (y - x) p ≤ θ ∫ (y - x)`. -/
theorem exchange (le : LeAlong id x y δ') : θ * ⟪x, 𝓘⟫ + ⟪y, p⟫ ≤
    ⟪x, p⟫ + θ * ⟪y, 𝓘⟫ + δ * ‖x.prod y‖ + δ' * ‖(θ • 𝓘).prod p‖ := by
  -- Let `S = E + D` and `n = θ 𝓘`. The left side is the product of `x E ∔ y D` with `n E ∔ p D`.
  -- These points are near `w = x S ∔ y D` and `v = p S ∔ n E`.
  set n := θ • 𝓘
  let w := x ⊗[id] y
  let v := p ⊗[id] 0 ∔ n.prod 0
  have near : dist v (n.prod p) ≤ δ := by simpa using! h.dist_prod_comap_le isBalanced_id
  -- Independent sums add componentwise, and `n.prod n = θ 𝓘`.
  have on_pairs : p.prod n ∔ n.prod 0 = p.prod 0 ∔ θ • 1 := by
    rw [← prod_smul_one θ, prod_add_prod, prod_add_prod, coneAdd_comm 0]
  -- Pull this back along the bijection `(E, D) ↦ (S, E)`, which fixes `𝓘` and takes `a.prod b` to
  -- `a S ∔ b E`. It becomes `(p S ∔ n E) ∔ n S = p S ∔ θ 𝓘(E, D)`.
  have coordinates : Bijective fun q : Γ × Γ => (q.1 + q.2, q.1) := by
    simpa [comp_def, add_comm] using (bijective_shear (@id Γ)).comp Prod.swap_bijective
  have sum : v ∔ n ⊗[id] 0 = p ⊗[id] 0 ∔ θ • 1 := by
    simpa [v, CenteredFamily.prod, comap_comap, comp_def, comap_one _ coordinates] using
      congr(($on_pairs).comap _ (.of_bijective coordinates))
  -- Pair this with `w`, whose mass is the sum of the masses.
  have added := calc ⟪w, v⟫ + θ * ⟪x, 𝓘⟫
    _ ≤ ⟪w, p ⊗[id] 0 ∔ θ • 1⟫ := by
        grw [← sum, ← inner_add_inner_le, ← CatZeroCone.inner_smul_right]
        simp [w, n]
    _ = ⟪x, p⟫ + θ * (⟪x, 𝓘⟫ + ⟪y, 𝓘⟫) := by simp [w, inner_add_smul_one]
  calc _ = ⟪x.prod y, n.prod p⟫ := by rw [inner_prod, CatZeroCone.inner_smul_right]
    _ ≤ ⟪w, n.prod p⟫ + δ' * ‖n.prod p‖ := inner_le_inner_add_of_dist_le (leAlong_iff_dist.1 le) _
    _ ≤ ⟪w, v⟫ + δ * ‖x.prod y‖ + δ' * ‖n.prod p‖ := by
        grw [inner_comm, inner_le_inner_add_of_dist_le near, inner_comm, norm_comap]
    _ ≤ _ := by linarith

/-- If `p ≤ θ 𝓘` up to `δ`, then `⟪y, p⟫ ≤ θ ⟪y, 𝓘⟫ + δ ‖y‖` for every family `y`. For functions
`y ≥ 0` and `p ≤ θ` this reads `∫ y p ≤ θ ∫ y`. -/
theorem inner_le_add (y : CenteredFamily X Γ) : ⟪y, p⟫ ≤ θ * ⟪y, 𝓘⟫ + δ * ‖y‖ := by
  simpa [CenteredFamily.prod] using h.exchange (y := y) zero_left

omit h in
/-- **The mass is monotone.** If `x ≤ y` up to `δ`, then the mass of `x` is at most that of `y` plus
`δ ‖𝓘‖`. This is the exchange with `0 ≤ 𝓘`. -/
theorem inner_one_le (le : LeAlong id x y δ) : ⟪x, 𝓘⟫ ≤ ⟪y, 𝓘⟫ + δ * ‖𝓘‖ := by
  simpa [CenteredFamily.prod] using zero_left.exchange (θ := 1) le

/-- **Rigidity: the mass is strictly monotone.** Let `x ≤ p` and `p ≤ θ 𝓘` (the hypothesis `h`),
each up to `δ`. Then `d(x, p)² ≤ 2 θ (⟪p, 𝓘⟫ - ⟪x, 𝓘⟫) + 11 δ N` with `N = ‖θ 𝓘‖ + δ`, a bound for
`‖p‖`: close masses force close families. For functions `0 ≤ x ≤ p ≤ θ` one has
`∫ (p - x)² ≤ θ ∫ (p - x)`. The numerals come from `d(x, p)² ≤ 2 (‖p‖² - ⟪x, p⟫) + 3 δ N` and the
error `4 δ N` of `exchange`, doubled. -/
theorem dist_sq_le (le : LeAlong id x p δ) :
    dist x p ^ 2 ≤ 2 * θ * (⟪p, 𝓘⟫ - ⟪x, 𝓘⟫) + 11 * (δ * (‖θ • 𝓘‖ + δ)) := by
  -- The family `x` is hardly longer than `p`, which is no longer than `N = ‖θ 𝓘‖ + δ`.
  set N := ‖θ • 𝓘‖ + δ
  have nonneg := h.nonneg
  have δ_le : δ ≤ N := le_add_of_nonneg_left (CatZeroCone.norm_nonneg _)
  have p_le : ‖p‖ ≤ N := h.norm_le
  have shorter : ‖x‖ ^ 2 ≤ ‖p‖ ^ 2 + 3 * (δ * N) := by
    -- Expand `(‖p‖ + δ)²`.
    nlinarith [pow_le_pow_left₀ (CatZeroCone.norm_nonneg x) le.norm_le 2]
  -- By exchange `‖p‖²` exceeds `⟪x, p⟫` by little more than `θ` times the difference of the masses.
  have prod_le (u) : ‖u.prod p‖ ≤ ‖(u : CenteredFamily X Γ)‖ + N := by
    grw [CenteredFamily.prod, norm_coneAdd_le, norm_comap, norm_comap, p_le]
  have exchanged := calc θ * ⟪x, 𝓘⟫ + ⟪p, p⟫ - (⟪x, p⟫ + θ * ⟪p, 𝓘⟫)
    _ ≤ δ * (‖x.prod p‖ + ‖(θ • 𝓘).prod p‖) := by linarith [h.exchange le]
    _ ≤ δ * (N + δ + N + (‖θ • 𝓘‖ + N)) := by grw [prod_le, prod_le, le.norm_le, p_le]
    _ = 4 * (δ * N) := by ring
  -- Add twice this bound to the first one.
  linarith [dist_sq_eq x p, inner_self p]

omit h in
/-- If `x ∔ y ≤ θ 𝓘` up to `δ` and `y` has a small mass, then `y` adds little to the squared norm of
`x`. For functions `x, y ≥ 0` this reads `∫ (x + y)² - ∫ x² = ∫ y (2 x + y) ≤ 2 θ ∫ y`. -/
theorem norm_coneAdd_sq_le (h : LeAlong id (x ∔ y) (θ • 1) δ) :
    ‖x ∔ y‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * θ * ⟪y, 1⟫ + δ ^ 2 := by
  have product : ⟪x, y⟫ + ‖y‖ ^ 2 ≤ θ * ⟪y, 1⟫ + δ * ‖y‖ := by
    grw [← inner_self, inner_comm, inner_add_inner_le, h.inner_le_add]
  linarith [norm_coneAdd_sq x y, sq_nonneg (‖y‖ - δ)]

end LeAlong

end CenteredFamily

export CenteredFamily (LeAlong)

end ModP
