import New.ModP.Family.Lattice
import Lib.ValuedLattice.Basic

/-!
# Indicator families

Indicators play subgroups of characters; the step *Digits* cuts `𝓘(E)`, `E` uniform mod `pⁿ`, into
them. A family on a finite abelian group `Γ` attaches a point `x E` of an entropy cone, with sum
`∔`, to each uniform `E`; `1` is `𝓘 : E ↦ 𝓘(E)`, and `⟪x, 𝓘⟫` is the mass. For `g : Δ → Γ`,
`x ≤_g w` (`LeAlong`) means `x (E + g D) ∔ w D = x E ∔ w D` for independent `E`, `D`, and `≤` is the
case `g = id`. An *indicator* is a family with `e ≤ e ≤ 𝓘` whose mass is `‖e‖²`. The example
`𝓘(E mod H)` stands for the group `A` of the characters trivial on `H` and has mass `log |A|`. But
"character" is a metaphor: in a Gaussian model mod `p` the indicators on `ℤ/pⁿ` take every real mass
up to `n log p`. Think of subgroups for `⊓` and `⊔`, and of functions with values `0`, `1` only for
`⟪e, u⟫`, the integral of `u` over `e`.

Main result (the instance `CompleteMetricLattice`): the indicators on `Γ` form a complete modular
lattice (distributivity is not claimed), with the mass `val` as dimension and the distance
`val (e ⊔ e') - val (e ⊓ e')`. A homomorphism `g` acts on characters by `a ↦ a ∘ g`; so the *image*
`e.restrict g` is an indicator on `Δ`, and the preimage `w.preimage g` one on `Γ`. They obey rank
and nullity (`val_kernel_add`), which gives a diagram chase for `New.ModP.Arc.KeepArc`.
-/

open Function Discrete CatZeroCone MetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

open CenteredFamily IsSelfAbsorbing

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {Γ Δ Θ : Type}
  [Finite Γ] [Finite Δ] [Finite Θ] [AddCommGroup Γ] [AddCommGroup Δ] [AddCommGroup Θ]

variable (X Γ) in
/-- An indicator is a family `e` with `e ≤ e ≤ 𝓘` whose mass `⟪e, 𝓘⟫` is its squared norm, as
`∫ f = ∫ f ^ 2` singles out the functions with values `0` and `1` among those with `0 ≤ f ≤ 1`.
Indicators imitate the subgroups of the character group of `Γ`: for an onto homomorphism `π`, the
family `E ↦ 𝓘(π E)` stands for the characters that factor through `π`. -/
@[ext] structure Indicator where
  /-- The underlying family. -/
  family : CenteredFamily X Γ
  /-- The relation `≤` is not reflexive; this says `e (E + D) ∔ e D = e E ∔ e D`. -/
  protected le_self : family ≤ family
  /-- The family lies below `𝓘`. -/
  protected le_one : family ≤ 1
  /-- The mass is the squared norm. -/
  protected inner_one : ⟪family, 1⟫ = ‖family‖ ^ 2

namespace Indicator

variable {e e' : Indicator X Γ} {w : Indicator X Δ} {g : Δ →+ Γ}

/-- The family of an indicator is self-absorbing (`IsSelfAbsorbing`): it lies below itself and below
a multiple of `𝓘`. -/
instance : e.family.IsSelfAbsorbing := .of_le e.le_self e.le_one

/-- An indicator lies below `𝓘` along every map. -/
theorem leAlong_one (f : Δ → Γ) : LeAlong f e.family 1 :=
  .of_le_left e.le_one (one_leAlong_infoComp f id)

/-! ### The lattice -/

theorem joinAlong_le_one : e.family.joinAlong w.family g ≤ 1 :=
  joinAlong_leAlong (leAlong_one _) w.le_one

/-- The meet and the join of two indicators along `g` have mass equal to their squared norm. Below
`𝓘` the mass is at least the squared norm, and by modularity the sums over meet and join agree. -/
theorem inner_one_meetAlong_and_joinAlong :
    ⟪e.family.meetAlong w.family g, 1⟫ = ‖e.family.meetAlong w.family g‖ ^ 2 ∧
      ⟪e.family.joinAlong w.family g, 1⟫ = ‖e.family.joinAlong w.family g‖ ^ 2 := by
  set m := e.family.meetAlong w.family g
  set j := e.family.joinAlong w.family g
  have total : ⟪m, 1⟫ + ⟪j, 1⟫ = ‖m‖ ^ 2 + ‖j‖ ^ 2 := by
    rw [mass_meetAlong_add_mass_joinAlong, norm_meetAlong_sq_add, e.inner_one, w.inner_one]
  have meet : ‖m‖ ^ 2 ≤ ⟪m, 1⟫ := norm_sq_le_inner_of_le (meetAlong_le e.le_one)
  have join : ‖j‖ ^ 2 ≤ ⟪j, 1⟫ := norm_sq_le_inner_of_le joinAlong_le_one
  constructor <;> linarith

variable (e w g) in
/-- The meet of two indicators along `g : Δ → Γ` (`CenteredFamily.meetAlong`), an indicator on `Γ`.
For groups of characters it holds the `a ∈ e` with `a ∘ g ∈ w`. -/
protected abbrev meetAlong : Indicator X Γ :=
  ⟨e.family.meetAlong w.family g, le_self, meetAlong_le e.le_one,
    inner_one_meetAlong_and_joinAlong.1⟩

variable (e w g) in
/-- The join of two indicators along `g : Δ → Γ` (`CenteredFamily.joinAlong`), an indicator on `Δ`.
For groups of characters it holds the `a ∘ g + b` with `a ∈ e`, `b ∈ w`. -/
protected abbrev joinAlong : Indicator X Δ :=
  ⟨e.family.joinAlong w.family g, le_self, joinAlong_le_one, inner_one_meetAlong_and_joinAlong.2⟩

/-- The indicators on `Γ` form a lattice for the order of families, with the meet and the join along
the identity, which imitate the intersection and the sum of subgroups. -/
instance : Lattice (Indicator X Γ) where
  le e e' := e.family ≤ e'.family
  le_refl := Indicator.le_self
  le_trans _ _ _ := CenteredFamily.le_trans
  le_antisymm _ _ le ge := Indicator.ext (eq_of_le_of_ge le ge)
  sup e e' := e.joinAlong e' (.id Γ)
  le_sup_left _ _ := leAlong_joinAlong_left
  le_sup_right _ _ := le_joinAlong_right
  sup_le _ _ _ := joinAlong_leAlong
  inf e e' := e.meetAlong e' (.id Γ)
  inf_le_left _ _ := meet_le_left
  inf_le_right _ _ := meet_le_right
  le_inf _ _ _ h h' := leAlong_meetAlong h h'

/-- The greatest indicator is `𝓘`, for the group of all characters, and the least is `0`, for the
trivial group. -/
instance : BoundedOrder (Indicator X Γ) where
  top := ⟨1, le_self, le_self, inner_self _⟩
  le_top := Indicator.le_one
  bot := ⟨0, le_self, CenteredFamily.zero_le _, by simp⟩
  bot_le _ := CenteredFamily.zero_le _

@[gcongr] theorem family_mono (le : e ≤ e') : e.family ≤ e'.family := le

@[simp] theorem family_top : (⊤ : Indicator X Γ).family = 1 := rfl

@[simp] theorem family_bot : (⊥ : Indicator X Γ).family = 0 := rfl

/-! ### The valuation and inner products -/

/-- The mass is a monotone modular function on indicators; it plays the logarithm of the
order of a subgroup. -/
instance : ValuedLattice (Indicator X Γ) where
  val e := ⟪e.family, 1⟫
  val_sup_add_val_inf e e' :=
    (add_comm ..).trans (mass_meetAlong_add_mass_joinAlong e.family e'.family _)
  val_mono _ _ le := by simpa using LeAlong.inner_one_le le

theorem val_eq_norm_sq : val e = ‖e.family‖ ^ 2 := e.inner_one

theorem inner_family_one : ⟪e.family, 1⟫ = val e := rfl

/-- The inner product of the families of two indicators is the mass `val` of their meet. -/
theorem inner_family : ⟪e.family, e'.family⟫ = val (e ⊓ e') := by
  refine le_antisymm ?_ ?_
  · -- The product with `e` is supermodular, and `𝓘` lies above `e` and `e'`.
    have super : ⟪e.family, e.family⟫ + ⟪e.family, e'.family⟫ ≤
        ⟪e.family, (e ⊓ e').family⟫ + ⟪e.family, 1⟫ :=
      inner_add_inner_le_inner_meet_add e.le_one e'.le_one le_self le_self
    rw [inner_self, ← val_eq_norm_sq, inner_family_one, add_comm, add_le_add_iff_right] at super
    grw [super, inner_comm, e.le_one, inner_family_one]
  · -- The meet `m` lies below both, so `‖m‖² ≤ ⟪m, e⟫ ≤ ⟪e', e⟫`.
    grw [val_eq_norm_sq, norm_sq_le_inner_of_le (family_mono inf_le_left), inner_comm,
      inf_le_right]

/-! ### The metric -/

/-- The squared distance of two indicators is `relVal e e' + relVal e' e`, where
`relVal e e' = val e - val (e ⊓ e')` plays `log [A : A ∩ B]`. -/
theorem dist_family_sq : dist e.family e'.family ^ 2 = relVal e e' + relVal e' e := by
  rw [dist_sq_eq, inner_family, ← val_eq_norm_sq, ← val_eq_norm_sq, relVal, relVal,
    inf_comm e']
  ring

/-- The metric of the lattice of indicators is the squared distance of families. -/
instance : MetricLattice (Indicator X Γ) where
  dist e e' := dist e.family e'.family ^ 2
  dist_self := by simp
  dist_comm := by simp [dist_comm]
  dist_triangle a b c := by
    simp only [dist_family_sq]
    linarith [relVal_triangle a b c, relVal_triangle c b a]
  eq_of_dist_eq_zero zero := Indicator.ext (by simpa using zero)
  dist_eq a b := by
    rw [dist_family_sq, relVal_eq_val_sup_sub, relVal, inf_comm]
    ring

/-- The metric of the lattice and that of families have the same uniform structure. -/
theorem isUniformEmbedding_family : IsUniformEmbedding (family : Indicator X Γ → _) :=
  Metric.isUniformEmbedding_iff'.2
    ⟨fun ε pos => ⟨ε ^ 2, by positivity, fun lt => lt_of_pow_lt_pow_left₀ 2 pos.le lt⟩,
      fun δ pos => ⟨√δ, by positivity, fun lt => (Real.lt_sqrt dist_nonneg).1 lt⟩⟩

/-- The conditions that define an indicator are closed, so the metric is complete. -/
instance : CompleteSpace (Indicator X Γ) := by
  refine isUniformEmbedding_family.isUniformInducing.completeSpace (IsClosed.isComplete ?_)
  have range_eq : Set.range (family : Indicator X Γ → _) =
      {x | x ≤ x} ∩ {x | x ≤ 1} ∩ {x | ⟪x, 1⟫ = ‖x‖ ^ 2} :=
    Set.ext fun x => ⟨fun ⟨e, eq⟩ => eq ▸ ⟨⟨e.le_self, e.le_one⟩, e.inner_one⟩,
      fun ⟨⟨self, le⟩, mass⟩ => ⟨⟨x, self, le, mass⟩, rfl⟩⟩
  rw [range_eq]
  refine .inter (isSubcone_le_self.isClosed.inter ?_) (isClosed_eq (by fun_prop) (by fun_prop))
  exact isClosed_leAlong continuous_id continuous_const

/-- **The indicators form a complete metric lattice.** Its valuation is the mass, and its distance
is `val (e ⊔ e') - val (e ⊓ e')`, the square of the distance of `e` and `e'` as families. -/
instance : CompleteMetricLattice (Indicator X Γ) where
  val_bot := inner_zero_left _

/-! ### Images and preimages -/

variable (e g) in
/-- The image of `e` under the map `a ↦ a ∘ g` from characters of `Γ` to characters of `Δ`, where
`g : Δ → Γ`: the least indicator on `Δ` that lies above `e` along `g`. It is called `restrict` since
`a ∘ g` is the restriction of `a` if `g` is an inclusion. -/
def restrict : Indicator X Δ := e.joinAlong ⊥ g

variable (w g) in
/-- The preimage of `w` along `g : Δ → Γ`: the greatest indicator on `Γ` that lies below `w` along
`g`. For a group of characters it is the group of the `a` with `a ∘ g ∈ w`. -/
def preimage : Indicator X Γ := .meetAlong ⊤ w g

/-- The image of `e` lies in `w` iff `e ≤_g w`. -/
theorem restrict_le_iff : e.restrict g ≤ w ↔ LeAlong g e.family w.family := restrict_leAlong_iff

/-- `e` lies in the preimage of `w` iff `e ≤_g w`. -/
theorem le_preimage_iff : e ≤ w.preimage g ↔ LeAlong g e.family w.family :=
  (leAlong_meetAlong_iff (f := .id Γ)).trans (and_iff_right e.le_one)

variable (X g) in
/-- Image and preimage along `g` form a Galois connection. -/
theorem gc_restrict_preimage :
    GaloisConnection (restrict · g : Indicator X Γ → _) (preimage · g) :=
  fun _ _ => restrict_le_iff.trans le_preimage_iff.symm

variable (e g) in
/-- The kernel of `a ↦ a ∘ g` on `e`. For the multiplication `g` by an integer `k` it plays the
`k`-torsion `e[k]`. -/
protected abbrev kernel : Indicator X Γ := e ⊓ preimage ⊥ g

/-- `e'` lies in the kernel on `e` iff it lies in `e` and has the image zero. -/
theorem le_kernel_iff : e' ≤ e.kernel g ↔ e' ≤ e ∧ e'.restrict g = ⊥ := by
  rw [le_inf_iff, ← gc_restrict_preimage X g, le_bot_iff]

@[simp] theorem restrict_kernel : (e.kernel g).restrict g = ⊥ := (le_kernel_iff.1 le_rfl).2

@[gcongr] theorem restrict_mono (le : e ≤ e') : e.restrict g ≤ e'.restrict g :=
  (gc_restrict_preimage X g).monotone_l le

theorem restrict_sup : (e ⊔ e').restrict g = e.restrict g ⊔ e'.restrict g :=
  (gc_restrict_preimage X g).l_sup

theorem restrict_restrict (f : Θ →+ Δ) : (e.restrict g).restrict f = e.restrict (g.comp f) :=
  eq_of_forall_ge_iff fun _ =>
    (restrict_le_iff.trans restrict_leAlong_iff).trans restrict_le_iff.symm

@[simp] theorem restrict_id : e.restrict (.id Γ) = e :=
  eq_of_forall_ge_iff fun _ => restrict_le_iff

/-- The image along the zero map is `⊥`. -/
theorem restrict_eq_bot (zero : ∀ d, g d = 0) : e.restrict g = ⊥ :=
  bot_unique (restrict_le_iff.2 (LeAlong.zero.congr fun d => (zero d).symm))

variable (e g) in
/-- **Rank and nullity**: the masses of the kernel and of the image of `a ↦ a ∘ g` on `e` add up to
the mass of `e`. -/
theorem val_kernel_add : val (e.kernel g) + val (e.restrict g) = val e := by
  have kernel : e.kernel g = e.meetAlong ⊥ g := eq_of_forall_le_iff fun _ => by
    rw [le_inf_iff, le_preimage_iff]
    exact (leAlong_meetAlong_iff (f := .id Γ)).symm
  simpa [kernel] using! mass_meetAlong_add_mass_joinAlong e.family 0 g

/-- Taking images is continuous: by rank and nullity it does not increase differences of masses. -/
theorem continuous_restrict : Continuous (restrict · g : Indicator X Γ → _) := by
  refine LipschitzWith.continuous <| .mk_one fun a b =>
    dist_apply_le_of_val_sub_le (fun _ _ => restrict_mono) ?_
  -- The masses of kernel and image add up to that of `a ⊔ b` or `a ⊓ b`, and the kernel grows.
  have kernel_le : val ((a ⊓ b).kernel g) ≤ val ((a ⊔ b).kernel g) :=
    val_mono (inf_le_inf_right _ inf_le_sup)
  linarith [val_kernel_add (a ⊔ b) g, val_kernel_add (a ⊓ b) g]

/-- **Lifting.** The image under `a ↦ a ∘ g` of the meet of `e` and `e'` is the meet of the images,
if `e'` contains the kernel. -/
theorem restrict_inf (kernel : preimage ⊥ g ≤ e') :
    (e ⊓ e').restrict g = e.restrict g ⊓ e'.restrict g := by
  -- One side contains the other. The kernels on `e ⊓ e'`, `e ⊔ e'` are those on `e`, `e'`. So by
  -- rank and nullity the modular law passes to the images.
  have meet : val (e.kernel g) + val ((e ⊓ e').restrict g) = val (e ⊓ e') := by
    simpa only [inf_assoc, inf_of_le_right kernel] using val_kernel_add (e ⊓ e') g
  have join : val (e'.kernel g) + val (e.restrict g ⊔ e'.restrict g) = val (e ⊔ e') := by
    simpa only [restrict_sup, inf_of_le_right kernel, inf_of_le_right (le_sup_of_le_right kernel)]
      using val_kernel_add (e ⊔ e') g
  refine eq_of_le_of_val_le ((gc_restrict_preimage X g).monotone_l.map_inf_le ..) ?_
  linarith [val_kernel_add e g, val_kernel_add e' g, val_sup_add_val_inf e e',
    val_sup_add_val_inf (e.restrict g) (e'.restrict g)]

/-- For a group `U` of pairs `(x, y)` of characters, the image of the projection `(x, y) ↦ x`. -/
abbrev im (U : Indicator X (Γ × Δ)) : Indicator X Γ := U.restrict (.inl Γ Δ)

/-- For a group `U` of pairs `(x, y)` of characters, the kernel of the projection `(x, y) ↦ x`,
written as the group of the `y` with `(0, y) ∈ U`. -/
abbrev ker (U : Indicator X (Γ × Δ)) : Indicator X Δ :=
  (U.kernel (.inl Γ Δ)).restrict (.inr Γ Δ)

/-- **Diagram chase.** Read indicators on `Γ × Γ` as groups of pairs of characters of `Γ`. Then
`A.im` is the group of the first coordinates in `A`, and `U.ker` that of the `u` with
`(0, u) ∈ U`; the shear `shearHom`, `(e, d) ↦ (e + d, d)`, takes the pair `(x, y)` to `(x, x + y)`.
Let `A ≤ U`, `A ≤ V`, `B ≤ V`, and let `(x, x + y) ∈ U` for all `(x, y) ∈ B`. Then a character that
is a first coordinate both in `A` and in `B` is a sum `u + v` with `(0, u) ∈ U` and `(0, v) ∈ V`.
With elements: if `(x, y) ∈ A` and `(x, y') ∈ B`, take `u = x + y' - y` and `v = y - y'`.

In `New.ModP.Arc.KeepArc`, `A.im` and `B.im` contain what is kept of an indicator over two arcs of
a circle, and the two terms on the right lie, up to multiples of `p`, in what is kept over the two
arcs that cover their intersection. -/
theorem im_inf_im_le_ker_sup_ker {U V A B : Indicator X (Γ × Γ)}
    (left : A ≤ U) (right : A ≤ V) (left' : B.restrict (shearHom (.id Γ)) ≤ U) (right' : B ≤ V) :
    A.im ⊓ B.im ≤ U.ker ⊔ V.ker := by
  -- Let `K` be the group of all pairs `(0, y)`, and let `C` hold the `(x, y') ∈ B` for which there
  -- is some `(x, y) ∈ A`.
  have gc := gc_restrict_preimage X (.inl Γ Γ)
  let K : Indicator X (Γ × Γ) := preimage ⊥ (.inl Γ Γ)
  let C := B ⊓ (K ⊔ A)
  let W := V ⊓ K ⊔ U
  -- A pair in `C` is `(0, y' - y) + (x, y)`, with the first term in `V` (modular law) and the
  -- second in `U`.
  have pair := calc C
    _ ≤ V ⊓ (K ⊔ A) := inf_le_inf_right _ right'
    _ = V ⊓ K ⊔ A := (inf_sup_assoc_of_le _ right).symm
    _ ≤ W := sup_le_sup_left left _
  have sheared : C.restrict (shearHom (.id Γ)) ≤ W :=
    le_sup_of_le_right ((restrict_mono inf_le_left).trans left')
  -- The difference `(x, x + y') - (x, y') = (0, x)` lies in the same sum `W`, and in `K`.
  let δ := (AddMonoidHom.inl Γ Γ).comp (.snd Γ Γ)
  have difference : C.restrict δ ≤ W := by
    have absorbed : LeAlong (⇑(shearHom (.id Γ)) - id) C.family W.family :=
      (restrict_le_iff.1 sheared).sub pair
    exact restrict_le_iff.2 (absorbed.congr (by simp [δ]))
  have killed : C.restrict δ ≤ K :=
    gc.le_u (by rw [restrict_restrict, restrict_eq_bot (by simp [δ])])
  -- The first projection kills `K`, and it respects the meet that defines `C` (lifting).
  have im_sup : (K ⊔ A).im = A.im := by rw [im, restrict_sup, gc.l_u_bot, bot_sup_eq]
  calc A.im ⊓ B.im = B.im ⊓ (K ⊔ A).im := by rw [im_sup, inf_comm]
    _ = C.im := (restrict_inf le_sup_left).symm
    _ = (C.restrict δ).restrict (.inr Γ Γ) := (restrict_restrict (g := δ) (.inr Γ Γ)).symm
    _ ≤ (W ⊓ K).restrict (.inr Γ Γ) := restrict_mono (le_inf difference killed)
    _ = (U ⊓ K ⊔ V ⊓ K).restrict (.inr Γ Γ) := by
        rw [sup_inf_assoc_of_le _ inf_le_right, sup_comm]
    _ = U.ker ⊔ V.ker := restrict_sup

/-! ### Multiples

For `k ∈ ℕ`, the multiple `k ⋆ e` is the image of `e` under multiplication by `k`, the group
of the `k a` with `a ∈ e`. It is an indicator, unlike the scalar multiple `θ • e` of a family. On
`ℤ/p²`, `p ⋆ ⊤` is `𝓘(E mod p)`. -/

scoped notation:73 k:74 " ⋆ " e:73 => Indicator.restrict e (nsmulAddMonoidHom k)

/-- The multiple `1 ⋆ e`, with the integer `1`, is `e`. -/
@[simp] theorem restrict_nsmul_one : 1 ⋆ e = e := by
  rw [show nsmulAddMonoidHom 1 = AddMonoidHom.id Γ by ext; simp, restrict_id]

theorem restrict_nsmul_restrict_nsmul (k l : ℕ) : l ⋆ k ⋆ e = (k * l) ⋆ e := by
  rw [restrict_restrict]
  congr 1
  ext
  simp [mul_smul]

/-- A multiple of an indicator lies below it. -/
theorem restrict_nsmul_le (k : ℕ) : k ⋆ e ≤ e :=
  restrict_le_iff.2 ((le_self.zsmul k).congr (by simp))

/-- If the homomorphism `g` is onto, so that its fibres have equal size (`IsBalanced`), then
`a ↦ a ∘ g` is injective, and the image of `e` has the mass of `e`. -/
theorem val_restrict (hg : IsBalanced g) : val (e.restrict g) = val e := by
  simp only [val_eq_norm_sq, restrict, family_bot, restrict_eq_comap hg, norm_comap]

end Indicator

end ModP
