import New.Model.Gaussian.Profile.Basic

/-!
# Copies and rotations of profiles

This file belongs to step 3 of the overview (Gaussian model). It builds the monoid `Symmetry`, under
which convex log volumes are invariant and models equivariant; a Gaussian rank is invariant under
local permutations, and a rotation takes it to another one. A profile `x = g • ofCoeffs ξ`
(`Profile.Basic`) names a centred Gaussian variable `X = ∑ ξ n X n`, summed over the sites
`n = (q, l)`; call `l` the index of the site. The sites with even and with odd index are two copies
of all sites. For `c₀, c₁ ≥ 0` with `c₀² + c₁² = 1` (`UnitPair`) the *rotation* `rotation c` takes
`x` to the profile `c₀ x ⊕ c₁ x` (`rotate`) that is `c₀ x` on the first copy and `c₁ x` on
the second; it names `c₀ X + c₁ X'` for an independent copy `X'`. Rotations and local permutations
generate `Symmetry`.

Main idea: an injection `e` of the indices agrees on a finite set `D` of sites with a local
permutation `g` (`relabelOn e D`). For large `D` a profile `x` compares patterns on `D` and treats
all other sites alike, so `g • x` is `x` moved along `e` (`eventually_relabelOn_smul`). "Limit"
below means this equality for all large `D`; no topology is involved. So invariance under local
permutations passes to the copies `x ⊕ 0` and `0 ⊕ x`
(`eventually_smul_eq_copy`). A local permutation exchanges the two copies
(`exists_smul_copy_eq_copy_rev`), which `Model.Rotation` uses to show that copies are orthogonal.
And on finitely many given profiles any two rotations commute up to a local permutation
(`exists_smul_rotate_rotate`), so rotations of ranks commute (`Rank.Defs`). Steps 5 and 6 use this
fact on random variables: independent ones can be moved to different copies
(`Independent.exists_smul_eq_comp_restrictCopy`).

The `a`-th copy, `a = 0, 1`: of an index, `indexCopy a l = 2 l + a`; of a site, `siteCopy a`; of a
variable `Z`, `Z ∘ restrictCopy a`, which reads `Z` on these sites; of a profile, `Symmetry.copy a`.
-/

open Finset Filter Function
open scoped NNReal

noncomputable section

namespace Discrete

/-! ### Copies of the sites -/

variable (e : ℕ ↪ ℕ) (a : Fin 2) {J D : Finset Site}

/-- The embedding `(q, l) ↦ (q, e l)` of the sites into themselves. -/
def relabelSite : Site ↪ Site := .prodMap (.refl _) e

/-- The outcome whose symbol at the site `(q, l)` is that of `ω` at `(q, e l)`. -/
def relabel (ω : SampleSpace) : SampleSpace := fun n => ω (relabelSite e n)

/-- If `X` depends only on the sites in `D`, then `X ∘ relabel e` depends only on their images. -/
theorem _root_.Function.FactorsThrough.comp_relabel {α : Type} {X : SampleSpace → α}
    (hX : X.FactorsThrough (pattern D)) :
    (X ∘ relabel e).FactorsThrough (pattern (D.map (relabelSite e))) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨_, mem_map_of_mem _ n.2⟩)

/-- The map `l ↦ 2 l + a` of the indices of sites, for `a = 0, 1`. -/
def indexCopy : ℕ ↪ ℕ := ⟨(2 * · + a), fun _ => by grind⟩

/-- The embedding `(q, l) ↦ (q, 2 l + a)` of the sites into themselves, for `a = 0, 1`. The two
images are disjoint and cover all sites. -/
abbrev siteCopy : Site ↪ Site := relabelSite (indexCopy a)

/-- The outcome formed by the symbols of `ω` on the `a`-th copy of the sites: the `a`-th projection
of the sample space, seen as its own square. -/
abbrev restrictCopy : SampleSpace → SampleSpace := relabel (indexCopy a)

/-- A property holds at all sites if and only if it holds on both copies. -/
theorem forall_site {p : Site → Prop} : (∀ n, p n) ↔ ∀ a m, p (siteCopy a m) :=
  ⟨fun h _ _ => h _, fun h (q, l) => Nat.div_add_mod l 2 ▸ h (.ofNat 2 l) (q, l / 2)⟩

variable {a} in
theorem siteCopy_inj {b : Fin 2} {m n : Site} : siteCopy a m = siteCopy b n ↔ a = b ∧ m = n := by
  change (m.1, 2 * m.2 + a) = (n.1, 2 * n.2 + b) ↔ _
  grind

theorem disjoint_map_siteCopy : Disjoint (J.map (siteCopy 0)) (D.map (siteCopy 1)) :=
  disjoint_left.2 (by simp [siteCopy_inj, -Prod.forall, -Prod.exists])

theorem symbol_congr (ω : SampleSpace) {q l l'} (eq : l = l') : ω (q, l) = ω (q, l') := eq ▸ rfl

/-- The sample space is its own square: an outcome is the pair of its restrictions to the two copies
of the sites, as each site lies in exactly one copy. -/
theorem bijective_restrictCopy : Bijective fun (ω : SampleSpace) a => restrictCopy a ω :=
  -- The pairs of a copy and a site are in bijection with the sites. Reindex by them and curry.
  have sites : Bijective fun p : Σ _, Site => siteCopy p.1 p.2 :=
    ⟨fun _ _ => by simp [siteCopy_inj, Sigma.ext_iff], forall_site.2 fun a n => ⟨⟨a, n⟩, rfl⟩⟩
  (((Equiv.ofBijective _ sites).piCongrLeft Discrete.Symbol).symm.trans
    (.piCurry fun _ => Discrete.Symbol)).bijective

/-- **Two local permutations act as one.** For local permutations `k 0`, `k 1` some `g` acts as
`k a` on the `a`-th copy of the sites. This is stated for the inverses, which move partitions. -/
theorem exists_restrictCopy_inv_apply (k : Fin 2 → LocalPerm) : ∃ g : LocalPerm,
    ∀ a ω, restrictCopy a (g⁻¹.1 ω) = (k a)⁻¹.1 (restrictCopy a ω) := by
  -- Let `u` act on the factors of the square by the inverses of the `k a`, and put `g = u⁻¹`.
  let split := Equiv.ofBijective _ bijective_restrictCopy
  let u := split.symm.permCongr (.piCongrRight fun a => (k a)⁻¹.1)
  have acts (a ω n) : u ω (siteCopy a n) = (k a)⁻¹.1 (restrictCopy a ω) n :=
    congrFun₂ (split.apply_symm_apply _) a n
  suffices mem : u ∈ localPerms from ⟨⟨u, mem⟩⁻¹, fun a ω => funext (acts a ω)⟩
  -- If both live on `D`, then `u` keeps the symbols off the union `I` of the two copies of `D`.
  obtain ⟨D, hk⟩ := (eventually_all.2 fun a => (k a)⁻¹.eventually_mem_localPermsOn).exists
  let I := univ.biUnion (D.map <| siteCopy ·)
  have outside (ω a n) (hn : siteCopy a n ∉ I) : u ω (siteCopy a n) = restrictCopy a ω n := by
    rw [acts, apply_eq_of_mem_localPermsOn (hk a)]
    simpa [I, siteCopy_inj, -Prod.exists] using hn
  -- A new symbol is a local variable that is read on one of the copies.
  have inside (a n) : DependsOnFinite (u · (siteCopy a n)) := by
    obtain ⟨_, known⟩ : DependsOnFinite ((k a)⁻¹.1 · n) := (dependsOnFinite_apply n).smul (k a)
    simp only [acts]
    exact ⟨_, known.comp_relabel _⟩
  exact mem_localPerms (fun ω => forall_site.2 (outside ω)) (forall_site.2 fun a n _ => inside a n)

/-! ### A change of the indices is a limit of local permutations

Example: let `e l = 2 l`, and let `ξ` be supported on `D = {(2, 0), (2, 1)}`. Moving `ofCoeffs ξ`
along `e` puts the two coefficients at `(2, 0)` and `(2, 2)`. The exchange `g` of the sites `(2, 1)`
and `(2, 2)`, a local permutation, does the same. For `g • ofCoeffs ξ` compares the outcomes
`g⁻¹ ω`, and the symbol of `g⁻¹ ω` at `(2, 1)` is that of `ω` at `(2, 2)`, as for `relabel e ω`.
So sites and coefficients move forward along `e`, and outcomes are pulled back.

A local permutation `g` moves a random variable `X` to `g • X = X ∘ g⁻¹`. `DependsOnFinite X` says
that `X` depends on finitely many sites. `Uniform X` says that it does and takes all values of its
type with equal probability. `Independent X Y` says that `X` is a function of `E` and `Y` of `E'`
for a uniform pair `(E, E')`. -/

variable (D) in
/-- Let `e` be an injection of the indices and `D` a finite set of sites. Some local permutation `g`
moves each site `(q, l)` of `D` to `(q, e l)`, and the other sites onto those off the image of `D`.
So `g⁻¹ ω` has the pattern of `relabel e ω` on `D`, and `g⁻¹ ω`, `g⁻¹ ω'` agree off `D` if and only
if `ω`, `ω'` agree off the image of `D`. -/
theorem exists_localPerm_permuting_sites : ∃ g : LocalPerm,
    (∀ ω, pattern D (g⁻¹.1 ω) = pattern D (relabel e ω)) ∧
      ∀ ω ω', sitePartition Dᶜ (g⁻¹.1 ω) (g⁻¹.1 ω') ↔ sitePartition (relabelSite e '' D)ᶜ ω ω' := by
  -- For each size `q` extend `e` to a permutation of the set `L` of the indices of the sites in `D`
  -- and in its image.
  let I := D ∪ D.map (relabelSite e)
  have extend (q) : ∃ σ : Equiv.Perm ℕ, ∀ l, ((q, l) ∈ D → σ l = e l) ∧ ((q, l) ∉ I → σ l = l) := by
    let L := I.preimage (q, ·) (Prod.mk_right_injective q).injOn
    have maps : {l : L | (q, l.1) ∈ D}.MapsTo (e ·.1) L :=
      fun _ hl => mem_preimage.2 (mem_union_right _ (mem_map_of_mem _ hl))
    obtain ⟨σ, hσ⟩ := maps.exists_equiv_extend_of_card_eq (by simp) (by simp [Set.InjOn])
    refine ⟨.ofSubtype σ, fun l => ⟨fun hl => ?_, fun hl => ?_⟩⟩
    · exact (Equiv.Perm.ofSubtype_apply_coe σ ⟨l, by grind [mem_preimage]⟩).trans (hσ _ hl)
    · exact Equiv.Perm.ofSubtype_apply_of_not_mem σ (by simpa [L])
  choose σ copied outside using extend
  -- Reading the symbols at the permuted sites is a local permutation. Take its inverse.
  let π := Equiv.prodCongrRight σ
  let read : LocalPerm := ⟨(π.piCongrLeft Discrete.Symbol).symm,
    mem_localPerms (fun ω _ hn => symbol_congr ω (outside _ _ hn)) fun n _ =>
      dependsOnFinite_apply (π n)⟩
  refine ⟨read⁻¹, fun ω => funext fun n => symbol_congr ω (copied _ _ n.2), fun ω ω' => ?_⟩
  -- As `π` maps `D` onto its image under `e`, it maps the complements onto each other.
  have image : relabelSite e '' D = π '' D :=
    Set.image_congr fun n hn => Prod.ext rfl (copied _ _ hn).symm
  rw [image, ← π.image_compl, sitePartition_iff, sitePartition_iff, Set.forall_mem_image]
  -- Both sides say that `ω` and `ω'` agree at the sites `π n` with `n` off `D`.
  rfl

variable (D) in
/-- A local permutation that permutes the sites as the injection `e` of the indices does on the
finite set `D`. The map `relabel e` need not be a local permutation; the inverses of these agree
with it on larger and larger sets. -/
def relabelOn : LocalPerm := (exists_localPerm_permuting_sites e D).choose

/-- On `D` the inverse of `relabelOn e D` agrees with `relabel e`. -/
theorem pattern_relabelOn_inv (ω) : pattern D ((relabelOn e D)⁻¹.1 ω) = pattern D (relabel e ω) :=
  (exists_localPerm_permuting_sites e D).choose_spec.1 ω

/-- The outcomes `g⁻¹ ω`, `g⁻¹ ω'` for `g = relabelOn e D` agree off `D` if and only if
`relabel e ω`, `relabel e ω'` do and `ω`, `ω'` agree off the image of `e`. -/
theorem sitePartition_relabelOn_inv (ω ω') :
    sitePartition Dᶜ ((relabelOn e D)⁻¹.1 ω) ((relabelOn e D)⁻¹.1 ω') ↔
      sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
        sitePartition (Set.range (relabelSite e))ᶜ ω ω' := by
  -- A site off the image of `D` is the image of a site off `D`, or not an image.
  refine ((exists_localPerm_permuting_sites e D).choose_spec.2 ..).trans ?_
  simp only [(relabelSite e).injective.compl_image_eq, sitePartition_iff, Set.forall_mem_union,
    Set.forall_mem_image]
  rfl

/-- **Relabelling is a limit of local permutations.** A profile `x` gives for each real level `t` a
partition `x t` of the outcomes. Let `y` be `x` moved along `e`: for `y`, `ω` and `ω'` are
equivalent at the level `t` if and only if `relabel e ω` and `relabel e ω'` are so for `x` and, when
`t ≤ 0`, the outcomes `ω` and `ω'` agree at the sites `(q, l)` with `l` not a value of `e`. The last
clause is how a profile treats a site of coefficient zero: its symbol is known up to the level `0`
and not above. Then the local permutation `relabelOn e D` takes `x` to `y` for all large finite sets
`D` of sites. -/
theorem PartitionProfile.eventually_relabelOn_smul {x y : PartitionProfile}
    (read : ∀ t ω ω', y t ω ω' ↔ x t (relabel e ω) (relabel e ω') ∧
      (t ≤ 0 → sitePartition (Set.range (relabelSite e))ᶜ ω ω')) :
    ∀ᶠ D in atTop, relabelOn e D • x = y := by
  -- Put `x` into the normal form on `D` on both sides: a relation between patterns on `D` and, for
  -- `t ≤ 0`, agreement off `D`.
  filter_upwards [x.eventually_exists_rel_pattern] with D ⟨r, normal⟩
  ext t ω ω'
  calc (relabelOn e D • x) t ω ω'
    _ ↔ r t (pattern D (relabel e ω)) (pattern D (relabel e ω')) ∧
        (t ≤ 0 → sitePartition Dᶜ (relabel e ω) (relabel e ω') ∧
          sitePartition (Set.range (relabelSite e))ᶜ ω ω') := by
        simp only [smul_iff, normal, pattern_relabelOn_inv, sitePartition_relabelOn_inv]
    _ ↔ y t ω ω' := by rw [read, normal, imp_and, and_assoc]

section

variable {α β : Type} {X : SampleSpace → α} {Y : SampleSpace → β}

/-- If `X` depends on finitely many sites, then `relabelOn e D` takes it to `X ∘ relabel e` for all
large `D`. -/
theorem DependsOnFinite.eventually_smul_eq (hX : DependsOnFinite X) :
    ∀ᶠ D in atTop, relabelOn e D • X = X ∘ relabel e := by
  filter_upwards [hX.eventually_factorsThrough] with D hD
  exact funext fun ω => hD (pattern_relabelOn_inv e ω)

/-- A copy of a uniform variable is uniform. -/
theorem Uniform.comp_restrictCopy (hX : Uniform X) : Uniform (X ∘ restrictCopy a) :=
  (hX.dependsOnFinite.eventually_smul_eq (indexCopy a)).exists.elim fun _ eq => eq ▸ hX.smul _

/-- Variables of finitely many sites are independent when they are read on different copies. -/
theorem DependsOnFinite.independent_comp_restrictCopy (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    Independent (X ∘ restrictCopy 0) (Y ∘ restrictCopy 1) :=
  have ⟨⟨_, hX⟩, _, hY⟩ := And.intro hX hY
  (independent_pattern disjoint_map_siteCopy).mono (hX.comp_relabel _) (hY.comp_relabel _)

/-- If `X` and `Y` are independent (so depend on finitely many sites), one local permutation takes
`X` to its first copy and `Y` to its second copy. -/
theorem Independent.exists_smul_eq_comp_restrictCopy (h : Independent X Y) :
    ∃ g : LocalPerm, g • X = X ∘ restrictCopy 0 ∧ g • Y = Y ∘ restrictCopy 1 := by
  -- Let `X` and `Y` be functions of the members of a uniform pair `(E, E')`. The first copy of `E`
  -- and the second copy of `E'` form a uniform pair too, so some `g` takes one pair to the other.
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  have copies : Uniform (pair (E ∘ restrictCopy 0) (E' ∘ restrictCopy 1)) :=
    (both.fst.dependsOnFinite.independent_comp_restrictCopy both.snd.dependsOnFinite).uniform_pair
      (both.fst.comp_restrictCopy 0) (both.snd.comp_restrictCopy 1)
  exact (both.exists_smul_eq_and copies).imp fun _ => .imp (congrArg (f ∘ ·)) (congrArg (f' ∘ ·))

end

/-! ### Rotations and copies -/

/-- A point `(c₀, c₁) = (c 0, c 1)` of the unit circle with both coordinates `≥ 0`, the parameter of
a rotation. -/
structure UnitPair where
  /-- The two coordinates. -/
  toFun : Fin 2 → ℝ≥0
  /-- The point lies on the unit circle. -/
  sq_add_sq : toFun 0 ^ 2 + toFun 1 ^ 2 = 1

instance : CoeFun UnitPair fun _ => Fin 2 → ℝ≥0 := ⟨UnitPair.toFun⟩

/-- For `s, t ≥ 0` the vector `(√s, √t)` is `√(s + t)` times a point of the unit circle. -/
theorem UnitPair.exists_mul_sqrt_eq (s t : ℝ≥0) :
    ∃ c : UnitPair, c 0 * .sqrt (s + t) = .sqrt s ∧ c 1 * .sqrt (s + t) = .sqrt t := by
  obtain zero | ne := eq_or_ne (s + t) 0
  · exact ⟨⟨![1, 0], by simp⟩, by simp_all⟩
  · refine ⟨⟨![.sqrt (s / (s + t)), .sqrt (t / (s + t))], ?_⟩, by simp [← NNReal.sqrt_mul, ne]⟩
    simp [← add_div, ne]

variable (c : UnitPair)

/-- The linear map on coefficients that gives the `a`-th copy of the site `n` the coefficient
`c a * ξ n`. -/
def rotateCoeffs : Module.End ℝ (Site →₀ ℝ) := ∑ a, c a • Finsupp.lmapDomain ℝ ℝ (siteCopy a)

theorem rotateCoeffs_apply (ξ n) : rotateCoeffs c ξ (siteCopy a n) = (c a • ξ) n := by
  fin_cases a <;>
    simp [rotateCoeffs, Finsupp.mapDomain_apply, (siteCopy _).injective, siteCopy_inj, -Prod.exists]

/-- A rotation keeps the variance, as the two copies of the sites are disjoint. -/
theorem siteVariance_rotateCoeffs (ξ) : siteVariance (rotateCoeffs c ξ) = siteVariance ξ :=
  calc _ = siteVariance ((c 0 • ξ).embDomain (siteCopy 0) + (c 1 • ξ).embDomain (siteCopy 1)) := by
        simp [rotateCoeffs, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_smul]
    _ = siteVariance (c 0 • ξ) + siteVariance (c 1 • ξ) := by
        rw [siteVariance, Finsupp.sum_add_index_of_disjoint disjoint_map_siteCopy]
        exact congrArg₂ _ Finsupp.sum_embDomain Finsupp.sum_embDomain
    _ = _ := by
        simp [NNReal.smul_def, ← add_mul, ← NNReal.coe_pow, ← NNReal.coe_add, c.sq_add_sq]

namespace PartitionProfile

/-- Outcomes are equivalent for the rotated coefficients if and only if they are so for `c a • ξ` on
the `a`-th copy of the sites, for both `a`. -/
theorem ofCoeffs_rotateCoeffs_iff {ξ t ω ω'} : ofCoeffs (rotateCoeffs c ξ) t ω ω' ↔
    ∀ a, ofCoeffs (c a • ξ) t (restrictCopy a ω) (restrictCopy a ω') := by
  rw [ofCoeffs_iff, forall_site]
  simp only [rotateCoeffs_apply]
  exact forall_congr' fun _ => ofCoeffs_iff.symm

/-- The profile `c₀ x ⊕ c₁ x` that is `c a • x` on the `a`-th copy of the sites: two outcomes are
equivalent at the level `t` if for both `a` their restrictions to the `a`-th copy are equivalent for
`c a • x`. It names `c₀ X + c₁ X'`, where `X` is the variable of `x` and `X'` an independent copy;
as `c₀² + c₁² = 1`, this has the law of `X`. Example: the coefficient `1` at the site `(q, 0)`
becomes `c₀` at `(q, 0)` and `c₁` at `(q, 1)`. -/
def rotate (x : PartitionProfile) : PartitionProfile where
  partitionAt t := ⨅ a, ((c a • x) t).comap (restrictCopy a)
  exists_coeffs := by
    -- For `x = g • ofCoeffs ξ` rotate `ξ`, and let `k` act as `g` on both copies.
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    obtain ⟨k, acts⟩ := exists_restrictCopy_inv_apply fun _ => g
    simp only [nnreal_smul_smul_ofCoeffs]
    refine ⟨k, rotateCoeffs c ξ, ?_⟩
    ext t ω ω'
    calc _ ↔ ∀ a, (g • ofCoeffs (c a • ξ)) t (restrictCopy a ω) (restrictCopy a ω') :=
          Setoid.iInf_iff
      _ ↔ (k • ofCoeffs (rotateCoeffs c ξ)) t ω ω' := by
          simp only [smul_iff, ofCoeffs_rotateCoeffs_iff, acts]

/-! ### Symmetries -/

/-- The symmetries of profiles: the monoid of maps that the local permutations and the rotations
generate. It is not a group, since a copy is not surjective. Convex log volumes are invariant under
symmetries, and symmetries act on lattices and models. -/
def Symmetry : Type := Submonoid.closure (M := Function.End PartitionProfile)
  (.range (MulAction.toEndHom (M := LocalPerm)) ∪ .range rotate)
deriving Monoid

instance : MulAction Symmetry PartitionProfile := Submonoid.mulAction _

/-- A local permutation as a symmetry. -/
def Symmetry.ofLocalPerm : LocalPerm →* Symmetry :=
  MulAction.toEndHom.codRestrict _ fun g => Submonoid.subset_closure (.inl ⟨g, rfl⟩)

namespace Symmetry

variable {X : Type*} [MulAction Symmetry X]

/-- An action of `Symmetry` restricts along `ofLocalPerm` to one of the local permutations. On
profiles this is, by definition, the action of `Profile.Basic`. -/
instance (priority := low) : MulAction LocalPerm X := .compHom X ofLocalPerm

theorem ofLocalPerm_smul (g : LocalPerm) (x : X) : ofLocalPerm g • x = g • x := rfl

/-- If the symmetries act by isometries, so do the local permutations. -/
instance [PseudoEMetricSpace X] [IsIsometricSMul Symmetry X] : IsIsometricSMul LocalPerm X :=
  ⟨(isometry_smul _ <| ofLocalPerm ·)⟩

/-- If the symmetries commute with dilations, so do the local permutations. -/
instance [SMul ℝ≥0 X] [SMulCommClass Symmetry ℝ≥0 X] : SMulCommClass LocalPerm ℝ≥0 X :=
  ⟨(smul_comm <| ofLocalPerm ·)⟩

end Symmetry

/-- The rotation `x ↦ c₀ x ⊕ c₁ x` (`rotate`) as a symmetry. -/
def Symmetry.rotation : Symmetry := ⟨rotate c, Submonoid.subset_closure (.inr ⟨c, rfl⟩)⟩

open Symmetry (rotation)

/-- Outcomes are equivalent for `c₀ x ⊕ c₁ x` if and only if they are so on both copies. -/
theorem rotation_smul_iff {x : PartitionProfile} {t ω ω'} :
    (rotation c • x) t ω ω' ↔ ∀ a, (c a • x) t (restrictCopy a ω) (restrictCopy a ω') :=
  Setoid.iInf_iff

/-- The `a`-th copy: it takes `x` to the profile that is `x` on the `a`-th copy of the sites and
zero on the other, the rotation by `(1, 0)` or `(0, 1)`. This stands for a variable with the law
of `x`, and copies on different sides stand for independent ones. -/
abbrev Symmetry.copy : Symmetry := .rotation ⟨Pi.single a 1, by fin_cases a <;> simp⟩

open Symmetry (copy)

/-- The `a`-th copy of `x` compares outcomes by `x` on the `a`-th copy of the sites and, like the
zero profile, by all symbols on the other copy at the levels `t ≤ 0`. -/
theorem copy_smul_iff {x : PartitionProfile} {t ω ω'} :
    (copy a • x) t ω ω' ↔ x t (restrictCopy a ω) (restrictCopy a ω') ∧
      (t ≤ 0 → restrictCopy a.rev ω = restrictCopy a.rev ω') := by
  -- The two sides of the rotation are `1 • x = x` and `0 • x = 0`.
  have sides : (copy a • x) t ω ω' ↔ ((1 : ℝ≥0) • x) t (restrictCopy a ω) (restrictCopy a ω') ∧
      ((0 : ℝ≥0) • x) t (restrictCopy a.rev ω) (restrictCopy a.rev ω') := by
    rw [rotation_smul_iff, Fin.forall_fin_two]
    fin_cases a
    · rfl
    · exact and_comm
  rw [sides, one_smul, zero_smul, zero_iff]

/-- A property of local permutations and rotations that passes to products holds for all
symmetries. -/
@[elab_as_elim] theorem Symmetry.induction_on {P : Symmetry → Prop} (φ)
    (renamed : ∀ g, P (ofLocalPerm g)) (rotated : ∀ c, P (rotation c))
    (mul : ∀ φ φ', P φ → P φ' → P (φ * φ')) : P φ := by
  refine Submonoid.closure_induction (motive := fun φ mem => P ⟨φ, mem⟩) ?_ (renamed 1)
    (fun _ _ _ _ => mul _ _) φ.2
  rintro _ (⟨g, rfl⟩ | ⟨c, rfl⟩)
  exacts [renamed g, rotated c]

/-! ### Laws of rotations -/

theorem rotate_ofCoeffs (ξ) : rotation c • ofCoeffs ξ = ofCoeffs (rotateCoeffs c ξ) := by
  ext
  rw [rotation_smul_iff, ofCoeffs_rotateCoeffs_iff]
  exact forall_congr' fun a => by rw [ofCoeffs_smul]

/-- For each local permutation `g` some `k` takes `c₀ x ⊕ c₁ x` to `c₀ (g x) ⊕ c₁ (g x)` for all `c`
and `x`: it acts as `g` on both copies of the sites. -/
theorem exists_smul_rotate (g : LocalPerm) : ∃ k : LocalPerm,
    ∀ (c : UnitPair) (x : PartitionProfile), k • rotation c • x = rotation c • g • x := by
  refine (exists_restrictCopy_inv_apply fun _ => g).imp fun _ acts c x => ?_
  ext
  rw [smul_iff, rotation_smul_iff, rotation_smul_iff]
  exact forall_congr' fun a => by rw [acts, acts, ← smul_iff, localPerm_nnreal_smul_comm]

/-- Symmetries commute with dilations of the level. -/
instance : SMulCommClass Symmetry ℝ≥0 PartitionProfile where
  smul_comm φ t := by
    induction φ using Symmetry.induction_on with
    | renamed g => exact localPerm_nnreal_smul_comm g t
    | rotated c =>
      -- A rotation is linear in the coefficients.
      intro x
      obtain ⟨g, ξ, rfl⟩ := x.exists_eq
      obtain ⟨k, moved⟩ := exists_smul_rotate g
      simp only [nnreal_smul_smul_ofCoeffs, ← moved, rotate_ofCoeffs, LinearMap.map_smul_of_tower]
    | mul _ _ left right => exact fun x => by rw [mul_smul, right, left, mul_smul]

/-- Symmetries fix the zero profile. -/
@[simp] theorem Symmetry.smul_zero (φ : Symmetry) : φ • (0 : PartitionProfile) = 0 := by
  simpa using smul_comm φ (0 : ℝ≥0) (0 : PartitionProfile)

/-- One local permutation moves the first copies `x ⊕ 0` as `g 0` moves `x`, and the second copies
`0 ⊕ x` as `g 1` moves `x`. -/
theorem exists_smul_copy (g : Fin 2 → LocalPerm) : ∃ k : LocalPerm,
    ∀ a (x : PartitionProfile), k • copy a • x = copy a • g a • x := by
  refine (exists_restrictCopy_inv_apply g).imp fun _ acts a x => ?_
  ext
  rw [smul_iff, copy_smul_iff, copy_smul_iff, smul_iff]
  -- On the other copy all symbols are compared, and a permutation keeps equality.
  simp only [acts, Equiv.apply_eq_iff_eq]

/-- **A copy is a limit of local permutations.** The `a`-th copy of `x` is `x` on the `a`-th copy of
the sites and zero on the other. For all large finite sets `D` of sites it equals the image of `x`
under the local permutation that carries `D` to its `a`-th copy. -/
theorem eventually_smul_eq_copy (x : PartitionProfile) :
    ∀ᶠ D in atTop, relabelOn (indexCopy a) D • x = copy a • x := by
  refine eventually_relabelOn_smul _ fun t ω ω' => ?_
  -- The sites off the `a`-th copy form the other copy.
  have other : (Set.range (siteCopy a))ᶜ = Set.range (siteCopy a.rev) :=
    Set.ext <| forall_site.2 fun b n => by
      fin_cases a <;> fin_cases b <;> simp [siteCopy_inj, -Prod.exists]
  rw [copy_smul_iff, other, sitePartition_iff, Set.forall_mem_range, funext_iff]
  -- Both sides compare by `x` on the `a`-th copy and, for `t ≤ 0`, all symbols on the other copy.
  rfl

/-- A permutation `e` of the indices acts on finitely many profiles as a local permutation does: if
each `y i` is the profile `x i` read at the sites moved by `e`, then one local permutation takes all
`x i` to the `y i`. -/
theorem exists_smul_eq_of_relabel (e : Equiv.Perm ℕ) {ι : Type} [Finite ι]
    {x y : ι → PartitionProfile}
    (read : ∀ i t ω ω', x i t (relabel e ω) (relabel e ω') ↔ y i t ω ω') :
    ∃ k : LocalPerm, ∀ i, k • x i = y i :=
  -- As `e` is onto, no site lies off its image.
  have moved (i) : ∀ᶠ D in atTop, relabelOn e D • x i = y i :=
    eventually_relabelOn_smul _ (by simp [read, sitePartition_iff, relabelSite])
  (eventually_all.2 moved).exists.elim fun _ all => ⟨_, all⟩

/-- **The two copies can be exchanged.** The copies of a profile `x` are `x ⊕ 0`, on the sites with
even index, and `0 ⊕ x`, on those with odd index. One permutation of the sample space that involves
finitely many sites takes `z 0 ⊕ 0` to `0 ⊕ z 0` and `0 ⊕ z 1` to `z 1 ⊕ 0`. -/
theorem exists_smul_copy_eq_copy_rev (z : Fin 2 → PartitionProfile) :
    ∃ k : LocalPerm, ∀ a, k • copy a • z a = copy a.rev • z a := by
  -- Let `e` change the last binary digit of the indices.
  let flip (l : ℕ) := l / 2 * 2 + (1 - l % 2)
  let e := Involutive.toPerm flip fun _ => by grind
  have copies (a ω) : restrictCopy a (relabel e ω) = restrictCopy a.rev ω := funext fun n =>
    symbol_congr ω (show flip (2 * n.2 + a) = 2 * n.2 + a.rev by grind)
  exact exists_smul_eq_of_relabel e fun a t ω ω' => by simp only [copy_smul_iff, copies]

/-- **Rotations commute up to a local permutation.** Apply the rotations `x ↦ c₀ x ⊕ c₁ x` and
`x ↦ d₀ x ⊕ d₁ x` in the two orders to finitely many profiles `x i`. One permutation of the sample
space that involves finitely many sites takes the results in one order to those in the other. -/
theorem exists_smul_rotate_rotate (d : UnitPair) {ι : Type} [Finite ι] (x : ι → PartitionProfile) :
    ∃ k : LocalPerm, ∀ i, k • rotation c • rotation d • x i = rotation d • rotation c • x i := by
  -- Let `e` exchange the last two binary digits of the indices.
  let swap (l : ℕ) := l / 4 * 4 + l % 2 * 2 + l / 2 % 2
  let e := Involutive.toPerm swap fun _ => by grind
  let quarter (a b ω) := restrictCopy b (restrictCopy a ω)
  have copies (a b ω) : quarter a b (relabel e ω) = quarter b a ω := funext fun n =>
    symbol_congr ω (show swap (2 * (2 * _ + b) + a) = 2 * (2 * _ + a) + b by grind)
  -- Two rotations compare outcomes on the four quarters of the sites.
  have quarters (c d : UnitPair) (x : PartitionProfile) (t ω ω') :
      (rotation c • rotation d • x) t ω ω' ↔
        ∀ a b, (d b • c a • x) t (quarter a b ω) (quarter a b ω') :=
    (rotation_smul_iff c).trans <| forall_congr' fun a => by
      rw [← smul_comm (rotation d), rotation_smul_iff]
  refine exists_smul_eq_of_relabel e fun i t ω ω' => ?_
  simp only [quarters, copies]
  -- It is left to exchange the names of the quarters and the order of the two scalars.
  exact forall_comm.trans (forall₂_congr fun a b => by rw [smul_comm])

end PartitionProfile

end Discrete
