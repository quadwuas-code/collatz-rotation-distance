import Lib.Combinatorics.CardBound
import Lib.Combinatorics.Setoid
import Lib.Probability.Independent

/-!
# Partition profiles

This file begins step 3 of the overview (Gaussian model, main theorem in `Gaussian.Main`). The
folder `Profile` supplies the index set of the Gaussian process that this step imitates in linear
algebra: profiles label the rows and columns of matrices, and a Gaussian model has one filtration
`F(x)` for each profile `x`. Read `Basic` (profiles, local permutations, dilations), then `Copies`
(independent copies and rotations, with the main theorem `eventually_smul_eq_copy`), then
`Frame` (linear coordinates).

The sample space is the product of the rings `ZMod q` over the sites `n = (q, l)`, with `q ≥ 1` any
integer and `l ∈ ℕ` (`Lib.Probability.SampleSpace`); the symbols are uniform and independent. Give
each site a real coefficient `ξ n`, zero for almost all `n`. At the level `t ∈ ℝ` call two outcomes
equivalent if they agree at all sites with `t ≤ ξ n`. A `PartitionProfile` is the image of this
family of partitions under a local permutation. The level `t` is a threshold for coefficients, not
the index `b` of the filtration `F(x)`. A profile names `X = ∑ ξ n X n`, for independent centred
Gaussians `X n` of variance `log q`, the entropy of the symbol (`siteVariance`). No such variable is
constructed; the name records laws proved later. A Gaussian rank gives the `1 × 1` matrix `1` with
the column profile `x` the value `E exp X` (`Rank.Defs`), `F(x)_b` has laws of the event `{X ≥ b}`,
and `F` is additive in `ξ`, so that among the `F(η)` the filtration `F(-ξ)` serves as `-F(ξ)`
(`Model.Basic`, `splits_map_neg`).

Why partitions, and not just the vectors `ξ`? Step 5 attaches to each random variable `Z` that reads
finitely many sites a filtration modulo `p` that depends only on the partition by the values of `Z`
and has the entropy of `Z` as squared norm (`ModP.norm_info_sq`). For bits `a`, `b` at two sites the
local permutation `(a, b) ↦ (a, a + b)` takes the partition by `b` to that by `a + b`, so these must
be treated alike. Independent Gaussian variables at the sites cannot be permuted so (see
`GaussianModel`).

Local permutations act on profiles, and `ℝ≥0` acts by dilating the level, which multiplies `ξ`
(`ofCoeffs_smul`); the actions commute (`localPerm_nnreal_smul_comm`).

## Glossary

* symbol, pattern: the coordinate of an outcome at a site; its restriction to a finite set `I` of
  sites (`pattern I`). `sitePartition s`: outcomes are equivalent if they agree on `s`. Partitions
  are ordered as in `Setoid`, so `⨅` is the common refinement. A partition *knows* a function of the
  outcome if the function is constant on its classes.
* local permutation (`LocalPerm`): a permutation `g` of the outcomes that, for some finite `I`,
  permutes the patterns on `I` and keeps all other symbols (`localPermsOn I`). Outcomes are
  equivalent for `g • x` if their images under `g⁻¹` are so for `x`, and `g • Z = Z ∘ g⁻¹` for a
  random variable `Z`.
* `DependsOnFinite Z`: `Z` depends on finitely many sites. `Uniform Z`: moreover it takes all values
  of its type with equal probability. `Independent Z Z'`: `Z` and `Z'` are functions of the two
  members of a uniform pair.
* coefficients (`ofCoeffs`): the finitely supported function `ξ`, and its profile for `g = 1`.
* profile (`PartitionProfile`): the family of partitions above, coarser at higher levels.
* block (`block`): the profile with the coefficient `c` on a finite set of sites and `0` elsewhere.
* copy, rotation, symmetry (file `Copies`): `c₀ x ⊕ c₁ x` is `c₀ x` on the sites with even `l` and
  `c₁ x` on those with odd `l`; a rotation is a map `x ↦ c₀ x ⊕ c₁ x` with `c₀, c₁ ≥ 0` and
  `c₀² + c₁² = 1`.
* label, shift, frame (file `Frame`): a label `(x, β)` names `X + β`, with a real shift `β`. A frame
  is the set of the labels with one `g`; it has the linear coordinates `(ξ, β)`.
-/

open Finset
open scoped NNReal

noncomputable section

namespace Discrete

variable {I : Finset Site} {g : LocalPerm} {ξ : Site →₀ ℝ} {t : ℝ} {ω ω' : SampleSpace}

/-- The partition by the sites in `s`: two outcomes are equivalent if they have the same symbols at
all sites of `s`. It is the analogue of the σ-algebra that these coordinates generate. A larger `s`
gives a finer partition. -/
def sitePartition (s : Set Site) : Setoid SampleSpace := Setoid.ker s.domRestrict

theorem sitePartition_iff {s : Set Site} : sitePartition s ω ω' ↔ ∀ n ∈ s, ω n = ω' n :=
  Set.domRestrict_eq_iff

/-- A local permutation on `I` keeps the symbols off `I`, so it keeps their partition. -/
theorem sitePartition_compl_apply {g} (hg : g ∈ localPermsOn I) :
    sitePartition Iᶜ (g ω) (g ω') ↔ sitePartition Iᶜ ω ω' := by
  simp +contextual [sitePartition_iff, apply_eq_of_mem_localPermsOn hg]

/-- The number `∑ (ξ n)² log q` for coefficients `ξ`, where `q` is the number of symbols at the site
`n`, so that `log q` is the entropy of its uniform symbol. It is the variance of the Gaussian
variable that `ξ` names. Modulo `p` the filtration of a random variable has its entropy as
squared norm (`ModP.norm_info_sq`). -/
def siteVariance (ξ : Site →₀ ℝ) : ℝ := ξ.sum fun n t => t ^ 2 * Real.log n.1

theorem siteVariance_nonneg : 0 ≤ siteVariance ξ := sum_nonneg fun _ _ => by positivity

@[simp] theorem siteVariance_smul (c : ℝ) : siteVariance (c • ξ) = c ^ 2 * siteVariance ξ := by
  simp [siteVariance, Finsupp.sum_smul_index', Finsupp.mul_sum, mul_pow, mul_assoc]

@[simp] theorem siteVariance_neg : siteVariance (-ξ) = siteVariance ξ := by
  simpa using siteVariance_smul (ξ := ξ) (-1)

/-- A profile: a family of partitions of the sample space, indexed by a real level `t`, the images
of the `sitePartition {n | t ≤ ξ n}` under a local permutation `g`, for finitely supported
coefficients `ξ`. It imitates a decreasing filtration of a vector space. The log of the number of
classes of patterns plays the dimension: it drops by `log q` as `t` passes `ξ n`. This is not the
filtration `F(x)`: the level `t` is compared with coefficients, the index `b` of `F(x)_b` with
values of `X`, and no formula gives `F(x)_t` from the partition at `t`. In the construction a level
becomes a position on an edge in the plane (`Rank.MatrixLayout`). Example: `g = 1`, `ξ m = 1`,
`ξ n = -1` and `ξ = 0` elsewhere. The partition knows all symbols for `t ≤ -1`, all but that at `n`
for `-1 < t ≤ 0`, only that at `m` for `0 < t ≤ 1`, and none for `t > 1`. Example: the sites
`(p, i)`, `i < k`, hold the digits of a residue modulo `p ^ k` and have coefficients `a₀ ≥ a₁ ≥ ⋯`.
At a level `t > 0` the residue is known modulo `p ^ #{i | t ≤ aᵢ}`. -/
@[ext] structure PartitionProfile where
  /-- The partition at the level `t`: the outcomes that can no longer be told apart. -/
  partitionAt : ℝ → Setoid SampleSpace
  /-- The partitions come from a pair `(g, ξ)`. -/
  exists_coeffs : ∃ (g : LocalPerm) (ξ : Site →₀ ℝ),
    partitionAt = fun t => (sitePartition {n | t ≤ ξ n}).comap g⁻¹.1

instance : CoeFun PartitionProfile fun _ => ℝ → Setoid SampleSpace := ⟨PartitionProfile.partitionAt⟩

namespace PartitionProfile

/-- The profile of the coefficients `ξ`: at the level `t` two outcomes are equivalent if they agree
at all sites `n` with `t ≤ ξ n`. Every profile is the image of one of these under a local
permutation (`exists_eq`). -/
def ofCoeffs (ξ : Site →₀ ℝ) : PartitionProfile := ⟨(sitePartition {n | · ≤ ξ n}), 1, ξ, rfl⟩

theorem ofCoeffs_iff : ofCoeffs ξ t ω ω' ↔ ∀ n, t ≤ ξ n → ω n = ω' n := sitePartition_iff

/-- A local permutation transports the partition at each level: the classes for `g • x` are the
images under `g` of those for `x`. So if `g` exchanges the symbols at two sites, it exchanges their
coefficients. -/
instance : MulAction LocalPerm PartitionProfile where
  smul g x := ⟨fun t => (x t).comap g⁻¹.1,
    have ⟨k, ξ, known⟩ := x.exists_coeffs
    ⟨g * k, ξ, known ▸ rfl⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Every profile is the image under a local permutation of the profile of some `ξ`. -/
theorem exists_eq (x : PartitionProfile) : ∃ (g : LocalPerm) (ξ : _), g • ofCoeffs ξ = x :=
  x.exists_coeffs.imp fun _ => .imp fun _ known => .symm (PartitionProfile.ext known)

/-- Outcomes that are equivalent at all levels are equal. -/
theorem eq_of_forall (x : PartitionProfile) (h : ∀ t, x t ω ω') : ω = ω' := by
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  exact g.1.symm.injective (funext fun n => ofCoeffs_iff.1 (h (ξ n)) n le_rfl)

/-- Outcomes are equivalent for `g • x` if their images under `g⁻¹` are so for `x`. -/
theorem smul_iff {x : PartitionProfile} : (g • x) t ω ω' ↔ x t (g⁻¹.1 ω) (g⁻¹.1 ω') := .rfl

/-! ### Finite support -/

/-- Coefficients supported on `I` compare the symbols off `I` exactly at the levels `t ≤ 0`. -/
theorem ofCoeffs_iff_of_subset (inside : ξ.support ⊆ I) : ofCoeffs ξ t ω ω' ↔
    (∀ n : I, t ≤ ξ n → pattern I ω n = pattern I ω' n) ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp only [ofCoeffs_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff, mem_coe]
  -- Split the sites into those in `I` and the others, where `ξ = 0`.
  grind

/-- **Normal form.** For all large finite sets `I` of sites there are relations `r t` on the
patterns on `I` such that two outcomes are equivalent at the level `t` if and only if their patterns
are related by `r t` and, for `t ≤ 0`, they agree at all sites off `I`. -/
theorem eventually_exists_rel_pattern (x : PartitionProfile) :
    ∀ᶠ I in Filter.atTop, ∃ r : ℝ → Pattern I → Pattern I → Prop, ∀ t ω ω',
      x t ω ω' ↔ r t (pattern I ω) (pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  -- Let `x = g • ofCoeffs ξ`, where `g⁻¹` acts on the patterns on `I` as `e`.
  obtain ⟨g, ξ, rfl⟩ := x.exists_eq
  filter_upwards [g⁻¹.eventually_mem_localPermsOn, Filter.eventually_ge_atTop ξ.support]
    with I hg inside
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  refine ⟨fun t v w => ∀ n : I, t ≤ ξ n → e v n = e w n, fun t ω ω' => ?_⟩
  rw [smul_iff, ofCoeffs_iff_of_subset inside, he, he, sitePartition_compl_apply hg]

/-! ### Blocks -/

/-- The profile with the coefficient `c` at the sites of `I` and `0` elsewhere: the pattern on `I`
is known at the levels `t ≤ c`, the other symbols at the levels `t ≤ 0`. It names `c ∑ n ∈ I, X n`.
Example: `block 1 I` is the partition by the pattern on `I` at the levels in `(0, 1]`, and its
variance `∑ log q` is the entropy of that pattern. -/
abbrev block (c : ℝ) (I : Finset Site) : PartitionProfile := ofCoeffs (.indicator I fun _ _ => c)

/-- The coefficients of `block (-1) I` are the negatives of those of `block 1 I`. -/
theorem block_neg (I : Finset Site) : block (-1) I = ofCoeffs (-.indicator I fun _ _ => 1) :=
  congrArg ofCoeffs (by ext; grind [Finsupp.neg_apply, Finsupp.indicator_apply])

/-- A block compares the patterns on `I` up to the level `c`, and the other symbols up to `0`. -/
theorem block_iff {c : ℝ} : block c I t ω ω' ↔
    (t ≤ c → pattern I ω = pattern I ω') ∧ (t ≤ 0 → sitePartition Iᶜ ω ω') := by
  simp [ofCoeffs_iff_of_subset (Finsupp.support_indicator_subset ..), funext_iff,
    forall_comm (α := t ≤ c), Finsupp.indicator_apply, -Subtype.forall]

/-- A local permutation on `I` fixes each block on `I`, as it permutes the patterns on `I` and keeps
the other symbols. -/
theorem smul_block (hg : g.1 ∈ localPermsOn I) (c : ℝ) : g • block c I = block c I := by
  replace hg : g⁻¹.1 ∈ localPermsOn I := inv_mem hg
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  ext
  rw [smul_iff, block_iff, block_iff, he, he, e.apply_eq_iff_eq, sitePartition_compl_apply hg]

/-- A local permutation that leaves the pattern on `I` of every outcome unchanged fixes
`block 1 I`. -/
theorem smul_block_one (hg : g • pattern I = pattern I) : g • block 1 I = block 1 I := by
  have compares {t ω ω'} :
      block 1 I t ω ω' ↔ (t ≤ 1 → pattern I ω = pattern I ω') ∧ (t ≤ 0 → ω = ω') := by
    simp only [block_iff, funext_iff, pattern, Subtype.forall, sitePartition_iff, Set.mem_compl_iff]
    -- At the levels `t ≤ 0` the block compares all symbols, as `0 ≤ 1`.
    grind
  have fixed (ω) : pattern I (g⁻¹.1 ω) = pattern I ω := congrFun hg ω
  ext
  rw [smul_iff, compares, compares, fixed, fixed, g⁻¹.1.apply_eq_iff_eq]

/-! ### Dilations -/

/-- The common refinement of the partitions for `ξ` at all levels `s` with `t ≤ c s` is the
partition for `c ξ` at the level `t`. -/
theorem iInf_dilate (c : ℝ≥0) (ξ : Site →₀ ℝ) (t : ℝ) :
    ⨅ (s) (_ : t ≤ c * s), sitePartition {n | s ≤ ξ n} = sitePartition {n | t ≤ (c • ξ) n} := by
  ext ω ω'
  simp only [Setoid.iInf_iff, sitePartition_iff]
  exact ⟨fun h n le => h (ξ n) le n (le_refl (ξ n)),
    fun h s le n later => h n (le.trans (mul_le_mul_of_nonneg_left later c.2))⟩

/-- The profile of `ξ = 0`: discrete at the levels `t ≤ 0`, with one class at the levels `t > 0`. -/
instance : Zero PartitionProfile := ⟨ofCoeffs 0⟩

/-- Dilation of the level by `c ≥ 0`: the partition at `t` is the common refinement of those at the
levels `s` with `t ≤ c s`. It multiplies the coefficients by `c`; this form also covers `c = 0`. -/
instance : SMul ℝ≥0 PartitionProfile where
  smul c x := ⟨fun t => ⨅ (s) (_ : t ≤ c * s), x s, x.exists_coeffs.imp fun g ⟨ξ, known⟩ =>
    ⟨c • ξ, by simp only [known, ← iInf_dilate, Setoid.comap_iInf]⟩⟩

theorem ofCoeffs_zero : ofCoeffs 0 = 0 := rfl

theorem zero_iff : (0 : PartitionProfile) t ω ω' ↔ (t ≤ 0 → ω = ω') :=
  ofCoeffs_iff.trans (by simp [funext_iff, forall_comm (β := t ≤ 0)])

/-- Dilating the profile of `ξ` by `c` gives the profile of `c ξ`. -/
theorem ofCoeffs_smul (c : ℝ≥0) (ξ) : ofCoeffs (c • ξ) = c • ofCoeffs ξ :=
  PartitionProfile.ext (funext fun t => (iInf_dilate c ξ t).symm)

/-- Local permutations fix the zero profile. -/
protected theorem smul_zero (g : LocalPerm) : g • (0 : PartitionProfile) = 0 := by
  ext
  exact zero_iff.trans (by simp [zero_iff])

/-- Dilation of the level commutes with local permutations, as common refinements do. -/
theorem localPerm_nnreal_smul_comm (g : LocalPerm) (c : ℝ≥0) (x : PartitionProfile) :
    g • c • x = c • g • x := by
  ext : 2
  exact (Setoid.comap_iInf ..).trans (iInf_congr fun _ => Setoid.comap_iInf ..)

/-- In the coordinates `(g, ξ)`, dilation by `c` keeps `g` and multiplies `ξ` by `c`. -/
theorem nnreal_smul_smul_ofCoeffs (c : ℝ≥0) (g : LocalPerm) (ξ) :
    c • g • ofCoeffs ξ = g • ofCoeffs (c • ξ) := by
  rw [ofCoeffs_smul, localPerm_nnreal_smul_comm]

instance : MulActionWithZero ℝ≥0 PartitionProfile where
  one_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, one_smul]
  mul_smul _ _ x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    simp only [nnreal_smul_smul_ofCoeffs, mul_smul]
  smul_zero c := (ofCoeffs_smul c 0).symm.trans (congrArg _ (smul_zero c))
  zero_smul x := by
    obtain ⟨g, ξ, rfl⟩ := x.exists_eq
    rw [nnreal_smul_smul_ofCoeffs, zero_smul, ofCoeffs_zero, PartitionProfile.smul_zero]

end PartitionProfile

end Discrete
