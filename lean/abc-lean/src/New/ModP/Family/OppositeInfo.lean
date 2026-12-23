import New.ModP.Family.Info

/-!
# Opposite information points

A CAT(0) cone has no negatives, and an inner product `⟪z, ·⟫` is only superadditive for `∔`. This
file constructs a substitute for `-𝓘(Z)`; with it `New.ModP.Family.Basic` shows that the mass, the
inner product with `𝓘(Z)`, is additive (`inner_coneAdd_one`). `X` is an entropy cone
(`EntropyCone`), `𝓘(Z) = info X Z` is the information point of a variable `Z`, and `F(I)`, `F⁻(I)`
are the points of the coefficients `1`, `-1` on a finite set `I` of sites.

Points `n`, `n'` are *opposite* if `n ∔ n' = 0`, and such points *split* `y` if
`⟪y, n⟫ + ⟪y, n'⟫ = 0`, as `v` and `-v` do in a Hilbert space.
The first does not imply the second: of three rays glued at the
origin, unit points on two rays are opposite, and both have the product `-1` with the unit point on
the third. Main result: for uniform `Z` the point `𝓘⁻(Z) = oppositeInfo X Z`, some `F⁻(I)` moved by
a local permutation, is opposite to `𝓘(Z)` (`Uniform.isOpposite_oppositeInfo`) and with it splits
every centered point `y` on `Z` (`Uniform.splits_oppositeInfo`). Then `⟪y, 𝓘(Z)⟫` and its negative
`⟪y, 𝓘⁻(Z)⟫` are both superadditive in `y`, hence additive. The axiom
`EntropyCone.centered_subset_closure` gives `-⟪y, 𝓘(A)⟫ ≤ ⟪y, 𝓘⁻(Z)⟫` for centered `y` on any local
variable `A` (`DependsOnVar.neg_inner_info_le`), and splitting is the case `A = Z`.
-/

open Function Discrete CatZeroCone ModP
open scoped NNReal RealInnerProductSpace

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {y : X}
  [IsCentered y] {α β : Type} {Z : SampleSpace → α} {A : SampleSpace → β}

namespace ModP

/-! ### Blocks of sites -/

-- The point `F⁻(I)` of the coefficients `-1` on `I` and `0` elsewhere.
local notation "F⁻" I:max => EntropyCone.point X (PartitionProfile.block (-1) I)

/-- For disjoint sets of sites, `F⁻(I) = F(J) ∔ F⁻(J ∪ I)`. On the coefficients this is the identity
`-1_I = 1_J - 1_(J ∪ I)`. -/
theorem block_neg_eq_coneAdd {I J} (disjoint : Disjoint J I) :
    F⁻ I = info X (pattern J) ∔ F⁻ (J ∪ I) := by
  rw [info_pattern, ← EntropyCone.point_add]
  exact congrArg (EntropyCone.point X <| .ofCoeffs ·)
    (by ext; grind [Finsupp.add_apply, Finsupp.indicator_apply, Finset.disjoint_left])

/-- `F(I) ∔ F⁻(I) = 0`, where `F(I)` is the information point of the pattern on `I`: the two points
have opposite coefficients. -/
theorem isOpposite_block (I) : IsOpposite (info X (pattern I)) (F⁻ I) := by
  rw [info_pattern, PartitionProfile.block_neg]
  exact isOpposite_map_neg (EntropyCone.point X <| .ofCoeffs ·) EntropyCone.point_add _

/-- A lower bound for products with `F⁻(I)`, the substitute for `-F(I)`. Let the centered point `y`
depend only on a local variable `Z` with the information point `𝓘(Z)`. Then
`-⟪y, 𝓘(Z)⟫ ≤ ⟪y, F⁻(I)⟫` for every finite set `I` of sites: `y` sees no more of `F(I)` than of
`𝓘(Z)`. -/
theorem DependsOnVar.neg_inner_info_le_inner_block (hy : DependsOnVar y Z) (hZ : DependsOnFinite Z)
    (I) :
    -⟪y, info X Z⟫ ≤ ⟪y, F⁻ I⟫ := by
  -- The condition `-⟪t, F⁻(I)⟫ ≤ ⟪y, 𝓘(Z)⟫ + d(t, y) ‖F(I)‖` on `t` is closed, and is the claim at
  -- `t = y`. As `y` is centered, it is a limit of points `t` that are split by the pairs `F(L)`,
  -- `F⁻(L)` of all large sets `L`, so it suffices to treat such `t`.
  let f (K) := info X (pattern K)
  suffices y ∈ {t | -⟪t, F⁻ I⟫ ≤ ⟪y, info X Z⟫ + dist t y * ‖f I‖} by
    simpa [neg_le] using this
  refine closure_minimal (fun t large_split => ?_) (isClosed_le (by fun_prop) (by fun_prop))
    (EntropyCone.centered_subset_closure IsCentered.mem)
  -- Take such a set `L = J ∪ I` that contains `I` and determines `Z`.
  obtain ⟨L, le, known, split⟩ :
      ∃ L, I ⊆ L ∧ Z.FactorsThrough (pattern L) ∧ Splits (f L) (F⁻ L) t := by
    simpa only [f, info_pattern] using
      ((Filter.eventually_ge_atTop I).and (hZ.eventually_factorsThrough.and large_split)).exists
  obtain ⟨J, disjoint, rfl⟩ : ∃ J, Disjoint J I ∧ J ∪ I = L :=
    ⟨_, Finset.sdiff_disjoint, Finset.sdiff_union_of_subset le⟩
  have distance : dist (f (J ∪ I)) (f J) = ‖f I‖ := by
    simp only [f, info_pattern, block_union disjoint, dist_comm (_ ∔ _), dist_self_coneAdd]
  have superadditive : ⟪t, f J⟫ + ⟪t, F⁻ (J ∪ I)⟫ ≤ ⟪t, F⁻ I⟫ := by
    grw [block_neg_eq_coneAdd disjoint, inner_add_inner_le]
  -- As `J ∪ I` determines `Z`, the projection of `F(J ∪ I)` given `Z` is `𝓘(Z)`.
  have project : ⟪y, f (J ∪ I)⟫ ≤ ⟪y, info X Z⟫ := by
    grw [inner_comm, hy.inner_le_inner_condProj, info_eq_condProj known, ← info_pattern, inner_comm]
  -- The splitting gives `⟪t, F⁻(J ∪ I)⟫ = -⟪t, F(J ∪ I)⟫`.
  calc -⟪t, F⁻ I⟫ ≤ ⟪t, f (J ∪ I)⟫ - ⟪t, f J⟫ := by
        linarith [split.inner_eq_neg (isOpposite_block _)]
    -- Reshetnyak's inequality replaces `t` by `y`.
    _ ≤ ⟪y, f (J ∪ I)⟫ - ⟪y, f J⟫ + dist t y * ‖f I‖ := by
        linarith [distance ▸ inner_sub_sub_add_le_dist_mul_dist t y _ (f J)]
    -- Project, and drop `⟪y, F(J)⟫ ≥ 0`.
    _ ≤ _ := by grw [project, ← inner_info_nonneg (uniform_pattern J) hy hZ, sub_zero]

/-- A centered point on the sites `J` off `I` has a product `≥ 0` with `F⁻(I) = F(J) ∔ F⁻(J ∪ I)`;
in a Hilbert space it would be orthogonal to `-F(I)`. -/
theorem DependsOnVar.inner_block_nonneg {I J} (hy : DependsOnVar y (pattern J))
    (disjoint : Disjoint J I) : 0 ≤ ⟪y, F⁻ I⟫ := by
  grw [block_neg_eq_coneAdd disjoint, ← inner_add_inner_le,
    ← hy.neg_inner_info_le_inner_block (dependsOnFinite_pattern J), add_neg_cancel]

/-! ### Uniform variables -/

variable (X Z) in
/-- The *opposite information point* `𝓘⁻(Z)` of a uniform variable `Z`, a substitute for `-𝓘(Z)`.
Choose a local permutation `g` and a finite set `I` of sites such that `Z` and the image under `g`
of the pattern on `I` determine each other (equal `Setoid.ker`). Then `𝓘(Z) = g • F(I)`, and
`𝓘⁻(Z)` is `g • F⁻(I)`. The choice is the same in all cones `X`. If no such pair exists (one does
for uniform `Z`), `g` and `I` are arbitrary.

Unlike `𝓘(Z)` the point varies with the choice, and it need not depend only on `Z`. Let `A`, `B` be
the bits at two sites `a`, `b`. For `Z = A` one choice gives `F⁻({a}) = 𝓘(B) ∔ F⁻({a, b})`, and the
permutation `(A, B) ↦ (A, A + B)`, which fixes `A`, gives `𝓘(A + B) ∔ F⁻({a, b})`. -/
noncomputable def oppositeInfo : X :=
  let (g, I) : LocalPerm × Finset Site :=
    Classical.epsilon fun (g, I) => Setoid.ker Z = Setoid.ker (g • pattern I)
  EntropyCone.point X (g • .block (-1) I)

instance : IsCentered (oppositeInfo X Z) := ⟨EntropyCone.point_mem_centered _⟩

variable (Z) in
/-- The lower bound moves with the permutation: `-⟪y, 𝓘(A)⟫ ≤ ⟪y, 𝓘⁻(Z)⟫` for centered `y` on a
local variable `A`, which need have no relation to `Z`. -/
theorem DependsOnVar.neg_inner_info_le (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    -⟪y, info X A⟫ ≤ ⟪y, oppositeInfo X Z⟫ := by
  obtain ⟨g, I, eq⟩ : ∃ (g : LocalPerm) (I : _), g • F⁻ I = oppositeInfo X Z :=
    ⟨_, _, EntropyCone.smul_point ..⟩
  -- Apply the bound for `F⁻(I)` to `g⁻¹ • y` on `g⁻¹ • A`; the isometry `g` carries it back.
  have moved : -⟪g⁻¹ • y, info X (g⁻¹ • A)⟫ ≤ ⟪g⁻¹ • y, F⁻ I⟫ :=
    (hy.smul _).neg_inner_info_le_inner_block (hA.smul _) I
  rwa [← smul_info _ hA, inner_group_smul, ← inner_group_smul g _ (F⁻ I), smul_inv_smul,
    eq] at moved

/-- For centered `y` on a local variable `A`, `0 ≤ ⟪y, 𝓘(A) ∔ 𝓘⁻(Z)⟫`, by the lower bound and
superadditivity. If `Z = (Z', A)` is a uniform pair, `𝓘(A) ∔ 𝓘⁻(Z)` stands for `-𝓘(Z')`, which in a
Hilbert space would be orthogonal to `y`. `New.Lift` and `New.Zeta` use this in place of the
orthogonality. -/
theorem DependsOnVar.inner_info_coneAdd_nonneg (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    0 ≤ ⟪y, info X A ∔ oppositeInfo X Z⟫ := by
  grw [← inner_add_inner_le, ← hy.neg_inner_info_le Z hA, add_neg_cancel]

end ModP

namespace Discrete.Uniform

/-- For uniform `Z`, `𝓘(Z) ∔ 𝓘⁻(Z) = 0`. -/
theorem isOpposite_oppositeInfo (hZ : Uniform Z) : IsOpposite (info X Z) (oppositeInfo X Z) := by
  -- Let `g`, `I` be the chosen pair, so that `𝓘⁻(Z) = g • F⁻(I)`. As `Z` is uniform, a pair with
  -- the property exists, so the chosen one has it.
  unfold oppositeInfo
  split
  rename_i g I chosen
  have reads : Setoid.ker Z = .ker (g • pattern I) :=
    (chosen ▸ Classical.epsilon_spec (Prod.exists'.2 hZ.exists_ker_eq_ker_smul) :)
  -- Then `𝓘(Z) ∔ 𝓘⁻(Z) = g • F(I) ∔ g • F⁻(I) = g • (F(I) ∔ F⁻(I)) = g • 0`.
  rw [IsOpposite, info_congr reads, ← smul_info g (dependsOnFinite_pattern I),
    ← EntropyCone.smul_point, ← group_smul_coneAdd, isOpposite_block, group_smul_zero]

/-- A centered point `y` on a local variable `A` sees no more of `𝓘(Z)`, for uniform `Z`, than of
`𝓘(A)`, as `⟪y, 𝓘(Z)⟫ ≤ -⟪y, 𝓘⁻(Z)⟫ ≤ ⟪y, 𝓘(A)⟫`. -/
theorem inner_info_le (hZ : Uniform Z) (hy : DependsOnVar y A) (hA : DependsOnFinite A) :
    ⟪y, info X Z⟫ ≤ ⟪y, info X A⟫ := by
  linarith [hZ.isOpposite_oppositeInfo.inner_add_inner_nonpos y, hy.neg_inner_info_le Z hA]

/-- **The opposite pair of a uniform `Z` splits every centered point on `Z`**:
`⟪y, 𝓘(Z)⟫ + ⟪y, 𝓘⁻(Z)⟫ = 0`. The sum is `≤ 0` for an opposite pair, and `≥ 0` by the lower bound
for `A = Z`. -/
theorem splits_oppositeInfo (hZ : Uniform Z) (hy : DependsOnVar y Z) :
    Splits (info X Z) (oppositeInfo X Z) y :=
  hZ.isOpposite_oppositeInfo.splits_of_nonneg
    (neg_le_iff_add_nonneg'.1 (hy.neg_inner_info_le Z hZ.dependsOnFinite))

/-- On the centered points on a uniform `Z`, adding `θ 𝓘⁻(Z)` undoes adding `θ 𝓘(Z)`. -/
theorem coneAdd_smul_info_coneAdd_smul_oppositeInfo (hZ : Uniform Z) (hy : DependsOnVar y Z)
    (θ : ℝ≥0) : y ∔ θ • info X Z ∔ θ • oppositeInfo X Z = y :=
  ((hZ.splits_oppositeInfo hy).smul_pair θ θ).coneAdd_coneAdd_eq_self
    (hZ.isOpposite_oppositeInfo.smul θ)

end Discrete.Uniform

