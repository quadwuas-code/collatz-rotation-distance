import New.WittVanishing.DigitHeight.DigitUniformTuple

/-!
# Reduction with noise to the uniform model

This file carries heights from the number field `F` to filtrations modulo primes, for the Liouville
inequality in step 8 (reading order and glossary in `Main`). The problem: heights are known for
digit points of small random integers `G`, which are far from uniform modulo `p ^ k`, while jet
duality needs filtrations `x E` by the digits of uniform residues `E`. Here `(k, p)` is a stage,
written `k.1`, `k.2.p` in the code, and limits run along an ultrafilter. The remedy is noise: for
`B` uniform and independent of `G`, the sum `B + G` is uniform, the *uniform model*. Let `b` be the
filtration with the large weight `U` (`HeightScales.U`) on the `n` low digits of `B`. Given `B`, the
tuples `G` and `B + G` determine each other. For digit-uniform `G` the reduction `τ` of the digit
point of `G` has `b ∔ τ = b ∔ x (B + G)` in the limit.
Projecting this sum to the functions of `B + G` gives `x (B + G)`, and projecting it to the
functions of the sites that `G` reads gives `τ`.

A point `T` over `F` *reduces with noise* to a family `E` modulo primes, and stands for it, if these
two maps (add `b`, then project) exchange the reduction of `T` and the limit of `E`
(`ReducesWithNoise`). Main results: digit points for weights at most those of `b` do so
(`reducesWithNoise_point`), and as neither map increases distances, the relation keeps distances
(`tendsto_dist`), joins, meets, inclusions and relative means. Used by `OneDigit`
and, above all, `ModPrimes`.
-/

open NumberField Discrete CatZeroCone MetricLattice CompleteMetricLattice
  RealFiltration ModP Filter Topology CatZeroCone.Ultralimit ParabolicBundle IsSortingLattice
open scoped NNReal RealInnerProductSpace

variable {F σ : Type} [Field F] [NumberField F] [Fintype σ]

local notation "𝒰" => FiltrationCone.stageUltrafilter F

namespace FiltrationCone

-- In this section `A` is a filtration cone, `ξ`, `η` are limits over the stages of filtrations
-- modulo primes, and the `Z k` are random variables, one for each stage.
variable {A : FiltrationCone F} {β : Stage F → Type} {Z : ∀ k, SampleSpace → β k}
  {ξ η : A.LimitFiltrationModP}

/-- Reduction at a generic prime keeps inclusions. -/
theorem monotone_reduce : Monotone A.reduce :=
  monotone_of_represents (represents_reduce ·) fun _ _ le k => map_mono _ (le k.1)

/-- The map `projBesideNoise Z η` adds `η` and projects at each stage to the functions of `Z`. It
keeps inclusions. -/
theorem monotone_projBesideNoise : Monotone (projBesideNoise Z η) :=
  monotone_of_represents (represents_projBesideNoise η.represents_out ·)
    fun _ _ le k => monotone_condProj (fun _ => map_mono _) _ (coneAdd_mono le_rfl (le k))

/-- Adding a point and projecting commutes with adding a constant, a shift of all jumps. -/
theorem projBesideNoise_coneAdd_const {c : ℝ} {γ} (constant : Represents (fun _ => const c) γ) :
    projBesideNoise Z η (ξ ∔ γ) = projBesideNoise Z η ξ ∔ γ := by
  -- At each stage the shift commutes with the sum and with the projection.
  have out := ξ.represents_out
  refine (represents_projBesideNoise η.represents_out (out.coneAdd constant)).unique
    ((represents_projBesideNoise η.represents_out out).coneAdd constant) fun k => ?_
  rw [coneAdd_const, coneAdd_const, ← condProj_shift]
  exact congrArg _ (coneAdd_shift ..)

end FiltrationCone

namespace DigitHeight.HeightScales

open DigitWeight FiltrationCone

variable {n : ℕ} {S : HeightScales F n}

namespace DigitUniformTuple

variable (G : S.DigitUniformTuple σ) {E E' : S.FiltrationsModP} {T T' : S.toFiltrationCone}

/-- A chosen noise `B` for the tuple `G`: uniform tuples of residues, independent of a pattern that
determines `G`. The digit filtrations of the uniform model `B + G` (`Noise.uniformModel`) stand in
for the digit points of `G` (`reducesWithNoise_point`). -/
noncomputable def noise : Noise G := G.dependsOnFinite.nonempty_noise.some

-- The weights for the digits of the noise: `U` on the `n` low digits of each entry.
-- Their digit filtration `b` at `B` absorbs `B`, so that beside `b` the digits of `B + G`
-- tell no more than those of `G`.
local notation "𝐛" => fun _ => ((HeightScales.U S : ℝ≥0) • low n n : DigitWeight n)

variable (E T) in
/-- The limit `T` of filtrations over `F` stands for the family `E` of filtrations modulo primes; we
say that `T` *reduces with noise* to `E`. It lets heights, which exist over `F` only, be assigned to
`E`. Let `B` be uniform residues independent of `G`, and `b` the filtration with the large weight
`U • low n n` on their digits. One map adds `b` and projects to the functions of `B + G`, where `E`
lives, and another adds `b` and projects to the sites that `G` reads, where `T` lives
(`projBesideNoise`). The first map takes the reduction `S.reduce T` of `T` modulo the primes of
the stages to the ultralimit of `E`, and the second takes it back (`ExchangedByNoise`).
Example: `G` uniform in `[0, 3 ^ n)`, `T`
its digit point and `E` the filtrations by the same weights on the digits of `B + G`
(`reducesWithNoise_point`). -/
abbrev ReducesWithNoise : Prop := S.ExchangedByNoise (𝐛 ·) G.noise E (S.reduce T)

/-- **Digit points reduce with noise to digit filtrations.** Let `g` be a linear map over `𝓞 F` on
tuples whose determinant is not zero (`det`), and let `A` be weights of size at most `U` on the
base-`p` digits, that is, below the weights `𝐛` of the noise. They define a filtration for every
uniform tuple of residues (`digitFiltrationModP`). The digit point of the integers `g G` (`point`)
reduces with noise to these filtrations for the residues `g (B + G)`. -/
theorem reducesWithNoise_point {g det A} (le : A ≤ 𝐛) :
    G.ReducesWithNoise
      (fun k => S.digitFiltrationModP k (A ·) (k.linearMap g ∘ G.noise.uniformModel k))
      ((G.map g det).point A) := by
  -- The point reduces to the limit digit filtration at `g G`, and `g` is onto on the residues at
  -- almost all stages. So we may descend from `g (B + G)` to `g G`.
  have reduces : S.reduce ((G.map g det).point A) = S.limitDigitFiltration (A ·) (g ∘ G) :=
    ((G.map g det).hasFullNorm_weight A).reduce_digitPoint
  rw [ReducesWithNoise, reduces]
  -- The tuple `G` has full norm for the weights of the noise, which are at least the `A i`.
  exact (G.hasFullNorm_weight 𝐛).exchangedByNoise_limitDigitFiltration _
    (eventually_surjective_linearMap det) fun i _ _ => le i

namespace ReducesWithNoise

variable {G}

theorem zero : G.ReducesWithNoise 0 0 := by
  rw [ReducesWithNoise, S.isConeEmbedding_reduce.map_zero]
  exact (G.hasFullNorm_weight 𝐛).exchangedByNoise_zero _

variable (h : G.ReducesWithNoise E T)
include h

theorem congr (agree : ∀ᶠ k in 𝒰, E k = E' k) : G.ReducesWithNoise E' T :=
  ⟨h.forth.congr agree, h.back⟩

/-- If `T` reduces with noise to `E`, then `T` with all jumps shifted by `c` reduces with noise to
the shifted filtrations `E k`. -/
theorem shift (c : ℝ) : G.ReducesWithNoise (fun k => (E k).shift c) (T.shift c) := by
  -- To translate is to add the constant `γ`, which commutes with both maps.
  let γ := S.reduce (ofConst _ (const c))
  have constant : Represents (fun _ => const c) γ :=
    (represents_reduce (.const _)).congr (by simp [RealFiltration.map_const])
  have reduces : S.reduce (T.shift c) = S.reduce T ∔ γ :=
    S.isConeEmbedding_reduce.map_coneAdd ..
  exact {
    -- The `E k` represent the image `ξ` of `S.reduce T`, so the `E k ∔ const c` represent `ξ ∔ γ`.
    forth := by
      simpa only [reduces, projBesideNoise_coneAdd_const constant, coneAdd_const]
        using h.forth.coneAdd constant
    -- Both maps pass `γ`, and the second returns `ξ` to `S.reduce T`.
    back := by simp only [reduces, projBesideNoise_coneAdd_const constant, h.back] }

omit h in
theorem const (c : ℝ) : G.ReducesWithNoise (fun _ => const c) (ofConst _ (const c)) := by
  simpa [Ultralimit.shift] using! zero.shift c

variable (h' : G.ReducesWithNoise E' T')
include h'

/-- **Reduction with noise keeps distances.** If `T`, `T'` reduce with noise to `E`, `E'`, the
distance of `E k` and `E' k` tends to the distance of `T` and `T'`. In particular `E` determines
`T`. -/
theorem tendsto_dist : Tendsto (fun k => dist (E k) (E' k)) 𝒰 (𝓝 (dist T T')) :=
  S.isConeEmbedding_reduce.isometry.dist_eq T T' ▸ ExchangedByNoise.tendsto_dist h h'

/-- The inner product of `E k` and `E' k` tends to that of `T` and `T'`. -/
theorem tendsto_inner : Tendsto (fun k => ⟪E k, E' k⟫) 𝒰 (𝓝 ⟪T, T'⟫) := by
  simpa only [S.isConeEmbedding_reduce.map_inner] using
    ExchangedByNoise.tendsto_inner h h' ((G.hasFullNorm_weight 𝐛).exchangedByNoise_zero _)

/-- If `T`, `T'` reduce with noise to `E`, `E'`, then `T ⊔ T'` does so to the joins `E k ⊔ E' k` and
`T ⊓ T'` to the meets `E k ⊓ E' k`. -/
theorem sup_and_inf :
    G.ReducesWithNoise (E ⊔ E') (T ⊔ T') ∧ G.ReducesWithNoise (E ⊓ E') (T ⊓ T') := by
  -- A monotone map that does not increase distances, and keeps that of two points, commutes with
  -- their join and meet. This applies to reduction, an isometry,
  have isometry := S.isConeEmbedding_reduce.isometry.dist_eq
  have reduce : S.reduce (T ⊔ T') = S.reduce T ⊔ S.reduce T' ∧
      S.reduce (T ⊓ T') = S.reduce T ⊓ S.reduce T' :=
    map_sup_and_inf monotone_reduce (isometry · · |>.le) (isometry T T').ge
  -- to the first map, which keeps the distance of the reductions, and to the second map, which
  -- takes their images back to them.
  have ⟨forth_sup, forth_inf⟩ := map_sup_and_inf monotone_projBesideNoise
    (fun _ _ => S.dist_projBesideNoise_le) (h.dist_eq h').ge
  have ⟨back_sup, back_inf⟩ := map_sup_and_inf monotone_projBesideNoise
    (fun _ _ => S.dist_projBesideNoise_le)
    ((h.dist_eq h').trans_le (congrArg₂ dist h.back h'.back).ge)
  rw [ReducesWithNoise, ReducesWithNoise, reduce.1, reduce.2]
  constructor
  · exact { forth := forth_sup ▸ h.forth.sup h'.forth
            back := by rw [forth_sup, back_sup, h.back, h'.back] }
  · exact { forth := forth_inf ▸ h.forth.inf h'.forth
            back := by rw [forth_inf, back_inf, h.back, h'.back] }

theorem sup : G.ReducesWithNoise (E ⊔ E') (T ⊔ T') := (h.sup_and_inf h').1

theorem inf : G.ReducesWithNoise (E ⊓ E') (T ⊓ T') := (h.sup_and_inf h').2

/-- Inclusions pass from the families to the points: both `T ⊓ T'` and `T` reduce with noise to
`E`. -/
theorem le (le : E ≤ E') : T ≤ T' := by
  have meet : G.ReducesWithNoise E (T ⊓ T') := inf_of_le_left le ▸ h.inf h'
  simpa [eq_comm (a := (0 : ℝ))] using meet.tendsto_dist h

/-- Relative means are kept, since a mean is the inner product with the constant `1`. -/
theorem tendsto_relVal : Tendsto (fun k => relVal (E k) (E' k)) 𝒰 (𝓝 (relVal T T')) := by
  simpa only [inner_const_right, one_mul] using!
    (h.tendsto_inner (const 1)).sub ((h.inf h').tendsto_inner (const 1))

end ReducesWithNoise

end DigitUniformTuple

end DigitHeight.HeightScales
