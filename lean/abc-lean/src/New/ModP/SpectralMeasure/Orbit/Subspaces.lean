import New.ModP.SpectralMeasure.Orbit.Characters
import New.ModP.SpectralMeasure.Orbit.Splitting

/-!
# Orbit maps on subspaces

This file carries the orbit maps of `Orbit.Splitting` (which has the plan of the folder) from single
filtrations to the characters of `R = ℤ / p ^ n`, where `Orbit.Scalars` identifies those for
degrees divisible by `p ^ n`, for a suitable profile `δ`, with
Teichmüller scalars (step 5 of the overview). Degrees `w : σ → ℕ` grade a uniform tuple in `R ^ σ`
by the weight `a s = w s δ` on all digits of the coordinate `s` (`splitting`). The orbit map `N_t`,
`t ∈ Kˣ`, on the subspaces `x` of `𝒳 ^ σ` (`orbitMap`) imitates the image under `diag(t ^ w s)`; for
`w = (0, 1)` it is meant to take the line of slope `c` to that of slope `t c`.

For any bound `ϱ ≥ a`, the family `N_t x ∔ ϱ 𝓘` is the fibre at `t` of the Harder–Narasimhan
filtration on `ℙ¹` for the weights `ζ(ϱ - a), x, ζ(a)` at `0, 1, ∞` (`family_orbitMap_coneAdd`). As
such fibres add masses and are monotone, the `N_t` keep dimensions (`val_orbitMap`) and are monotone
along graded matrices (`mem_hom_orbitMap`). They compose like a torus where `N_1 x = x`
(`HasOrbit.orbitMap_orbitMap`). This can fail, as there need not be a subbundle of small enough
degree through all three weights (an example is at `Splitting.HasOrbit`).

## Glossary

* *Family* `y` on `R ^ σ` (`CenteredFamily`): a filtration `y(E)` of the Gaussian model `W` for each
  uniform random `E ∈ R ^ σ`. The family `𝓘` records all of `E` with the weight `1`; `∔` adds
  weights. A filtration or family placed at a point of `ℙ¹` is called a (parabolic) weight too.
* *Order* (`CenteredFamily.LeAlong`): `y ≤_φ z` if `y(E + φ D) ∔ z(D) = y(E) ∔ z(D)` for independent
  `E, D`, and `y ≤ z` if `φ = id`.
* *Mass* of a family `y`: the inner product `⟪y, 𝓘⟫`.
* *Self-absorbing family* (`CenteredFamily.IsSelfAbsorbing`): `x ≤ x` and `x ≤ θ 𝓘` for some `θ`,
  such as `E ↦ 𝓘(ψ E)` for an onto homomorphism `ψ`.
* *Profile* (`Profile`): a bounded measurable function `δ ≥ 0` of the spectral parameter `μ`, used
  as the weight of a digit. The *degrees* are natural numbers `w s`, one for each coordinate.
* *Splitting* (`RealFiltration.Splitting`): the filtrations `up`, `down` of a grading by the degree
  and by minus the degree. It *splits* `y` if `⟪y, up⟫ + ⟪y, down⟫ = 0` (`Splits`), that is, if the
  steps of `y` are graded: in `K²` with the degrees `0, 1` it splits the two axes and no other line.
  Two splittings *commute* if one splits both filtrations of the other.
* *Module of characters* `𝒳` below a profile `δ` (`characters`): an `R`-module. A *subspace*
  `x : Sub σ` is a submodule of `𝒳 ^ σ` that belongs to a self-absorbing family `x.family` on
  `R ^ σ` below the weight `δ` on all digits; its dimension is the mass. A matrix `M` maps `x` into
  `z` (`M ∈ x.hom z`) iff `x.family ≤ z.family` along `d ↦ d M`.
* *Translate*: `y` is the translate of `x` by `t` if `N_t x = y` and `N_{1 / t} y = x`
  (`IsTranslate`); `x` *has an orbit* if `N_1 x = x` (`HasOrbit`).
* *Graded matrix* (`Matrix.IsGraded`): it joins only coordinates of equal degree.
* *Line* (`line`): the subspace `{(u, c u)}`, with the weight `δ` on all digits of `E 0 + c E 1`.
-/

open Function Set Discrete CatZeroCone ParabolicBundle RealFiltration MeasureTheory
open scoped NNReal RealInnerProductSpace

namespace Matrix

variable {R σ τ α : Type} [CommRing R] {w : σ → α} {v : τ → α}

/-- Give the rows of `M` the degrees `w i` and the columns the degrees `v k`. The matrix is graded
if an entry vanishes unless its row and its column have the same degree: it is the matrix of a map
of degree zero between graded free modules. -/
def IsGraded (M : Matrix σ τ R) (w : σ → α) (v : τ → α) : Prop := ∀ i k, M i k ≠ 0 → w i = v k

/-- The matrix of `x ↦ x ∘ f` is graded if each row `i` has the degree of the column `f i`. -/
theorem isGraded_selectionMatrix (f : σ → τ) (eq : ∀ i, w i = v (f i)) :
    (selectionMatrix R f).IsGraded w v := by
  simp +contextual [IsGraded, selectionMatrix, eq]

end Matrix

noncomputable section

namespace ModP

open CenteredFamily

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {ϱ : ℝ≥0}
  {s t : 𝔽̄_[p]ˣ}

-- The fibre at `t` of the Harder–Narasimhan filtration for three weights at `0, 1, ∞`.
local notation "fibre" x:max =>
  LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty 𝔽̄_[p]) x) (t : 𝔽̄_[p])

/-! ### Weights on the coordinates -/

namespace SpectralMeasure

open DigitProfile Matrix IsSelfAbsorbing ValuedModule MetricLattice

variable {𝔥 : ℝ≥0} {S : SpectralMeasure W 𝔥} {n : ℕ} {σ τ : Type}
  {a : σ → Profile} {b : τ → Profile}

variable [Fintype σ] [Fintype τ] {M : Matrix τ σ (ZMod (p ^ n))}
  {E : SampleSpace → σ → ZMod (p ^ n)}

-- The digit filtrations with the weight `a s` or `ϱ - a s` on all digits of the coordinate `s`.
local notation "ζ" a:max => S.piFiltration n (onAllDigits ∘ a)
local notation "ζᶜ" ϱ:max a:max => ζ fun s => ϱ • 1 - a s

/-- The weights `a` and `ϱ - a` add up to `ϱ 𝓘`. -/
theorem piFiltration_coneAdd_sub (le : ∀ s μ, a s μ ≤ ϱ) : ζ a ∔ ζᶜ ϱ a = ϱ • 1 := by
  have weights : onAllDigits ∘ a + onAllDigits ∘ (ϱ • 1 - a ·) = ϱ • 1 := by
    ext
    simp [le]
  rw [← piFiltration_add, weights, piFiltration_smul, piFiltration_one_eq]

/-- If `M` joins a column `i` only to rows `j` of no smaller weight, then `ζ(a)` lies below `ζ(b)`
along `v ↦ v M`. -/
theorem piFiltration_onAllDigits_leAlong (le : ∀ j i, M j i ≠ 0 → a i ≤ b j) :
    (ζ a).LeAlong M.vecMulLinear (ζ b) := by
  classical
  exact piFiltration_leAlong _ fun i j ne _ => le j i (by simpa using ne)

variable {δ : Profile} {w w' : σ → ℕ} {v : τ → ℕ}

-- The filtrations with the weights `w s δ` and `ϱ - w s δ`, for degrees `w s ∈ ℕ` and a profile
-- `δ`.
local notation "u" w:max => ζ (w · • δ)
local notation "uᶜ" ϱ:max w:max => ζᶜ ϱ (w · • δ)

/-! ### The grading of a uniform tuple

This section is bookkeeping, and after `splitting` it may be skipped. A grading needs the weights
`a` and `-a`, but digit filtrations have weights `≥ 0`; so `-a` is written as `(ϱ - a) - ϱ` for a
bound `ϱ` (`bounded.choose`). In the notation, the filtrations of `E` have these weights on all
digits of the coordinate `s`: `u w` has `w s δ`, `uᶜ ϱ w` has `ϱ - w s δ`, and `o` has `-1`. Here
`N w` is the splitting itself; from the next section on it is its orbit map.
-/

section Splitting

variable (hE : Uniform E)

-- The filtration `o = 𝓘⁻(E)` is opposite to `𝓘(E)`, the weight `1` on all of `E`.
local notation "o" => oppositeInfo W.M.Filtration E

include hE in
/-- The opposite filtrations `ϱ 𝓘(E)` and `ϱ o` split all values of families at `E`. -/
theorem splits_apply (x : CenteredFamily W.M.Filtration _) : Splits (ϱ • info _ E) (ϱ • o) (x E) :=
  (hE.splits_oppositeInfo (x.dependsOnVar hE)).smul_pair ϱ ϱ

include hE in
/-- The filtrations `ζ(a)(E)` and `ζ(ϱ - a)(E) ∔ ϱ o` have the sum `ϱ 𝓘(E) ∔ ϱ o = 0`. -/
theorem isOpposite_piFiltration (le : ∀ s μ, a s μ ≤ ϱ) :
    IsOpposite ((ζ a) E) ((ζᶜ ϱ a) E ∔ ϱ • o) :=
  (splits_apply hE _).isOpposite_coneAdd (hE.isOpposite_oppositeInfo.smul ϱ) (splits_apply hE _)
    (by simpa [hE] using congr($(piFiltration_coneAdd_sub le) E))

variable (S δ w) in
/-- The grading of a uniform random tuple `E` of residues modulo `p ^ n` that gives the degree
`a s = w s δ` to all base-`p` digits of the coordinate `s`. Like any grading it is recorded by two
opposite filtrations of `W`, by rising and by falling degree. The upper one is the filtration
`ζ(a)(E)` that `S` attaches to the weights `a`. The lower one should have the weights `-a`, but `S`
takes only weights `≥ 0`. So we take the weights `ϱ - a` for a bound `ϱ`, and subtract `ϱ` by adding
`ϱ o`, where `o` is opposite to the filtration with the weight `1` on all of `E`. The result does
not depend on `ϱ` (`splitting_down`). -/
def splitting : Splitting (W.M.Sub Unit) :=
  have bounded := Profile.exists_uniform_bound_of_finite (w · • δ)
  { up := (u w) E
    down := (uᶜ bounded.choose w) E ∔ bounded.choose • o
    isOpposite := isOpposite_piFiltration hE bounded.choose_spec }

-- In this section `N w` is the splitting for the degrees `w` at the variable `E`.
local notation "N" w:max => S.splitting δ w hE

variable (S n E) in
/-- The filtrations that give the digits of the tuple `E` weights of either sign. Let `ζ(A)(E)` have
the weights `A ≥ 0` (`piFiltration`), and let `o` be opposite to the weight `1` on all of `E`. Then
`ζ(A)(E) ∔ ϱ o` stands for the weights `A - ϱ`. Both filtrations of a `splitting` have this form. -/
def signedFiltrations : Set W.M.Filtration :=
  {x ∔ ϱ • o | (x ∈ range (S.piFiltration n · E)) (ϱ : ℝ≥0)}

include hE in
/-- The digit filtrations with signed weights form a flat set (`IsFlat`): it is closed under sums,
and the inner product is additive on it. -/
theorem isFlat_signedFiltrations : IsFlat (S.signedFiltrations n E) := by
  -- The opposite pair `o`, `𝓘(E)` splits all digit filtrations, so `⟪o, ·⟫` is additive on them.
  have splits (A) : Splits o (info _ E) (S.piFiltration n A E) :=
    (hE.splits_oppositeInfo (dependsOnVar _ hE)).symm
  refine (S.isFlat_range_piFiltration E).adjoin ?_
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact (splits A).of_isOpposite hE.isOpposite_oppositeInfo.symm (splits B)

theorem piFiltration_mem (A) : S.piFiltration n A E ∈ S.signedFiltrations n E :=
  ⟨_, ⟨A, rfl⟩, 0, by simp⟩

theorem down_mem : (N w).down ∈ S.signedFiltrations n E := ⟨_, ⟨_, rfl⟩, _, rfl⟩

/-- The splitting splits all digit filtrations with signed weights, as its two filtrations are among
them. -/
theorem splits_of_mem {z} (mem : z ∈ S.signedFiltrations n E) : (N w).Splits z :=
  (isFlat_signedFiltrations hE).additive mem (piFiltration_mem ..) (down_mem hE)

/-- The splitting splits all digit filtrations of `E`. -/
theorem splits_piFiltration (A) : (N w).Splits (S.piFiltration n A E) :=
  splits_of_mem hE (piFiltration_mem ..)

/-- The splittings for any two systems of degrees commute: one splits the lower filtration of the
other, as well as the upper one, which is a digit filtration. -/
theorem splits_down : (N w).Splits (N w').down := splits_of_mem hE (down_mem hE)

/-- The lower filtration does not depend on the bound for the weights: it is the only filtration
opposite to the upper one that the splitting splits. -/
theorem splitting_down (le : ∀ s μ, (w s • δ) μ ≤ ϱ) : (N w).down = (uᶜ ϱ w) E ∔ ϱ • o :=
  (splits_of_mem hE ⟨_, ⟨_, rfl⟩, ϱ, rfl⟩).eq_of_isOpposite (N w).isOpposite
    (isOpposite_piFiltration hE le)

/-- The upper filtration is additive in the degrees; the sum `∔` of filtrations adds their
weights. -/
theorem up_add : (N (w + w')).up = (N w).up ∔ (N w').up := by
  simp only [splitting, Pi.add_apply, add_smul, ← CenteredFamily.add_apply, ← piFiltration_add]
  rfl

/-- The lower filtration of the `splitting` `N w` is additive in the degrees `w`, as the upper one
is (`up_add`). -/
theorem down_add : (N (w + w')).down = (N w).down ∔ (N w').down := by
  -- The products of a lower filtration with the upper ones add, so those with the lower ones do.
  have additive (v) :
      ⟪(N v).down, (N (w + w')).down⟫ = ⟪(N v).down, (N w).down⟫ + ⟪(N v).down, (N w').down⟫ := by
    have upper : Splits (N w).up (N w').up (N v).down :=
      (isFlat_signedFiltrations hE).additive (down_mem hE) (piFiltration_mem ..)
        (piFiltration_mem ..)
    simp only [(splits_down hE).inner_eq_neg (Splitting.isOpposite _), up_add, upper, neg_add]
  apply eq_coneAdd_of_inner_eq_add <;> apply additive

/-- The splitting for the degrees `k w` is `k` times that for `w`. -/
theorem splitting_smul (k : ℕ) : N (k • w) = (k : ℝ≥0) • N w := by
  have up : (N (k • w)).up = (k : ℝ≥0) • (N w).up := by
    simp only [splitting, Pi.smul_apply, smul_assoc, ← nnreal_smul_apply, ← piFiltration_smul,
      Nat.cast_smul_eq_nsmul]
    rfl
  -- The multiple of the lower filtration is split and opposite to the upper one.
  have down : (N (k • w)).down = (k : ℝ≥0) • (N w).down :=
    ((splits_down ..).smul k).eq_of_isOpposite (N (k • w)).isOpposite
      (up ▸ (N w).isOpposite.smul k)
  exact Splitting.ext up down

/-- **The torus of a grading moves families.** A family `x` attaches a filtration `x E` to each
uniform random tuple `E` of residues; `𝓘` records all of `E`, and `∔` adds weights. Grade `E` by
weights `a = w δ ≤ ϱ`. As parabolic weights on `ℙ¹` place `x` at `1`, and the digit filtrations with
the weights `ϱ - a` and `a` at `0` and `∞`. If the fibre at `t` of the Harder–Narasimhan filtration
is `y ∔ ϱ 𝓘`, then `y E` is the image of `x E` under the orbit map at `t` (`Splitting.orbitMap`). -/
theorem apply_eq_orbitMap (le : ∀ s μ, (w s • δ) μ ≤ ϱ) {x y}
    (sum : y ∔ ϱ • 1 = fibre ![uᶜ ϱ w, x, u w]) : y E = (N w).orbitMap t (x E) := by
  -- Add `ϱ o` to both sides of `sum` at `E`. On the left it cancels `ϱ 𝓘(E)`; on the right it may
  -- be added to the weight at `0`, which becomes the lower filtration of the splitting.
  let Z := ![uᶜ ϱ w, x, u w]
  let z := ![(uᶜ ϱ w) E, x E, (u w) E]
  have value : (fibre Z) E = fibre z :=
    (fibre_hnFiltration_apply _ _ _ hE).trans (congrArg (fibre ·) (funext fun | 0 | 1 | 2 => rfl))
  -- The opposite pair `ϱ 𝓘(E)`, `ϱ o` splits the three weights.
  have cancel : ϱ • info _ E ∔ ϱ • o = 0 := hE.isOpposite_oppositeInfo.smul ϱ
  have splits : ∀ v, Splits (ϱ • info _ E) (ϱ • o) (z v) | 0 | 1 | 2 => splits_apply hE _
  calc _ = y E ∔ ϱ • info _ E ∔ ϱ • o :=
        (hE.coneAdd_smul_info_coneAdd_smul_oppositeInfo (y.dependsOnVar hE) ϱ).symm
    _ = (fibre Z) E ∔ ϱ • o := by simp [Z, ← sum, hE, -nsmul_eq_mul]
    _ = fibre ![(uᶜ ϱ w) E ∔ ϱ • o, x E, (u w) E] := by
        rw [value, fibre_hnFiltration_triple_coneAdd splits (by simp [cancel])]
    _ = fibre ![(N w).down, x E, (N w).up] := by rw [splitting_down hE le, splitting]

end Splitting

/-! ### Orbit maps on subspaces -/

variable (S t) in
/-- Let `a ≤ ϱ`. In the order of families, the Harder–Narasimhan fibre for the weights `ϱ - a`, `x`,
`a` at `0, 1, ∞` lies above that for `ϱ - a`, `0`, `a`, which is their sum `ϱ 𝓘`. So `ϱ 𝓘` can be
subtracted from it. -/
theorem exists_coneAdd_eq_fibre_hnFiltration (le : ∀ s μ, a s μ ≤ ϱ) (x) :
    ∃ y, y ∔ ϱ • 1 = fibre ![ζᶜ ϱ a, x, ζ a] := by
  have outer : fibre ![ζᶜ ϱ a, 0, ζ a] = ϱ • 1 := by
    simp [hnFiltration_triple_zero, coneAdd_comm, piFiltration_coneAdd_sub le]
  have above : fibre ![ζᶜ ϱ a, 0, ζ a] ≤ fibre ![ζᶜ ϱ a, x, ζ a] :=
    .fibre_hnFiltration _ _ fun
      | 0 | 2 => (S.isSelfAbsorbing_piFiltration _).le_self
      | 1 => .zero_left
  exact exists_coneAdd_smul_one_eq (outer ▸ above)

variable {x x' y y' : (S.characters n δ).Sub σ} {z z' : (S.characters n δ).Sub τ}

variable (t w x) in
/-- The orbit maps take subspaces to subspaces: the images of the filtrations `x.family E` of a
subspace under the orbit maps at `t`, for the gradings of the `E`, are the filtrations of one
subspace. -/
theorem exists_family_apply_eq_orbitMap : ∃ y : (S.characters n δ).Sub σ,
    ∀ E (hE : Uniform E), y.family E = (S.splitting δ w hE).orbitMap t (x.family E) := by
  -- Let `N y ∔ ϱ 𝓘` be the fibre for a family `y`. The map `N` is monotone, and it fixes the
  -- greatest subspace `T`.
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  choose N sum using S.exists_coneAdd_eq_fibre_hnFiltration t le
  have mono {y} (below : x.family ≤ y) : N x.family ≤ N y := by
    refine .of_add_smul_one (θ := ϱ) ?_
    rw [sum, sum]
    exact .fibre_hnFiltration _ _ fun
      | 0 | 2 => (S.isSelfAbsorbing_piFiltration _).le_self
      | 1 => below
  let T := ζ fun _ : σ => δ
  have fixed : N T = T := ext fun E hE => (apply_eq_orbitMap hE le (sum T)).trans
    (Splitting.orbitMap_eq_of_splits (splits_piFiltration ..) t)
  -- So the image of `x` lies below `T` and below itself: it belongs to a subspace.
  have bounded : N x.family ≤ T := (mono family_le).trans_eq fixed
  have : (N x.family).IsSelfAbsorbing := .of_le (mono le_self) bounded
  obtain ⟨y, eq⟩ := exists_family_eq bounded
  exact ⟨y, fun E hE => eq ▸ apply_eq_orbitMap hE le (sum _)⟩

/-- The orbit map `N_t`, `t ∈ Kˣ`, on the subspaces of `𝒳 ^ σ`, for the degrees `w s`. It applies
`Splitting.orbitMap`, for the grading by the weights `w s δ`, to the values of the family
(`family_orbitMap_apply`). It imitates the image under the diagonal matrix of the `t ^ w s`. -/
def orbitMap (w : σ → ℕ) (t : 𝔽̄_[p]ˣ) (x : (S.characters n δ).Sub σ) : (S.characters n δ).Sub σ :=
  (exists_family_apply_eq_orbitMap t w x).choose

-- From here on `N w t` is the orbit map on subspaces.
local notation "N" => orbitMap

/-- At a uniform tuple `E` the family of `N_t x` is the image of that of `x` under the orbit map of
the grading of `E`. -/
theorem family_orbitMap_apply (hE : Uniform E) :
    (N w t x).family E = (S.splitting δ w hE).orbitMap t (x.family E) :=
  (exists_family_apply_eq_orbitMap ..).choose_spec E hE

attribute [irreducible] orbitMap

/-- The orbit map as a Harder–Narasimhan fibre of families, for any bound `ϱ` of the weights. -/
theorem family_orbitMap_coneAdd (le : ∀ s μ, (w s • δ) μ ≤ ϱ) :
    (N w t x).family ∔ ϱ • 1 = fibre ![uᶜ ϱ w, x.family, u w] := by
  obtain ⟨y, sum⟩ := S.exists_coneAdd_eq_fibre_hnFiltration t le x.family
  have same : (N w t x).family = y :=
    ext fun _ hE => (family_orbitMap_apply hE).trans (apply_eq_orbitMap hE le sum).symm
  rwa [same]

/-- An equation for the orbit map may be checked on the splittings. -/
theorem orbitMap_eq
    (h : ∀ E (hE : Uniform E), (S.splitting δ w hE).orbitMap t (x.family E) = y.family E) :
    N w t x = y :=
  family_injective (ext fun E hE => (family_orbitMap_apply hE).trans (h E hE))

/-- **The orbit maps are monotone.** Let the matrix `M` join only coordinates of equal degree. If it
maps `x` into `z`, it maps `N_t x` into `N_t z`. -/
theorem mem_hom_orbitMap (graded : M.IsGraded v w) (maps : M ∈ x.hom z) :
    M ∈ (N w t x).hom (N v t z) := by
  -- Add `ϱ 𝓘`. The weights at `0` and `∞` are in order along `M`, entry by entry.
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (Sum.elim w v · • δ)
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_coneAdd (w := w) (le <| .inl ·),
    family_orbitMap_coneAdd (w := v) (le <| .inr ·)]
  exact .fibre_hnFiltration _ _ fun
    | 0 | 2 => piFiltration_onAllDigits_leAlong fun j i ne => by simp only [graded j i ne, le_rfl]
    | 1 => mem_hom_iff_leAlong.1 maps

@[gcongr] theorem orbitMap_mono (le : x ≤ y) : N w t x ≤ N w t y := by
  classical
  rw [← Sub.one_mem_hom_iff_le] at le ⊢
  exact mem_hom_orbitMap (by simp +contextual [IsGraded, Matrix.one_apply]) le

/-- **The orbit maps keep the dimension**, since the masses of the weights add up in the fibre. -/
theorem val_orbitMap : val (N w t x) = val x := by
  obtain ⟨ϱ, le⟩ := Profile.exists_uniform_bound_of_finite (w · • δ)
  -- The outer weights add up to `ϱ 𝓘`, so their masses stand on both sides.
  have mass := calc val (N w t x) + (⟪u w, 1⟫ + ⟪uᶜ ϱ w, 1⟫)
    _ = ⟪(N w t x).family ∔ ϱ • 1, 1⟫ := by
        rw [← S.piFiltration_coneAdd_sub le, inner_coneAdd_one, inner_coneAdd_one, val_eq]
    _ = ⟪uᶜ ϱ w, 1⟫ + val x + ⟪u w, 1⟫ := by
        rw [family_orbitMap_coneAdd le, inner_fibre_hnFiltration_one, val_eq]
        exact Fin.sum_univ_three _
  linarith

/-- The orbit maps fix the subspaces that belong to digit filtrations. -/
theorem orbitMap_of_family_eq {A} (eq : x.family = S.piFiltration n A) : N w t x = x :=
  orbitMap_eq fun _ _ => Splitting.orbitMap_eq_of_splits (eq ▸ splits_piFiltration ..) t

/-- For the degrees `0` the orbit maps are the identity. -/
theorem orbitMap_zero : N 0 t x = x :=
  -- Both filtrations of the splitting for `0 • 0` are zero.
  orbitMap_eq (w := 0 • 0) fun _ _ => Splitting.orbitMap_eq_of_splits (t := t) <| by
    rw [splitting_smul]
    simp [Splitting.Splits, Splits]

/-! ### Translates and orbits -/

/-- The subspace `y` is the translate of `x` by `t` if the orbit map at `t` takes `x` to `y` and
that at `1 / t` leads back, as for a group action. -/
structure IsTranslate (w : σ → ℕ) (t : 𝔽̄_[p]ˣ) (x y : (S.characters n δ).Sub σ) : Prop where
  forth : N w t x = y
  back : N w t⁻¹ y = x

namespace IsTranslate

/-- Inclusions suffice, as the orbit maps keep the dimension. -/
theorem of_le (forth : N w t x ≤ y) (back : N w t⁻¹ y ≤ x) : IsTranslate w t x y :=
  ⟨eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back),
    eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)⟩

theorem of_ge (forth : y ≤ N w t x) (back : x ≤ N w t⁻¹ y) : IsTranslate w t x y :=
  ⟨(eq_of_le_of_val_le forth (by simpa only [val_orbitMap] using val_mono back)).symm,
    (eq_of_le_of_val_le back (by simpa only [val_orbitMap] using val_mono forth)).symm⟩

theorem zero : IsTranslate 0 t x x := ⟨orbitMap_zero, orbitMap_zero⟩

/-- Translates pass to images under matrices that join only coordinates of equal degree. -/
theorem map (h : IsTranslate w t x y) (graded : M.IsGraded v w) :
    IsTranslate v t (x.map M) (y.map M) :=
  have le (t x) : (N w t x).map M ≤ N v t (x.map M) :=
    Sub.map_le_iff_mem_hom.2 (mem_hom_orbitMap graded (x.mem_hom_mapSup M ⊥))
  of_ge (h.forth ▸ le t x) (h.back ▸ le t⁻¹ y)

/-- Translates pass to preimages under matrices that join only coordinates of equal degree. -/
theorem comap (h : IsTranslate v t z z') (graded : M.IsGraded v w) :
    IsTranslate w t (z.comap M) (z'.comap M) :=
  have le (t z) : N w t (z.comap M) ≤ (N v t z).comap M :=
    Sub.le_infComap_iff.2 ⟨le_top, mem_hom_orbitMap graded (Sub.mem_hom_infComap ⊤ M z)⟩
  of_le (h.forth ▸ le t z) (h.back ▸ le t⁻¹ z')

theorem inf (h : IsTranslate w t x y) (h' : IsTranslate w t x' y') :
    IsTranslate w t (x ⊓ x') (y ⊓ y') :=
  have le (t x x') : N w t (x ⊓ x') ≤ N w t x ⊓ N w t x' :=
    Monotone.map_inf_le (fun _ _ => orbitMap_mono) x x'
  of_le (h.forth ▸ h'.forth ▸ le t x x') (h.back ▸ h'.back ▸ le t⁻¹ y y')

theorem finset_inf {ι : Type} {x y : ι → (S.characters n δ).Sub σ} {I : Finset ι}
    (h : ∀ i ∈ I, IsTranslate w t (x i) (y i)) : IsTranslate w t (I.inf x) (I.inf y) :=
  of_le (Finset.le_inf fun i mem => by grw [Finset.inf_le mem, (h i mem).forth])
    (Finset.le_inf fun i mem => by grw [Finset.inf_le mem, (h i mem).back])

end IsTranslate

/-- The subspace `x` has an orbit under the degrees `w` if the orbit map at `t = 1` fixes it, which
is not automatic (see `Splitting.HasOrbit`). Then the orbit maps move `x` as a group `Kˣ` would
(`orbitMap_orbitMap`). -/
abbrev HasOrbit (x : (S.characters n δ).Sub σ) (w : σ → ℕ) : Prop := IsTranslate w 1 x x

namespace HasOrbit

variable (h : HasOrbit x w)
include h

/-- If `x` has an orbit under the degrees `w`, then the value of its family at a uniform `E` has an
orbit under the splitting for `w`. -/
theorem splitting (hE : Uniform E) : (S.splitting δ w hE).HasOrbit (x.family E) := by
  rw [Splitting.HasOrbit, ← family_orbitMap_apply, h.forth]

/-- If `x` has an orbit under `w` and under `w'`, it has one under `w + w'`. -/
theorem add (h' : HasOrbit x w') : HasOrbit x (w + w') :=
  have fixed : N (w + w') 1 x = x := orbitMap_eq fun _ hE => (h.splitting hE).coneAdd_of_commute
    (h'.splitting hE) (splits_piFiltration ..) (splits_down ..) (up_add hE) (down_add hE)
  ⟨fixed, by simpa⟩

/-- **The law of the orbit maps.** Let `N`, `N'` be the orbit maps for the degrees `w` and `k w`. If
`x` has an orbit under `w`, then `N'_s (N_t x) = N_{t s ^ k} x`. -/
theorem orbitMap_orbitMap (k : ℕ) : N (k • w) s (N w t x) = N w (t * s ^ k) x := by
  refine orbitMap_eq fun _ hE => ?_
  simp only [family_orbitMap_apply hE, splitting_smul]
  exact (h.splitting hE).orbitMap_orbitMap _ s t

/-- For the degrees `k w` the translate of `x` by `t` is the point of its orbit at `t ^ k`. -/
theorem isTranslate (k : ℕ) : IsTranslate (k • w) t x (N w (t ^ k) x) where
  forth := calc
    _ = N (k • w) t (N w 1 x) := by rw [h.forth]
    _ = _ := by rw [h.orbitMap_orbitMap, one_mul]
  back := calc
    _ = N w 1 x := by rw [h.orbitMap_orbitMap, inv_pow, mul_inv_cancel]
    _ = x := h.forth

end HasOrbit

end SpectralMeasure

end ModP

