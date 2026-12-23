import Lib.Probability.Shear
import New.WittVanishing.JetDuality.DistributionModel
import New.ModP.SpectralMeasure.Orbit.Scalars

/-!
# Extending digit filtrations from integers to Witt vectors

Digit filtrations satisfy the axioms `DistributionModel` of jet duality (for `JetDuality.Main`). The
matrix `diag(1, t)` takes the line `v = χ u` of the plane to the line of slope `t χ`, and here the
same happens to filtrations. A spectral measure `S` (step 5 of the overview) attaches to a uniform
residue mod `p ^ n` a filtration of a space over `K = 𝔽̄_p` that weighs its digits by a function `γ`
of a real parameter `μ`. Let `γ(μ)` be `𝔥 μ` or zero, for the unit `𝔥` of `S`, as for `𝔥` times the
band; for such `γ` the Witt vectors act (`leastSaturating_filtration_leAlong`,
`exists_isTeichmullerAction`).

Main result (`exists_distributionModel`): for uniform `(X, V)` the filtrations of `X β + z V β`,
`z ∈ ℕ`, extend to all slopes in `W(K)`, and the grading by the digits of `V β` in the coordinates
`(X + z V, V)` moves them by the homotheties `χ ↦ z + [t] (χ - z)` (`orbitMap_slopeLine`). A
grading `⨁ L_j` by integers has a torus, in which `s` acts by `s ^ j` on `L_j`. For real degrees
(`Splitting`) its action on filtrations is replaced by `orbitMap s`, a Harder–Narasimhan fibre.

Idea: there is a `ℤ / p ^ n`-module `𝒳` (`characters`) whose subspaces `Z` of pairs `(u, v)`
correspond to rules `Z.family` that attach a filtration to each uniform `(X, V)`. The line
`{(u, z u)}` gives the filtration by all digits of `X + z V`, and a part of it killed by `p ^ d`
that by the `d` lowest. `W(K)` acts on `𝒳` so that `orbitMap` is a diagonal matrix of Teichmüller
lifts (`IsTeichmullerAction`), and the line `v = χ u` makes sense for `χ ∈ W(K)` (`slopeLine`).
-/

open Function Discrete RealFiltration CatZeroCone LocalComparison WittJet ValuedModule
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily WittVector DigitProfile Matrix

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {B : Type} [Fintype B] [DecidableEq B]
  {E : SampleSpace → B ⊕ B → ZMod (p ^ n)}

local notation "K" => 𝔽̄_[p]

/-- The grading (`SpectralMeasure.splitting`) that gives the degree `q γ` to all digits of one
coordinate `E s`, and zero to the others, has the upper filtration of `E s`. -/
theorem splitting_single_up (γ : Profile) (hE : Uniform E) (s : B ⊕ B) (q : ℕ) :
    (S.splitting γ (Pi.single s q) hE).up = S.filtration n (onAllDigits (q • γ)) (E · s) :=
  (S.piFiltration_eq_filtration s (fun _ ne => by ext; simp [ne]) hE).trans (by simp)

/-! ### Lines with slopes in the Witt vectors -/

namespace IsTeichmullerAction

variable {γ : Profile} [Module (WittVector p 𝔽̄_[p]) (S.characters n γ).Carrier]
  (h : S.IsTeichmullerAction n γ) {Z : (S.characters n γ).Sub Unit} {β : B} {d : ℕ}
  {χ : WittVector p 𝔽̄_[p]}

variable (Z β χ) in
/-- The line of slope `χ ∈ W(K)` over a subspace `Z` of the module `characters`, in the plane of the
block `β`: the part over `Z` of the graph of `χ` (`exists_graph`), placed at the coordinates `inl β`
and `inr β`. -/
def slopeLine : (S.characters n γ).Sub (B ⊕ B) :=
  ((h.exists_graph χ).choose ⊓ Z.comap (selectionMatrix _ 0)).map
    (selectionMatrix _ ![.inl β, .inr β])ᵀ

-- The line, and the tuple with the entries `u` at `inl β`, `v` at `inr β` and zero elsewhere.
local notation "ℓ" => h.slopeLine Z β
local notation "𝐯" u:max v:max => Sum.elim (Pi.single β u) (Pi.single β v)

/-- The line consists of the pairs `(u, χ u)` with `u ∈ Z`, in the plane of the block `β`. -/
theorem mem_slopeLine {a} : a ∈ ℓ χ ↔ ∃ u ∈ Z.toSubmodule, 𝐯 u (χ • u) = a := by
  -- The part of the graph consists of these pairs, and the matrix puts them into the plane.
  have part (b) : b ∈ (h.exists_graph χ).choose ⊓ Z.comap (selectionMatrix _ 0) ↔
      ∃ u ∈ Z.toSubmodule, ![u, χ • u] = b := by
    simp [(h.exists_graph χ).choose_spec, comp_def, funext_iff, and_comm]
  have place (u v : (S.characters n γ).Carrier) :
      (selectionMatrix (ZMod (p ^ n)) ![.inl β, .inr β])ᵀ.onTuples ![u, v] = 𝐯 u v := by
    simp [funext_iff, onTuples_apply, selectionMatrix, Pi.single_apply]
  simp only [slopeLine, Sub.mem_map, part, exists_exists_and_eq_and, place]

/-- Let `E = (X, V)` be a uniform pair of vectors of residues and `z ∈ ℕ`. The filtration that the
line of slope `χ` attaches to `E` (`Sub.family`) is the one that the line of slope `χ - z` attaches
to `(X + z V, V)`. -/
theorem family_slopeLine_eq_family_shear (hE : Uniform E) (z : ℕ) :
    (ℓ χ).family E = (ℓ (χ - z)).family (shear z ∘ E) := by
  -- The matrix `M` moves the line, and acts on the coordinates as `shear z`.
  let M : Matrix (B ⊕ B) (B ⊕ B) (ZMod (p ^ n)) := fromBlocks 1 0 (diagonal fun _ => z) 1
  have moved : ℓ χ = (ℓ (χ - z)).map M := by
    -- The matrix takes the pair `(u, (χ - z) u)` to `(u, χ u)`.
    simp only [Sub.ext_iff, Sub.mem_map, mem_slopeLine, exists_exists_and_eq_and]
    simp [M, funext_iff, onTuples_apply, Matrix.one_apply, diagonal_apply, Pi.single_apply,
      sub_smul, Nat.cast_smul_eq_nsmul, ite_add_ite]
  have same : ⇑M.vecMulLinear.toAddMonoidHom = shear (z : B → ZMod (p ^ n)) := by
    simp [M, vecMul_fromBlocks, funext_iff, mul_comm]
  have balanced := same ▸ IsBalanced.of_bijective (shear (z : B → ZMod (p ^ n))).bijective
  rw [moved]
  simp only [family_map_eq_comap balanced, comap_apply _ _ _ hE, same]

/-- **The tori scale the slopes.** Grade by the degree `p ^ n w γ` on all digits of the coordinate
`inr β'`. If `β = β'`, the orbit map at `s` multiplies the slope of a line over `Z` by `[s] ^ w`;
otherwise it keeps the line. -/
theorem orbitMap_slopeLine (w : ℕ) (β' : B) (s : Kˣ) :
    orbitMap (Pi.single (.inr β') (p ^ n * w)) s (ℓ χ) =
      ℓ ((if β = β' then teichmuller p (s : K) ^ w else 1) * χ) := by
  -- The orbit map is the image under a diagonal matrix.
  rw [← SetLike.coe_set_eq, ← smul_eq_mul, Pi.single_smul, h.coe_orbitMap]
  ext
  simp only [Set.mem_smul_set, SetLike.mem_coe, mem_slopeLine, exists_exists_and_eq_and]
  -- It remains to apply the matrix to a pair `(u, χ u)`.
  congr! 4
  ext (α | α) <;> by_cases α = β <;> simp [diagonal_apply, Pi.single_apply, mul_smul, *]

-- From here on `Z` is the subspace whose filtration reads the `d` lowest base-`p` digits.
variable (hZ : Z.family = S.piFiltration n fun _ => onLowDigits d γ)
include hZ

/-- The line of slope `z ∈ ℕ` attaches to a uniform pair `(X, V)` the filtration by the `d` lowest
digits of `X β + z V β`. -/
theorem family_slopeLine_natCast (hE : Uniform E) (z : ℕ) : (ℓ z).family E =
    S.filtration n (onLowDigits d γ) fun ω => E ω (.inl β) + z * E ω (.inr β) := by
  -- The line is the image of `Z` under a column `M`, whose dual is this linear form.
  let M := replicateCol Unit (𝐯 1 (z : ZMod (p ^ n)))
  have line : ℓ z = Z.map M := by
    -- Both consist of the pairs `(u, z u)` with `u ∈ Z`.
    simp [Sub.ext_iff, Sub.mem_map, mem_slopeLine, M, funext_iff, onTuples_apply, Pi.single_apply,
      Nat.cast_smul_eq_nsmul, (Equiv.funUnique Unit _).exists_congr_left, Sub.mem_iff_toSubmodule,
      -Sub.mem_toSubmodule]
  have balanced : IsBalanced M.vecMulLinear.toAddMonoidHom :=
    .of_surjective_addMonoidHom _ fun u => ⟨Pi.single (.inl β) (u ()), by simp [M, funext_iff]⟩
  rw [line, family_map_eq_comap balanced, comap_apply _ _ _ hE, hZ,
    S.piFiltration_eq_filtration () (by simp) (hE.comp balanced)]
  simp [M, vecMul, dotProduct, Pi.single_apply, mul_comm]

/-- As `Z` is killed by `p ^ d`, the line over it depends only on the slope modulo `p ^ d`. -/
theorem slopeLine_eq_of_dvd {χ'} (dvd : (p : WittVector p K) ^ d ∣ χ - χ') : ℓ χ = ℓ χ' := by
  -- Multiplication by `χ - χ'` shifts the digits by `d`, to where the weights are zero.
  have same (u) (mem : u ∈ Z.toSubmodule) : χ • u = χ' • u := by
    simpa [funext_iff, sub_smul, sub_eq_zero] using h.smul_subset (G := .of fun _ _ => χ - χ')
      hZ (family_bot.trans S.piFiltration_zero.symm) (fun _ _ _ => ⟨d, dvd, by simp⟩) ⟨_, mem, rfl⟩
  -- So the pairs `(u, χ u)` and `(u, χ' u)` with `u ∈ Z` agree.
  ext a
  rw [mem_slopeLine, mem_slopeLine]
  exact exists_congr fun u => and_congr_right fun mem => by rw [same u mem]

end IsTeichmullerAction

/-! ### The axioms of jet duality -/

variable (S) in
/-- **Digit filtrations satisfy the axioms of jet duality.** Take jointly uniform residues `X β`,
`V β` modulo `p ^ n`, one pair for each block `β` of depth `d = blockDepth β ≤ n`. The exponent `a`
is that of `P` (`Margins`). Let the weight function `γ` be `𝔥 μ` or zero at each `μ`, so that the
Witt vectors act, and let `δ = p ^ a γ` be the scaled weight function. There is a
`DistributionModel` whose `x β z`, for `z ∈ ℤ_p`, is the filtration with the weight `δ` on the `d`
lowest digits of `X β + z V β`, and whose `y β` is that with the weight `δ` on all `n` digits of
`V β`. Its axioms: a grading of `y β` at each integer centre (`splitting_single_up`) that splits the
other data, `x β z ∔ y β` independent of `z`, dependence on the point modulo `p ^ d` only
(`slopeLine_eq_of_dvd`), and the homotheties (`orbitMap_slopeLine`). -/
theorem exists_distributionModel {ι : Type} [Fintype ι] [DecidableEq ι]
    (P : Margins p ι n) {E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ n)}
    (hE : Uniform E) {γ δ : Profile} (full : ∀ μ, γ μ = 0 ∨ (γ μ : ℝ) = 𝔥 * μ)
    (scaled : (p ^ P.a : ℝ≥0) • γ = δ) :
    ∃ X : DistributionModel W.M P,
      (∀ β z, X.x β (ofPadicInt p K z) = S.filtration n (onLowDigits (blockDepth β) δ)
        fun ω => E ω (.inl β) + PadicInt.toZModPow _ z * E ω (.inr β)) ∧
      ∀ β, X.y β = S.filtration n (onLowDigits n δ) (E · (.inr β)) := by
  -- The Witt vectors act on the characters below `γ`. Take the lines over the subspace `Z d` that
  -- belongs to the `d` lowest digits of a residue.
  have : NeZero n := ⟨P.n_pos.ne'⟩
  obtain ⟨_, h⟩ := S.exists_isTeichmullerAction n (k := 0) (one_smul ..) full
  let d : WittIndex ι n → ℕ := blockDepth
  have digits (d) : ∃ Z : (S.characters n γ).Sub Unit,
      Z.family = S.piFiltration n fun _ => onLowDigits d γ :=
    exists_family_eq (S.piFiltration_mono fun _ => onLowDigits_le_onAllDigits _ d)
  choose Z hZ using digits
  -- Let `L β z` grade by the digits of `V β` in the coordinates `(X + z V, V)`, in which the slope
  -- `χ` becomes `χ - z`. Its torus moves the lines `ℓ β χ` by a homothety, and fixes the others.
  -- Write `a = n + k`.
  obtain ⟨k, a_eq⟩ := exists_add_of_le P.n_le
  let ℓ (β χ) := (h.slopeLine (Z (d β)) β χ).family E
  let L (β) (z : ℕ) :=
    S.splitting γ (Pi.single (.inr β) (p ^ P.a)) (hE.comp_equiv (shear z))
  have moved (β) (z : ℕ) (s β' χ) : (L β z).orbitMap s (ℓ β' χ) =
      ℓ β' (z + (if β' = β then teichmuller p (s : K) ^ p ^ k else 1) * (χ - z)) := by
    -- In the new coordinates the torus multiplies the slope `χ - z` by the ratio.
    have centred (χ) : ℓ β' χ = (h.slopeLine (Z (d β')) β' (χ - z)).family (shear z ∘ E) :=
      h.family_slopeLine_eq_family_shear hE z
    rw [centred, centred, add_sub_cancel_left, ← h.orbitMap_slopeLine, ← pow_add, ← a_eq]
    exact (family_orbitMap_apply _).symm
  -- Precede the slopes by a power `F` of Frobenius, which fixes integers and takes powers of
  -- `[t]`, and scale the lines to the weight `δ`.
  let F := map (p := p) (iterateFrobenius K p (n - 1 + k))
  let x (β χ) := (p ^ P.a : ℝ≥0) • ℓ β (F χ)
  let y (β) := S.filtration _ (onAllDigits δ) (E · (.inr β))
  have x_eq (β) (z : ℕ) : x β z =
      S.filtration n (onLowDigits (d β) δ) fun ω => E ω (.inl β) + z * E ω (.inr β) := by
    have line : ℓ β (F z) =
        S.filtration n (onLowDigits (d β) γ) fun ω => E ω (.inl β) + z * E ω (.inr β) :=
      (map_natCast F z).symm ▸ h.family_slopeLine_natCast (hZ _) hE z
    simp only [x, line, ← scaled, onLowDigits_smul, filtration_smul, nnreal_smul_apply]
  have up_eq (β z) : (L β z).up = y β := by
    simp [L, y, ← scaled, splitting_single_up, ← Nat.cast_smul_eq_nsmul ℝ≥0]
  -- The torus of `L β z` fixes `x β z` and the lines of other blocks, so they are split.
  have splits_x (β) (z : ℕ) (β') (χ : WittVector p K) (fixed : β' = β → χ = z) :
      (L β z).Splits (x β' χ) := by
    have kept (s) : (L β z).orbitMap s (ℓ β' (F χ)) = ℓ β' (F χ) := by
      by_cases eq : β' = β <;> simp [moved, eq, fixed]
    exact (Splitting.splits_of_forall_orbitMap_eq kept).smul _
  -- The sum of the filtrations of `X β + z V β` and of `V β` does not depend on `z`.
  have coneAdd_eq (β) (z : ℕ) : x β z ∔ y β = x β 0 ∔ y β := by
    rw [← Nat.cast_zero]
    simp only [x_eq, y, S.filtration_add_mul_coneAdd δ (hE.blocks.apply β)]
  -- A line sees its slope only modulo `p ^ d`, and `F` keeps congruences.
  have periodic (β) {χ χ'} (dvd : (p : WittVector p K) ^ d β ∣ χ - χ') : x β χ = x β χ' := by
    have dvd' : (p : WittVector p K) ^ d β ∣ F χ - F χ' := by simpa using map_dvd F dvd
    simp only [x, ℓ, h.slopeLine_eq_of_dvd (hZ _) dvd']
  -- At `s = t ^ p ^ (n - 1)` the ratio of the homothety is `F [t]`.
  have orbitMap_eq (β) (z : ℕ) (t : Kˣ) (χ) :
      (L β z).orbitMap (t ^ p ^ (n - 1)) ((p ^ P.a : ℝ≥0)⁻¹ • x β χ) =
        (p ^ P.a : ℝ≥0)⁻¹ • x β (z + teichmuller p (t : K) * (χ - z)) := by
    have unscaled (χ) : (p ^ P.a : ℝ≥0)⁻¹ • x β χ = ℓ β (F χ) := by simp [x, NeZero.ne p]
    have ratio : (teichmuller p (t : K) ^ p ^ (n - 1)) ^ p ^ k =
        F (teichmuller p (t : K)) := by
      simp [F, iterateFrobenius_def, pow_add, pow_mul]
    rw [unscaled, unscaled]
    calc (L β z).orbitMap (t ^ p ^ (n - 1)) (ℓ β (F χ))
      _ = ℓ β (z + F (teichmuller p (t : K)) * (F χ - z)) := by simp [moved, ratio]
      _ = ℓ β (F (z + teichmuller p (t : K) * (χ - z))) := by
          rw [map_add F, map_mul F, map_sub F, map_natCast F]
  let X : DistributionModel W.M P :=
    { x, y, splitting := L, up_eq, splits_x, coneAdd_eq, periodic, orbitMap_eq
      -- In the coordinates of `L β z` the `y β'` weigh digits, so they are split too.
      splits_y β z β' := up_eq β' z ▸ splits_piFiltration .. }
  exact ⟨X, fun β z => (X.x_ofPadicInt z).trans (x_eq β _),
    fun _ => by rw [filtration_onLowDigits_self]⟩

end ModP.SpectralMeasure
