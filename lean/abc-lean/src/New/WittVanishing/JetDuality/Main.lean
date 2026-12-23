import New.WittVanishing.JetDuality.Annihilator
import New.WittVanishing.JetDuality.WittAction.DigitExtension
import New.ModP.DigitProfile.DigitWeight
import New.WittVanishing.JetDuality.Cell

/-!
# Jet duality for digit filtrations

The main theorem of the folder, *jet duality*, is the local part of step 8 of the overview (**Witt
vanishing theorem**): certain subspaces mod `p` annihilate polynomials as derivatives of Dirac
masses do. So the Liouville inequality between their dimensions
(`FiltrationLiouville.ModPrimes`) becomes a statement on polynomials. The model: the span of the
`∂ ^ i δ_w / i!`, `i ≤ θ`, annihilates the polynomials of order above `θ` at `w` (picture and
glossary in `Defs`, the case `n = 2` below). Take a space over `𝔽̄_p` whose subspaces have a real
dimension (`GaussianModel`, step 3) and a spectral measure on it with the unit `𝔥` (step 5). A
uniform residue `X` mod `p ^ j` gives a filtration `ζ(X)` (`SpectralMeasure.filtration`), whose
steps are like the events `{ζ(X) ≥ c}` of a Gaussian sum over the `j` digits of `X`.

Main result (`exists_jetDuality`), told in the simplest case, one variable and one digit. Let a
digit have variance one and a negative tail (`HasStandardDigit` in `Cell`, verified in
`FiltrationLiouville.OneDigit`). For `σ = p ^ a 𝔥` there are numbers `A`, `B`, and for each
`z ∈ ℤ_p` and each filtration a space of polynomials, its annihilator; each subspace below stands
for a filtration whose step at `0` it is. Up to the degree `N - 10 Δ`, the part `D w θ` of
`{σ ζ(V) ≥ B}` where `σ ζ(X + w V) ≥ A - θ` annihilates order `θ + 10 Δ` at `w ∈ ℤ_p`, and
`{σ ζ(V) ≥ B + c}` degree at most `c - 10 Δ`. Modulo a filtration that annihilates an `f` with
`f z ≠ 0`, `D z 0` has a dimension (an integral over the steps) bounded below, and zero lemmas give
inclusions between the `D w θ`, modulo `{σ ζ(V) ≥ B + N}`. Here `Δ ≪ N < σ`, and `p` is large
against `𝔥` and `σ / Δ` (`Margins`). Proof: the filtrations satisfy the axioms `DistributionModel`
(`WittAction.DigitExtension`); a cell (`Cell`, `Distributive`) gives `A`, `B`; `Annihilator` deduces
the duality at the origin, and `JetDuality.ofOrigin` moves it to `z`.
-/

open Function DigitHeight DigitWeight WittJet Discrete CatZeroCone LocalComparison MetricLattice
  MeasureTheory
open PadicInt (toZModPow cast_toZModPow)
open scoped NNReal

namespace ModP.SpectralMeasure

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}

/-- Scaling the weight function by `q ≠ 0` turns a standard digit into one of deviation `q`. -/
theorem HasStandardDigit.smul {S : SpectralMeasure W 𝔥} {γ : Profile}
    (h : S.HasStandardDigit γ 1) {q : ℝ≥0} (ne : q ≠ 0) : S.HasStandardDigit (q • γ) q := by
  have scaled : S.filtration 1 (.onAllDigits (q • γ)) = q • S.filtration 1 (.onAllDigits γ) :=
    S.filtration_smul (a := .onAllDigits γ)
  refine ⟨by simp [scaled, CatZeroCone.norm_smul, h.norm_eq], fun Z => ?_⟩
  have level : -(q / 2 ^ 27 : ℝ) / q = -(1 / 2 ^ 27) := by field
  rw [scaled, CenteredFamily.nnreal_smul_apply, RealFiltration.step_smul ne, level]
  exact h.le_relVal Z

/-- The filtrations by digits modulo `p` that imitate the order and the weight of derivatives of
Dirac masses (`DistributionFiltrations`). A *block* `β = (l, i)`, a variable `l` with a Witt
coordinate `i < n`, has two random residues modulo `p ^ m`, with the values `X β = E ω (.inl β)` and
`V β = E ω (.inr β)` at the sample `ω`. For a `p`-adic integer `w`, `x β w` is the filtration
(`SpectralMeasure.filtration`) by the `i + 1 = blockDepth β` lowest base-`p` digits of
`X β + w V β`, and `y β` is that by the `n` lowest digits of `V β`. The weight `low n d` is the
function `band` on the `d` lowest digits and zero on the others. The corner `c` lists the values
`A β`, `B β` from which one counts: the order at `w` is `A - ρ x` and the weight is `ρ y - B`. -/
noncomputable abbrev distributionFiltrations (D : SpectralMeasure W 𝔥) {ι : Type} {m n : ℕ}
    (E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ m))
    (c : WittIndex ι n ⊕ WittIndex ι n → ℝ) (ρ : ℕ) :
    WittVanishing.DistributionFiltrations p ι n (W.M.Sub Unit) where
  x β w := D.filtration m (low n (blockDepth β))
    fun ω => E ω (.inl β) + toZModPow m w * E ω (.inr β)
  y β := D.filtration m (low n n) (E · (.inr β))
  corner := c
  ρ := ρ

/-- Let `n ≤ m` and let `z` be a point. Reduce uniform residues `(X, V)` modulo `p ^ n` and pass to
`(X + z V, V)`. The filtrations of these at `w` are those of `(X, V)` at `z + w`. -/
theorem distributionFiltrations_shear_cast (D : SpectralMeasure W 𝔥) {ι : Type} {m n : ℕ}
    (n_le : n ≤ m) {E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ m)}
    (hE : Uniform E) (c ρ) (z : ι → ℤ_[p]) : letI P := D.distributionFiltrations E c ρ
    D.distributionFiltrations (shear (toZModPow n <| z ·.1) ∘ (ZMod.cast ∘ E ·)) c ρ =
      { P with x β w := P.x β (z β.1 + w) } := by
  -- For `d ≤ n` the `d` lowest digits depend only on the residue modulo `p ^ d`, so the reduction
  -- keeps their filtration.
  have reads {d Z} (le : d ≤ n) (hZ : Uniform Z) :
      D.filtration n (low n d) (ZMod.cast ∘ Z) = D.filtration m (low n d) Z := by
    have reduced : Uniform (ZMod.cast (R := ZMod (p ^ n)) ∘ Z) :=
      hZ.comp (isBalanced_reduction n_le)
    rw [coe_low le, D.filtration_onLowDigits_apply le _ reduced,
      D.filtration_onLowDigits_apply (le.trans n_le) _ hZ]
    simp only [comp_def, ZMod.cast_cast_of_dvd (pow_dvd_pow _ le)]
  -- Compare the fields `x β w` and `y β`.
  congr! with β w β
  · -- The right side reads the uniform residue `Z = X + (z + w) V`, the left side its reduction.
    let Z (ω) := E ω (.inl β) + toZModPow m (z β.1 + w) * E ω (.inr β)
    have hZ : Uniform Z := (hE.comp_equiv (shear fun _ => _)).apply (.inl β)
    calc _ = D.filtration n (low n (blockDepth β)) (ZMod.cast ∘ Z) := by
          -- One has `(X + z V) + w V = X + (z + w) V`, and the reduction is a ring map.
          simp [Z, comp_def, ZMod.cast_add (pow_dvd_pow p n_le), ZMod.cast_mul (pow_dvd_pow p n_le),
            cast_toZModPow _ _ n_le, add_mul, add_assoc]
      _ = D.filtration m (low n (blockDepth β)) Z := reads (blockDepth_le β) hZ
  · -- The shear keeps `V`, so the left side reads the reduction of `V`.
    exact reads le_rfl (hE.apply (.inr β))

/-- **Jet duality for digit filtrations.** Modulo a large prime, the filtrations by the digits of
`X + w V` and of `V`, counted from a suitable corner, annihilate polynomials in Witt coordinates as
the distributions at `w` and those of large weight do (`JetDuality`: an annihilator for each
filtration, with the four rules of derivatives of Dirac masses; the corner is the pair of base
values of each block from which order and weight are counted). It is applied at almost all stages in
`FiltrationLiouville.ModPrimes`.

Fix a spectral measure `D` with the unit `𝔥` (its parameter `μ` ranges over `(1 / 𝔥, p / 𝔥]`), a
depth `n ≤ m`, and constants `P : Margins p ι n`: a unit of degrees `Δ`, a large ratio `ρ` and a
scale exponent `a`, such that the deviation `σ = ρ Δ` of a scaled digit is `p ^ a 𝔥`. Let `E` list
jointly uniform residues `X β`, `V β` modulo `p ^ m` for the blocks `β = (l, i)`. Digits are weighed
by the *band*, which is `μ` on `(1 / 2, 3 / 2]` and zero elsewhere; let one such digit resemble a
standard Gaussian variable (`HasStandardDigit`). Then one corner serves all points: there are
indices `c < ρ²`, two for each block, such that the filtrations by the digits of these residues
(`distributionFiltrations`) with the corner values `(2 c - ρ²) / 2 ^ 30` (`gridValue`) have a
`JetDuality` in the unit `Δ` at each point `z` of `ℤ_p ^ ι`. -/
theorem exists_jetDuality (D : SpectralMeasure W 𝔥) {ι : Type} [Fintype ι]
    [DecidableEq ι] {m n : ℕ} (P : Margins p ι n) (σ_eq : P.σ = p ^ P.a * 𝔥) (n_le : n ≤ m)
    (standard : D.HasStandardDigit band 1)
    {E : SampleSpace → WittIndex ι n ⊕ WittIndex ι n → ZMod (p ^ m)} (hE : Uniform E) :
    ∃ c : _ ⊕ _ → Fin (P.ρ ^ 2), ∀ z, Nonempty (WittVanishing.JetDuality P.Δ
      (D.distributionFiltrations E (gridValue P.ρ <| c ·) P.ρ) z) := by
  -- The digit for `σ` times the band is often of order `-σ`, so some corner `c` on the grid has a
  -- likely cell, for all uniform residues modulo `p ^ n`.
  have digit := standard.smul P.σ_ne_zero
  obtain ⟨c, cell⟩ := exists_le_cellProbability digit
  refine ⟨c, fun z => ?_⟩
  -- Pass to `G = (X + z V, V)` modulo `p ^ n`, so that `z` becomes the origin.
  let G := shear (toZModPow n <| z ·.1) ∘ (ZMod.cast ∘ E ·)
  have uniform : Uniform G := (hE.comp (.piMap fun _ => isBalanced_reduction n_le)).comp_equiv _
  let Q := D.distributionFiltrations G (gridValue P.ρ <| c ·) P.ρ
  suffices origin : Nonempty (WittVanishing.JetDuality P.Δ Q 0) by
    unfold Q at origin
    rw [D.distributionFiltrations_shear_cast n_le hE] at origin
    exact origin.map .ofOrigin
  -- Extend the filtrations of the blocks to Witt vectors.
  -- The model `H` exists as `𝔥` times the band is `𝔥 μ` where it is not zero, and
  -- `σ = p ^ P.a * 𝔥`. For `G = (X', V')` its filtrations weigh the digits of `X' + w V'`
  -- (`x_eq`) and of `V'` (`y_eq`) by `σ` times the band.
  have full (μ) : (𝔥 • band) μ = 0 ∨ ((𝔥 • band) μ : ℝ) = 𝔥 * μ := by
    by_cases mem : μ ∈ Set.Ioc 2⁻¹ (3 / 2) <;>
      simp [← NNReal.coe_eq_zero, band_apply, mem, -Set.mem_Ioc]
  have scaled : (p ^ P.a : ℝ≥0) • 𝔥 • band = P.σ • band := by rw [σ_eq, mul_smul]
  obtain ⟨H, x_eq, y_eq⟩ := D.exists_distributionModel P uniform full scaled
  -- Above the corner the joint step has a definite dimension modulo `highSpan`.
  let a (α) := gridValue P.ρ (c α) * P.Δ
  let rel := relVal ((H.atCorner a).distributionsAt .univ 0 0) (H.atCorner (a · - P.Δ / 8)).highSpan
  have large : P.relLowerBound ≤ rel := by
    -- The cell is made of the filtrations of `H` at `0`, at the last point and at infinity.
    have le_a (α) : -(P.ρ * P.N) ≤ a α := neg_le_of_abs_le (P.abs_gridValue_mul_le (c α).is_le')
    have bound := calc 2 * P.relLowerBound
      _ ≤ D.cellProbability (P.σ • band) P G a := cell _ uniform
      _ ≤ rel + P.relLowerBound :=
        cellProbability_le_relVal_highSpan digit (fun β => by simpa using x_eq β 0)
          (fun β => by simpa using! x_eq β (lastPoint _ β)) y_eq le_a
    linarith
  -- The filtrations of `H` are `σ` times those of `Q`, which weigh the same digits by the band.
  have x_scaled (β w) : H.x β (.ofPadicInt _ _ w) = P.σ • Q.x β w := by
    simp [x_eq, Q, coe_low (blockDepth_le β), DigitProfile.onLowDigits_smul, filtration_smul]
  have y_scaled (β) : H.y β = P.σ • Q.y β := by
    simp [y_eq, Q, coe_low, DigitProfile.onLowDigits_smul, filtration_smul]
  exact ⟨H.jetDuality rfl x_scaled y_scaled large⟩

end ModP.SpectralMeasure

/-! ### Two digits

The case `n = 2`, one variable `ξ = [ξ₀] + p [ξ₁ ^ (1 / p)]`. There are two *blocks*, each with
its own pair `(X, V)`. The block `{X₀, X₁}` reads two digits of `X + z V`, so it sees `z` modulo
`p²`. The homothety `[t]` multiplies the piece `k` of the grading by `s ^ k`, `s = t ^ p`. With
centres `p` apart it gives the translation by `p [t] - p`, where `s = ξ₁`, and with centres `1`
apart that by `[t] - 1`, where `s = ξ₀ ^ p` (`digitTranslation`). So a rise by `k` in the grading
comes with a polynomial of degree at most `k`, if `ξ₀ ^ p` and `ξ₁` have degree one. The block
`{X₀}` reads one digit, and only `ξ₀ ^ p` occurs. A block has one grading, so it measures one
exponent, that of its last coordinate (`Pairing`), while monomials `X₀ ^ i X₁ ^ j` have two. The
pieces `k₀`, `k₁` of the two blocks together act roughly as the Taylor coefficient of
`X₀ ^ (p k₀) X₁ ^ k₁`, and order zero in both blocks as the Dirac mass. -/

