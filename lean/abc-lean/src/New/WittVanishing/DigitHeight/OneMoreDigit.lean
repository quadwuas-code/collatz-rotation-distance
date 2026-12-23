import New.WittVanishing.DigitHeight.ProjectionsAndTails
import New.WittVanishing.DigitHeight.Scales

/-!
# The height of one more digit

This file is the core of the height bound for small integers in step 6(b) (Lift), for
`SmallIntegers`. Let `S` be the setting `HeightScales`, with `n` digits and the height `ht`, and `V`
a random integer. Give `j ≤ n` digits, in a large prime base, the weight one for `μ ∈ (l, 3 l]`
(`window`), where `1 / 2 ≤ l ≤ 3 / 2`; the squared norm is `j log 3`, the entropy of a uniform
residue modulo `3 ^ j`. The *information point* `𝓘(Z)` of a random variable has squared norm its
entropy and height zero. If `V mod 3 ^ j` is uniform, then at a prime of `F` over `3` the digit
point of `V` reduces like `𝓘(V mod 3 ^ j)` (`New.Lift.Residue`). This bounds no height, but
reduction keeps norms, so it measures lengths.

Main result (`ht_digitPoint_window_le_pow`): if `|V| ≤ q ^ 4`, `q = 3 ^ U³`, and `V` has full norm,
the height is at most `4 ^ j J / U ^ 32`. For `j = 0` the point is `0`, and each digit turns a bound
`h` into `3 h + J / U ^ 32`. Put `X = V + noise`, take `Y` uniform in `[0, q ^ 4)`, and let `x s`
weigh `j + 1` digits of `X + s Y` and `j` digits of `Y`. Its squared norm is `ρ² = α + γ`, with
`α = (j + 1) log 3`, `γ = j log 3`. Errors are left out, and `𝓘` is read after reduction in 3 and 4.
1. *High points become short* (`two_mul_lipschitzHeight_le`). Replace `x s` by the minimiser of
   `κ ht w + dist (x s) w ^ 2 / 2` among centered `w` (`cheapestLift`) and average over `ℙ¹`. This
   gives a filtration `ζ` by subbundles with `2 κ ht (x s) ≤ ρ² - ‖ζ‖²` for some `s`. It remains to
   show that `ζ` is long.
2. *Conditions.* A multiple of `𝓘(X + s Y)`, put as a weight at `s` (of `𝓘(Y)` at `∞`), raises the
   parabolic degree of `ζ` by a known amount, and nothing is lost to the penalty as its height is
   zero.
3. *The count over `ℙ¹(𝔽₃)`* (`profileMass_le_inner_fibre` in `Lift.Residue.OneDigit`). Modulo `3`
   the weights at `0, 1, 2, ∞` can add no more than the sum of these amounts, as in Stepanov's
   method. So none is lost: the fibre `w` at `0` of the reduction of `ζ` has `⟪w, 𝓘(X + s Y)⟫ ≥ α`
   for `s = 0, 3, q³`, which all reduce to `0`.
4. *From classes to residues* (`sub_inner_red_info_le`). Also `⟪w, 𝓘(Y mod 3 ^ j)⟫ ≥ γ - κ h`, by
   the digit point of `Y`. What `(X, Y mod 3 ^ j)` and `(X + 3 Y, Y mod 3 ^ j)` both determine is
   `Z = (X mod 3 ^ (j + 1), Y mod 3 ^ j)`; the point `q³` makes up for the short range of `Y`. The
   three losses add, so `⟪w, 𝓘(Z)⟫ ≥ ρ² - 3 κ h`. As `‖𝓘(Z)‖ = ρ` and `‖w‖ ≤ ‖ζ‖`, this gives
   `ρ² - ‖ζ‖² ≤ 6 κ h` (`HasScales.exists_dist_sq_le`), and `ht (x s) ≤ 3 h` by step 1.
-/

open NumberField Discrete CatZeroCone Finset ParabolicBundle FiltrationCone ModP
  LatticeBox DigitProfile Function
open scoped NNReal House

noncomputable section

namespace DigitHeight.HeightScales

variable {F : Type} [Field F] [NumberField F] {n j : ℕ} (S : HeightScales F n)

/-- The number `q = 3 ^ U³`. The noise added to `V` and the second variable `Y` range over intervals
of lengths `q ^ 6` and `q ^ 4`. It is a power of `3` that is at least `3 ^ n` and `J`. -/
@[irreducible] def sideRatio : ℕ := 3 ^ S.U ^ 3

instance : NeZero S.sideRatio := ⟨by simp [sideRatio]⟩

theorem exp_le_sideRatio : Real.exp (S.U ^ 3) ≤ S.sideRatio := by
  grw [sideRatio, Nat.cast_pow 3, ← Nat.cast_pow S.U, ← Real.exp_one_pow, Real.exp_one_lt_three]
  rfl

theorem J_le_sideRatio : S.J ≤ S.sideRatio :=
  (S.J_le_exp.trans (Real.exp_le_exp.2 S.scales.le_monomial)).trans S.exp_le_sideRatio

variable {S} {l : ℝ≥0} {X Y : SampleSpace → ℤ}

-- Here `ω` is the basis `1` of `ℤ`, and `ι` reads an integer as a tuple over `𝓞 F` with one entry.
-- The weight `ϑ i` is one on `i` digits over `(l, 3 l]`.
local notation "ω" => Module.Basis.singleton Unit ℤ
local notation "ι" => algebraMap ℤ (Unit → 𝓞 F)
local notation "ϑ" i:max => fun _ : Unit => window i l (3 * l)

-- The weights of a pair: `j + 1` digits of the first entry and `j` digits of the second.
local notation "𝐚" => Sum.elim (ϑ (j + 1)) (ϑ j)

variable (hl : l ∈ Set.Icc 2⁻¹ (3 / 2))
include hl

/-! ### One more digit -/

/-- The weights one on `j + 1` and on `j` low digits for `μ ∈ (l, 3 l]` (`window`) have the shape of
the step from residues modulo `3 ^ j` to residues modulo `3 ^ (j + 1)` (`IsOneDigitExtension`): they
are sums of `j + 1` and `j` intervals of ratio `3` (`IsPeriodSum`) that differ in one digit. -/
theorem isOneDigitExtension_window : IsOneDigitExtension 3 j l (ϑ (j + 1)) (ϑ j) := by
  have pos : 0 < l := hl.1.trans_lt' (by norm_num)
  have fills (i) : IsPeriodSum 3 i (window i l (3 * l)) :=
    isPeriodSum_period Nat.prime_three (NNReal.coe_pos.2 pos) i
  exact
    { interlaced _ := interlaced_onLowDigits _ j.le_succ le_rfl
      left _ := fills _
      right _ := fills _
      lo_pos := pos
      gap := by grind [window_apply] }

section

variable (hj : j < n)
include hj

/-- The scales of `S` meet the size conditions (`HasScales`) of the step from `j < n` to `j + 1`
digits at the prime `3`, for one variable (`Unit`) and `1 / 2 ≤ l ≤ 3 / 2`. The bound for `3`, `j`
and the rank is `U ^ 3`, the boxes have the scale `q = 3 ^ U³`, the accuracy is `1 / U ^ 189`, the
loss of norm is `0`, and height costs `κ = 1 / (U ^ 64 Λ)`, where `Λ = U ^ 32 J` is the Lipschitz
constant of `ht`. -/
theorem hasScales_window :
    HasScales Unit 3 j l S.sideRatio (S.U ^ 189) (S.U ^ 3) 0 (1 / (S.U ^ 64 * S.Λ)) where
  sizes := by
    -- The prime is `3`, there are `j < n` periods, and the rank is one.
    have le : (10 + 3 + n + 1 : ℝ) ≤ S.U ^ 3 := S.scales.le_monomial
    calc 10 + 3 + j + 1 ≤ 10 + 3 + n + 1 := by omega
      _ ≤ S.U ^ 3 := mod_cast le
  eq_pow := by rw [sideRatio]
  pos := pow_pos S.U_pos _
  -- Here and in `cheap` a power of `U` is small against `J ≥ U ^ 4096`, and `Λ = U ^ 32 J`.
  large := by
    grw [Nat.cast_pow, ← S.J_le_sideRatio]
    exact (S.scales.le_monomial : 2 * (S.U ^ 189) ^ 8 ≤ S.J)
  small := by simp
  cheap := by
    grw [show (l : ℝ) ≤ 3 / 2 from hl.2]
    push_cast
    exact (S.scales.le_monomial : (1 / (S.U ^ 64 * S.Λ) * (3 / 2) : ℝ) ≤ 1 / (S.U ^ 189) ^ 18)

/-- One more digit, for a pair. Let `j < n` and `1 / 2 ≤ l ≤ 3 / 2`, and let the independent random
integers `X`, `Y` fill intervals of lengths `q ^ 6` and `q ^ 4`, where `q = sideRatio`
(`IsBoxPair`). Let `h` be the height of the digit point that gives the `j` low digits of `Y` the
weight one for `μ ∈ (l, 3 l]`. Then for some `s ∈ 𝓞 F` the point that gives this weight to `j + 1`
digits of `X + s Y` and `j` digits of `Y` has height at most `3 h + J / U ^ 32`, if all these pairs
(`taylorCoordsAt s`) have full norm. -/
theorem exists_ht_taylorCoordsAt_le (box : IsBoxPair ω S.sideRatio X Y)
    (full : ∀ s : 𝓞 F, S.HasFullNorm 𝐚 (taylorCoordsAt s ∘ concat (ι ∘ X) (ι ∘ Y))) :
    ∃ s : 𝓞 F, S.ht (S.digitPoint 𝐚 (taylorCoordsAt s ∘ concat (ι ∘ X) (ι ∘ Y))) ≤
      3 * S.ht (S.digitPoint (ϑ j) (ι ∘ Y)) + S.J / S.U ^ 32 := by
  -- Let height cost `κ`, where `κ Λ = 1 / U ^ 64`, and count at a prime over `3`.
  obtain ⟨𝔭, three : 𝔭.p = 3⟩ := exists_prime_above F 3
  have step : IsOneDigitExtension 𝔭.p j l (ϑ (j + 1)) (ϑ j) := three ▸ isOneDigitExtension_window hl
  set h := S.ht (S.digitPoint (ϑ j) (ι ∘ Y))
  obtain ⟨κ, κ_eq⟩ : ∃ κ : ℝ≥0, κ = 1 / (S.U ^ 64 * S.Λ) := exists_eq
  have scales : HasScales Unit 𝔭.p j l S.sideRatio (S.U ^ 189) (S.U ^ 3) 0 κ := by
    rw [three, κ_eq]
    exact hasScales_window hl hj
  -- The weights on `j` digits record the residues `π j` modulo `𝔮 ^ j`, where `𝔮 = (3)`.
  let 𝔮 := Ideal.span {(𝔭.p : ℤ)}
  let π (i) := Int.castRingHom (ZMod (𝔭.p ^ i))
  have ker (i) : RingHom.ker (π i) = 𝔮 ^ i := ZMod.ker_intCastRingHom_pow 𝔭.p i
  have records {V} (hV : DependsOnFinite V) (uniform : Uniform (π j ∘ V)) :
      𝔭.red (S.digitPoint (ϑ j) (ι ∘ V)) = 𝔭.red (info _ (π j ∘ V)) :=
    (step.right ()).red_digitPoint_eq_red_info ker hV uniform
  -- The ideal `𝔮` is `(q ^ 3, 3)`, and `3` is small against the boxes, as `3 ∣ q`.
  have generate : Ideal.span {(S.sideRatio ^ 3 : ℤ), ↑𝔭.p} = 𝔮 :=
    Ideal.span_pair_eq_span_right_iff_dvd.2 (mod_cast scales.p_dvd.pow three_ne_zero)
  have near : ‖algebraMap ℤ (𝓞 F) 𝔭.p‖₊ ≤ S.sideRatio ^ 3 := by
    simpa using mod_cast scales.p_le.trans (Nat.le_self_pow (by simp) _)
  have short : CoordLE ω ((𝔭.p : ℤ) • Y) (S.sideRatio ^ 5) := box.coordLE_natCast_smul scales.p_le
  -- So the cheapest lift `y s` of some digit point `x` is nearly as long as the norm `ρ` of the
  -- weights, and `x` has small height.
  let ρ := profileNorm 𝐚
  let W (s : 𝓞 F) := taylorCoordsAt s ∘ concat (ι ∘ X) (ι ∘ Y)
  let y (s) := cheapestLift S.Λ κ (S.limitDigitFiltration 𝐚 (W s))
  obtain ⟨s, long⟩ :
      ∃ s, 0 ≤ ‖y s‖ ^ 2 - ρ ^ 2 + 2 * (3 * (κ * h + (S.U ^ 3) ^ 20 / S.U ^ 189)) := by
    -- The right side bounds a squared distance.
    obtain ⟨_, ⟨s, close⟩, -⟩ := scales.exists_dist_sq_le (Λ := S.Λ) step box
      (ker := by rw [ker j, ker (j + 1), pow_succ']) generate short near full records
    exact ⟨s, (sq_nonneg _).trans (mod_cast close)⟩
  let x := S.digitPoint 𝐚 (W s)
  have cheap : 2 * (κ * S.ht x) ≤ ρ ^ 2 - ‖y s‖ ^ 2 + (κ * S.Λ) ^ 2 := by
    rw [profileNorm_sq, ← (full s).norm_sq_eq]
    exact two_mul_lipschitzHeight_le (full s).reduce_digitPoint
  -- Add the two bounds and divide by `2 κ`. As `Λ = U ^ 32 J`, each error is at most
  -- `κ J / U ^ 32`.
  have errors : 6 * ((S.U ^ 3) ^ 20 / S.U ^ 189) + (κ * S.Λ) ^ 2 ≤ 2 * (κ * (S.J / S.U ^ 32)) := by
    push_cast [κ_eq]
    exact S.scales.le_monomial
  have κ_pos : (0 : ℝ) < κ := by
    push_cast [κ_eq]
    positivity [S.U_pos, (S.scales.pos_of_isMonomial : (0 : ℝ) < S.Λ)]
  have sum : κ * S.ht x ≤ κ * (3 * h + S.J / S.U ^ 32) := by
    linarith only [cheap, long, errors]
  exact ⟨s, le_of_mul_le_mul_left sum κ_pos⟩

/-- The induction step. Give the low digits of a random rational integer the weight one for
`μ ∈ (l, 3 l]`, `1 / 2 ≤ l ≤ 3 / 2`. Let `|V| ≤ q ^ 4`, where `q = sideRatio` (`CoordLE`), and let
`V` have full norm for `j + 1 ≤ n` digits. Then there is a `Y` with `|Y| ≤ q ^ 4` and full norm for
`j` digits such that the height of the digit point of `V` is at most `3 h + J / U ^ 32`, where `h`
is that of `Y`. -/
theorem exists_ht_digitPoint_succ_le {V} (small : CoordLE ω V (S.sideRatio ^ 4))
    (full : S.HasFullNorm (ϑ (j + 1)) (ι ∘ V)) :
    ∃ Y, CoordLE ω Y (S.sideRatio ^ 4) ∧ S.HasFullNorm (ϑ j) (ι ∘ Y) ∧
      S.ht (S.digitPoint (ϑ (j + 1)) (ι ∘ V)) ≤
        3 * S.ht (S.digitPoint (ϑ j) (ι ∘ Y)) + S.J / S.U ^ 32 := by
  -- Take points `T`, `Y` of boxes, independent of `V`, and put `X = V + T`.
  have hV : DependsOnFinite V := full.dependsOnFinite.of_factorsThrough fun o o' eq =>
    Int.cast_injective (congrFun eq ())
  have short : CoordLE ω V (S.sideRatio ^ 5) :=
    small.mono (Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ 4))
  obtain ⟨T, Y, box, fresh : Independent (pair T Y) V⟩ := exists_isBoxPair hV short
  -- The pair `(X + s Y, Y)` is `(V + N s, Y)` with `N s`, `Y` independent of `V`. It has full norm,
  -- as `V` has and `Y` is uniform modulo `3 ^ j`.
  let N (s : 𝓞 F) := ι ∘ T + s • ι ∘ Y
  have split (s : 𝓞 F) :
      taylorCoordsAt s ∘ concat (ι ∘ (V + T)) (ι ∘ Y) = concat (ι ∘ V + N s) (ι ∘ Y) := by
    ext _ (_ | _) <;> simp [N, add_assoc]
  have apart (s) : Independent (ι ∘ V) (pair (N s) (ι ∘ Y)) :=
    fresh.symm.mono (.comp_left .rfl _) (by simp +contextual [FactorsThrough, N])
  have dvd : 3 ^ j ∣ S.sideRatio := (hasScales_window hl hj).pow_dvd j.le_succ
  have right : S.HasFullNorm (ϑ j) (ι ∘ Y) :=
    ((isOneDigitExtension_window hl).right ()).hasFullNorm_hom
      (C := ⟨ι, injective_of_subsingleton _, ω⟩) (box.uniformMod_right.mono (dvd.pow four_ne_zero))
  have whole (s) : S.HasFullNorm 𝐚 (concat (ι ∘ V + N s) (ι ∘ Y)) :=
    full.sumElim right (apart s) (by simp)
  -- Some pair obeys the bound, and removing `N s` and `Y` does not raise the height.
  obtain ⟨s, cheap⟩ := exists_ht_taylorCoordsAt_le hl hj box fun s => split s ▸ whole s
  rw [split, (whole s).digitPoint_sumElim] at cheap
  have removed : S.ht (S.digitPoint (ϑ (j + 1)) (ι ∘ V)) ≤
      S.ht (S.digitPoint (ϑ (j + 1)) (ι ∘ V + N s) ∔ S.digitPoint (ϑ j) (ι ∘ Y)) :=
    lipschitzHeight_le_of_independent full .rfl (apart s) (factorsThrough_pair_left ..)
      (dependsOnVar_digitPoint.pair_right _)
  exact ⟨Y, box.right.coordLE, right, removed.trans cheap⟩

end

/-- **Low digits of small integers have small height.** Let the random rational integer `V` have
`|V| ≤ q ^ 4`, where `q = sideRatio`. Give its `j ≤ n` low digits the weight one for `μ ∈ (l, 3 l]`
(`window`), `1 / 2 ≤ l ≤ 3 / 2`. If `V` has full norm for this weight, the height of its digit point
is at most `4 ^ j J / U ^ 32`. This is far below `J`, as `4 ^ j ≤ W ≤ U`. -/
theorem ht_digitPoint_window_le_pow (hj : j ≤ n) {V : SampleSpace → ℤ}
    (small : CoordLE ω V (S.sideRatio ^ 4)) (full : S.HasFullNorm (ϑ j) (ι ∘ V)) :
    S.ht (S.digitPoint (ϑ j) (ι ∘ V)) ≤ 4 ^ j * (S.J / S.U ^ 32) := by
  have J_pos := S.J_pos
  induction j generalizing V with
  | zero =>
    have zero : (ϑ 0) = 0 := by ext; simp [window_apply]
    rw [zero, S.digitPoint_zero]
    exact lipschitzHeight_zero.trans_le (by positivity)
  | succ j ih =>
    obtain ⟨Y, small_Y, full_Y, le⟩ := exists_ht_digitPoint_succ_le hl hj small full
    calc _ ≤ 3 * (4 ^ j * (S.J / S.U ^ 32)) + 4 ^ j * (S.J / S.U ^ 32) := by
          grw [le, ih (by omega) small_Y full_Y, add_le_add_iff_left]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      _ = _ := by ring

end DigitHeight.HeightScales
