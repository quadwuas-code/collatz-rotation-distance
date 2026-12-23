import New.ModP.SpectralMeasure.Defs
import New.ModP.Saturation.PencilFibre

/-!
# Laws of digit filtrations in one variable

This file proves the laws through which later steps use the digit filtrations `ζ(a)` of a residue
modulo `p ^ n` (step 5 of the overview; setting and glossary in `SpectralMeasure.Defs`). Here
`a₀ ≥ a₁ ≥ ⋯` are functions of a real `μ`, and the step `θ` of `ζ(a)` consists of the characters `x`
with `pⁱ x` over the set `{aᵢ ≥ θ}` for all `i`. A law has two readings: for self-absorbing families
`x`, `y`, such as the `ζ(a)`, an additive `g` maps each step of `x` into that of `y` if and only if
`x(E + g D) ∔ y(D) = x(E) ∔ y(D)` for independent uniform `E, D` (`x ≤ y` along `g`, `LeAlong`).

* Shear (`filtration_leAlong_pow_mul`): `ζ(a) ≤ ζ(c)` along `p ^ k` if `aᵢ₊ₖ ≤ cᵢ`. For `n = 2`,
  `𝓘(E + p D) ∔ 𝓘(D mod p) = 𝓘(E) ∔ 𝓘(D mod p)`.
* Truncation (`filtration_onLowDigits_apply`): one weight `γ` on the `k ≤ n` lowest digits reads
  only `E mod p ^ k`.
* Freeness (`kernel_pow`, `restrict_filtration_onLowDigits`): put the weight `γ` on the `j + k ≤ n`
  lowest digits. Both the kernel of `p ^ k` and the image of `p ^ j` have this weight on the `k`
  lowest digits.
* Saturation (`leastSaturating_filtration_leAlong`): `⌈v⌉ ≤ v` along `p ^ (n - 1)` for the family
  `v` of the weight `𝔥 μ`. This starts the action of the Witt vectors (`Orbit.Lines`).
* Gram law (`inner_filtration`): `⟪ζ(a), ζ(b)⟫ = ∑_{i < n} ∫ aᵢ bᵢ dμ / μ`, over the interval of
  `periodMeasure`; so `ζ` is additive.
-/

open Function Discrete CatZeroCone MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace ModP.Indicator

noncomputable section

namespace ModP

namespace SpectralMeasure

open DigitProfile CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  (S : SpectralMeasure W 𝔥) {k n : ℕ} {a c : DigitProfile} {E : SampleSpace → ZMod (p ^ n)}
  {ϱ θ : ℝ≥0}

-- The filtrations, and the multiplication `P k` by `p ^ k`. On a family, `kernel (P k)` is the
-- kernel of `p ^ k` and `restrict (P k)` its image, step by step.
local notation "ζ" => S.filtration n
local notation "P" k:max => nsmulAddMonoidHom (p ^ k)

/-! ### Order -/

/-- **Shear.** If `a (i + k) ≤ c i` for `i + k < n`, then `ζ(a) ≤ ζ(c)` along `p ^ k`: the
multiplication by `p ^ k` maps each step of `ζ(a)` into that of `ζ(c)`. By definition (`LeAlong`),
the sum of filtrations `ζ(a)(E) ∔ ζ(c)(D)` at independent uniform residues `E`, `D` does not change
when `E` is translated by `p ^ k D`, whose digit `i + k` is the digit `i` of `D`. -/
theorem filtration_leAlong_pow_mul (h : ∀ i, i + k < n → a (i + k) ≤ c i) :
    (ζ a).LeAlong ((p : ZMod (p ^ n)) ^ k * ·) (ζ c) := by
  refine (leAlong_of_step (g := P k) fun θ _ => ?_).congr (by simp)
  simp only [step_filtration, le_digitPart_iff]
  intro i
  rw [Indicator.restrict_nsmul_restrict_nsmul, ← pow_add, add_comm]
  obtain lt | ge := lt_or_ge (i + k) n
  · exact S.restrict_digitPart_le (by grw [h i lt])
  · exact (Indicator.restrict_pow_eq_bot ge).trans_le bot_le

/-- `ζ` is monotone in the profile; only the digits below `n` matter. -/
theorem filtration_mono (h : ∀ i < n, a i ≤ c i) : ζ a ≤ ζ c :=
  (S.filtration_leAlong_pow_mul (k := 0) h).congr (by simp)

/-- The steps of `ζ(γ, γ, …)` are the parts over the sets `{γ ≥ θ}`. -/
theorem step_filtration_onAllDigits (γ : Profile) :
    (ζ (onAllDigits γ)).step θ = S.part n (γ.superlevel θ) := by
  rw [step_filtration]
  exact (S.digitPart_le_part le_rfl).antisymm
    (S.le_digitPart_iff.2 fun _ => Indicator.restrict_nsmul_le _)

/-- The digit profile `1`, the weight `1` on all digits, gives the family `𝓘` that records all of
`E`, also written `1`. -/
theorem filtration_one : ζ 1 = 1 := by
  -- On both sides the step `θ` is everything for `θ ≤ 1` and nothing for `θ > 1`.
  refine eq_of_step fun θ _ => (S.step_filtration_onAllDigits 1).trans ?_
  show S.part n (Profile.superlevel 1 θ) = step 1 θ
  obtain le | lt := le_or_gt θ 1
  · calc _ = ⊤ := by rw [Profile.superlevel_eq_top fun _ => le, map_top]
      _ = _ := (le_step_iff.2 (by grw [le, one_smul, Indicator.le_one])).antisymm le_top
  · calc _ = ⊥ := by rw [Profile.superlevel_eq_bot fun _ => lt, map_bot]
      _ = _ := (step_eq_bot (by rw [one_smul]) lt).symm

/-! ### The lowest digits -/

theorem filtration_onLowDigits_le (γ : Profile) : ζ (onLowDigits k γ) ≤ ζ (onAllDigits γ) :=
  S.filtration_mono fun i _ => onLowDigits_le_onAllDigits _ k i

/-- A residue modulo `p ^ n` has only `n` digits. -/
theorem filtration_onLowDigits_self (γ : Profile) : ζ (onLowDigits n γ) = ζ (onAllDigits γ) :=
  eq_of_le_of_ge (S.filtration_onLowDigits_le γ) (S.filtration_mono (by simp +contextual))

/-- Let `a` give the weight `γ` to the `k` lowest digits. The kernel of `p ^ k` on `ζ(a)`, whose
steps consist of the characters in the steps of `ζ(a)` that `p ^ k` kills, has the weight `γ` on
these digits and zero on the others. -/
theorem kernel_pow {γ : Profile} (eq : ∀ i < k, a i = γ) :
    (ζ a).kernel (P k) = ζ (onLowDigits k γ) := by
  -- Compare the indicators `e` below the steps `θ` of the two sides.
  refine eq_of_step fun θ pos => eq_of_forall_le_iff fun e => ?_
  -- If `p ^ k` kills `e`, only the digits below `k` matter, and there the weights agree.
  have agree (zero : p ^ k ⋆ e = ⊥) : e ≤ (ζ a).step θ ↔ e ≤ (ζ (onLowDigits k γ)).step θ := by
    simp only [step_filtration, S.le_digitPart_iff_of_killed zero]
    exact forall₂_congr fun i lt => by simp [eq, lt]
  -- On the right the digit `k` has weight at least `θ` nowhere, so `p ^ k` kills `e`.
  have killed (le : e ≤ (ζ (onLowDigits k γ)).step θ) : p ^ k ⋆ e = ⊥ := by
    have none : Profile.superlevel 0 θ = ⊥ := Profile.superlevel_eq_bot fun _ => pos
    rw [step_filtration, le_digitPart_iff] at le
    simpa [none] using le k
  rw [step_kernel pos, Indicator.le_kernel_iff]
  exact (and_congr_left agree).trans (and_iff_left_of_imp killed)

/-- Give the weight `γ`, a function of the parameter `μ`, to the `k` lowest digits. Then the step
`θ > 0` consists of the characters in the part over the set `{γ ≥ θ}` that `p ^ k` kills. -/
theorem step_filtration_onLowDigits (γ : Profile) (pos : 0 < θ) :
    (ζ (onLowDigits k γ)).step θ = (S.part n (γ.superlevel θ)).kernel (P k) := by
  rw [← step_filtration_onAllDigits, ← step_kernel pos, S.kernel_pow fun _ _ => rfl]

/-- **Truncation.** Let `E` be a uniform random residue modulo `p ^ n` and `k ≤ n`. The weight `γ`
on the `k` lowest digits of `E` gives the same filtration as the weight `γ` on all digits of
`E mod p ^ k`. -/
theorem filtration_onLowDigits_apply (hk : k ≤ n) (γ : Profile) (hE : Uniform E) :
    ζ (onLowDigits k γ) E = S.filtration k (onAllDigits γ) (ZMod.cast ∘ E) := by
  have pullback : ζ (onLowDigits k γ) =
      (S.filtration k (onAllDigits γ)).comap _ (isBalanced_reduction hk) :=
        eq_of_step fun θ pos => by
    rw [S.step_filtration_onLowDigits γ pos, ← restrict_eq_comap, step_restrict pos,
      step_filtration_onAllDigits, S.kernel_part hk]
  rw [pullback]
  exact comap_apply _ _ _ hE

/-- **Freeness.** The multiplication by `p ^ j` maps the filtration with the weight `γ` on the
`j + k ≤ n` lowest digits onto that with the weight `γ` on the `k` lowest digits; `restrict` takes
the image of each step. The analogue for free modules over `ℤ / p ^ n`: `p ^ j` maps the kernel of
`p ^ (j + k)` onto that of `p ^ k`. -/
theorem restrict_filtration_onLowDigits {j : ℕ} (le : j + k ≤ n) (γ : Profile) :
    (ζ (onLowDigits (j + k) γ)).restrict (P j) = ζ (onLowDigits k γ) :=
  eq_of_step fun θ pos => by
    simp only [step_restrict pos, S.step_filtration_onLowDigits γ pos, S.restrict_part_pow le]

/-- Let `E` and `V` be independent uniform residues. The filtration of `V` with the weight `γ` on
all digits absorbs translations by `z V`: once it is added, translating `E` by `z V` does not change
the filtration with the weight `γ` on the `k` lowest digits of `E`. -/
theorem filtration_add_mul_coneAdd (γ : Profile) {V} (hEV : Uniform (pair E V)) (z) :
    ζ (onLowDigits k γ) (fun ω => E ω + z * V ω) ∔ ζ (onAllDigits γ) V =
      ζ (onLowDigits k γ) E ∔ ζ (onAllDigits γ) V :=
  (leAlong_const_mul_of_le (S.filtration_onLowDigits_le γ) z).eq hEV

local notation "π" => (p : ZMod (p ^ n)) ^ (n - 1)

/-- **Saturation.** Let the weight `γ` be zero or `𝔥 μ` at each `μ`, for the unit `𝔥` of `S`; let
`v = ζ(γ, γ, …)` be the family with this weight on all digits, `⌈v⌉` its least saturating family
(`leastSaturating`) and `π = p ^ (n - 1)`. Then `⌈v⌉ ≤ v` along `π` (`LeAlong`), that is,
`⌈v⌉(E + π D) ∔ v(D) = ⌈v⌉(E) ∔ v(D)` for independent uniform `E`, `D`. So one filtration on `ℙ¹`
passes through all `v(E + a π D)`, `a ∈ 𝔽_p`, and `v(D)` pays for its degree. The factor `π` is
there because `π D` depends only on the lowest digit of `D`, where `step_leastSaturating` applies;
for `n = 1` it is `1`, and `⌈v⌉ = v`. -/
theorem leastSaturating_filtration_leAlong {γ : Profile}
    (full : ∀ μ, γ μ = 0 ∨ (γ μ : ℝ) = 𝔥 * μ) :
    (ζ (onAllDigits γ)).leastSaturating.LeAlong (AddMonoidHom.mulLeft π) (ζ (onAllDigits γ)) := by
  -- Let `Y` be the lowest digit over the support `U` of `γ`. Its least saturating family `c` is `γ`
  -- on this digit.
  let U : {U // MeasurableSet U} := ⟨_, measurableSet_support γ.measurable⟩
  let Y := (S.part n U).kernel (P 1)
  let c := ζ (onLowDigits 1 γ)
  have killed : p ⋆ Y = ⊥ := by simp [Y]
  have least : Y.family.leastSaturating = c := eq_of_step fun θ pos => by
    -- On `U` the weight is `𝔥 μ`, and off `U` it is zero, so less than `θ`.
    have sets : ⟨{μ | θ ≤ 𝔥 * μ}, by measurability⟩ ⊓ U = γ.superlevel θ := by
      ext μ
      suffices θ ≤ 𝔥 * μ ∧ γ μ ≠ 0 ↔ θ ≤ γ μ by simpa [U, Profile.superlevel]
      obtain zero | value := full μ
      · simp [zero, pos.ne']
      · simpa [← value] using fun le => (pos.trans_le le).ne'
    rw [S.step_leastSaturating pos killed, S.step_filtration_onLowDigits γ pos, ← inf_assoc,
      ← map_inf, sets]
  -- So `⌈c⌉ = c`. As `π v ≤ c ≤ v`, also `π ⌈v⌉ ≤ ⌈c⌉ = c ≤ v`.
  have idem : c.leastSaturating = c :=
    least ▸ leastSaturating_idem (congrArg Indicator.family killed)
  have below : (ζ (onAllDigits γ)).LeAlong (AddMonoidHom.mulLeft π) c :=
    S.filtration_leAlong_pow_mul fun i lt => by simp [show i < 1 by omega]
  have rounded : (ζ (onAllDigits γ)).leastSaturating.LeAlong (AddMonoidHom.mulLeft π) c :=
    idem ▸ below.leastSaturating
  exact rounded.trans (S.filtration_onLowDigits_le γ)

/-! ### Inner products -/

variable (n) in
/-- **Gram law.** The inner product of `ζ(a)` and `ζ(b)` is `∑_{i < n} ∫ aᵢ bᵢ dμ / μ`, with the
integrals over `(1 / 𝔥, p / 𝔥]` (`periodMeasure`). -/
theorem inner_filtration (a b : DigitProfile) :
    ⟪ζ a, ζ b⟫ = ∑ i ∈ .range n, ∫ μ, (a i μ * b i μ : ℝ) ∂periodMeasure p 𝔥 := by
  -- The steps `t` and `t'` meet in the subgroup of the sets `{aᵢ ≥ t, bᵢ ≥ t'}`.
  rw [inner_eq_integral, ← Profile.integral_integral_sum_superlevel]
  congr! 4 with t t'
  rw [step_filtration, step_filtration, ← digitPart_inf]
  exact S.val_digitPart n (.inf (a.antitone_superlevel _) (b.antitone_superlevel _))

/-- The inner product with a digit filtration is additive in the weights. -/
theorem inner_filtration_add (a b c : DigitProfile) :
    ⟪ζ a, ζ (b + c)⟫ = ⟪ζ a, ζ b⟫ + ⟪ζ a, ζ c⟫ := by
  simp [inner_filtration, mul_add, integral_add, Profile.integrable_mul, Finset.sum_add_distrib]

/-- Additivity: `ζ(a + c) = ζ(a) ∔ ζ(c)`. -/
theorem filtration_add : ζ (a + c) = ζ a ∔ ζ c := by
  apply eq_coneAdd_of_inner_eq_add <;> apply inner_filtration_add

/-- Homogeneity: `ζ(ϱ a) = ϱ ζ(a)`, as the product with `ζ(ϱ a)` is `ϱ` times that with `ζ(a)`. -/
theorem filtration_smul : ζ (ϱ • a) = ϱ • ζ a := by
  have inner_eq (c) : ⟪ζ (ϱ • a), ζ c⟫ = ϱ * ⟪ζ a, ζ c⟫ := by
    simp [inner_filtration, mul_assoc, integral_const_mul, Finset.mul_sum]
  apply eq_of_inner_self_le <;> simp only [CatZeroCone.inner_smul_left,
    CatZeroCone.inner_smul_right, inner_comm (ζ a), inner_eq, le_refl]

theorem filtration_zero : ζ 0 = 0 := by
  simpa using S.filtration_smul (ϱ := 0) (a := 0)

/-- Let `k ≤ j`, and let `k` be at most the number `n` of digits. The filtrations by the `j` and by
the `k` lowest digits, each with the weight `γ`, have `k` common digits, so their inner product is
`k ∫ γ² dμ / μ`. The integral is written as the squared norm of the filtration of a residue modulo
`p`. -/
theorem inner_filtration_onLowDigits {j : ℕ} (le : k ≤ j) (hk : k ≤ n) (γ : Profile) :
    ⟪ζ (onLowDigits j γ), ζ (onLowDigits k γ)⟫ = k * ‖S.filtration 1 (onAllDigits γ)‖ ^ 2 := by
  -- The digits from `k` on contribute nothing.
  rw [inner_filtration, ← Finset.sum_subset (Finset.range_mono hk) (by simp +contextual [not_lt.2])]
  simp +contextual [Finset.mem_range.1, le.trans_lt', ← inner_self, inner_filtration]

end SpectralMeasure

end ModP
