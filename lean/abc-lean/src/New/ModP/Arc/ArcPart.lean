import New.ModP.Arc.KeepArc
import Lib.ValuedLattice.OuterMeasure

/-!
# The part of the characters over an arc

This is the main file of the folder `Arc`, in the mod `p` part of the proof (step 5, *Digits*); the
plan and the glossary are in `KeepArc`. For a Gaussian model mod `p` (`W` here, `G` in `KeepArc`),
indicators on `ℤ / p ^ n` play subgroups of characters and have a real dimension `val`, with
`val ⊤ = n log p`. We cut `⊤` along the circle `ℝ / ℤ`. The operator `T s t = keepArc s t` keeps
what of an indicator `Y` lies over the arc `[s, t)`, but obeys the laws of arcs only modulo `p Y`.
The *part* `e s t` over the arc (`arcPart`) is the greatest indicator that `T s t` fixes. If it
fixes `Y`, it fixes `p Y`, …, `p ^ n Y = 0`, so for fixed points an induction removes the error; for
`n = 1` there is none. As for an outer measure, the part `outerPart e U` over a set `U` is the meet
of the indicators that contain the parts over all small arcs about each point of `U ∩ [0, 1]`.

Main result (`val_outerPart_arcPart`): the part over a measurable `U ⊆ [0, 1]` has dimension
`n log p · vol U`. It is no larger, as disjoint arcs have disjoint parts and the dilation of
families (`dilate`) rotates the circle (`val_arcPart_le_val_arcPart_add`). It is no smaller, as the
parts span `⊤`: modulo `p Y`, `T s t Y` lies in the part over any arc longer at both ends, and an
induction removes `p Y`. Used by `SpectralMeasure.Main`.
-/

open Set Filter Topology MeasureTheory CatZeroCone MetricLattice CompleteMetricLattice
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.Indicator

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {s s' t t' : ℝ}

-- The operator `keepArc`, and the power of `p` with a real exponent.
local notation "T" => keepArc
local notation:max "p^" s:max => (p : ℝ≥0) ^ (s : ℝ)

variable {n k : ℕ} {Y Z : Indicator W.M.Filtration (ZMod (p ^ n))} {U V : Set ℝ}

-- The lattice `𝕃` of indicators on `ℤ / p ^ n`. The multiple `p Y`, written `p ⋆ Y`, is the image
-- of `Y` under `χ ↦ χ ∘ (p • ·) = p χ`. The number `val ⊤` equals
-- `n log p` (`val_eq_norm_sq`, `norm_one_sq`).
local notation "𝕃" => Indicator W.M.Filtration (ZMod (p ^ n))

variable (W n) in
/-- The part of the characters of `ℤ / p ^ n` over the arc `[s, t)` of `ℝ / ℤ`: the greatest fixed
point of the monotone map `keepArc s t` (Knaster–Tarski). It imitates the spectral subspace of a
unitary operator for an arc. -/
def arcPart (s t : ℝ) : 𝕃 := OrderHom.gfp ⟨T s t, fun _ _ => keepArc_le_keepArc le_rfl le_rfl⟩

local notation "e" => arcPart W n

/-- All of the part over an arc is kept over this arc. -/
theorem arcPart_le_keepArc : e s t ≤ T s t (e s t) := (OrderHom.map_gfp _).ge

/-- The part grows with the arc. -/
theorem arcPart_mono (left : s' ≤ s) (right : t ≤ t') : e s t ≤ e s' t' :=
  OrderHom.gfp.monotone fun _ => keepArc_le_keepArc left right le_rfl

/-- The map `χ ↦ χ ∘ φ` takes the part of the characters of `ℤ / p ^ n` over an arc into the part
of those of `ℤ / p ^ k` over this arc. -/
theorem restrict_arcPart_le (φ : ZMod (p ^ k) →+ ZMod (p ^ n)) :
    (e s t).restrict φ ≤ arcPart W k s t :=
  OrderHom.le_gfp _ (restrict_le_keepArc arcPart_le_keepArc φ)

/-- The map `χ ↦ χ ∘ φ` takes the part of the characters of `ℤ / p ^ n` over a set `U` (`outerPart`)
into the part of those of `ℤ / p ^ k` over `U`. -/
theorem restrict_outerPart_le (φ : ZMod (p ^ k) →+ ZMod (p ^ n)) (U) :
    (outerPart e U).restrict φ ≤ outerPart (arcPart W k) U := by
  -- If `Z` contains the parts for `k` over small arcs, its preimage contains those for `n`.
  have gc := gc_restrict_preimage W.M.Filtration φ
  refine le_sInf fun Z bound => gc.l_le (sInf_le fun x mem => ?_)
  filter_upwards [bound x mem] with δ below
  exact gc.le_u ((restrict_arcPart_le φ).trans below)

/-- A property of indicators that holds for `0` and passes from `p Z` to `Z` holds always, because
`p ^ n` kills `ℤ / p ^ n`. -/
@[elab_as_elim] theorem induction_on_restrict_nsmul {Q : 𝕃 → Prop} (Y) (bot : Q ⊥)
    (step : ∀ Z, Q (p ⋆ Z) → Q Z) : Q Y := by
  have power (j) : Q (p ^ j ⋆ Y) → Q Y := by
    induction j with
    | zero => simp
    | succ j ih => simpa only [restrict_nsmul_restrict_nsmul, ← pow_succ] using ih ∘ step _
  exact power n (by rwa [restrict_eq_bot (ZModModule.char_nsmul_eq_zero _)])

/-! ### Short arcs -/

/-- Let `t < s'` and `t' < s + 1`, so that the closed arcs `[s, t]` and `[s', t']` of the circle
`ℝ / ℤ` are disjoint. If all of `Y` is kept over the first arc (`Y ≤ T s t Y`, `keepArc`) and all
of `Z` over the second, then the indicators `Y` and `Z`, analogues of groups of characters, are
disjoint. -/
theorem disjoint_of_le_keepArc (left : t < s') (right : t' < s + 1) (hY : Y ≤ T s t Y)
    (hZ : Z ≤ T s' t' Z) : Disjoint Y Z := by
  -- The multiples `p Y` and `p Z` are kept too. So by induction on both indicators we may assume
  -- that `p Y` is disjoint from `Z`, and `Y` from `p Z`.
  induction Y using induction_on_restrict_nsmul generalizing Z with
  | bot => exact disjoint_bot_left
  | step Y ihY =>
  induction Z using induction_on_restrict_nsmul with
  | bot => exact disjoint_bot_right
  | step Z ihZ =>
  have meet := calc Y ⊓ Z
    _ ≤ T s t (Y ⊔ Z) ⊓ T s' t' (Y ⊔ Z) :=
      inf_le_inf (by grw [← le_sup_left, ← hY]) (by grw [← le_sup_right, ← hZ])
    _ ≤ p ⋆ Y ⊔ p ⋆ Z := (keepArc_inf_keepArc_le left right).trans_eq restrict_sup
  have apartY : Disjoint (p ⋆ Y) Z := ihY (restrict_le_keepArc hY _) hZ
  have apartZ : Disjoint Y (p ⋆ Z) := ihZ (restrict_le_keepArc hZ _)
  -- By the modular law `Y` meets `Z` inside `p Y`.
  have inside := calc Y ⊓ Z
    _ ≤ (p ⋆ Y ⊔ p ⋆ Z) ⊓ Y := le_inf meet inf_le_left
    _ = p ⋆ Y := by
      rw [sup_inf_assoc_of_le _ (Y.restrict_nsmul_le p), apartZ.symm.eq_bot, sup_bot_eq]
  exact disjoint_iff_inf_le.2 (apartY inside inf_le_right)

variable (Y) in
/-- Let `Y` be an indicator on `ℤ / p ^ n`, the analogue of a group of characters. Dilating its
family by `a ≠ 0` (`dilate`) and dividing by `a` gives the family of an indicator `Z` of the same
dimension `val`. For this map of families is monotone, keeps inner products and fixes the family
`𝓘` of all characters. -/
theorem exists_smul_family_eq_dilate {a : ℝ≥0} (ne : a ≠ 0) :
    ∃ Z : 𝕃, a • Z.family = Y.family.dilate a ∧ val Z = val Y := by
  let ρ (x : CenteredFamily W.M.Filtration (ZMod (p ^ n))) := a⁻¹ • x.dilate a
  have mono {x y} (le : x ≤ y) : ρ x ≤ ρ y := (le.dilate a).smul _
  have isometry (x y) : ⟪ρ x, ρ y⟫ = ⟪x, y⟫ := by
    simp [ρ, inner_smul_smul, inner_dilate, sq, mul_assoc, mul_left_comm _ (a : ℝ), ne]
  have one : ρ 1 = 1 := by simp [ρ, dilate_one, ne]
  have mass : ⟪ρ Y.family, 1⟫ = ⟪Y.family, 1⟫ := by rw [← isometry Y.family 1, one]
  let Z : 𝕃 :=
    { family := ρ Y.family
      le_self := mono le_self
      le_one := one ▸ mono Y.le_one
      inner_one := by rw [mass, ← inner_self, isometry, inner_self, Y.inner_one] }
  exact ⟨Z, smul_inv_smul₀ ne _, mass⟩

/-- **Rotation of the circle.** The part over the rotated arc `[s + r, t + r)` has at least the
dimension `val` of the part over `[s, t)`. -/
theorem val_arcPart_le_val_arcPart_add (r) : val (e s t) ≤ val (e (s + r) (t + r)) := by
  -- Let `a Z` be the dilation of `Y = e s t` by `a = p ^ r`.
  let Y := e s t
  let a := p^r
  have ne : a ≠ 0 := rpow_pos.ne'
  obtain ⟨Z, family_eq, val_eq⟩ := Y.exists_smul_family_eq_dilate ne
  have scale (s) : p^(s + r) • Z.family = (p^s • Y.family).dilate a := by
    rw [dilate_smul, ← family_eq, NNReal.rpow_add (NeZero.ne _), mul_smul]
  -- Dilate `p ^ s Y ≤ ⌈p ^ (t - 1) Y⌉`: all of `Z` is kept over the rotated arc.
  have dilated : (p^s • Y.family).dilate a ≤ ((p^(t - 1) • Y.family).dilate a).leastSaturating :=
    CenteredFamily.le_trans ((le_step_iff.1 arcPart_le_keepArc).dilate a)
      (dilate_leastSaturating_le ne)
  have kept : Z ≤ T (s + r) (t + r) Z :=
    le_step_iff.2 (by simpa only [add_sub_right_comm, scale] using dilated)
  exact val_eq.ge.trans (val_mono (OrderHom.le_gfp _ kept : Z ≤ e (s + r) (t + r)))

/-- The part over an arc shorter than `2⁻ᵏ` has at most the share `2⁻ᵏ` of the whole dimension
`val ⊤`. Indeed `2 ^ k` rotated copies of the arc fit disjointly on the circle, and their
parts are disjoint and have one dimension. The power of two comes from a proof by repeated
doubling. -/
theorem val_arcPart_le (k : ℕ) (short : t < s + 2⁻¹ ^ k) : val (e s t) ≤ 2⁻¹ ^ k * val (⊤ : 𝕃) := by
  induction k generalizing t with
  | zero => simpa using val_le_val_top _
  | succ k ih =>
    -- The arc and its rotation by `d = 2⁻ᵏ⁻¹` are disjoint and lie in an arc shorter than `2 d`.
    set d : ℝ := 2⁻¹ ^ (k + 1)
    have nonneg : 0 ≤ d := by positivity
    have double : 2⁻¹ ^ k = 2 * d := by ring
    have turn : (2⁻¹ : ℝ) ^ k ≤ 1 := by bound
    have apart : Disjoint (e s t) (e (s + d) (t + d)) :=
      disjoint_of_le_keepArc short (by linarith) arcPart_le_keepArc arcPart_le_keepArc
    have inside : e s t ⊔ e (s + d) (t + d) ≤ e s (t + d) :=
      sup_le (arcPart_mono le_rfl (by linarith)) (arcPart_mono (by linarith) le_rfl)
    have twice := calc val (e s t) + val (e s t)
      _ ≤ val (e s t) + val (e (s + d) (t + d)) := by grw [← val_arcPart_le_val_arcPart_add]
      _ = val (e s t ⊔ e (s + d) (t + d)) := by
        rw [← val_sup_add_val_inf, apart.eq_bot, val_bot, add_zero]
      _ ≤ 2 * d * val (⊤ : 𝕃) := by grw [val_mono inside, ih (by linarith), double]
    linarith

/-! ### Covers -/

/-- **What is kept over an arc lies in the part over a longer arc, modulo `p Y`.** Let `Y` be an
indicator on `ℤ / p ^ n`, the analogue of a group of characters, and `p ⋆ Y` its image under
multiplication by `p`. Let `T s t Y` be what `keepArc` keeps of `Y` over the arc `[s, t)`. It lies
in the join of `p ⋆ Y` and the greatest fixed point `e s' t'` of `T s' t'` (`arcPart`), for any arc
`[s', t')` that is longer at both ends. This is why the parts over small arcs span everything. -/
theorem keepArc_le_arcPart_sup (left : s' < s) (right : t < t') : T s t Y ≤ e s' t' ⊔ p ⋆ Y := by
  -- Take a minimal `Z ≤ T s t Y` with `T s t Y ≤ Z ⊔ p Y`. Split it along the longer arc and the
  -- complement of that arc. The complement is disjoint from `[s, t]`, so the second piece lies in
  -- `p Y`. Thus the first piece still spans; by minimality it is `Z`, so `T s' t'` fixes `Z`.
  have closed : IsClosed {Z | T s t Y ≤ Z ⊔ p ⋆ Y} := isClosed_le (by fun_prop) (by fun_prop)
  obtain ⟨Z, below, spans, minimal⟩ := exists_minimal_of_isClosed closed (T s t Y) (by simp)
  have inside : Z ≤ Y := below.trans keepArc_le
  have rest : T t' (s' + 1) Z ≤ p ⋆ Y := (le_inf (keepArc_le.trans below) (by grw [inside])).trans
    (keepArc_inf_keepArc_le right (by gcongr))
  have split : Z ≤ T s' t' Z ⊔ p ⋆ Y :=
    calc Z = T s' (s' + 1) Z := (keepArc_eq_self le_rfl).symm
      _ ≤ T s' t' Z ⊔ T t' (s' + 1) Z ⊔ p ⋆ Z := keepArc_le_sup t'
      _ ≤ _ := by grw [rest, restrict_mono inside, sup_right_idem]
  have fixed : Z ≤ T s' t' Z := minimal (spans.trans (sup_le split le_sup_right)) keepArc_le
  exact spans.trans (sup_le_sup_right (OrderHom.le_gfp _ fixed) _)

/-- Let `[s, t]` lie in `U` and in `[0, 1]`. The piece `T s t Y` of `Y` over the arc `[s, t)`
(`keepArc`) lies in the join of the multiple `p Y` and the part over `U` (`outerPart`), that is, the
meet of all `Z` that contain the parts over all small arcs about each point of `U ∩ [0, 1]`. -/
theorem keepArc_le_outerPart_sup (subset : Icc s t ⊆ U ∩ Icc 0 1) :
    T s t Y ≤ outerPart e U ⊔ p ⋆ Y := by
  -- Let `Z` contain the parts over all small arcs about each point. The relation
  -- `T x y Y ≤ Z ⊔ p Y` holds for near points and is transitive.
  refine le_outerPart_sup fun Z bound => ?_
  let R (x y) := T x y Y ≤ Z ⊔ p ⋆ Y
  have near (x) (mem : x ∈ Icc s t) : ∀ᶠ y in 𝓝 x, R x y ∧ R y x := by
    obtain ⟨δ, below, pos⟩ : ∃ δ, e (x - δ) (x + δ) ≤ Z ∧ 0 < δ :=
      ((bound x (subset mem)).and self_mem_nhdsWithin).exists
    have short {y y'} (left : x - δ < y) (right : y' < x + δ) : R y y' :=
      (keepArc_le_arcPart_sup left right).trans (sup_le_sup_right below _)
    filter_upwards [Ioo_mem_nhds (sub_lt_self x pos) (lt_add_of_pos_right x pos)] with y near
    exact ⟨short (by simpa) near.2, short near.1 (by simpa)⟩
  have trans (x y z) (first : R x y) (second : R y z) : R x z :=
    (keepArc_le_sup y).trans (sup_le (sup_le first second) le_sup_right)
  obtain lt | le := lt_or_ge t s
  · simp [keepArc_eq_bot lt]
  · exact isPreconnected_Icc.induction₂' R (near · · |>.filter_mono inf_le_left)
      (fun x y z _ _ _ => trans x y z) (left_mem_Icc.2 le) (right_mem_Icc.2 le)

/-- Only `⊤` contains the parts over all small arcs about each point of `[0, 1]`, one turn of the
circle. -/
theorem outerPart_arcPart_univ : outerPart e univ = ⊤ := by
  -- Over a full turn all of `Y` is kept, so `Y` lies in the part as soon as `p Y` does.
  refine top_unique (induction_on_restrict_nsmul ⊤ bot_le fun Y ih => ?_)
  calc Y = T 0 1 Y := (keepArc_eq_self (by simp)).symm
    _ ≤ outerPart e univ ⊔ p ⋆ Y := keepArc_le_outerPart_sup (by simp)
    _ ≤ _ := sup_le le_rfl ih

-- The Lebesgue measure on the unit interval.
local notation "ℓ" => Measure.real (volume.restrict (Icc (0 : ℝ) 1))

/-- **The dimension of a part.** For measurable `U`, the dimension of the part over `U` is the total
dimension `val ⊤ = n log p` times the Lebesgue measure of `U ∩ [0, 1]`. -/
theorem val_outerPart_arcPart (hU : MeasurableSet U) : val (outerPart e U) = val (⊤ : 𝕃) * ℓ U := by
  -- The parts over `U` and its complement span `⊤`, and each has at most its share.
  have le (U) : val (outerPart e U) ≤ val (⊤ : 𝕃) * ℓ U :=
    val_outerPart_le arcPart_mono val_arcPart_le U
  have span : val (⊤ : 𝕃) ≤ val (outerPart e U) + val (outerPart e Uᶜ) := by
    grw [← val_sup_le, ← outerPart_union, union_compl_self, outerPart_arcPart_univ]
  have rest : val (outerPart e Uᶜ) ≤ val (⊤ : 𝕃) * (1 - ℓ U) :=
    (le _).trans_eq (by rw [measureReal_compl hU]; simp)
  linarith [le U]

/-- For measurable sets the part over an intersection is the meet of the parts, as both dimension
and measure are modular. -/
theorem outerPart_arcPart_inter (hU : MeasurableSet U) (hV : MeasurableSet V) :
    outerPart e (U ∩ V) = outerPart e U ⊓ outerPart e V := by
  refine eq_of_le_of_val_le (outerPart_mono.map_inf_le U V) ?_
  rw [eq_sub_of_add_eq' (val_sup_add_val_inf ..), ← outerPart_union]
  simp only [val_outerPart_arcPart, hU, hV, hU.union, hU.inter]
  rw [← mul_add, ← measureReal_union_add_inter hV, mul_add, add_sub_cancel_left]

/-- **The weights of the least saturating family.** Let `p Y = 0`, as is always the case for
`n = 1`. Then `T s 1 Y` (`keepArc`) is the meet of `Y` with the part over the points `≥ s` of
`[0, 1]` (`outerPart` reads only the points in `[0, 1]`). By definition `T s 1 Y` is the `step` of
weight at least `p ^ s` of the filtration `⌈Y⌉` (`leastSaturating`), which rounds the weight `1` of
`Y` up. So `⌈Y⌉` has the weight `p ^ u` over the point `u`. -/
theorem keepArc_eq_outerPart_inf (killed : p ⋆ Y = ⊥) : T s 1 Y = outerPart e (Ici s) ⊓ Y := by
  -- The pieces `T s 1 Y` and `T 0 s Y` span `Y` and lie in disjoint parts. Use the modular law.
  have inside {s t U} (subset : Icc s t ⊆ U ∩ Icc 0 1) : T s t Y ≤ outerPart e U := by
    simpa [killed] using keepArc_le_outerPart_sup subset (Y := Y)
  have high := calc T s 1 Y
    _ = T (max s 0) 1 Y := by cases le_total s 0 <;> simp [*, keepArc_eq_self]
    _ ≤ outerPart e (Ici s) := inside (by grind)
  have low := calc T 0 s Y
    _ = T 0 (min s 1) Y := by cases le_total s 1 <;> simp [*, keepArc_eq_self]
    _ ≤ outerPart e (Iic s) := inside (by grind)
  have apart : outerPart e (Iic s) ⊓ outerPart e (Ici s) = ⊥ := by
    rw [← outerPart_arcPart_inter measurableSet_Iic measurableSet_Ici, Iic_inter_Ici, Icc_self]
    refine eq_bot_of_val_nonpos ((val_outerPart_arcPart (measurableSet_singleton s)).trans_le ?_)
    rw [Measure.real, measure_singleton, ENNReal.toReal_zero, mul_zero]
  have span : Y ≤ T s 1 Y ⊔ T 0 s Y := by
    simpa [keepArc_eq_self, killed, sup_comm] using keepArc_le_sup (r := 0) (t := 1) (Y := Y) s
  refine eq_of_le_of_inf_le_of_le_sup (le_inf high keepArc_le) ?_ (inf_le_right.trans span)
  grw [low, inf_le_left (b := Y), inf_comm, apart, bot_le]

end ModP.Indicator
