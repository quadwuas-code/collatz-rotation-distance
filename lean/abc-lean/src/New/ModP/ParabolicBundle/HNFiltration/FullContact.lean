import New.ModP.ParabolicBundle.HNFiltration.Frobenius

/-!
# Full contact: the fibres determine the Harder–Narasimhan filtration

This file, a tool of step 5 of the overview (Digits), shows that over `K = 𝔽̄_p` the
Harder–Narasimhan (HN) filtration `h` on `ℙ¹` is determined by its fibres `h(s)`. This is not
obvious, as `h` is an ultralimit and no function on `ℙ¹`: the line through `(s, 1)` and the limit of
the lines through `(s ^ p ^ k!, 1)` differ, but have the same fibres. The weights `z v` of `h`, at
the marked points `ν v`, are filtrations of a rank module `M` over `K`.

The local parabolic degree at `s` measures the order of contact with the flag of a weight; the limit
of the lines `e₂ + u ^ m_k e₁`, with `u` a local coordinate, `m_k ≥ 1` and `m_k / p ^ k! → m`, gets
`min g m / 2` from the jump `g` on `K e₂`. The contact is *full* if it reaches its bound, the inner
product of weight and fibre; here, if `m ≥ g`. Off the marked points `h` has full contact with
`t h(s)` for small `t > 0` (`mul_norm_sq_le_localParabolicDegree`).

Main result (`tendsto_meanHNFiltration`): for distinct points `sᵢ` that are not marked, `h` is the
limit of `hₙ = (1 / n) HN(h(sᵢ) / n at sᵢ, for i < n²)`. So all but finitely many fibres determine
`h` (`hnFiltration_eq_of_eventually`). `New.ModP.CenteredPoint.Main` and
`New.ModP.SpectralMeasure.Orbit.Splitting` use this.
-/

open Filter Topology RankModule CatZeroCone CatZeroCone.Ultralimit RealFiltration
open scoped NNReal RealInnerProductSpace

/-- A property of all but finitely many elements of an infinite type is true along a sequence of
distinct elements. -/
theorem Filter.Eventually.exists_embedding {α : Type*} [Infinite α] {P : α → Prop}
    (h : ∀ᶠ a in cofinite, P a) : ∃ t : ℕ ↪ α, ∀ i, P (t i) :=
  let t := (frequently_cofinite_iff_infinite.1 h.frequently).natEmbedding
  ⟨t.trans (.subtype _), fun i => (t i).2⟩

namespace ParabolicBundle

open LimitBundleFiltration

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι : Type} [Fintype ι]

/-! ### Full contact

In this section `s` is not a marked point, `N` is the number of finite marked points, and `t ≥ 0`
satisfies `t N ≤ 1 + t`, that is, `t (N - 1) ≤ 1`. We mark `s` too, with the weight `t h(s)`.

Let the weights be integers. The step `a` of `h(s)` consists of values of sections. By Griffiths
transversality their `k`-th Taylor coefficient at `s` lies in the step `a - k (N - 1)` of `h(s)`;
the point `∞` is not counted, as a derivative in the affine coordinate loses no order of vanishing
there. As `t (N - 1) ≤ 1`, this coefficient lies in the step `t a - k` of `t h(s)`. So these
sections meet the condition of level `t a` at the new marked point, and their values lie in the step
`a + t a` of the new fibre. Thus the new fibre is `(1 + t) h(s)`, and the second-order bound
`norm_hnFiltration_sumElim_sq_le` allows such a gain in norm only with full contact. -/

variable {ν : ι ↪ OnePoint 𝔽̄_[p]} (z : ι → M.Filtration)

local notation "h" => hnFiltration ν z

section

-- Here `μ` lists the marked points and `s` (it is not the spectral parameter of step 5).
variable {s : OnePoint 𝔽̄_[p]} (off : s ∉ Set.range ν) {μ : ι ⊕ Unit ↪ OnePoint 𝔽̄_[p]}
  (hμ : ⇑μ = Sum.elim ν fun _ => s) {t : ℝ≥0}
  (le : t * {v | ν v ≠ .infty}.ncard ≤ 1 + t)
include off le

-- The enlarged weights: `z v` at `ν v` as before, and `t h(s)` at the new marked point `s`.
local notation "added" z:max =>
  Sum.elim z fun _ : Unit => t • LimitBundleFiltration.fibre (hnFiltration ν z) s

include hμ in
/-- Let all jumps of the weights `w v` at the marked points `ν v` be integers in `[-R, R]`, and let
`H` be the fibre of their Harder–Narasimhan filtration at a point `s` that is not marked. If `s` is
marked too, with the weight `t H`, the new fibre at `s` is `(1 + t) H`. The factor `t ≥ 0` has to be
small: `t (N - 1) ≤ 1`, where `N` of the points `ν v` are finite. -/
theorem fibre_hnFiltration_add_fibre_of_hasIntegerJumps {w : ι → M.Filtration} {R : ℕ}
    (jumps : ∀ v, (w v).HasIntegerJumps R) :
    (hnFiltration μ (added w)).fibre s = (1 + t) • (hnFiltration ν w).fibre s := by
  -- The means agree, so one inclusion suffices, step by step.
  refine (hasIntegerJumps_fibre_hnFiltration ν s jumps).eq_smul (by positivity)
    (by simp [mean_fibre_hnFiltration, mean_smul, add_mul, add_comm]) fun e => ?_
  -- The step `a` of the fibre `H` consists of the values of the sections `Γ` of degree `≤ e`.
  set H := (hnFiltration ν w).fibre s
  set N := {v | ν v ≠ .infty}.ncard
  set a : ℝ := (∑ _ : ι, R : ℕ) - e
  let Γ := parabolicSections ν w (fun _ => R) (e + 1)
  have values : H.step a = Γ.valuesAt s := by
    simpa only [← fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s jumps] using
      step_fibre_harderNarasimhanFiltration_of_notMem jumps off e
  -- By transversality their `k`-th Taylor coefficient at `s` lies in the step `a - k (N - 1)` of
  -- `H`.
  have jets {x} (hx : x ∈ Γ) {k : ℕ} (hk : k ≤ e) :
      moduleJet s x k ∈ (H.step (a - k * (N - 1))).toSubmodule := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have level : a - k * (N - 1) = ∑ _ : ι, (R : ℝ) - k * N - d := by
      simp [a]
      ring
    exact level ▸ jet_mem_step_fibre_hnFiltration off (j := 0) rfl hx nofun
  -- As `t (N - 1) ≤ 1`, it lies in the step `t a - k` of `t H`: they have the weight `t a` at `s`.
  have steps (k : ℕ) : H.step (a - k * (N - 1)) ≤ (t • H).step (t * a - k) := by
    refine (step_le_step_smul t ..).trans ((t • H).antitone_step ?_)
    linear_combination (k : ℝ) * (mod_cast le : (t * N : ℝ) ≤ 1 + t)
  -- So they are sections for the new weights, at levels `r` of sum `(1 + t) a + e`.
  let r : ι ⊕ Unit → ℝ := Sum.elim (fun _ => R) fun _ => t * a
  have sections : Γ ≤ parabolicSections μ (added w) r (e + 1) := fun x hx => by
    refine mem_parabolicSections.2 ?_
    rw [hμ]
    exact Sum.rec (mem_parabolicSections.1 hx) fun _ k lt => steps k (jets hx (by omega))
  have level : ∑ v, r v - e = (1 + t : ℝ≥0) * a := by
    simp [r, a]
    ring
  grw [values, sections, map_parabolicSections_le_step_fibre_hnFiltration, level]

include hμ in
/-- **Adding a fibre as a weight.** Let `h(s)` be the fibre, at a point `s` that is not marked, of
the Harder–Narasimhan filtration for the weights `z`. If `s` is marked with the weight `t h(s)`, the
fibre at `s` becomes `(1 + t) h(s)`. Here `t ≥ 0` and `t (N - 1) ≤ 1`, where `N` of the old marked
points are finite. -/
theorem fibre_hnFiltration_add_fibre :
    (hnFiltration μ (added z)).fibre s = (1 + t) • (h).fibre s := by
  -- The law is closed, and homogeneous for `1 / p ^ k!`.
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps => exact fibre_hnFiltration_add_fibre_of_hasIntegerJumps off hμ le jumps
  | scale =>
    filter_upwards [eventually_fibre_hnFiltration_inv_smul ν s,
      eventually_fibre_hnFiltration_inv_smul μ s] with k old new w eq
    let c := ((p : ℝ≥0) ^ k.factorial)⁻¹
    have data : added (c • w ·) = (c • (added w) ·) :=
      funext (Sum.rec (fun _ => rfl) (by simp [c, old, smul_comm t]))
    rw [data, new, old, eq, smul_comm]
  | closed =>
    have continuous : Continuous fun z : ι → M.Filtration => added z := continuous_pi <|
      Sum.rec continuous_apply fun _ => ((continuous_hnFiltration ν).fibre s).const_smul t
    exact isClosed_eq (by fun_prop) (by fun_prop)

/-- **Full contact.** Let `h` be the Harder–Narasimhan filtration for the weights `z`, with the
fibre `h(s)` at `s`. Let `s` not be a marked point, let `N` of the marked points be finite, and let
`t N ≤ 1 + t`. Then the local parabolic degree at `s` of `h` for the weight `t h(s)` is at least
`t ‖h‖²`, the largest value that Cauchy–Schwarz allows. -/
theorem mul_norm_sq_le_localParabolicDegree :
    t * ‖h‖ ^ 2 ≤ localParabolicDegree s (t • (h).fibre s) h := by
  -- Mark `s` with the weight `t h(s)`. The filtration gets the norm of its new fibre at `s`.
  let μ : ι ⊕ Unit ↪ OnePoint 𝔽̄_[p] := ⟨Sum.elim ν fun _ => s,
    ν.injective.sumElim (Function.injective_of_subsingleton _) fun v _ eq => off ⟨v, eq⟩⟩
  have norm_added : ‖hnFiltration μ (added z)‖ = (1 + t) * ‖h‖ := by
    rw [← norm_fibre_hnFiltration μ _ s, fibre_hnFiltration_add_fibre z off rfl le]
    simp [CatZeroCone.norm_smul, norm_fibre_hnFiltration]
  -- Put this into the second-order bound; the new weight has the norm `t ‖h‖`.
  have bound : ((1 + t) * ‖h‖) ^ 2 ≤
      ‖h‖ ^ 2 + 2 * localParabolicDegree s (t • (h).fibre s) h + (t * ‖h‖) ^ 2 := by
    simpa [norm_added, CatZeroCone.norm_smul, norm_fibre_hnFiltration] using!
      norm_hnFiltration_sumElim_sq_le μ z fun _ => t • (h).fibre s
  linarith

end

/-! ### Recovering the filtration from its fibres -/

/-- **The filtration is recovered from its fibres.** Take distinct points of `ℙ¹` that are not
marked; here the letter `t` names this sequence of points. Put `1 / n` times the fibre `h(t i)` at
`t i` for `i < n²`, and divide the Harder–Narasimhan filtration of these weights by `n`, the sum of
the `n²` factors (`meanHNFiltration`). The result tends to `h`. The factor `1 / n` is small enough
for full contact, and the sum `n` is large enough to make the error `deg h / n` tend to zero. -/
theorem tendsto_meanHNFiltration {t : ℕ ↪ OnePoint 𝔽̄_[p]} (off : ∀ i, t i ∉ Set.range ν) :
    Tendsto (fun n : ℕ => meanHNFiltration (fun i : Fin (n ^ 2) => (h).fibre (t i))
      (Fin.valEmbedding.trans t) (n : ℝ≥0)⁻¹) atTop (𝓝 h) := by
  -- Full contact makes `h` a near-maximiser of the parabolic degree for these weights, so it is
  -- near their mean (`dist_meanHNFiltration_sq_le`).
  refine Metric.tendsto_nhds.2 fun δ pos => ?_
  filter_upwards [eventually_gt_atTop (Fintype.card ι), (tendsto_const_div_atTop_nhds_zero_nat
    (2 * (h).degree)).eventually_lt_const (pow_pos pos 2)] with n large small
  have : NeZero n := ⟨large.ne_bot⟩
  let μ : Fin (n ^ 2) ↪ _ := Fin.valEmbedding.trans t
  let y (i) := (h).fibre (μ i)
  let c : ℝ≥0 := (n : ℝ≥0)⁻¹
  have few : {v | ν v ≠ .infty}.ncard ≤ n := (Set.ncard_le_card _).trans (by simpa using large.le)
  have node (i) : c * ‖h‖ ^ 2 ≤ localParabolicDegree (μ i) (c • y i) h :=
    mul_norm_sq_le_localParabolicDegree z (off i)
      (le_add_right (inv_mul_le_one_of_le₀ (mod_cast few) zero_le))
  -- Add up over the `n²` points; the factors `c` have the sum `n`.
  have total : (Fintype.card (Fin (n ^ 2)) * c : ℝ≥0) = (n : ℝ) := by simp [c, field]
  have contact : n * ‖h‖ ^ 2 - (h).degree ≤ parabolicDegree μ (c • y ·) h := by
    grw [parabolicDegree, ← node, ← total]
    simp [mul_assoc]
  have near : dist h (meanHNFiltration y μ c) ^ 2 ≤ 2 * (h).degree / n := by
    rw [← total] at contact ⊢
    exact dist_meanHNFiltration_sq_le (by simp [c, NeZero.ne])
      (isGradientOn_hnFiltration ν z).mem le_rfl (fun _ => (norm_fibre_hnFiltration ..).le) contact
  rw [dist_comm]
  exact lt_of_pow_lt_pow_left₀ 2 pos.le (near.trans_lt small)

variable {z}

/-- Two Harder–Narasimhan filtrations, for any marked points and weights, are equal if their fibres
agree at all but finitely many points. -/
theorem hnFiltration_eq_of_eventually {κ : Type} [Fintype κ] {μ : κ ↪ OnePoint 𝔽̄_[p]}
    {y : κ → M.Filtration} (eq : (h).fibre =ᶠ[cofinite] (hnFiltration μ y).fibre) :
    h = hnFiltration μ y := by
  -- Take distinct points `t i`, marked for neither, where the fibres agree.
  obtain ⟨t, ht⟩ : ∃ t : ℕ ↪ _, ∀ i, (h).fibre (t i) = (hnFiltration μ y).fibre (t i) ∧
      t i ∉ Set.range ν ∧ t i ∉ Set.range μ :=
    (eq.and ((Set.finite_range ν).eventually_cofinite_notMem.and
      (Set.finite_range μ).eventually_cofinite_notMem)).exists_embedding
  obtain ⟨same, off_ν, off_μ⟩ := by simpa only [forall_and] using ht
  -- Both filtrations are the limit of the same sequence, made from these fibres.
  refine tendsto_nhds_unique (tendsto_meanHNFiltration z off_ν) ?_
  simpa only [same] using tendsto_meanHNFiltration y off_μ

end ParabolicBundle

