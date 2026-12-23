import New.Foundations.RankModule.Levels
import New.ModP.SpectralMeasure.Orbit.Splitting

/-!
# A linear torus nearly induces the orbit maps

The orbit maps of `Orbit.Splitting` act on filtrations, not on vectors. This file shows that linear
maps, which twist each graded piece by a power of `t`, nearly induce them; step 8 of the overview
composes these to translations by Witt vectors (`WittVanishing.JetDuality.WittAction.Translation`).
Let `W`, the module of `M`, be a space over the algebraic closure `K` of `𝔽_p` with a real grading
`n` (a `Splitting`); put `W_{≥ a} = n.up.step a` and `W_{< a} = n.below a`. For a filtration `y`
with steps `y_c`, `N_t y` is the fibre at `t` of the Harder–Narasimhan (HN) filtration for the three
weights `n.down, y, n.up` at `0, 1, ∞`; on `K²` with the degrees `0, 1` it turns the slope `c` into
`t c`.

For integer degrees one expects `N_t y = τ y`, where `τ` is `t ^ j` in degree `j`. Real and
unbounded degrees must be rounded and cut off: let `τ = n.torus r t` be `t ^ j` in degrees
`[j, j + 1)` for `0 ≤ j < r`, `t ^ r` in degrees `≥ r` and `1` in degrees `< 0`. Main result
(`torus_apply_mem_step_orbitMap`): if `N_1 y = y` (`HasOrbit`), then `τ` maps
`W_{≥ 0} ∩ (y_c + W_{≥ r})` into `(N_t y)_{c - 1} + W_{≥ r}`. Proof: replace `y` by `y ⊔ u`, where
`u` has the steps `W`, `W_{≥ r}`, `0` and the jumps `c - 1`, `c` (`orbitMap_sup`, which uses
`N_1 y = y`). Split `v = ∑ f_j` by degree, modulo `W_{≥ r}`. Then `∑ f_j X ^ j` is a section of
`O(r) ⊗ W` that respects the three weights up to rounding, with the values `v` at `1` and `τ v` at
`t` modulo `W_{≥ r}`, and values of such sections lie in the HN fibres
(`map_parabolicSections_le_step_fibre_hnFiltration`). Rounding down costs the shift by one.
-/

open Set Filter RankModule CatZeroCone RealFiltration ParabolicBundle OnePoint
open ValuedModule MetricLattice
open scoped NNReal Topology

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]}

local notation "K" => 𝔽̄_[p]

namespace RealFiltration.Splitting

variable {n : Splitting (M.Sub Unit)} {u y : M.Filtration} {t : 𝔽̄_[p]ˣ} {c : ℝ} {r : ℕ}
  {v : M.Carrier}

/-- **Twisting graded vectors by powers of `t`**, the core of `torus_apply_mem_step_orbitMap`. Grade
`W` by real degrees: `n.up.step a`, `n.below a` and `n.down.step (-a)` are the parts of degrees
`≥ a`, `< a` and `≤ a`. The step `y_c` of a filtration `y` is its part of weight `≥ c`. Let `N_t y`
be the fibre at `t` of the Harder–Narasimhan filtration on `ℙ¹` with the weights `n.down, y, n.up`
at `0, 1, ∞` (`orbitMap`), and let `y_{c - 1} = W`. If the vectors `f j` have degrees in
`[j, j + 1)` and `∑ f j ∈ y_c`, then `∑ t ^ j f j` lies in the span of the `(N_t y)_b` with
`b > c - 1`. -/
theorem sum_pow_smul_mem_iSup_step {f : Fin r → M.Carrier} (top : y.step (c - 1) = ⊤)
    (high : ∀ j : Fin _, f j ∈ (n.up.step j).toSubmodule)
    (low : ∀ j : Fin _, f j ∈ (n.below (j + 1)).toSubmodule)
    (hf : ∑ j, f j ∈ (y.step c).toSubmodule) :
    ∑ j : Fin _, (t : K) ^ (j : ℕ) • f j ∈
      (⨆ b > c - 1, (n.orbitMap t y).step b).toSubmodule := by
  -- Read `f` as the polynomial `∑ f j X ^ j`, a section of `O(r) ⊗ W` with these sums as its values
  -- at `1` and `t`. The degrees of `f j` exceed `j` by less than `1`; this excess is lost from `c`.
  obtain _ | r := r
  · simp
  let A := ⨆ b > c - 1, (n.orbitMap t y).step b
  have value (s : K) : moduleJet (s : OnePoint K) f 0 = ∑ j : Fin _, s ^ (j : ℕ) • f j := by
    simp [moduleJet, Matrix.onTuples, jetRow_apply, Polynomial.coeff_X_add_C_pow]
  -- Weight `c` at `1` puts the `k`-th Taylor coefficient into the step at `c - k`; by `top` this
  -- restricts only the value. At `∞` the Taylor coefficients are the `f j` in reverse order.
  have at_one : f ∈ (jetFiltration (1 : K) (r + 1) y).step c :=
    (mem_step_jetFiltration_of_step_eq_top (m := 1) (by simpa)).2 (by simpa [value] using hf)
  have at_infty : f ∈ (jetFiltration ∞ (r + 1) n.up).step r :=
    Sub.mem_comap.2 <| Sub.mem_box.2 fun j => by
      simpa [Matrix.onTuples, jetMatrix_infty_apply, step_shift, Nat.cast_sub j.is_le]
        using high j.rev
  -- Among such polynomials take those whose `j`-th coefficient has degrees `≤ j - a`, `a > -1`.
  -- They are also sections for the weight `n.down` at `0`, so their values at `t` lie in the span
  -- `A`.
  let Γ := (jetFiltration (1 : K) (r + 1) y).step c ⊓ (jetFiltration ∞ (r + 1) n.up).step r
  let D (a : ℝ) (j : Fin (r + 1)) := n.down.step (a - j)
  have bound (a : ℝ) (lt : -1 < a) : Sub.box (D a) ⊓ Γ ≤ A.comap (jetRow (t : K) (r + 1) 0) := by
    have at_zero : Sub.box (D a) = (jetFiltration (0 : K) (r + 1) n.down).step a := by
      rw [step_jetFiltration, jetMatrix_zero, Sub.comap_one]
    have sections : Sub.box (D a) ⊓ Γ =
        parabolicSections (zeroOneInfty K) ![n.down, y, n.up] ![a, c, r] (r + 1) := by
      simp [at_zero, Γ, Sub.ext_iff, parabolicSections, RankModule.mem_iInf, Fin.forall_fin_succ,
        coe_zeroOneInfty]
    have level : c - 1 < ∑ v, ![a, c, r] v - r := by
      linarith [show ∑ v, ![a, c, r] v = a + c + r from Fin.sum_univ_three _]
    rw [← Sub.map_le_iff_le_comap, sections]
    calc _ ≤ (n.orbitMap t y).step (∑ v, ![a, c, r] v - r) :=
          map_parabolicSections_le_step_fibre_hnFiltration ..
      _ ≤ A := le_iSup₂_of_le _ level le_rfl
  -- As `a` decreases to `-1`, the spaces `D a j` increase to the part with degrees `< j + 1`.
  let B := Sub.box fun j : Fin (r + 1) => n.below (j + 1)
  have lim (j : Fin _) : Tendsto (D · j) (𝓝[>] (-1)) (𝓝 (n.below (j + 1))) :=
    (n.down.tendsto_step_nhdsGT _).comp ((map_add_right_nhdsGT ..).trans (by rw [neg_add_rev])).le
  have boxes : Tendsto (fun a => Sub.box (D a) ⊓ Γ) (𝓝[>] (-1)) (𝓝 (B ⊓ Γ)) :=
    ((continuous_box.tendsto _).comp (tendsto_pi_nhds.2 lim)).inf_nhds tendsto_const_nhds
  have le : B ⊓ Γ ≤ A.comap (jetRow (t : K) (r + 1) 0) :=
    le_of_tendsto boxes (eventually_mem_nhdsWithin.mono bound)
  exact value t ▸ Sub.mem_comap.1
    (le (Sub.mem_inf.2 ⟨Sub.mem_box.2 low, Sub.mem_inf.2 ⟨at_one, at_infty⟩⟩))

-- The standing hypothesis `N_1 y = y`, which can fail (see `Splitting.HasOrbit`).
variable (orbit : n.HasOrbit y)
include orbit

/-- The orbit maps `N_t = n.orbitMap t` commute with adding graded subspaces, as the torus of a
grading does. Let `N_1 y = y` (the standing hypothesis `orbit`), and let all steps of `u` be graded
(`Splits`). Then `N_t (y ⊔ u) = N_t y ⊔ u`, where `⊔` adds the steps with the same index. -/
theorem orbitMap_sup (hu : n.Splits u) : n.orbitMap t (y ⊔ u) = n.orbitMap t y ⊔ u := by
  -- The orbit maps are monotone, `1`-Lipschitz and fix `u`. As `N_{1 / t}` undoes `N_t` at `y`, the
  -- map `N_t` keeps the distance of `y` and `u`, and so their join.
  have mono : Monotone (n.orbitMap t) := fun _ _ le =>
    fibre_hnFiltration_mono _ _ (by simp [Fin.forall_fin_succ, le])
  have contracts (s x x') : dist (n.orbitMap s x) (n.orbitMap s x') ≤ dist x x' :=
    (dist_fibre_hnFiltration_le ..).trans_eq (by simp [Fin.sum_univ_three])
  have back : n.orbitMap t⁻¹ (n.orbitMap t y) = y := by
    simpa [show n.orbitMap 1 y = y from orbit] using orbit.orbitMap_orbitMap 1 t⁻¹ t
  have kept : dist y u ≤ dist (n.orbitMap t y) (n.orbitMap t u) := by
    simpa only [back, orbitMap_eq_of_splits hu] using contracts t⁻¹ (n.orbitMap t y) u
  rw [(IsSortingLattice.map_sup_and_inf mono (contracts t) kept).1, orbitMap_eq_of_splits hu]

/-- **A torus nearly induces the orbit map.** Grade `W` by real degrees, let `N_t y` be the fibre at
`t` of the Harder–Narasimhan filtration with the weights `n.down, y, n.up` at `0, 1, ∞`
(`orbitMap`), and assume `N_1 y = y` (`HasOrbit`). Let the torus act by `t ^ j` in degrees
`[j, j + 1)` for `0 ≤ j < r`, and by `t ^ r` in degrees `≥ r`. Let `v` lie in `W_{≥ 0}` and in the
sum of `W_{≥ r}` and the step of `y` at `c`. Then the torus takes `v` into the sum of `W_{≥ r}` and
the step of `N_t y` at `c - 1`: rounding the degrees costs one step. -/
theorem torus_apply_mem_step_orbitMap (above : v ∈ (n.up.step 0).toSubmodule)
    (hv : v ∈ (y.step c ⊔ n.up.step r).toSubmodule) :
    n.torus r t v ∈ ((n.orbitMap t y).step (c - 1) ⊔ n.up.step r).toSubmodule := by
  -- Split `v` into its parts `f j` of degrees `[j, j + 1)`, `j < r`, and a part `a` in
  -- `Q = W_{≥ r}`. The torus only scales `a`, so it remains to treat `∑ t ^ j f j`.
  set Q := n.up.step r
  let f (j : Fin r) := n.level r j.castSucc v
  let a := n.level r (.last r) v
  have top : a ∈ Q.toSubmodule := level_apply_mem_step (l := .last r) fun _ => above
  have sum : ∑ j, f j = v - a := by
    rw [eq_sub_iff_add_eq, ← Fin.sum_univ_castSucc (n.level r · v), ← LinearMap.sum_apply,
      (n.completeOrthogonalIdempotents_level r).complete, one_apply_eq_self]
  rw [torus, LinearMap.sum_apply, Fin.sum_univ_castSucc]
  refine add_mem ?_ (le_sup_right (b := Q) (Submodule.smul_mem _ _ top))
  -- Replace `y` by `y ⊔ u`, where `u` has the steps `⊤, Q, ⊥` and the jumps `c - 1, c`.
  let u := (indicator Q).shift (c - 1)
  have graded : n.Splits u := Splits.shift (splits_iff_forall_step.1 (splits_left ..) r) _
  have steps (b) (lt : b > c - 1) :
      (n.orbitMap t (y ⊔ u)).step b ≤ (n.orbitMap t y).step (c - 1) ⊔ Q := by
    rw [orbitMap_sup orbit graded, step_sup]
    exact sup_le_sup (antitone_step _ lt.le) (by grind [step_shift, step_indicator, bot_le])
  refine iSup₂_le steps (sum_pow_smul_mem_iSup_step (f := f) ?top ?high ?low ?value)
  case top => simp [u, step_sup, step_shift, step_indicator]
  case high => exact fun j => level_apply_mem_step (l := j.castSucc) fun _ => above
  case low => exact fun j => level_apply_mem_below (l := j.castSucc) j.castSucc_ne_last
  case value =>
    simpa [sum, u, step_sup, step_shift, step_indicator, zero_lt_one.not_ge] using
      sub_mem hv (le_sup_right (b := Q) top)

end RealFiltration.Splitting
