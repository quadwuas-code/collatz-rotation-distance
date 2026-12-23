import New.ModP.Family.Lattice
import Lib.Analysis.TensorPowerTrick
import Lib.Probability.Resampling

/-!
# The squared norm of the information point is the entropy

This file justifies the name *entropy cone* and fixes all masses in the step *Digits*. `X` is an
entropy cone, with sum `∔`, and a local variable `Z` (a function of finitely many sites) has the
point `𝓘(Z) = info X Z`. On a finite set `Γ`, `infoComp X κ` is the family `E ↦ 𝓘(κ E)`, and `1` or
`𝓘[Γ]` is the family `𝓘 : E ↦ 𝓘(E)`. The mass of a family `y` is `⟪y, 𝓘⟫`.

Main result (`norm_info_sq`): `‖𝓘(Z)‖²` is the entropy `H(Z)`, in natural logarithms. For `Z`
uniform on `N` values, `‖𝓘(Z)‖²` grows with `N`, and its values at `N` and `N'` add up to that at
`N N'`; it is `log 2` for `N = 2` by an axiom, so it is `log N` (`norm_one_sq`). Any other `Z` is
`κ E` for a uniform `E`, and is reached through the *tables* of `κ`, the maps of `Γ` to itself that
keep each point in its fibre (`Table`). For `N = |Γ|`, counting gives
`log |tables| = N (log N - H(Z))`; with fibres of sizes `2` and `1` there are `4` tables, and
`H(Z) = log 3 - (2/3) log 2`. The bound `‖𝓘(Z)‖² ≤ H(Z)` comes from the Efron–Stein inequality, and
the reverse bound from subtracting `𝓘(Z)` from itself; see the two sections. Hence changes of small
entropy move points little (`dist_info_pair_le`). `New.Lift` and `New.Zeta` read this file.
-/

open Function Finset Real Discrete CatZeroCone
open Fintype (card)
open scoped NNReal RealInnerProductSpace

namespace ModP

variable {X : Type*} [CatZeroCone X] [EntropyCone X] {α β γ Γ Δ : Type}
  [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] {Z : SampleSpace → α} {Z' : SampleSpace → β}

/-! ### Functions of a uniform variable -/

/-- For uniform `E` we have `⟪𝓘(κ E), 𝓘(E)⟫ = ‖𝓘(κ E)‖ ^ 2`. -/
theorem inner_infoComp_one (κ : Γ → α) : ⟪infoComp X κ, 1⟫ = ‖infoComp X κ‖ ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, Uniform E := ⟨_, uniform_uniformVariable Γ⟩
  suffices ⟪info X E, info X (κ ∘ E)⟫ = ‖info X (κ ∘ E)‖ ^ 2 by
    simpa [← infoComp_apply _ hE, ← CenteredFamily.one_apply hE, inner_comm]
  apply le_antisymm
  · -- The point `𝓘(κ E)` is on `κ E`, so it sees no more of `𝓘(E)` than of itself.
    grw [inner_comm, hE.inner_info_le dependsOnVar_info (hE.dependsOnFinite.comp κ), inner_self]
  · exact norm_sq_le_inner_info hE.dependsOnFinite (.comp_left .rfl κ)

-- The family `E ↦ 𝓘(E)` on uniform variables with values in `Γ`.
local notation "𝓘[" Γ "]" => (1 : CenteredFamily X Γ)

/-! ### Uniform variables -/

open CenteredFamily in
/-- If `|Γ| ≤ |Δ|`, and `E`, `D` are uniform on `Γ`, `Δ`, then `‖𝓘(E)‖² ≤ ‖𝓘(D)‖²`. These are the
squared norms of the information families `1 = 𝓘[Γ]` and `1 = 𝓘[Δ]`. -/
theorem norm_one_sq_le_of_card_le (le : card Γ ≤ card Δ) : ‖𝓘[Γ]‖ ^ 2 ≤ ‖𝓘[Δ]‖ ^ 2 := by
  -- For an injection `f`, the restriction `r` of `𝓘[Δ]` along `f` absorbs `f E`, which determines
  -- `E`. So `r` lies above `𝓘[Γ]`, and it is no longer than `𝓘[Δ]`.
  obtain ⟨f⟩ := Embedding.nonempty_of_card_le le
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro (nonempty_commRing Γ) (nonempty_commRing Δ)
  let r := (𝓘[Δ]).restrict f
  have along : LeAlong f ((1 : ℝ≥0) • 1) r := by simpa using leAlong_joinAlong_left
  have above : (1 : ℝ≥0) • 𝓘[Γ] ≤ r := along.of_factorsThrough (f.injective.factorsThrough _)
  calc _ ≤ ‖r‖ ^ 2 := by simpa using norm_sq_le above
    _ ≤ _ := pow_le_pow_left₀ (CatZeroCone.norm_nonneg r) norm_restrict_le 2

/-- For `E` uniform among `N` values, `‖𝓘(E)‖ ^ 2 = log N`. The `one` of the name is the family `𝓘`,
written `1`. -/
theorem norm_one_sq : ‖𝓘[Γ]‖ ^ 2 = log (card Γ) := by
  -- This holds for a symbol with two values. Compare powers of `N` with powers of `2`.
  let Bit := Pattern {(2, 0)}
  have bit : ‖𝓘[Bit]‖ ^ 2 = log (card Bit) := by
    simp [Bit, ← CenteredFamily.norm_apply 1 (pattern _), uniform_pattern, info_pattern,
      EntropyCone.norm_point_sq]
  have power {Γ : Type} [Fintype Γ] [Nonempty Γ] (k : ℕ) :
      ‖𝓘[Fin k → Γ]‖ ^ 2 = k * ‖𝓘[Γ]‖ ^ 2 := by
    -- The coordinates of a uniform vector are orthogonal.
    let E := uniformVariable (Fin k → Γ)
    have hE : Uniform E := uniform_uniformVariable _
    have sum : 𝓘[Fin k → Γ] E = coneSum univ fun i => 𝓘[Γ] (E · i) := by
      simp [hE, hE.apply, info_tuple hE]
    rw [← CenteredFamily.norm_apply _ E, sum, ← inner_self, CenteredFamily.inner_coneSum_apply hE]
    simp [inner_self]
  have mono {Γ Δ : Type} [Fintype Γ] [Nonempty Γ] [Fintype Δ] [Nonempty Δ] (k j : ℕ)
      (le : card Γ ^ k ≤ card Δ ^ j) : k * ‖𝓘[Γ]‖ ^ 2 ≤ j * ‖𝓘[Δ]‖ ^ 2 := by
    rw [← power, ← power]
    exact norm_one_sq_le_of_card_le (by simpa)
  have two : 1 < card Bit := by simp [Bit]
  have ratio : ‖𝓘[Γ]‖ ^ 2 * log (card Bit) = ‖𝓘[Bit]‖ ^ 2 * log (card Γ) :=
    mul_log_eq_mul_log_of_pow_le_pow Fintype.card_pos two mono mono
  rwa [bit, mul_comm, mul_right_inj' (log_pos (mod_cast two)).ne'] at ratio

/-- The squared norm of `𝓘(Z)`, for a uniform `Z`, is the logarithm of the number of its values. -/
theorem _root_.Discrete.Uniform.norm_info_sq (hZ : Uniform Z) :
    ‖info X Z‖ ^ 2 = log (Nat.card α) := by
  have := hZ.nonempty
  have := @Fintype.ofFinite α hZ.finite
  rw [← CenteredFamily.one_apply hZ, CenteredFamily.norm_apply, norm_one_sq,
    Nat.card_eq_fintype_card]

/-! ### The upper bound

Let `E` be uniform on `N` points, `Z = κ E`, and `τ` a uniform table independent of `E`. To forget
part of the uniform variable `(E, τ)` is to project `𝓘(E, τ)`, and by Pythagoras' theorem the
squared distance moved is the squared norm lost.

1. Forgetting all of `τ` loses `log |tables| = N (log N - H(Z))`.
2. Forgetting the one entry `τ (E + s)` loses `log N - ‖𝓘(Z)‖²`. Indeed `(E, τ)` carries the same
   information as this entry `T` and an independent uniform table `A`, and what remains is
   `(κ T, A)`.
3. Given `E` the `N` entries are independent. So by the Efron–Stein inequality
   (`dist_condProj_sq_le_sum`) the first loss is at most the sum of the `N` others, and
   `‖𝓘(Z)‖² ≤ H(Z)`. -/

omit [Fintype Γ] [Nonempty Γ] in
/-- Let `E` and the tables `R s`, `s ∈ Γ`, be uniform and independent. The table that has at `E + s`
the entry of `R s` is uniform and independent of `E`. -/
theorem uniform_pair_table [AddGroup Γ] {κ : Γ → α} {E : SampleSpace → Γ}
    {R : SampleSpace → Γ → Table κ} (h : Uniform (pair E R)) :
    Uniform (pair E fun ω => (fun t => R ω (t - E ω) t : Table κ)) := by
  -- Shift the index by `E`, and then read the table with the index `t` at `t`.
  classical
  have reindex : Bijective fun ((e, r) : Γ × (Γ → Table κ)) => (e, fun t => r (t - e)) :=
    (Equiv.prodCongrRight fun e => (Equiv.subRight e).symm.arrowCongr (.refl (Table κ))).bijective
  have diagonal : IsBalanced fun (r : Γ → Table κ) => (fun t => r t t : Table κ) :=
    .piMap isBalanced_eval
  exact (h.comp (.of_bijective reindex)).comp (isBalanced_id.prodMap diagonal)

/-- **The upper bound.** The squared norm of the family `infoComp X κ`, that is of `𝓘(κ E)` for a
uniform variable `E`, is at most the entropy of `κ`. -/
theorem norm_infoComp_sq_le (κ : Γ → α) : ‖infoComp X κ‖ ^ 2 ≤ univ.entropy κ := by
  -- Take a uniform `E` and independent uniform tables `R s` of `κ` (maps that keep each point in
  -- its fibre), `s ∈ Γ`. Let `Y = (E, τ)`, where the table `τ` has at `E + s` the entry of `R s`;
  -- so to forget `R s` is to forget this entry.
  classical
  obtain ⟨_⟩ := nonempty_commRing Γ
  obtain ⟨E, R, h⟩ := exists_uniform_pair Γ (Γ → Table κ)
  let τ ω : Table κ := fun t => R ω (t - E ω) t
  let Y := pair E τ
  have hY : Uniform Y := uniform_pair_table h
  -- Change the coordinates at `E + s`: `T s` is the entry of `τ` there, and the table `B s` names
  -- the rest. The pair `(T s, B s)` is uniform, so `κ (T s)` and `B s` are independent.
  obtain ⟨A, coordinates, names⟩ := Table.exists_rest κ
  let T (s : Γ) ω : Γ := τ ω (E ω + s)
  let B (s : Γ) ω := A (E ω + s, τ ω)
  let W (s : Γ) := pair (κ ∘ T s) (B s)
  have hTB (s) : Uniform (pair (T s) (B s)) :=
    have shifted := coordinates.comp ((AddGroup.addRight_bijective s).prodMap bijective_id)
    (hY.comp (.of_bijective shifted) :)
  have norm_W (s) : ‖info X (W s)‖ ^ 2 = ‖infoComp X κ‖ ^ 2 + log (card (Table κ)) := by
    rw [((hTB s).independent.comp_left κ).norm_info_pair_sq, ← infoComp_apply _ (hTB s).fst,
      CenteredFamily.norm_apply, (hTB s).snd.norm_info_sq, Nat.card_eq_fintype_card]
  -- The variable `W s` is a function of `Y`. It depends only on `E` and the entries off `E + s`
  -- (`names`), and the entry at `t` comes from `R (t - E)`. So `W s` does not read `R s`.
  have known (s) : (W s).FactorsThrough Y :=
    .comp_left .rfl fun p : Γ × Table κ => (κ (p.2 (p.1 + s)), A (p.1 + s, p.2))
  have hides (s) : (W s).FactorsThrough (pair E fun ω (j : {j // j ≠ s}) => R ω j) := by
    intro ω ω' eq
    obtain ⟨index, others⟩ : E ω = E ω' ∧ ∀ j ≠ s, R ω j = R ω' j := by
      simpa [funext_iff] using eq
    refine names.2 ⟨congr($index + s), fun t (ne : t ≠ E ω + s) => ?_⟩
    simp [τ, ← index, others, sub_eq_iff_eq_add', ne]
  -- To forget one `R s` costs at most `‖𝓘(Y)‖² - ‖𝓘(W s)‖²`, where `log |Table κ|` cancels.
  have loss (s) : dist (info X Y) (info X (W s)) ^ 2 ≤ log (card Γ) - ‖infoComp X κ‖ ^ 2 := by
    simpa [hY.norm_info_sq, norm_W, log_mul, -Fintype.card_pi] using
      dist_info_sq_le (X := X) hY.dependsOnFinite (known s)
  -- To forget all of them drops the term `𝓘(τ)`, and costs `‖𝓘(τ)‖² = log |Table κ|`.
  have split : info X Y = info X τ ∔ info X E := (info_pair hY.independent).trans (coneAdd_comm ..)
  have forget : condProj E (info X τ ∔ info X E) = info X E :=
    hY.independent.symm.condProj_coneAdd_eq_right dependsOnVar_info dependsOnVar_info
  have efron_stein := calc log (card (Table κ))
    _ = dist (info X Y) (condProj E (info X Y)) ^ 2 := by
      rw [split, forget, dist_coneAdd_self, hY.snd.norm_info_sq, Nat.card_eq_fintype_card]
    _ ≤ ∑ s, dist (info X Y) (info X (W s)) ^ 2 :=
      dist_condProj_sq_le_sum h (dependsOnVar_info.mono fun _ _ eq => by simp_all [Y, τ])
        fun s => dependsOnVar_info.mono (hides s)
    _ ≤ card Γ * (log (card Γ) - ‖infoComp X κ‖ ^ 2) := by
      grw [loss, sum_const, card_univ, nsmul_eq_mul]
  -- Compare with the count `log |Table κ| = |Γ| (log |Γ| - H(κ))`.
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < card Γ)
  linarith [card_mul_entropy_add κ]

omit [Fintype Γ] in
/-- **A variable of small entropy has a short absorber.** Let `x ≤ ϱ 𝓘`, and let `D` be uniform.
Then every function of `ζ D` is absorbed in `x` by a family of norm at most `ϱ √H(ζ D)`. The proof
takes `D ↦ ϱ 𝓘(ζ D)`. -/
theorem CenteredFamily.exists_leAlong_norm_le [Finite Γ] {M : Type} [Finite M] [AddCommGroup M]
    {x : CenteredFamily X M} {ϱ : ℝ≥0} (h : x ≤ ϱ • 1) (κ : α → M) (ζ : Γ → α) {D}
    (hD : Uniform D) : ∃ y, LeAlong (κ ∘ ζ) x y ∧ ‖y‖ ≤ ϱ * √(entropy (ζ ∘ D)) := by
  have := Fintype.ofFinite Γ
  refine ⟨_, leAlong_infoComp h κ ζ, ?_⟩
  grw [CatZeroCone.norm_smul, hD.entropy_comp, le_sqrt_of_sq_le (norm_infoComp_sq_le ζ)]

/-! ### The lower bound

Exact subtraction is proved only for multiples of the uniform `𝓘`
(`exists_coneAdd_smul_one_eq`). The
first theorem gives a substitute for subtracting `𝓘(φ D)`, which lowers the mass by at least
`H(φ D)`. Apply it to the family `𝓘(φ D)` itself, whose mass is `‖𝓘(φ D)‖²`. The mass that remains
is not negative, so `0 ≤ ‖𝓘(φ D)‖² - H(φ D)`. -/

open CenteredFamily in
/-- **Subtracting `θ 𝓘(φ D)`, where `φ D` need not be uniform.** Let `y` absorb `φ` in `θ 𝓘` exactly
(`LeAlong φ (θ • 1) y`: to translate `E` by `φ D` fixes `θ 𝓘(E) ∔ y D`). Then some family `y'` has
two properties of the difference of `y` and `θ` times the family `D ↦ 𝓘(φ D)` (`infoComp X φ`).

1. The mass of `y'` is at most that of `y` less `θ H(φ)`.
2. Let `f` map into any finite abelian group. If `y` absorbs `f` in `x ∔ θ 𝓘`, then `y'` absorbs
   `f` in `x`. This also holds up to an error `δ`, a bound for the distance of the two sides in the
   definition of `LeAlong`.

For `φ = id` compare the exact difference of `exists_coneAdd_smul_one_eq`. -/
theorem CenteredFamily.LeAlong.exists_sub_infoComp {M : Type} [Finite M] [AddCommGroup M]
    {φ : Δ → M} {θ : ℝ≥0} {y : CenteredFamily X Δ} (h : LeAlong φ (θ • 1) y) :
    ∃ y' : CenteredFamily X Δ, ⟪y', 1⟫ + θ * univ.entropy φ ≤ ⟪y, 1⟫ ∧
      ∀ {N : Type} [Finite N] [AddCommGroup N] {f : Δ → N} {x δ},
        LeAlong f (x ∔ θ • 1) y δ → LeAlong f x y' δ := by
  -- The plan is to add to `y` enough information to subtract `θ 𝓘` exactly, twice, and to count
  -- masses. Let `τ` be a uniform table of `φ`, independent of the variable `E` of `y`. Let
  -- `T = τ E`, and let the table `A` name the rest (`Table.exists_rest`). Put `u = y E ∔ θ 𝓘(A)`
  -- and `v = θ 𝓘(T, E)`. To speak of absorbing, put any group laws on `Δ` and on the tables.
  classical
  obtain ⟨⟨_⟩, ⟨_⟩⟩ := And.intro (nonempty_commRing Δ) (nonempty_commRing (Table φ))
  obtain ⟨A, coordinates, names⟩ := Table.exists_rest φ
  have hA : IsBalanced A := isBalanced_snd.comp (.of_bijective coordinates)
  let u := y.comap _ isBalanced_fst ∔ (θ • 𝓘[Table φ]).comap A hA
  let T (p : Δ × Table φ) : Δ := p.2 p.1
  let w p := (T p, p.1)
  let v := θ • infoComp X w
  -- The sum `u ∔ v` absorbs `T` and `A`, so `(E, τ)`, in `θ 𝓘`. Write it as `z ∔ θ 𝓘(E, τ)`.
  have u_rest : LeAlong A (θ • 1) u := ((one_le_one.smul θ).comap_right hA).coneAdd_left _
  have v_entry : LeAlong T (θ • 1) v := (one_leAlong_infoComp Prod.fst w).smul θ
  have both : LeAlong (fun p => (T p, A p)) (θ • 1) (u ∔ v) :=
    (v_entry.coneAdd_left u).prodMk (u_rest.coneAdd_right v)
  have above : θ • 1 ≤ u ∔ v := both.of_factorsThrough (coordinates.1.factorsThrough _)
  obtain ⟨z, whole : z ∔ θ • 1 = u ∔ v⟩ := exists_coneAdd_smul_one_eq above
  -- As `v` absorbs all functions of `E`, the marginal `m` of `z` on `E` absorbs those that `u`
  -- absorbs.
  let m := z.map _ isBalanced_fst
  have marginal {N : Type} [Finite N] [AddCommGroup N] {f : Δ → N} {x δ}
      (le : LeAlong (f ∘ Prod.fst) x u δ) : LeAlong f x m δ := by
    have added : LeAlong (f ∘ Prod.fst) (x ∔ θ • 1) (z ∔ θ • 1) δ :=
      whole ▸ le.leAlong_coneAdd ((one_leAlong_infoComp (f ∘ Prod.snd) w).smul θ)
    exact added.of_add_smul_one.map_right
  -- Now `u` absorbs `φ E = φ T`, and the pair `(φ T, A)` determines `E` (`names`). So `u` absorbs
  -- `E`, and `m` is a sum `y' ∔ θ 𝓘`.
  have u_value : LeAlong (φ ∘ T) (θ • 1) u :=
    ((h.comap_right _).coneAdd_right _).congr fun p => (p.2 p.1).2.symm
  have index : LeAlong Prod.fst (θ • 1) u :=
    (u_value.prodMk u_rest).of_factorsThrough fun _ _ eq => (names.1 eq).1
  obtain ⟨y', sum : y' ∔ θ • 1 = m⟩ := exists_coneAdd_smul_one_eq (marginal index)
  -- Property 2: what `y` absorbs in `x ∔ θ 𝓘`, so do `u` and `m = y' ∔ θ 𝓘`; cancel `θ 𝓘`.
  refine ⟨y', ?_, fun le =>
    .of_add_smul_one (sum ▸ marginal ((le.comap_right _).coneAdd_right _))⟩
  -- Property 1: the marginal has no more mass than `z`. Take masses in `sum` and `whole`: they add,
  -- the mass of `𝓘(Z)` is `‖𝓘(Z)‖²`, and that of `θ 𝓘` on tables cancels.
  have forget : ⟪m, 1⟫ ≤ ⟪z, 1⟫ := by
    simpa using z.inner_map_add_comap_one_le bijective_id isBalanced_fst isBalanced_snd 0
  have mass_m : ⟪m, 1⟫ = ⟪y', 1⟫ + θ * ‖𝓘[Δ]‖ ^ 2 := by
    rw [← sum, inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_self]
  have masses := calc ⟪z, 1⟫ + θ * (‖𝓘[Δ]‖ ^ 2 + ‖𝓘[Table φ]‖ ^ 2)
    _ = ⟪z ∔ θ • 1, 1⟫ := by
      rw [← norm_prod_sq, one_prod_one, inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_self]
    _ = ⟪u, 1⟫ + ⟪v, 1⟫ := by rw [whole, inner_coneAdd_one]
    _ = ⟪y, 1⟫ + θ * ‖𝓘[Table φ]‖ ^ 2 + θ * ‖infoComp X w‖ ^ 2 := by
      simp [u, v, inner_coneAdd_one, CatZeroCone.inner_smul_left, inner_self, inner_infoComp_one]
  -- The pair `(T, E)` has at most the entropy `2 log |Δ| - H(φ)`.
  have pair_le : ‖infoComp X w‖ ^ 2 + univ.entropy φ ≤ 2 * ‖𝓘[Δ]‖ ^ 2 := by
    grw [norm_infoComp_sq_le w, norm_one_sq]
    exact entropy_pair_add_le isBalanced_fst fun p => (p.2 p.1).2
  linear_combination forget - mass_m + masses + (θ : ℝ) * pair_le

/-- The squared norm of the family `E ↦ 𝓘(κ E)` is the entropy of `κ`. -/
theorem norm_infoComp_sq (κ : Γ → α) : ‖infoComp X κ‖ ^ 2 = univ.entropy κ := by
  obtain ⟨_⟩ := nonempty_commRing Γ
  refine (norm_infoComp_sq_le κ).antisymm ?_
  -- The family `𝓘(κ E)` absorbs a chosen point `φ E` of the fibre of `E`, which determines `κ E`.
  -- Subtract `𝓘(φ E)`: some `y` has `mass y + H(φ) ≤ mass 𝓘(κ E)`, and `mass y ≥ 0`.
  let φ := invFun κ ∘ κ
  have above : LeAlong φ ((1 : ℝ≥0) • 1) (infoComp X κ) := by
    simpa using CenteredFamily.one_leAlong_infoComp _ κ
  obtain ⟨y, mass, -⟩ := above.exists_sub_infoComp
  calc univ.entropy κ
    _ ≤ univ.entropy φ := entropy_le_of_factorsThrough fun _ _ eq => by
      simpa [φ, invFun_eq] using congrArg κ eq
    _ ≤ ⟪y, 1⟫ + (1 : ℝ≥0) * univ.entropy φ := by
      simpa using y.zero_le.inner_one_le
    _ ≤ ⟪infoComp X κ, 1⟫ := mass
    _ = ‖infoComp X κ‖ ^ 2 := inner_infoComp_one κ

/-- **The squared norm of the information point is the entropy**: `‖𝓘(Z)‖² = H(Z)` for every local
variable `Z`. -/
theorem norm_info_sq (hZ : DependsOnFinite Z) : ‖info X Z‖ ^ 2 = entropy Z := by
  obtain ⟨I, κ, rfl⟩ := hZ.exists_eq_comp_pattern
  have hT := uniform_pattern I
  rw [← infoComp_apply _ hT, CenteredFamily.norm_apply, norm_infoComp_sq, hT.entropy_comp]

/-- For local `Z`, `Z'` the distance of `𝓘(Z, Z')` and `𝓘(Z')` is at most `√H(Z)`. -/
theorem dist_info_pair_le (hZ : DependsOnFinite Z) (hZ' : DependsOnFinite Z') :
    dist (info X (pair Z Z')) (info X Z') ≤ √(entropy Z) := by
  -- The squared distance is at most the conditional entropy `H(Z, Z') - H(Z')`.
  refine Real.le_sqrt_of_sq_le ?_
  grw [dist_info_sq_le (hZ.prodMk hZ') (factorsThrough_pair_right ..),
    norm_info_sq (hZ.prodMk hZ'), norm_info_sq hZ', entropy_pair_le hZ hZ', add_sub_cancel_right]

/-- If two local variables determine each other given a local `V`, their information points are
within `2 √H(V)`. -/
theorem dist_info_le_of_iff {V : SampleSpace → γ} (hZ : DependsOnFinite Z)
    (hZ' : DependsOnFinite Z')
    (hV : DependsOnFinite V) (h : ∀ ω ω', V ω = V ω' → (Z ω = Z ω' ↔ Z' ω = Z' ω')) :
    dist (info X Z) (info X Z') ≤ 2 * √(entropy V) := by
  -- Both are near the point of the pair with `V`.
  have same : info X (pair V Z) = info X (pair V Z') :=
    info_congr <| Setoid.ext fun ω ω' => by simpa [Setoid.ker_def] using h ω ω'
  grw [dist_triangle_left _ _ (info X (pair V Z)), dist_info_pair_le hV hZ, same,
    dist_info_pair_le hV hZ', two_mul]

end ModP
