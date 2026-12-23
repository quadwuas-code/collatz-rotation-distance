import New.ModP.NearlyUniform.Defs
import New.Lift.Pencil.Profiles
import New.Lift.DigitPoint.Basic

/-!
# Boxes of small integers are nearly uniform for low digits

This file, in step 6 (Lift) of the overview, shows that random integers far smaller than a large
prime `p` (the `P` of the other files) can replace uniform residues modulo a power of `p`.
`Residue.BoxPair` uses this to get full norm up to a small error for pairs of boxes. A stage `k` is
such a power, and `ζ k a` is the digit filtration there, the family on tuples of residues that gives
the digits the weights `a`. A random tuple `V` is *nearly uniform* for `x = ζ k a` up to `δ`
(`NearlyUniform`) if whatever knows what `x` reads of `V` is nearly as long as `x`: every `z` with
`x (E + V) ∔ z = x E ∔ z` for independent uniform `E` (`LeAlong`) has `‖z‖² ≥ ‖x‖² - δ`.

Near uniformity at almost all stages (for `stageUltrafilter`) and full norm up to a small error
imply each other for weights of compact support, so the
chain rule for defects gives one for full norm (`HasFullNorm.sumElim`). Main result
(`eventually_hasFullNorm_boxRep`): for weights of compact support, a uniform point of the box of
side `M` has full norm up to an error below every power of `1 / log M`. It is enough to find one
small natural number that works (`nearlyUniform_boxRep`). For weights on `j` digits there is one of
size `q ^ (4 j)` with the error `O(1 / q)` (`exists_nearlyUniformBelow`), by induction on `j` and,
for fixed `j`, descent from `2 q` to `q`.
1. A uniform class modulo `p ^ j` works without error (`nearlyUniformBelow_of_pow_le`).
2. Let `c` be `a` without its first weight. For uniform `X`, `Y` the filtrations `ζ k (a, c)` of the
   pairs `(X + s Y, Y)` are values of one filtration by subbundles on `ℙ¹` of bounded degree, so
   `q²` of them determine that of `(X, Y)` up to `O(1 / q)`
   (`eventually_exists_nearlyUniform_shear`).
3. Let independent `I`, `T` work for `a` and `c`, and take `(X, Y) = (I, T - ⌊I / q³⌋)`. Some
   `X + (q³ - s) Y` with `s < q²` works for `a`. The factor near `q³` cancels the top part of `I`,
   so the new number is about `q` times smaller.
-/

open Function Discrete CatZeroCone ParabolicBundle Finset ModP CenteredFamily DigitProfile
  LatticeBox
open scoped NNReal RealInnerProductSpace

/-- The size estimate for the descent in `exists_nearlyUniformBelow`: for large `q`, writing `x` in
the base `q³` and replacing the base by `s < q²` brings the bound `(2 q) ^ (e + 4)` down to
`q ^ (e + 4)`, with room for a summand up to `q ^ (e + 3)`. -/
theorem Nat.mod_add_mul_div_add_le {x y q s e : ℕ} (hx : x ≤ (2 * q) ^ (e + 4))
    (hy : y ≤ q ^ (e + 3)) (hs : s < q ^ 2) (large : 2 + 2 ^ (e + 4) ≤ q) :
    x % q ^ 3 + s * (x / q ^ 3) + y ≤ q ^ (e + 4) := by
  have pos : 0 < q := large.trans_lt' (by positivity)
  have remainder : x % q ^ 3 ≤ q ^ (e + 3) := by
    grw [x.mod_lt (by positivity), ← Nat.le_add_left]
  have quotient : x / q ^ 3 ≤ 2 ^ (e + 4) * q ^ (e + 1) :=
    Nat.div_le_of_le_mul (hx.trans_eq (by ring))
  calc _ ≤ (2 + 2 ^ (e + 4)) * q ^ (e + 3) := by
        grw [remainder, quotient, hs, hy]
        exact le_of_eq (by ring)
    _ ≤ _ := by grw [large, ← pow_succ']

namespace FiltrationCone

open SpectralMeasure NumberField Filter

variable {F κ Θ : Type} [Field F] [NumberField F] {A : FiltrationCone F} {k : Stage F} [Fintype κ]
  [Finite Θ] [Nonempty Θ] {a c : κ → DigitProfile} {δ : ℝ}

-- `ζ k a` is the digit filtration at the stage `k` for the weights `a`. `𝐏` reads pairs of tuples
-- `(X, Y)` as linear polynomials, `(𝐏).chart s` is the shear `(X + s Y, Y)`, and `𝐚` is the pair of
-- weights `(a, c)`.
local notation "ζ" => A.digitFiltrationModP
local notation "𝐏" => linearPolynomialCoords κ
local notation "𝐚" => Sum.elim a c

/-! ### Pairs of tuples -/

/-- A pair of tuples is nearly uniform for the weights `(a, c)` if and only if every family that
absorbs both tuples is nearly as long as both filtrations together. -/
theorem nearlyUniform_sumElim_iff {κ'} [Fintype κ'] {c : κ' → DigitProfile} {W : Θ → _} :
    (ζ k (Sum.elim a c)).NearlyUniform W δ ↔ ∀ y, LeAlong (W · ∘ .inl) (ζ k a) y →
    LeAlong (W · ∘ .inr) (ζ k c) y → ‖ζ k a‖ ^ 2 + ‖ζ k c‖ ^ 2 ≤ ‖y‖ ^ 2 + δ := by
  simp [NearlyUniform, piFiltration_leAlong_iff, ← inner_self (ζ k _), inner_piFiltration]

/-- The first member of a nearly uniform pair is nearly uniform. -/
theorem _root_.ModP.CenteredFamily.NearlyUniform.comp_inl {W : Θ → _}
    (h : (ζ k (Sum.elim a c)).NearlyUniform W δ) :
    (ζ k a).NearlyUniform (W · ∘ .inl) δ := fun y absorbs => by
  -- The join `u` of `ζ k c` and `y` absorbs both members.
  let u := (ζ k c).joinAlong y (W · ∘ .inr)
  have short : ‖u‖ ^ 2 ≤ ‖ζ k c‖ ^ 2 + ‖y‖ ^ 2 := LeAlong.zero_left.dist_joinAlong_sq_le ..
  linarith [nearlyUniform_sumElim_iff.1 h u absorbs.joinAlong_right leAlong_joinAlong_left]

variable (A) in
/-- **Some shear keeps near uniformity**, by interpolation on `ℙ¹`. Let the weights `𝐚 = (a, c)`
have compact support and `a₀ ≥ c₀ ≥ a₁ ≥ ⋯` (`IsPencilProfile`), and let `d` be large. At almost all
stages `k`, powers of a prime `p`, let `q² ≤ p`, so that there are `q²` distinct points modulo `p`.
If the residues of a pair `W = (X, Y)` over `𝓞 F` are nearly uniform for `ζ k 𝐚` up to `δ`, then for
each `b ∈ 𝓞 F` there is an `i < q²` such that those of `(X + (b - i) Y, Y)` are so up to
`δ + d / q`. -/
theorem eventually_exists_nearlyUniform_shear (h : IsPencilProfile a c) :
    ∀ᶠ d : ℕ in atTop, ∀ᶠ k in stageUltrafilter F, ∀ {q : ℕ} [NeZero q], q ^ 2 ≤ k.2.p →
      ∀ {Θ} [Finite Θ] [Nonempty Θ] {W : Θ → _} {δ}, (ζ k 𝐚).NearlyUniform (k.residue ∘ W) δ →
        ∀ b : 𝓞 F, ∃ i : Fin (q ^ 2),
          (ζ k 𝐚).NearlyUniform (k.residue ∘ (𝐏).chart (.some (b - i)) ∘ W) (δ + d / q) := by
  classical
  -- Let `r 𝐚` have small gaps, and let `d` be large against the degree bound `e`.
  obtain ⟨r, pos, gaps⟩ := (𝐏).exists_hasSmallGaps h.isCompactlySupported
  set e := (𝐏).orbitDegreeBound 𝐚
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop
    (2 * √(2 * e / r) * profileNorm 𝐚)] with d cost
  filter_upwards [eventually_isInRange h.isCompactlySupported,
    A.eventually_norm_sum_eq h.isCompactlySupported, eventually_le_depth F 1]
    with k hA norm_eq deep q _ room Θ _ _ W δ uniform b
  obtain ⟨_, _⟩ : NeZero k.1 ∧ NeZero r := ⟨.of_pos deep, .of_pos pos⟩
  let p := k.2.p
  -- If no shear works, short families `z i` absorb these pairs. Let `z i₀` be the longest.
  by_contra! none
  simp only [NearlyUniform, not_forall, not_le] at none
  choose z absorbs short using none
  obtain ⟨i₀, longest⟩ := Finite.exists_max (‖z ·‖)
  -- Place the `r z i` at the marked points `b - i`, and let `t` be the total weight. The fibre `w`
  -- at zero of their Harder–Narasimhan filtration absorbs `W` in a family `m` that is like
  -- `t ζ k 𝐚` up to the degree `e`.
  let ν : Fin (q ^ 2) ↪ OnePoint 𝔽̄_[p] := ⟨fun i => k.2.toResidue (b - i), fun i i' eq =>
    Fin.ext (CharP.natCast_injOn_Iio 𝔽̄_[p] p (i.2.trans_le room) (i'.2.trans_le room)
      (by simpa using eq))⟩
  let w := hnFibreInUnit k.1.factorial ν (r • z ·) (0 : 𝔽̄_[p])
  let t := r * q ^ 2
  -- The interpolation theorem applies with the weights `r 𝐚` at each point.
  have scaled (i : Fin (q ^ 2)) :
      LeAlong (k.residue ∘ (𝐏).chart (.some (b - i)) ∘ W) (ζ k (r • 𝐚)) (r • z i) := by
    simpa only [piFiltration_smul] using (absorbs i).smul r
  -- The chart at zero is the identity, and all `q²` points contribute alike to the two bounds.
  obtain ⟨m, fibre, large, small⟩ : ∃ m, LeAlong (k.residue ∘ W) m w ∧
      t * ‖ζ k 𝐚‖ ^ 2 - e ≤ ⟪ζ k 𝐚, m⟫ ∧ ‖m‖ ≤ t * ‖ζ k 𝐚‖ := by
    simpa [w, t, comp_def, (𝐏).chart_zero, profileNorm_smul, ← norm_eq, mul_assoc,
      mul_left_comm] using exists_leAlong_hnFibreInUnit (ν' := ν) (.linear h.interlaced) hA
        (fun _ => rfl) (fun _ => gaps.forcesLocalParabolicDegree_smul)
        (fun _ x => (hA x).smul r) scaled 0
  have norm_w : ‖w‖ ≤ t * ‖z i₀‖ := calc
    _ ≤ ∑ i, ‖r • z i‖ := norm_hnFibreInUnit_le ..
    _ ≤ ∑ _ : Fin (q ^ 2), r * ‖z i₀‖ :=
        sum_le_sum fun i _ => by grw [CatZeroCone.norm_smul, longest]
    _ = _ := by simp [t, mul_assoc, mul_left_comm]
  -- Divide by `t`. Then `m` is near `ζ k 𝐚`, so `w` is long; but it is no longer than `z i₀`.
  have divide {X} [CatZeroCone X] {x : X} {ρ} (le : ‖x‖ ≤ t * ρ) : ‖t⁻¹ • x‖ ≤ ρ := by
    rwa [CatZeroCone.norm_smul, NNReal.coe_inv, inv_mul_le_iff₀ (mod_cast NeZero.pos t)]
  have near : dist (ζ k 𝐚) (t⁻¹ • m) ≤ √(2 * e / t) :=
    Real.le_sqrt_of_sq_le (dist_inv_smul_sq_le (NeZero.pos t) le_rfl (divide small) large)
  have error : 2 * √(2 * e / t) * ‖ζ k 𝐚‖ ≤ d / q := calc
    _ = 2 * √(2 * e / r) * profileNorm 𝐚 / q := by
        simp [t, norm_eq, ← div_div]
        ring
    _ ≤ _ := by grw [cost]
  refine (short i₀).not_ge ?_
  calc ‖ζ k 𝐚‖ ^ 2 ≤ ‖t⁻¹ • w‖ ^ 2 + (δ + 2 * √(2 * e / t) * ‖ζ k 𝐚‖) :=
        uniform.norm_sq_le_of_leAlong (fibre.smul _) near
    _ ≤ ‖z i₀‖ ^ 2 + (δ + d / q) := by
        grw [divide norm_w, error]
        exact CatZeroCone.norm_nonneg _

/-! ### Full norm -/

section FullNorm

variable {ε ε' η : ℝ≥0} {T : SampleSpace → Θ} {u : Θ → κ → 𝓞 F}

/-- Let `a` have compact support and `T` be uniform. If the residues of `u T` are nearly uniform for
`ζ k a` up to `ε ^ 2 + o(1)`, then `u T` has full norm up to `ε`, as the terms of its limit digit
filtration absorb it. -/
theorem hasFullNorm_of_nearlyUniform (compact : IsCompactlySupported a) (hT : Uniform T)
    (near : ∀ γ > 0, ∀ᶠ k in stageUltrafilter F,
      (ζ k a).NearlyUniform (k.residue ∘ u) (ε ^ 2 + γ)) : A.HasFullNorm a (u ∘ T) ε := by
  -- The terms absorb `u T`, so at almost all stages they lose at most `ε ^ 2 + γ` of the squared
  -- norm of `ζ k a`. This passes to the limit.
  have loss (γ) (pos : γ > 0) :
      profileInner a a - ‖A.limitDigitFiltration a (u ∘ T)‖ ^ 2 ≤ ε ^ 2 + γ :=
    le_of_tendsto (A.tendsto_norm_sq_sub compact hT) <|
      (near γ pos).mono fun k hk => sub_le_iff_le_add'.2 (hk leAlong_joinAlong_left)
  exact ⟨compact, hT.dependsOnFinite.comp u, by linarith [le_of_forall_pos_le_add loss]⟩

/-- The converse of `hasFullNorm_of_nearlyUniform`, which loses a root: if `u T` has full norm up to
`ε`, its residues are nearly uniform for the digit filtrations `ζ k a` up to `2 ε ‖a‖ + o(1)`. -/
theorem HasFullNorm.eventually_nearlyUniform (h : A.HasFullNorm a (u ∘ T) ε) (hT : Uniform T) {γ}
    (pos : 0 < γ) : ∀ᶠ k in stageUltrafilter F,
      (ζ k a).NearlyUniform (k.residue ∘ u) (2 * (ε * profileNorm a) + γ) := by
  -- The roots of the losses of squared norm at the stages tend to a limit `δ ≤ ε`.
  obtain ⟨δ, δ_le, loss⟩ := h.exists_tendsto_sqrt_norm_sq_sub hT
  have limit : 2 * (δ * profileNorm a) < 2 * (ε * profileNorm a) + γ := by
    grw [δ_le]
    simpa
  filter_upwards [A.eventually_norm_sum_eq h.isCompactlySupported,
    ((loss.mul_const _).const_mul 2).eventually_le_const limit] with k norm_eq le
  exact nearlyUniform_restrictLoss.mono (by simpa only [restrictLoss, norm_eq] using le)

/-- **Chain rule for full norm.** Let `V` and `U` have full norm for `a` and `c` up to `ε` and `ε'`,
and let `V` be independent of `(V', U)`. Then the pair `(V + V', U)` has full norm for `(a, c)` up
to `√(2 ε ‖a‖ + 2 ε' ‖c‖)`. For `V' = 0` and no errors: independent vectors of full norm are jointly
of full norm. -/
theorem HasFullNorm.sumElim {κ'} [Fintype κ'] {c : κ' → DigitProfile} {V V' U}
    (h : A.HasFullNorm a V ε) (h' : A.HasFullNorm c U ε') (indep : Independent V (pair V' U))
    (le : 2 * (ε * profileNorm a) + 2 * (ε' * profileNorm c) ≤ η ^ 2) :
    A.HasFullNorm (Sum.elim a c) (concat (V + V') U) η := by
  -- Write `V = f T` and `(V', U) = (g K, g' K)` for a uniform pair `(T, K)`.
  obtain ⟨_, _, T, K, f, G, joint, rfl, eq⟩ := indep
  obtain ⟨g, g', rfl, rfl⟩ : ∃ g g', V' = g ∘ K ∧ U = g' ∘ K :=
    ⟨Prod.fst ∘ G, Prod.snd ∘ G, congr(Prod.fst ∘ $eq), congr(Prod.snd ∘ $eq)⟩
  obtain ⟨_, _⟩ := And.intro joint.fst.finite joint.fst.nonempty
  obtain ⟨_, _⟩ := And.intro joint.snd.finite joint.snd.nonempty
  let w (t : _ × _) := Sum.elim (f t.1 + g t.2) (g' t.2)
  have compact : IsCompactlySupported (Sum.elim a c) :=
    h.isCompactlySupported.sumElim h'.isCompactlySupported
  refine hasFullNorm_of_nearlyUniform (u := w) compact joint fun γ pos => ?_
  -- Modulo large primes the defects add: a family `z` that absorbs both members of the pair is
  -- nearly as long as the two digit filtrations together.
  filter_upwards [h.eventually_nearlyUniform joint.fst (half_pos pos),
    h'.eventually_nearlyUniform joint.snd (half_pos pos)] with k hV hU
  refine nearlyUniform_sumElim_iff.2 fun z first second => ?_
  grw [add_comm, hV.norm_sq_add_le (κ := k.residue ∘ g) hU second
    (first.congr (by simp [w, funext_iff])), ← le]
  exact le_of_eq (by ring)

end FullNorm

/-! ### Small natural numbers -/

variable {a : Unit → DigitProfile} {j q L : ℕ} {l l' : ℝ}

variable (A k a L) in
/-- Some random natural number `I ≤ L` has residues at the stage `k` that are nearly uniform for
`ζ k a` up to `δ`. -/
def NearlyUniformBelow (δ : ℝ) : Prop :=
  ∃ (Θ : Type) (_ : Finite Θ) (_ : Nonempty Θ) (I : Θ → ℕ),
    (∀ t, I t ≤ L) ∧ (ζ k a).NearlyUniform (Nat.cast ∘ I) δ

/-- If the weights `a` vanish off the `j` lowest digits (and off an interval `(l, l']`, which plays
no part) and `p` is the prime of the stage `k`, some random number below `p ^ j ≤ L` is nearly
uniform for `ζ k a` up to any `δ ≥ 0`. -/
theorem nearlyUniformBelow_of_pow_le (inside : ∀ x, (a x).IsSupportedIn (window j l l'))
    (le : k.2.p ^ j ≤ L) (nonneg : 0 ≤ δ) : A.NearlyUniformBelow k a L δ := by
  -- Divide the least representative of a residue `t` by `p ^ j`, with remainder `I t` and quotient
  -- `Q t`.
  let p := k.2.p
  let I (t : Unit → ZMod (p ^ k.1)) := (t ()).val % p ^ j
  let Q (t : Unit → ZMod (p ^ k.1)) : ZMod (p ^ k.1) := ((t ()).val / p ^ j :)
  have division (t) : I t + p ^ j * Q t = t () := by
    rw [← (t ()).natCast_zmod_val, ← (t ()).val.mod_add_div (p ^ j)]
    simp [I, Q]
  -- Weights on `j` digits do not see multiples of `p ^ j`.
  let S := A.spectralMeasure k
  have high (i) : LeAlong (AddMonoidHom.mulLeft ((p : ZMod _) ^ j)) (S.filtration k.1 (a i)) 0 := by
    rw [← S.filtration_zero]
    exact S.filtration_leAlong_pow_mul fun i' _ μ =>
      ((inside i).apply_eq_zero_of_le (j.le_add_left i') μ).le
  -- So a family `z` that absorbs the remainder absorbs the whole residue, which is uniform.
  refine ⟨_, inferInstance, inferInstance, I, fun _ => (Nat.mod_lt _ (NeZero.pos _)).le.trans le,
    fun z absorbs => ?_⟩
  have multiples : LeAlong (fun t _ => p ^ j * Q t) (ζ k a) z :=
    piFiltration_leAlong_iff.2 fun i => (high i).trans (f := Q) .zero_left
  have whole : ζ k a ≤ z := (absorbs.add multiples).congr fun t => funext fun _ => division t
  linarith [norm_sq_le whole]

variable (A) in
/-- **Small numbers that act like uniform residues.** Let the weights `a` be zero except on the `j`
lowest digits and for `μ ∈ (l, l']`, `l > 0`. There is a constant `c` such that at almost all stages
`k`, for all `q > c`, some random natural number up to `q ^ (4 j)` is nearly uniform for `ζ k a` up
to `c / q`. -/
theorem exists_nearlyUniformBelow (pos : 0 < l)
    (inside : ∀ x, (a x).IsSupportedIn (window j l l')) : ∃ c : ℕ, ∀ᶠ k in stageUltrafilter F,
      ∀ q > c, A.NearlyUniformBelow k a (q ^ (4 * j)) (c / q) := by
  -- Induct on the number `j` of digits. For fixed `j` descend in the size of the numbers: large
  -- ones work without error, and a shear passes from `2 q` to `q`.
  induction j generalizing a with
  | zero =>
    exact ⟨0, .of_forall fun _ _ _ => nearlyUniformBelow_of_pow_le inside le_rfl (by simp)⟩
  | succ j ih =>
  -- The claim holds, with a constant `c`, for weights `a'` on `j` digits interlaced with `a`. A
  -- shear costs `d / q`.
  choose a' interlaced inside' using fun x => (inside x).exists_interlaced
  obtain ⟨c, lower⟩ := ih inside'
  have pencil : IsPencilProfile a a' := ⟨⟨pos, inside⟩, interlaced⟩
  obtain ⟨d, shear, lt_d⟩ := ((A.eventually_exists_nearlyUniform_shear pencil).and
    (eventually_gt_atTop (2 ^ (4 * j + 4)))).exists
  use 2 * (c + d)
  filter_upwards [lower, shear] with k lower shear q lt
  -- Induct downward in `q`, from the `q` with `q² > p`.
  induction he : k.2.p - q using Nat.strong_induction_on generalizing q with | _ e claim
  have large : 2 + 2 ^ (4 * j + 4) ≤ q := by omega
  have one_lt : 1 < q := le_of_add_le_left large
  obtain few | room := lt_or_ge k.2.p (q ^ 2)
  · refine nearlyUniformBelow_of_pow_le inside ?_ (by positivity)
    grw [few, ← pow_mul, show 2 ≤ 4 by simp]
  -- Otherwise `2 q` is nearer to `p` than `q`. Take independent numbers, `I` for `a` at `2 q` and
  -- `T` for `a'` at `q`. By the chain rule the pair `W = (I, T - Q)` is nearly uniform, where
  -- `Q = ⌊I / q³⌋`.
  have closer : k.2.p - 2 * q < e := by lia [lt_self_pow₀ one_lt one_lt_two]
  obtain ⟨Θ, _, _, I, I_le, hI⟩ := claim _ closer (2 * q) (by omega) rfl
  obtain ⟨Θ', _, _, T, T_le, hT⟩ := lower q (by omega)
  let Q (t) := I t / q ^ 3
  let W (t : Θ' × Θ) : Unit ⊕ Unit → 𝓞 F := Sum.elim (I t.2) (T t.1 - Q t.2)
  have pair : (ζ k (Sum.elim a a')).NearlyUniform (k.residue ∘ W)
      ((2 * (c + d) : ℕ) / (2 * q : ℕ) + c / q) :=
    nearlyUniform_sumElim_iff.2 fun _ first second => hT.norm_sq_add_le (κ := (-Q ·)) hI
      (first.congr (by simp [W, funext_iff]))
      (second.congr (by simp [W, funext_iff, sub_eq_add_neg]))
  -- So is `(I', T - Q)` for some `s < q²`, where `I' = I + (q³ - s) (T - Q)`, and then `I'`. This
  -- is a small natural number, as `I - q³ Q` is the remainder of `I`.
  have : NeZero q := .of_gt one_lt
  obtain ⟨s, sheared⟩ := shear room pair (q ^ 3)
  let I' (t : Θ' × Θ) := I t.2 % q ^ 3 + s * Q t.2 + (q ^ 3 - s) * T t.1
  have eq (t) : (I t.2 + (q ^ 3 - s) * (T t.1 - Q t.2) : ZMod (k.2.p ^ k.1)) = I' t := by
    have s_le : s ≤ q ^ 3 := by grw [s.2, Nat.le_succ 2]
    rw [← (I t.2).mod_add_div (q ^ 3)]
    push_cast [I', s_le]
    ring
  have small (t) : I' t ≤ q ^ (4 * j + 4) :=
    Nat.mod_add_mul_div_add_le (I_le _) (by grw [T_le, Nat.sub_le, pow_add, mul_comm]) s.2 large
  refine ⟨_, inferInstance, inferInstance, I', small, ?_⟩
  convert sheared.comp_inl using 1
  · simp [W, funext_iff, eq]
  · -- The errors add up to `2 (c + d) / q`.
    push_cast
    ring

/-! ### Boxes in a ring -/

variable {R ι : Type} [CommRing R] [Algebra R (𝓞 F)] [Fintype ι] {ω : Module.Basis ι ℤ R}

-- `φ` reads elements of `R` as tuples of length one over `𝓞 F`.
local notation "φ" => algebraMap R (Unit → 𝓞 F)

/-- **From one small number to boxes.** Let `R` be a ring that maps to `𝓞 F`, with a `ℤ`-basis `ω`
indexed by `ι`. Let some random number up to `L` be nearly uniform for `ζ k a` up to `δ`
(`NearlyUniformBelow`), let `ϱ` bound the weights `a`, and let `q > 0` bound the coordinates of
`1 ∈ R`. Take a uniform point of the box of positive side `M ≥ q ^ 5 L` in `R` (coordinates in
`[0, M)`). Its residue at the stage `k` is nearly uniform up to `δ + 4 ϱ √|ι| ‖ζ k a‖ / q`. -/
theorem NearlyUniformBelow.nearlyUniform_boxRep (h : A.NearlyUniformBelow k a L δ) {ϱ : ℝ≥0}
    (bounded : a ≤ ϱ • 1) (one_le : ∀ i, |ω.repr 1 i| ≤ q) {M} [NeZero M] [NeZero q]
    (le : q ^ 4 * (L * q) ≤ M) : (ζ k a).NearlyUniform (k.residue ∘ φ ∘ boxRep ω (q := M))
      (δ + 2 * (ϱ * (2 * √(Fintype.card ι) / q)) * ‖ζ k a‖) := by
  -- Add to the small number `I` an independent point of the box. The sum `W` is nearly uniform, and
  -- its class modulo `M` is uniform. Write `π` for the reduction.
  let π := (k.residue.comp φ).toAddMonoidHom
  obtain ⟨Θ, _, _, I, I_le, hI⟩ := h
  have small : CoordLE ω (I · • (1 : R)) (L * q) := fun t i => by
    grw [map_nsmul, Finsupp.smul_apply, abs_nsmul, one_le, I_le, nsmul_eq_mul, Nat.cast_mul]
  let W (t : Θ × (ι → ZMod M)) := boxRep ω t.2 + I t.1 • 1
  have hW : (ζ k a).NearlyUniform (π ∘ W) δ := by
    simpa [W, π, comp_def, add_comm] using hI.add (π ∘ boxRep ω (q := M))
  obtain ⟨T, E, joint⟩ := exists_uniform_pair Θ (ι → ZMod M)
  have fills : FillsBox ω M (L * q) (W ∘ pair T E) :=
    (fillsBox_boxRep ω joint.snd).add (joint.swap.independent.comp _ (I · • 1)) (small <| T ·)
  -- As `I` is small, the excess `Q` of `W` over its remainder has small entropy. So a short family
  -- `z` absorbs the excess.
  let Q := W - boxRep ω ∘ coordMod ω M ∘ W
  have entropy_le : √(entropy (Q ∘ pair T E)) ≤ 2 * √(Fintype.card ι) / q :=
    fills.sqrt_entropy_sub_boxRep_le (mod_cast NeZero.one_le) (mod_cast le)
  obtain ⟨z, absorbs, short⟩ :=
    exists_leAlong_norm_le (piFiltration_le_smul_one _ bounded) π Q joint
  grw [entropy_le] at short
  rw [map_comp_sub, ← comp_assoc π (boxRep ω)] at absorbs
  exact (hW.of_leAlong_sub absorbs short).of_comp (joint.isBalanced_of_comp fills.uniform)

variable (A ω) in
/-- **Boxes act like uniform residues**, up to an error below every power of `1 / log M` for the
side `M`. Let the weights `a` have compact support, let `b > 1`, and let `i` be large. Then a
uniform point of the box of side `M ≥ b ^ i` in the ring `R`, read in `𝓞 F`, has full norm for `a`
up to `1 / i ^ N`. -/
theorem eventually_hasFullNorm_boxRep (compact : IsCompactlySupported a) {b : ℕ}
    (hb : 1 < b) (N : ℕ) : ∀ᶠ i : ℕ in atTop, ∀ {M} [NeZero M] {E : SampleSpace → ι → ZMod M},
      Uniform E → b ^ i ≤ M → A.HasFullNorm a ((φ ∘ boxRep ω) ∘ E) ((i : ℝ≥0)⁻¹ ^ N) := by
  -- Some number of size `q ^ (4 j)` works up to `c / q`, so boxes of side `q ^ (4 j + 5)` work up
  -- to `O(1 / q)`. Take `q = i ^ (2 N + 1)`.
  obtain @⟨j, l, l', pos, inside⟩ := id compact
  obtain ⟨c, below⟩ := A.exists_nearlyUniformBelow pos inside
  obtain ⟨ϱ, bounded⟩ := exists_le_smul_one a
  have ratio : ∀ᶠ i : ℕ in atTop, i ^ ((2 * N + 1) * (4 + (4 * j + 1))) ≤ b ^ i :=
    (isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) _ (Nat.one_lt_cast.2 hb)).eventuallyLE.mono
      fun _ le => Nat.cast_le.1 (by simpa using le : (_ : ℝ) ≤ _)
  -- The error of the boxes is `C / q`. Let `i` exceed `c`, `C` and the coordinates of `1`.
  let C := c + 4 * ϱ * √(Fintype.card ι) * profileNorm a
  filter_upwards [eventually_gt_atTop c, ratio, tendsto_natCast_atTop_atTop.eventually_ge_atTop C,
    eventually_all.2 fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop |ω.repr 1 x|]
    with i large ratio (C_le : C ≤ i) one_le M _ E hE side
  let q := i ^ (2 * N + 1)
  have room : q ^ 4 * (q ^ (4 * j) * q) ≤ M := by
    grw [← side, ← ratio, ← pow_succ, ← pow_add, ← pow_mul]
  have le_q : i ≤ q := Nat.le_self_pow (by simp) i
  have lt : c < q := large.trans_le le_q
  have : NeZero q := .of_gt lt
  refine hasFullNorm_of_nearlyUniform compact hE fun γ pos => ?_
  filter_upwards [below, A.eventually_norm_sum_eq compact] with k below norm_eq
  refine ((below q lt).nearlyUniform_boxRep bounded (by grw [one_le ·, le_q]) room).mono ?_
  calc c / q + 2 * (ϱ * (2 * √(Fintype.card ι) / q)) * ‖ζ k a‖ = C / q := by
        rw [norm_eq]
        ring
    _ ≤ i / q := by gcongr
    _ = ((i : ℝ)⁻¹ ^ N) ^ 2 := by
        rw [Nat.cast_pow, pow_succ', div_mul_cancel_left₀ (mod_cast large.ne_bot)]
        simp [pow_mul']
    _ ≤ _ := by simp [pos.le]

end FiltrationCone
