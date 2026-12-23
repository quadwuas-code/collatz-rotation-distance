import New.WittVanishing.Interpolant.Fractions
import New.WittVanishing.FractionHeight.Jets

/-!
# The fraction height bound

This is the main file of the folder (plan, worked case and glossary in `FractionHeight.Basic`), the
end of step 6b. It bounds the height attached to a sum with fractional coefficients by a local term
at the primes of the denominator, as `h(a / q) = log q` for a reduced fraction with `|a| ≤ q`. Let
`F` be a number field with fast growing scales `W ≪ U ≪ J`, `J` the unit of height (`HeightScales`).
The lowest `n` digits, in base a large prime, of random integers define a limit of filtrations of a
module over `F`, their *digit point* (`DigitUniformTuple.point`), with an Arakelov height `ht`. An
integer `t₀` gives a pairing `b_{t₀}(ξ, η)` of two points, the fall in the height of `ξ` when the
lattice at the primes of `t₀` is replaced by `∑ t₀ ^ (-a) η_a` (`divisorPairing`).

Main result (`SmallInterpolants.ht_sub_pair_le`, used by `FiltrationLiouville.Fractions`). Take at
most `W` small digit-uniform rational integers `G β`, `β ∈ γ`, a base `t₀` with
`J ≤ W⁴ log t₀ ≤ 2 J`, and `z β / t₀ ^ d = x / t₀ ^ r` of house at most `e ^ J` with `r ≤ κ β ≤ W⁵`
and numerators in a ring with small interpolants (`SmallInterpolants`). Let `ξ` be the digit point
of `∑ z β G β`, digit-uniform, with the weight one on the `j` lowest digits, `0 < j ≤ n`, and `η`
that of the `G β` with the weights `κ β`, which allows `G β` the denominator `t₀ ^ κ β`.
Then `ht ξ - b_{t₀}(ξ, η) ≤ (1 + 8 n #γ) J`. Proof: times
`m / t₀ ^ (3 W⁴)`, for a fixed `m ≠ 0`, the fractions are values to order `j` of small polynomials
over `ℤ` at two centres whose denominators have the products `t₀ 2 ^ a` and `t₀ 3 ^ b`. Add an
independent random polynomial (*noise*). Up to small errors the height is then at most the local
term at either product (`FractionHeight.Jets`) and at least that at `t₀ 2 ^ a 3 ^ b`, so only the
term at `t₀` remains. Finally the noise is projected away, and the further weight is dropped.
-/

open NumberField Discrete CatZeroCone DigitHeight.DigitWeight Finset Function Subring
  FractionHeight FiltrationCone
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace DigitHeight.HeightScales

variable {F ι γ : Type} [Field F] [NumberField F] {n j t₀ : ℕ} {S : HeightScales F n} [Fintype ι]
  [DecidableEq ι] [Fintype γ] [DecidableEq γ] {κ : γ → ℝ≥0} {D : 𝓞 F}
  {z : γ → 𝓞 F}

/-- **With two centres only the denominator `t₀` counts.** Let the fractions `z β / D` be
interpolated by small polynomials at two centres (`IsSmallSystem`), whose denominators have the
products `t₀ 2 ^ a` and `t₀ 3 ^ b`. Let `s` be the limit of filtrations that records weighted digits
of the coefficients of `D a + ∑ z β G β` (`pointWithNoise`), and `ω` the filtration by degree;
neither depends on the centre. Let `b(s, ω)` be the fall in the height `H s` when polynomials of
degree `k` are allowed the denominator `t₀ ^ k`. Then `H s - (b(s, ω) - log t₀ ⟪s, ω⟫) ≤ J / 2`
(`htSubExcess`), for the unit of height `J` and the `3 Λ`-Lipschitz height `H`. -/
theorem IsSmallSystem.htSubExcess_le_of_two_centres {t q Ψ t' q' Ψ' a b}
    {T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ)} (h : IsSmallSystem t q Ψ κ T D z)
    (h' : IsSmallSystem t' q' Ψ' κ T D z) (prod_eq : ∏ i, q i = t₀ * 2 ^ a)
    (prod_eq' : ∏ i, q' i = t₀ * 3 ^ b) (pos : 0 < t₀) (hD : D ≠ 0) :
    htSubExcess 3 t₀ (T.point (flagWeight κ)) (T.pointWithNoise hD z) ≤ S.J / 2 := by
  -- Let `c u` be the height of `s` less its excess at `u`. It is small at both products.
  set s := T.pointWithNoise hD z
  let c (u : ℕ) := htSubExcess 3 u (T.point (flagWeight κ)) s
  have upper : c (t₀ * 2 ^ a) ≤ S.J / S.U ^ 2 := prod_eq ▸ h.htSubExcess_pointWithNoise_le hD
  have upper' : c (t₀ * 3 ^ b) ≤ S.J / S.U ^ 2 := prod_eq' ▸ h'.htSubExcess_pointWithNoise_le hD
  -- At their common multiple it is nearly nonnegative, by general position.
  have log_le : Real.log (t₀ * 2 ^ a * 3 ^ b : ℕ) ≤ S.U * S.J := by
    grw [Nat.le_mul_of_pos_left (3 ^ b) pos, Nat.cast_mul, Real.log_mul (by positivity)
      (by positivity), ← prod_eq, ← prod_eq', h.log_prod_le, h'.log_prod_le]
    exact S.scales.le_monomial
  have short : ‖s‖ ≤ S.U ^ 2 :=
    DigitUniformTuple.norm_point_le _ (h.isModerate (by simp [flagWeight_eq_add κ]))
  have lower : -S.θ ≤ c (t₀ * 2 ^ a * 3 ^ b) :=
    neg_θ_le_htSubExcess log_le (h.hasNegligibleHeight (by simp)) (by norm_num)
      (short.trans S.scales.le_monomial)
  -- As the powers of `2` and `3` are coprime, the excess is modular.
  have modular : c t₀ + c (t₀ * 2 ^ a * 3 ^ b) = c (t₀ * 2 ^ a) + c (t₀ * 3 ^ b) := by
    have coprime : (2 ^ a).Coprime (3 ^ b) := .pow _ _ rfl
    unfold c htSubExcess
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
    linarith [excess_add_excess (u := t₀) coprime.cast (by simp [pos.ne']) s
      (T.point (flagWeight κ))]
  linarith [(S.scales.le_monomial : S.J / S.U ^ 2 + S.J / S.U ^ 2 + S.θ ≤ S.J / 2)]

omit [DecidableEq γ] in
/-- Let `y` be the digit point of `Y` for weights `A` that are at most `a` on each digit (`low n n`
is the weight one on all `n` digits), and `b η` the pairing of `y` with `η` at `t₀`. Take for
`η` the digit point of `E` for any weights `B`. Adding to `B` weights `B'` that are at most `c`
raises `b η` by at most `log t₀ · n (#σ a) (#γ c)`, where `#σ`, `#γ` count the entries of `Y`, `E`.
-/
theorem pair_point_add_le {σ} [Fintype σ] (Y : S.DigitUniformTuple σ) (E : S.DigitUniformTuple γ)
    (B) {A B'} {a c : ℝ≥0} (hA : ∀ α, A α ≤ a • low n n)
    (hB' : ∀ β, B' β ≤ c • low n n) :
    letI b := (S.divisorPairing t₀).pair (Y.point A)
    b (E.point (B + B')) ≤
      b (E.point B) + Real.log t₀ * (n * (Fintype.card σ * a * (Fintype.card γ * c))) := by
  -- The pairing is Lipschitz, and the further weight moves the point by its norm.
  rw [← sub_le_iff_le_add']
  calc _ ≤ ‖Y.point A‖ * (Real.log t₀ * dist (E.point (B + B')) (E.point B)) := by
        simpa using (S.divisorPairing t₀).pair_sub_pair_le_mul_dist_right ..
    _ ≤ Real.log t₀ * (‖Y.point A‖ * ‖E.point B'‖) := by
        grw [E.point_add, dist_comm, dist_self_coneAdd, mul_left_comm]
    _ ≤ _ := by
        grw [Y.norm_point_le_sqrt_mul hA, E.norm_point_le_sqrt_mul hB', mul_mul_mul_comm,
          Real.mul_self_sqrt n.cast_nonneg]
        exact norm_nonneg _

/-! ### Removal of the noise

Let `T = (a, G)` list the coefficients of a random polynomial `a` and numbers `G β` independent of
them. Let `Y = ∑ z β G β` be digit-uniform and `D ≠ 0`. Two limits of filtrations record weighted
digits: `ξ` the `j > 0` lowest digits of `Y`, and `s` those of the polynomial `D a + Y`, with the
same weight on the constant term (`pointWithNoise`). Let `b(ξ, η)` be the fall in the height of `ξ`
when the lattice at the primes of `t₀` becomes `∑ t₀ ^ (-k) η_k`, and `H_Λ` the `Λ`-Lipschitz
envelope of the height. -/

section Noise

variable {T : S.DigitUniformTuple (LowExponent ι S.U j ⊕ γ)}
  (fresh : Independent (T.restrict .inl) (T.restrict .inr)) (pos : 0 < j) (hD : D ≠ 0)
  {Y : S.DigitUniformTuple Unit} (hY : ∀ ω, Y ω () = ∑ β, z β * T.restrict .inr ω β)
include fresh pos hY

/-- **An independent summand does not lower the height.** Let `ξ` record the low digits of
`Y = ∑ z β G β` and `s` those of `D a + Y`, where the noise `a` is independent of `G`. If `η` is a
digit point of `G` with `‖η‖ log t₀ ≤ Λ`, then `H_Λ ξ - b(ξ, η) ≤ H_{3 Λ} s - b(s, η)`, for the
pairing `b` at `t₀` and the `Λ`-Lipschitz height `H_Λ`. -/
theorem ht_sub_pair_le_of_independent {B η} (hη : (T.restrict .inr).point B = η)
    (le : Real.log t₀ * ‖η‖ ≤ S.Λ) :
    letI ξ := Y.point fun _ => low n j
    letI s := T.pointWithNoise hD z
    S.ht ξ - (S.divisorPairing t₀).pair ξ η ≤
      lipschitzHeight (3 * S.Λ) s - (S.divisorPairing t₀).pair s η := by
  -- The point `s` reads `j` digits of the constant term `o`, and has the weights `A` elsewhere.
  subst hη
  set a := T.restrict .inl
  set G := T.restrict .inr
  let T' := T.addConstant hD z
  let o : LowExponent ι S.U j := ⟨0, by simpa⟩
  let A := update (jetWeight + flagWeight (S := S) (0 : γ → _)) (.inl o) 0
  have weights : jetWeight + flagWeight 0 = Pi.single (.inl o) (low n j) + A := funext fun x => by
    obtain rfl | ne := eq_or_ne x (.inl o)
    · simp [A, jetWeight, flagWeight, o]
    · simp [A, ne]
  -- The constant term is `Y + N` with `N = D a o`.
  let N (x) (_ : Unit) := D * a x o
  have constant : ⇑(T'.restrict (.punit (.inl o))) = Y + N := by
    ext1 x
    ext1
    rw [Pi.add_apply, Pi.add_apply, hY]
    simpa [o, add_comm] using! T.addConstant_inl hD x o
  -- The weights `A` vanish on the constant term and on `G`, so they read only `a`.
  have others := calc T'.point A
    _ = T.point A := point_addConstant fun e eq => by simp [A, show e = o from Subtype.ext eq]
    _ = a.point (A ∘ .inl) := .symm <| T.point_restrict_comp .inl <|
        Sum.rec (by simp) (by simp [A, jetWeight, flagWeight])
  have s_eq : T.pointWithNoise hD z =
      S.digitPoint (fun _ => low n j) (⇑Y + N) ∔ a.point (A ∘ .inl) := by
    rw [DigitUniformTuple.pointWithNoise, weights, T'.point_add, others, T'.point_single,
      DigitUniformTuple.point, constant]
  -- As `Y` is a function of `G`, the terms in `a` are independent of it and may be dropped.
  have on_G : FactorsThrough Y G := fun x y same => by simp [funext_iff, hY, same]
  have on_a : N.FactorsThrough a := fun x y same => by simp only [N, same]
  -- The pairing `b` with `η` is a sum of local terms, kept by the permutations that fix `G`. At the
  -- information point of `a` it is at least a multiple of the inner product, which is zero.
  let b (x : S.toFiltrationCone) := (S.divisorPairing t₀).pair x (G.point B)
  have moved : IsLocalSum S.Λ b := isLocalSum_divisorPairing (by simpa)
  have invariant (g : LocalPerm) (fixes : g • ⇑G = G) : ∀ x, b (g • x) = b x :=
    divisorPairing_localPerm_smul _ (G.dependsOnVar_point g fixes)
  have acute : 0 ≤ b (ModP.info _ a) := by
    simpa [fresh.inner_eq_zero ModP.dependsOnVar_info G.dependsOnVar_point] using
      (S.divisorPairing t₀).inner_le (ModP.info _ a) (G.point B)
  -- Move the lattices by `b`, add the noise there, and move them back. Each move costs `Λ`.
  set ξ := Y.point fun _ => low n j
  set s := T.pointWithNoise hD z
  calc S.ht ξ - b ξ
    _ ≤ lipschitzHeight (S.Λ + S.Λ) ξ b := moved.sub_le_lipschitzHeight
    _ ≤ lipschitzHeight (S.Λ + S.Λ) s b :=
        s_eq ▸ lipschitzHeight_le_of_independent (Y.hasFullNorm_weight _) on_G fresh.symm on_a
          a.dependsOnVar_point invariant acute
    _ ≤ lipschitzHeight (S.Λ + 2 * S.Λ) s - b s := moved.lipschitzHeight_le_sub
    _ = lipschitzHeight (3 * S.Λ) s - b s := by rw [show S.Λ + 2 * S.Λ = 3 * S.Λ by ring]

/-- **In a small system removing the noise costs at most `J / 2`** if `W⁴ log t₀ ≤ 2 J`. Here
`IsSmallSystem` asks, among other things, for `j ≤ n`, at most `L⁵` variables, `#γ ≤ W` and
`κ β ≤ U`. Let `ξ` record the low digits of `Y = ∑ z β G β` and `s` those of `D a + Y`, for the
independent random polynomial `a`. Let `ω` be the digit point for the weights `|e|` on the
coefficients `a e` and `κ β` on `G β`, and `η` that for the weights `κ β` on `G β` alone. Then
`H_Λ ξ - b(ξ, η)` is at most `H_{3 Λ} s - (b(s, ω) - log t₀ ⟪s, ω⟫) + J / 2`, for the pairing `b` at
`t₀`. -/
theorem IsSmallSystem.ht_sub_pair_le {t q Ψ} (h : IsSmallSystem t q Ψ κ T D z)
    (log_le : S.W ^ 4 * Real.log t₀ ≤ 2 * S.J) :
    letI ξ := Y.point fun _ => low n j
    S.ht ξ - (S.divisorPairing t₀).pair ξ ((T.restrict .inr).point (κ · • low n n)) ≤
      htSubExcess 3 t₀ (T.point (flagWeight κ)) (T.pointWithNoise hD z) + S.J / 2 := by
  -- The weights of `ω` are those of `η` and those on the noise, which are small like those of `s`.
  let T' := T.addConstant hD z
  set s := T.pointWithNoise hD z
  set b := S.divisorPairing t₀
  set ω := T.point (flagWeight κ)
  set η := (T.restrict .inr).point (κ · • low n n)
  let B : LowExponent ι S.U j ⊕ γ → DigitWeight n := rightWeight κ
  have split : flagWeight κ = B + flagWeight 0 := flagWeight_eq_add κ
  have η_eq : η = T.point B := T.point_restrict_comp (A := B) .inr (by simp [B])
  have light (x : LowExponent ι S.U j ⊕ γ) :
      jetWeight x + flagWeight 0 x ≤ (n : ℝ≥0) • low n n :=
    jetWeight_add_flagWeight_le (mod_cast h.order_le) (fun _ => zero_le) x
  have J_pos := S.J_pos
  replace log_le : Real.log t₀ ≤ 2 * S.J / S.W ^ 4 :=
    (le_div_iff₀' S.scales.pos_of_isMonomial).2 log_le
  -- So passing from `η` to `ω` raises the pairing with `s`, a point of `T'`, by at most `J / 2`:
  -- there are `N ≤ 2 W` entries, and powers of `n` are far below `W`.
  let N := Fintype.card (LowExponent ι S.U j ⊕ γ)
  have raised := calc b.pair s ω
    _ ≤ b.pair s η + Real.log t₀ * (n * (N * n) ^ 2) := by
        simpa only [η_eq, ω, split, sq] using!
          pair_point_add_le T' T B (B' := flagWeight 0) light fun x => (light x).trans' (by simp)
    _ ≤ b.pair s η + 2 * S.J / S.W ^ 4 * (n * (2 * S.W * n) ^ 2) := by
        grw [log_le, show (N : ℝ) ≤ 2 * S.W from mod_cast h.card_le_two_mul]
    _ ≤ b.pair s η + S.J / 2 := add_le_add_right S.scales.le_monomial _
  -- Both `s` and `ω` are points of `T'`, so their inner product is that of two weights.
  have acute : 0 ≤ ⟪s, ω⟫ := by
    have ω_eq : T'.point (flagWeight κ) = ω :=
      point_addConstant (by simp +contextual [flagWeight])
    rw [← ω_eq, T'.inner_point]
    exact profileInner_nonneg ..
  -- In the lattice of `η` the noise may be dropped.
  have η_le : Real.log t₀ * ‖η‖ ≤ S.Λ := by
    grw [η_eq, T.norm_point_le (h.isModerate (by simp [split, add_left_comm _ B])), log_le]
    exact S.scales.le_monomial
  calc _ ≤ lipschitzHeight (3 * S.Λ) s - b.pair s η :=
        ht_sub_pair_le_of_independent fresh pos hD hY rfl η_le
    _ ≤ lipschitzHeight (3 * S.Λ) s - b.pair s ω + S.J / 2 := by linarith [raised]
    _ ≤ lipschitzHeight (3 * S.Λ) s - b.excess s ω + S.J / 2 := by
        -- The excess is the pairing less `log t₀ ⟪s, ω⟫ ≥ 0`.
        gcongr
        exact sub_le_self _ (mul_nonneg b.weight_nonneg acute)

end Noise

omit [DecidableEq γ] in
/-- **Small interpolants give small systems**, the input of the height bounds at a centre
(`IsSmallSystem`). Let each `z β / t₀ ^ d` be a fraction `x / t₀ ^ r` of house at most `e ^ J` with
`r ≤ κ β ≤ W⁵` and `x` in a ring `R` whose members, times a fixed `m`, are values of small
polynomials over `ℤ` (`SmallInterpolants`). Let `J ≤ W⁴ log t₀ ≤ 2 J`, let there be at most `W`
indices `β`, and let the entries of `T` be rational integers of absolute value at most `e ^ U`. For
`ℓ = 2, 3` there is a point `t / q`, the centre, with `∏ q i = t₀ ℓ ^ M`, at which polynomials `Ψ β`
with small coefficients and of degree at most `κ β + 4 W⁴` agree with the constants
`m z β / t₀ ^ (d + 3 W⁴)` to order `j ≤ n`. -/
theorem SmallInterpolants.exists_isSmallSystem {R : Subring (𝓞 F)} (P : S.SmallInterpolants R)
    [DecidableEq P.Variable] {ℓ : ℕ} (hℓ : ℓ ∈ Set.Icc 2 3)
    (log_mem : S.W ^ 4 * Real.log t₀ ∈ Set.Icc S.J (2 * S.J)) (card_le : Fintype.card γ ≤ S.W)
    {T : S.DigitUniformTuple (LowExponent P.Variable S.U j ⊕ γ)}
    (small : ∀ ω x, T ω x ∈ logHouseBall ⊥ S.U) (κ_le : ∀ β, κ β ≤ S.W ^ 5)
    {d : ℕ} (fraction : ∀ β, S.IsSmallFraction R t₀ (κ β) (z β / t₀ ^ d)) (hj : j ≤ n) :
    ∃ t q Ψ, IsSmallSystem t q Ψ (κ · + 4 * S.W ^ 4) T (t₀ ^ (d + 3 * S.W ^ 4)) (P.m * z ·) ∧
      ∃ M : ℕ, ∏ i, q i = t₀ * ℓ ^ M := by
  obtain ⟨t, q, M, chain, prod_eq, centre⟩ := P.exists_isFarChain hℓ log_mem
  -- Write `z β / t₀ ^ d = x β / t₀ ^ r β`, and interpolate `m x β / t₀ ^ (r β + 3 W⁴)` by `Ψ β`.
  choose r r_le x hx fraction using fraction
  choose Ψ interpolates degree_le abs_le using fun β =>
    centre.hasInterpolant_div hℓ log_mem (hx β)
  have value (β) : ((P.m * z β : 𝓞 F) / (t₀ ^ (d + 3 * S.W ^ 4) : 𝓞 F) : F) =
      P.m * (x β / t₀ ^ r β) / t₀ ^ (3 * S.W ^ 4) := by
    simp [← fraction, div_div, mul_div_assoc, pow_add]
  refine ⟨t, q, Ψ, ?_, M, prod_eq⟩
  exact
    { chain with
      card_le, abs_le
      order_le := hj
      card_variable_le := P.card_variable_le
      degree_le β := calc ((Ψ β).totalDegree : ℝ≥0)
        _ ≤ r β + 4 * S.W ^ 4 := mod_cast degree_le β
        _ ≤ κ β + 4 * S.W ^ 4 := by grw [r_le]
      weight_le β := calc κ β + 4 * S.W ^ 4
        _ ≤ S.W ^ 5 + 4 * S.W ^ 4 := by grw [κ_le]
        _ ≤ S.U := S.scales.le_monomial (x := S.W ^ 5 + 4 * S.W ^ 4) (y := S.U)
      interpolates β := value β ▸ (interpolates β).mono hj
      mem := small }

/-- **Fractions cost their denominators**, as `h(x / q) = log q` for a reduced fraction with
`|x| ≤ q`. Let `J ≤ W⁴ log t₀ ≤ 2 J`, and let each `z β / t₀ ^ d` be a fraction `x / t₀ ^ r`
of house at most `e ^ J` with `r ≤ κ β ≤ W⁵` (`IsSmallFraction`). Here `x` lies in a ring
`R ⊆ 𝓞 F` whose members are, up to a fixed factor, values of small polynomials over `ℤ` with
vanishing derivatives (`SmallInterpolants`). Take at most `W` random rational integers `G β`,
`|G β| ≤ e ^ U`, that act like uniform residues for digit weights (`DigitUniformTuple`), and let
`Y = ∑ z β G β` be digit-uniform too (as it is if `z ≠ 0`). Let `ξ` be the limit of filtrations
over `F` that records the `j` lowest digits of `Y`, `0 < j ≤ n`, and `η` the one that gives the
digits of `G β` the weight `κ β`. The lattice `∑ t₀ ^ (-k) η_k` allows `G β` the denominator
`t₀ ^ κ β`. In it the height of `ξ` is lower by the pairing `b_{t₀}(ξ, η)`, and what remains is at
most `(1 + 8 n #γ) J`, where `J` is the unit of height and `#γ` the number of the `G β`. -/
theorem SmallInterpolants.ht_sub_pair_le {R : Subring (𝓞 F)} (P : S.SmallInterpolants R)
    (log_mem : S.W ^ 4 * Real.log t₀ ∈ Set.Icc S.J (2 * S.J)) (card_le : Fintype.card γ ≤ S.W)
    (G : S.DigitUniformTuple γ) (small : ∀ ω β, G ω β ∈ Subring.logHouseBall ⊥ S.U)
    (κ_le : ∀ β, κ β ≤ S.W ^ 5) {d : ℕ}
    (fraction : ∀ β, S.IsSmallFraction R t₀ (κ β) (z β / t₀ ^ d)) (hj : j ∈ Set.Ioc 0 n)
    {Y : S.DigitUniformTuple Unit} (hY : ∀ ω, Y ω () = ∑ β, z β * G ω β) :
    letI ξ := Y.point fun _ => low n j
    S.ht ξ - (S.divisorPairing t₀).pair ξ (G.point (κ · • low n n)) ≤
      (1 + 8 * n * Fintype.card γ) * S.J := by
  -- Take a random polynomial `a` independent of `G`, and put `T = (a, G)`.
  classical
  obtain ⟨a, indep, -, a_small⟩ :=
    S.exists_independent (LowExponent P.Variable S.U j) G.dependsOnFinite
  have full : S.HasFullNorm (fun _ => .window n 2⁻¹ (3 / 2)) (concat a G) := by
    -- Independent vectors of full norm are jointly so (the chain rule with no summand `V'`).
    convert a.hasFullNorm.sumElim (V' := 0) G.hasFullNorm (indep.comp id (0, ·)) (by simp)
    all_goals simp
  let T : S.DigitUniformTuple (_ ⊕ γ) := ⟨concat a G, full⟩
  -- For `ℓ = 2` and `ℓ = 3` there is a centre `t / q` with `∏ q i = t₀ ℓ ^ M`, at which small
  -- polynomials `Ψ β` of degree at most `κ' β` interpolate `m z β / D'`.
  have pos : 0 < t₀ := S.pos_of_le_mul_log log_mem.1
  let κ' (β) := κ β + 4 * S.W ^ 4
  let D' := (t₀ : 𝓞 F) ^ (d + 3 * S.W ^ 4)
  have hD' : D' ≠ 0 := pow_ne_zero _ (mod_cast pos.ne')
  have system (ℓ) (hℓ : ℓ ∈ Set.Icc 2 3) :
      ∃ t q Ψ, IsSmallSystem t q Ψ κ' T D' (P.m * z ·) ∧ ∃ M : ℕ, ∏ i, q i = t₀ * ℓ ^ M :=
    P.exists_isSmallSystem hℓ log_mem card_le (fun ω => Sum.rec (a_small ω) (small ω)) κ_le
      fraction hj.2
  obtain ⟨t, q, Ψ, h, M, prod_eq⟩ := system 2 (by simp)
  obtain ⟨t', q', Ψ', h', M', prod_eq'⟩ := system 3 (by simp)
  -- The multiple `Y' = m Y` has the same point `ξ` as `Y`.
  set ξ := Y.point fun _ => low n j
  let b := (S.divisorPairing t₀).pair ξ
  let Y' := Y.map (P.m • .id) (by simp [P.m_ne])
  have hY' (ω) : Y' ω () = ∑ β, P.m * z β * G ω β := by
    simpa [mul_sum, mul_assoc] using! congr(P.m * $(hY ω))
  have ξ_eq : (Y'.point fun _ => low n j) = ξ := Y.point_map fun _ _ _ => le_rfl
  -- Pass to the point `s` of `D' a + Y'`, for which the powers of `2` and `3` cancel.
  let s := T.pointWithNoise hD' (P.m * z ·)
  have raised := calc S.ht ξ - b (G.point (κ' · • low n n))
    _ ≤ htSubExcess 3 t₀ (T.point (flagWeight κ')) s + S.J / 2 := by
        simpa only [ξ_eq] using! h.ht_sub_pair_le (T := T) indep hj.1 hD' hY' log_mem.2
    _ ≤ S.J / 2 + S.J / 2 :=
        add_le_add_left (h.htSubExcess_le_of_two_centres h' prod_eq prod_eq' pos hD') _
  -- Drop the further weight `4 W⁴` on all `G β`. It costs `log t₀` times two norms.
  have dropped : b (G.point (κ' · • low n n)) ≤
      b (G.point (κ · • low n n)) + Real.log t₀ * (n * (Fintype.card γ * (4 * S.W ^ 4))) := by
    let B' (_ : γ) := (4 * S.W ^ 4 : ℝ≥0) • low n n
    rw [show (κ' · • low n n) = (κ · • low n n) + B' from funext fun _ => add_smul ..]
    simpa using! pair_point_add_le Y G _ (B' := B') (fun _ => low_le_smul le_rfl) fun _ => le_rfl
  -- As `W⁴ log t₀ ≤ 2 J`, this cost is at most `8 n #γ J`.
  linear_combination raised + dropped + 4 * (n * Fintype.card γ : ℝ) * log_mem.2

end DigitHeight.HeightScales
