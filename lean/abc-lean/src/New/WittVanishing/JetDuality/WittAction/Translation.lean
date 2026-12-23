import Lib.WittJet.Teichmuller
import New.WittVanishing.JetDuality.DistributionModel
import New.ModP.SpectralMeasure.Orbit.LinearTorus

/-!
# Translations of Witt vectors from homotheties

Jet duality pairs a vector with a polynomial by moving it from point to point (`Interpolation`,
`Annihilator`). This file builds the translations from the axioms `X : DistributionModel`. Let
`K = 𝔽̄_p` and let `β` be a block over the variable `l`. Subspaces `D χ θ` (`distributionsUpTo`)
stand for the distributions at `χ ∈ W(K)` of order at most `θ`, and the operators of the block
(`blockOperators`) that take each `D χ θ` into `D χ' (θ + c)` form a vector space (`moving`).

Main result (`translation_div_mem`): there are invertible operators `U ξ`, for tuples `ξ` of Witt
vectors, with Taylor formulas `U (ξ + ε) (U η)⁻¹ = ∑ ε ^ I T_I`, and the same for
`U ξ (U (η + ε))⁻¹`. Here `ε ^ I` is a monomial in the Witt coordinates of `ε`, of degree `|I|`, and
`T_I` takes `D (η l) θ` into `D (ξ l) (θ + |I| + Δ)` and raises the level by at least `|I|`
(`raising`). The maps `ε ↦ ∑ ε ^ I T_I` with `T_I ∈ A I` form `polynomialMaps p A`.

Idea: for `z ∈ ℕ` the torus of the grading by levels (`s` acts by `s ^ j` on the level `j`) acts by
homotheties `χ ↦ z + [t] (χ - z)` (`torus_mem_moving`). The ratio `[t]⁻¹` at `z` and then `[t]` at
`z'` give the translation by `(1 - [t]) (z' - z)`, a polynomial in `s` whose term `s ^ j` raises the
level by `j` (`digitTranslation`). Multiply such factors, one for each term of
`ξ l = ∑ p ^ i [t i]`. Points with some `t i = 0` are reached as `moving` is a linear condition and
the others are Zariski dense.
-/

open RealFiltration Splitting RankModule WittJet ValuedModule MvPolynomial Function
open WittVector (teichmuller)
open scoped NNReal

noncomputable section

namespace LocalComparison.DistributionModel

variable {p n : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {M : RankModule 𝔽̄_[p]}
  {S : Margins p ι n} (X : DistributionModel M S) (β : WittIndex ι n) (z z' : ℕ)

local notation "K" => 𝔽̄_[p]

-- Witt vectors, tuples of them, the last level, and the power `p ^ (n - 1)` for a block over
-- `l`.
local notation "𝕎" => WittVector p K
local notation "𝐏" => ι → WittVector p K
local notation "R" => p ^ (S.a + 1)
local notation "e" => p ^ (n - 1)

/-! ### Tori move distributions by homotheties -/

/-- **Tori act by homotheties.** Grade `M` by the levels of the block `β = (l, i)` at the centre
`z`, and let a unit `s` act by `s ^ j` on the level `j`. For `s = t ^ p ^ (n - 1)` this operator
takes distributions at `χ` of order at most `θ` to distributions at `z + [t] (χ - z)` of order at
most `θ + p ^ a`. -/
theorem torus_mem_moving (t : Kˣ) (χ) : (X.splitting β z).torus R (t ^ e : Kˣ) ∈
    X.moving β χ (z + teichmuller p (t : K) * (χ - z)) (p ^ S.a) := by
  -- The torus nearly induces the orbit map, which acts on the `Ψ η = x β η / p ^ a` as the
  -- homothety.
  set G := X.splitting β z
  have mem : G.torus R (t ^ e : Kˣ) ∈ X.blockOperators β :=
    sum_mem fun _ _ => SMulMemClass.smul_mem _ X.level_mem_blockOperators
  refine ⟨mem, fun θ v hv => ⟨apply_mem_weightAtLeast mem hv.1, ?_⟩⟩
  let Ψ (η) := (p ^ S.a : ℝ≥0)⁻¹ • X.x β η
  have step (η c) : (X.x β η).step c = (Ψ η).step (c / p ^ S.a) := by
    simp [Ψ, step_smul, NeZero.ne p]
  have forth : G.orbitMap (t ^ e) (Ψ χ) = Ψ (z + teichmuller p (t : K) * (χ - z)) :=
    X.orbitMap_eq ..
  have orbit : G.HasOrbit (Ψ χ) := by simpa using! X.orbitMap_eq β z 1 χ
  have up : G.up = X.y β := X.up_eq β z
  have before : v ∈ ((Ψ χ).step (-θ / p ^ S.a) ⊔ G.up.step (R : ℕ)).toSubmodule := by
    simpa only [up, step, Sub.toSubmodule_sup, orderAtMost] using! hv.2
  have after : G.torus R (t ^ e : Kˣ) v ∈
      ((G.orbitMap (t ^ e) (Ψ χ)).step (-θ / p ^ S.a - 1) ⊔ G.up.step (R : ℕ)).toSubmodule :=
    torus_apply_mem_step_orbitMap orbit (up ▸ hv.1) before
  have level : -θ / p ^ S.a - 1 = -(θ + p ^ S.a) / p ^ S.a := by field [NeZero.ne p]
  simpa only [forth, level, ← step, up, Sub.toSubmodule_sup] using! after

/-! ### Translations at points with nonzero coordinates -/

/-- Invertible operators `A ξ`, polynomial in `ξ`, that move the distributions of the block `β` from
each point `χ` to `χ + s ξ` with the error `c`, provided that `ξ` is *generic*: none of its
coordinates is zero. Their Taylor coefficients at `ξ = 0` move distributions from the point `z` to
the point `z'`; in use `s 0 = z' - z`. The first field controls orders and levels term by term,
but at one pair of points only; the second holds at all points, but only for values at generic `ξ`.
`div_mem_raising` combines them. Example (`digitTranslation` for `i = 0`, `z = 1`, `z' = 0`): the
translation by `s ξ = [ξ₀] - 1`. -/
structure IsGenericTranslation (z z' : 𝕎) (s : 𝐏 → 𝕎) (c : ℝ)
    (A : 𝐏 → (Module.End K M.Carrier)ˣ) : Prop where
  /-- The operator `A ξ` is a polynomial in `ξ`. Its terms move distributions from `z` to `z'` and
  raise their weight by at least the degree `r` of the monomial and their order by at most `r + c`.
  -/
  mem_raising : (A · |>.val) ∈ polynomialMaps p (X.raising β z z' c)
  /-- If no coordinate of `ξ` is zero, it translates by `s ξ` with the error `c`. -/
  mem_moving : ∀ ξ : 𝐏, (∀ v : WittIndex ι n, (ξ v.1).coeff v.2 ≠ 0) →
    ∀ χ, (A ξ).val ∈ X.moving β χ (χ + s ξ) c

variable {X β} in
/-- Polynomial families of operators whose terms raise order and weight by their degree can be
multiplied, and the errors add up. -/
theorem mul_mem_polynomialMaps_raising {χ χ' χ'' c c' c''} {f g : 𝐏 → _}
    (hf : f ∈ polynomialMaps p (X.raising β χ' χ'' c))
    (hg : g ∈ polynomialMaps p (X.raising β χ χ' c')) (le : c' + c ≤ c'') :
    (fun ε => f ε * g ε) ∈ polynomialMaps p (X.raising β χ χ'' c'') :=
  mul_mem_polynomialMaps hf hg fun hu hu' =>
    ⟨mul_mem_moving hu.1 hu'.1 (by rw [map_add]; linarith), mul_mem_weightRaising hu.2 hu'.2⟩

variable {X β} in
/-- A product of translations is a translation, and the errors add up. -/
theorem IsGenericTranslation.mul {z z' z'' s s' s'' c c' c'' A A'}
    (h : X.IsGenericTranslation β z' z'' s c A) (h' : X.IsGenericTranslation β z z' s' c' A')
    (sum : ∀ ξ, s'' ξ = s' ξ + s ξ) (le : c' + c ≤ c'') :
    X.IsGenericTranslation β z z'' s'' c'' (A * A') where
  mem_raising := mul_mem_polynomialMaps_raising h.mem_raising h'.mem_raising le
  mem_moving ξ ne χ := by
    rw [sum, ← add_assoc χ]
    exact mul_mem_moving (h.mem_moving ξ ne _) (h'.mem_moving ξ ne χ) le

variable {X β} in
/-- For a block of depth `d` only the shift modulo `p ^ d` matters. -/
theorem IsGenericTranslation.of_dvd {z z' s s' c A} (h : X.IsGenericTranslation β z z' s c A)
    (dvd : ∀ ξ, (p : 𝕎) ^ blockDepth β ∣ s' ξ - s ξ) : X.IsGenericTranslation β z z' s' c A where
  __ := h
  mem_moving ξ ne χ := by
    have same : X.x β (χ + s' ξ) = X.x β (χ + s ξ) := X.periodic β (by simpa using dvd ξ)
    simpa only [moving, distributionsUpTo, orderAtMost, same] using h.mem_moving ξ ne χ

variable (i : ℕ)

-- The `p ^ i`-th root of the `i`-th coordinate, so that `ξ l = ∑ p ^ i [ρ i ξ]`. It is not the
-- constant `S.ρ`.
local notation "ρ" i:max ξ:max =>
  ((RingEquiv.symm (frobeniusEquiv K p) ^ (i : ℕ)) (WittVector.coeff (ξ (Sigma.fst β)) i) : K)

/-- The factor for one digit, that is, one term `p ^ i [t]` of the Teichmüller expansion of the Witt
vector `ξ l`, where the block lies over the variable `l` and `t ^ p ^ i` is the coordinate
`ξ_{l,i}`. Put `s = t ^ p ^ (n - 1) = ξ_{l,i} ^ p ^ (n - 1 - i)`, a monomial of degree one:
`ξ₀ ^ p` or `ξ₁` if `n = 2`. For `t ≠ 0` the factor multiplies the level `j` at the centre `z`
by `s ^ (-j)` and then the level `k` at `z'` by `s ^ k`, which translates distributions by
`(1 - [t]) (z' - z)`; for `z = z' + p ^ i` this is `p ^ i [t] - p ^ i`. It is the polynomial
`∑ s ^ (k - j) P'_k P_j` in the projections to the levels (`transition`), so it is defined and
invertible also for `t = 0`. -/
def digitTranslation (ξ : 𝐏) : (Module.End K M.Carrier)ˣ where
  val := (X.splitting β z').transition (X.splitting β z) R (ρ i ξ ^ e)
  inv := (X.splitting β z).transition (X.splitting β z') R (ρ i ξ ^ e)
  val_inv := transition_mul_transition _ _ X.up_eq_up
  inv_val := transition_mul_transition _ _ X.up_eq_up

variable {i} in
/-- **Two homotheties with inverse ratios give a translation.** Let `i` be less than the depth of
the block, and let `t` be the `p ^ i`-th root of the `i`-th coordinate of `ξ l`. For generic `ξ` (no
coordinate is zero) the operator for this coordinate translates by `(1 - [t]) (z' - z)` with the
error `2 p ^ a`. It is a polynomial in `ξ` whose terms raise the level by at least their degree. -/
theorem isGenericTranslation_digitTranslation (lt : i < blockDepth β) :
    X.IsGenericTranslation β z z' (fun ξ => (1 - teichmuller p (ρ i ξ)) * (z' - z)) (2 * p ^ S.a)
      (X.digitTranslation β z z' i) := by
  let v : WittIndex ι n := ⟨β.1, i, lt.trans_le (blockDepth_le β)⟩
  refine ⟨?terms, fun ξ ne χ => ?values⟩
  case values =>
    -- The homothety with the ratio `[t]⁻¹` at `z`, then that with the ratio `[t]` at `z'`.
    obtain ⟨t, ht⟩ : IsUnit (ρ i ξ) := (ne v).isUnit.map _
    let χ' := z + teichmuller p (t⁻¹ : Kˣ).val * (χ - z)
    have point : χ + (1 - teichmuller p (t : K)) * (z' - z) =
        z' + teichmuller p (t : K) * (χ' - z') := by
      simp [χ', mul_add, mul_sub, ← mul_assoc, ← map_mul]
      ring
    have product : (X.digitTranslation β z z' i ξ).val = (X.splitting β z').torus R (t ^ e : Kˣ) *
        (X.splitting β z).torus R (t⁻¹ ^ e : Kˣ) := by
      simp only [digitTranslation, ← ht, ← Units.val_pow_eq_pow_val, ← inv_pow,
        transition_eq_torus_mul_torus _ X.up_eq_up]
    rw [product, ← ht, point]
    exact mul_mem_moving (X.torus_mem_moving β z' t χ') (X.torus_mem_moving β z t⁻¹ _)
      (two_mul _).ge
  case terms =>
    -- The coordinate `v` has the degree `p ^ (-j)`, and `s = ρ i ξ ^ e` is its `p ^ j`-th power. So
    -- `s ^ r` is a monomial `ξ ^ I r` of degree `r` in the coordinates of the block.
    let j : ℕ := v.2.rev
    let I (r : ℕ) : WittIndex ι n →₀ ℕ := .single v (p ^ j * r)
    have value (r) (ξ : 𝐏) : (ρ i ξ ^ e) ^ r = eval K _ ξ (monomial (I r) 1) := by
      have exponent : n - 1 = i + j := by grind
      have power : ρ i ξ ^ e = (ξ β.1).coeff i ^ p ^ j := by simp [exponent, pow_add, pow_mul]
      rw [← X_pow_eq_monomial, map_pow, WittJet.eval_X, power, pow_mul]
    have weight (r) : (I r).weight (normalizedWeight p 1) = r := by
      have unit : p ^ j * normalizedWeight p 1 v = 1 := pow_mul_normalizedWeight _
      rw [Finsupp.weight_single]
      simp [mul_right_comm _ (r : ℝ), unit]
    have block (r) : ↑(I r).support ⊆ Set.Iic β :=
      Finsupp.single_mem_supported ℕ _ (Sigma.mk_le_mk_iff.2 (Nat.le_of_lt_succ lt))
    -- The term `s ^ (k - l) P'_k P_l` is zero for `k < l`, and else raises the level by its degree.
    have expansion : (fun ξ => (X.digitTranslation β z z' i ξ).val) = ∑ k : Fin _, ∑ l : Fin _,
        fun ξ : 𝐏 => eval K n ξ (monomial (I (k.val - l.val)) 1) •
          (X.level β z' k * X.level β z l) := by
      simp only [digitTranslation, transition, value, Finset.sum_fn]
    have entry (k l : Fin _) :
        X.level β z' k * X.level β z l ∈ X.raising β z z' (2 * p ^ S.a) (I (k - l)) := by
      obtain lt | le := lt_or_ge k l
      · simp [level_mul_level X.up_eq_up lt]
      have one_le : (1 : ℝ) ≤ 2 * p ^ S.a := mod_cast NeZero.one_le
      exact (X.level_mul_level_mem_raising le (block _) (by rw [weight, Nat.cast_sub le])).imp_left
        (moving_mono (by gcongr) ·)
    rw [expansion]
    exact sum_mem fun k _ => sum_mem fun l _ => monomial_mem_polynomialMaps (entry k l)

/-- **A product of one factor for each digit translates by a Witt vector.** Let the block lie over
the variable `l` and have the depth `d`. For some integer `z` there are operators `A ξ`, polynomial
in `ξ`, that move distributions by `ξ l - z` if no coordinate of `ξ` is zero
(`IsGenericTranslation`), and whose inverses move them by `z - ξ l`. Both raise orders by at most
`2 p ^ a` for each of the `d` digits. In the proof `z` is the sum of the `p ^ i`, `i < d`, and `A ξ`
is the product of the factors `digitTranslation`. -/
theorem exists_isGenericTranslation :
    let c := blockDepth β * (2 * p ^ S.a : ℝ)
    ∃ (A : _) (z : ℕ), X.IsGenericTranslation β z 0 (· β.1 - z) c A ∧
      X.IsGenericTranslation β 0 z (z - · β.1) c A⁻¹ := by
  -- Let `a j ξ` be the sum of the terms `p ^ i [t]`, `i ≤ j`, of the Teichmüller expansion of
  -- `ξ l`. For `j = d - 1` it is `ξ l` modulo `p ^ d`, so it suffices to translate by `a j ξ - z`.
  let a (j) (ξ : 𝐏) := ∑ i ≤ j, teichmuller p (ρ i ξ) * p ^ i
  let c (j : ℕ) := (j + 1 : ℕ) * (2 * p ^ S.a : ℝ)
  suffices digits : ∀ j < blockDepth β, ∃ (A : _) (z : ℕ),
      X.IsGenericTranslation β z 0 (a j · - z) (c j) A ∧
        X.IsGenericTranslation β 0 z (z - a j ·) (c j) A⁻¹ by
    obtain ⟨A, z, forth, back⟩ := digits β.2 (lt_add_one _)
    have dvd (ξ : 𝐏) : (p : 𝕎) ^ blockDepth β ∣ ξ β.1 - a β.2 ξ :=
      (ξ β.1).dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff β.2
    exact ⟨A, z, forth.of_dvd (by simpa), back.of_dvd (by simpa [dvd_sub_comm])⟩
  -- The lowest digit has the factor from the centre `1` to `0`, with the shift `[t] - 1`. For one
  -- more digit `i = j + 1` multiply by the factor from the centre `z + p ^ i` to `z`. The inverse
  -- of a factor is the factor with the two centres exchanged.
  intro j lt
  induction j with
  | zero =>
    have digit (z z') := X.isGenericTranslation_digitTranslation β z z' lt
    exact ⟨X.digitTranslation β 1 0 0, 1, by simpa [a, c] using digit 1 0,
      by simpa [a, c] using! digit 0 1⟩
  | succ j ih =>
    obtain ⟨A, z, forth, back⟩ := ih (by omega)
    have digit (z z') := X.isGenericTranslation_digitTranslation β z z' lt
    refine ⟨A * X.digitTranslation β (z + p ^ (j + 1)) z (j + 1), z + p ^ (j + 1),
      forth.mul (digit _ z) ?shift ?error, (digit z _).mul back ?shift_inv ?error_inv⟩
    -- The new factor has the shift `([t] - 1) p ^ i`, and its inverse the opposite one.
    case shift | shift_inv =>
      intro ξ
      push_cast [a, ← Nat.range_succ_eq_Iic, Finset.sum_range_succ]
      ring
    case error | error_inv => simp [c, add_mul, add_comm]

/-! ### Translations at all points -/

variable {X β} in
/-- **From generic values to Taylor coefficients.** Let the block `β` lie over the variable `l`. For
generic `ξ` let `A ξ` translate by `ξ l - z` and its inverse by `z - ξ l`, with the error `c`. Let
both be polynomials in `ξ` whose terms
of degree `r` move distributions from `z` to `0`, and from `0` to `z` for the inverse, and raise the
level by at least `r` and the order by at most `r + c` (`IsGenericTranslation`). Then for all `ξ`
and `η` the quotient `A (ξ + ε) / A (η + ε)` is a polynomial in `ε` whose terms move distributions
from `η l` to `ξ l`. A term of degree `r` raises the level by at least `r` and the order by at most
`r + 2 c`. -/
theorem IsGenericTranslation.div_mem_raising {z c A}
    (forth : X.IsGenericTranslation β z 0 (· β.1 - z) c A)
    (back : X.IsGenericTranslation β 0 z (z - · β.1) c A⁻¹) (ξ η) :
    (fun ε => (A (ξ + ε) / A (η + ε)).val) ∈
      polynomialMaps p (X.raising β (η β.1) (ξ β.1) (c + c)) := by
  -- A shift of the variable keeps the bound for the rise of the weight, so the product has one.
  have shifted {f χ χ'} (hf : f ∈ polynomialMaps p (X.raising β χ χ' c)) (w : 𝐏) :
      (f <| w + ·) ∈ polynomialMaps p (X.weightRaising β) :=
    add_mem_polynomialMaps hf w fun _ _ hJ => inf_le_of_right_le (weightRaising_le hJ)
  have product : (fun ε => (A (ξ + ε) * A⁻¹ (η + ε)).val) ∈ polynomialMaps p (X.weightRaising β) :=
    mul_mem_polynomialMaps (shifted forth.mem_raising ξ) (shifted back.mem_raising η)
      mul_mem_weightRaising
  obtain ⟨u, raises, value⟩ : ∃ u : _ →₀ _, (∀ I, u I ∈ X.weightRaising β I) ∧
      polynomialMap p K u = fun ε => (A (ξ + ε) * A⁻¹ (η + ε)).val := product
  -- It remains to see that each coefficient `u I` moves `η l` to `ξ l`, even with the error `2 c`.
  suffices moves : ∀ I, u I ∈ X.moving β (η β.1) (ξ β.1) (c + c) from
    ⟨u, fun I => ⟨moving_mono (le_add_of_nonneg_left (weight_nonneg I)) (moves I), raises I⟩,
      by simpa [div_eq_mul_inv] using value⟩
  -- This is a linear condition, so it suffices to check it for the values of the polynomial at the
  -- Zariski dense set of `ε` where no coordinate of `ξ + ε` or `η + ε` is zero. This is the set
  -- where a product `g g'` of nonzero polynomials does not vanish.
  obtain ⟨g, g_ne, at_ξ⟩ := exists_ne_zero_forall_eval_ne_zero_iff (n := n) ξ
  obtain ⟨g', g'_ne, at_η⟩ := exists_ne_zero_forall_eval_ne_zero_iff (n := n) η
  refine coeff_mem_of_forall_polynomialMap_mem (p := p) (mul_ne_zero g_ne g'_ne) fun ε generic => ?_
  rw [map_mul, mul_ne_zero_iff, at_ξ, at_η] at generic
  -- In such a value the shifts by `ε l` and `z` cancel.
  have point : ξ β.1 = η β.1 + (z - (η β.1 + ε β.1)) + (ξ β.1 + ε β.1 - z) := by ring
  rw [value, point]
  exact mul_mem_moving (forth.mem_moving _ generic.1 _) (back.mem_moving _ generic.2 _) le_rfl

/-- Invertible operators `U ξ` for the block `β` over the variable `l`, a choice of the family in
`exists_isGenericTranslation`: for some integer `z` not depending on `ξ`, `U ξ` is polynomial in `ξ`
and moves distributions by `ξ l - z`, up to an error in their order (`moving`), if no coordinate of
`ξ` is zero. The shift `z` cancels in the quotients `U ξ / U η`, which move distributions from
`η l` to `ξ l` (`translation_div_mem`). The model is the translation by `ξ`, which takes the Dirac
mass `δ_0^(0)` (evaluation at `0`) to evaluation at `ξ`, that is `∑ ξ ^ k δ_0^(k)` for the `k`-th
Taylor coefficients `δ_0^(k)` at `0`. -/
def translation : 𝐏 → (Module.End K M.Carrier)ˣ := (X.exists_isGenericTranslation β).choose

local notation "U" => translation X β

/-- **Taylor's formula for translations, in both points.** The operators `U (ξ + ε) / U η` and
`U ξ / U (η + ε)` are polynomials in `ε`; here `ξ + ε` is a Witt sum. Their terms move distributions
from `η l` to `ξ l`, and raise the level by at least the degree `r` of the monomial and the order by
at most `r + Δ`. `Interpolation` uses the first form, and `Annihilator` the second. -/
theorem translation_div_mem (ξ η) :
    (fun ε => (U (ξ + ε) / U η).val) ∈ polynomialMaps p (X.raising β (η β.1) (ξ β.1) S.Δ) ∧
      (fun ε => (U ξ / U (η + ε)).val) ∈ polynomialMaps p (X.raising β (η β.1) (ξ β.1) S.Δ) := by
  -- For generic `ξ` the operator `U ξ` translates from a centre `z` with the error
  -- `c ≤ 2 n p ^ a ≤ Δ / 6` (`le_Δ₀`), and the quotients below have six such factors.
  obtain ⟨z, forth, back⟩ := (X.exists_isGenericTranslation β).choose_spec
  rw [← translation] at forth back
  set c := blockDepth β * (2 * p ^ S.a : ℝ)
  have small := calc 6 * c
    _ = (p ^ S.a * (12 * blockDepth β) : ℕ) := by
        push_cast [c]
        ring
    _ ≤ S.Δ := by grw [blockDepth_le β, S.le_Δ₀, Margins.Δ]
  -- The quotients `U (ξ + ε) / U (η + ε)` translate from `η` to `ξ`.
  have law (ξ η) : (fun ε => (U (ξ + ε) / U (η + ε)).val) ∈
      polynomialMaps p (X.raising β (η β.1) (ξ β.1) (c + c)) := forth.div_mem_raising back ξ η
  -- They carry the Taylor formula from the origin to all points:
  -- `U (ξ + ε) = U (ξ + ε) / U ε * U ε` and `(U (η + ε))⁻¹ = (U ε)⁻¹ * (U ε / U (η + ε))`.
  have forthAt (ξ) :
      (fun ε => (U (ξ + ε)).val) ∈ polynomialMaps p (X.raising β z (ξ β.1) (c + (c + c))) := by
    simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (law ξ 0) forth.mem_raising le_rfl
  have backAt (η) :
      (fun ε => (U (η + ε))⁻¹.val) ∈ polynomialMaps p (X.raising β (η β.1) z (c + c + c)) := by
    simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising back.mem_raising (law 0 η) le_rfl
  -- Multiply one of these two polynomials by the value of the other at `ε = 0`.
  constructor
  · simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (forthAt ξ) (const_mem_polynomialMaps (backAt η)) (by linarith)
  · simpa [div_eq_mul_inv] using
      mul_mem_polynomialMaps_raising (const_mem_polynomialMaps (forthAt ξ)) (backAt η) (by linarith)

end LocalComparison.DistributionModel
