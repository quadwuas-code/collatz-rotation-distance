import Lib.WittJet.Disc
import Lib.WittJet.PolynomialMap

/-!
# Blocks of Witt coordinates

This file has the lemmas on monomials for `Pairing` and `Annihilator` in the proof of jet duality;
the picture of the folder, its reading order and its glossary are in `JetDuality.Defs`. `K` is a
field, the variable `l : ι` is a Witt vector of length `n`, and `JetRing K ι n` is the polynomial
ring in the coordinates `(l, j)`, of degrees `p ^ (j + 1 - n)` as in `Atlas` (`normalizedWeight`,
the weight `p ^ j` over `p ^ (n - 1)`). Put `(l, j) ≤ (l, i)` if `j ≤ i`; different variables are
incomparable. The pair `β = (l, i)` also names the *block* of the coordinates `≤ β`, which give the
vector modulo `p ^ (i + 1)` if `K` is perfect of characteristic `p`; its *depth* is `i + 1`.
A vector of length `3` has `X₀, X₁, X₂` of
degrees `1 / p ^ 2, 1 / p, 1` and the blocks `{X₀}`, `{X₀, X₁}`, `{X₀, X₁, X₂}`.

Carries go up: for `p = 2` the translation `G ↦ G(y + X)` (`translate`, Witt sum) takes `X₀` to
`X₀ + y₀` and `X₁` to `X₁ + y₁ - X₀ y₀`. So it adds to each coordinate a polynomial in the lower
ones, so one free of the coordinate itself (`notMem_vars_translate_X_sub`), and keeps the
polynomials of bounded degree in a lower set of
coordinates (`translate_mem_supportedWeightLE`).
-/

open MvPolynomial

noncomputable section

namespace WittJet

variable {ι : Type*} (p : ℕ) {K : Type*} [Field K] {n : ℕ}

/-- The depth `i + 1` of the block `(l, i)`, which consists of the coordinates `(l, j)`, `j ≤ i`, of
the `l`-th Witt vector. -/
def blockDepth (β : WittIndex ι n) : ℕ := β.2 + 1

theorem blockDepth_le (β : WittIndex ι n) : blockDepth β ≤ n := β.2.isLt

variable {p}

theorem weight_nonneg (I : WittIndex ι n →₀ ℕ) : 0 ≤ I.weight (normalizedWeight p 1) := by
  rw [weight_normalizedWeight]
  positivity

variable [Fact p.Prime]

theorem normalizedWeight_pos (v : WittIndex ι n) : 0 < normalizedWeight p 1 v := by
  simp [coordWeight, NeZero.pos p]

/-- The degree of `(l, j)`, its normalised weight, is the inverse of `p ^ (n - 1 - j)`. -/
theorem pow_mul_normalizedWeight (v : WittIndex ι n) :
    p ^ (v.2.rev : ℕ) * normalizedWeight p 1 v = 1 := by
  have depth_eq : n - 1 = v.2.rev + v.2 := by grind
  have p_ne : (p : ℝ) ≠ 0 := NeZero.ne _
  simp [coordWeight, depth_eq, pow_add, field, -Fin.val_rev]

variable (p) in
/-- The integer `π = p ^ i` for the block `β = (l, i)`, of depth `d = i + 1`. As a Witt vector in
characteristic `p` its coordinate `i`, the last of the block, is one and the others are zero
(`eval_lastPoint`): for `i = 1` it is `p = (0, 1)`. It is the point to which `Annihilator` moves
vectors before it pairs them with polynomials, chosen as an integer that is not zero modulo `p ^ d`
(`DistributionModel.highSpan` gives the reason). -/
abbrev lastPoint (β : WittIndex ι n) : ℕ := p ^ (β.2 : ℕ)

variable {β : WittIndex ι n} {I L : WittIndex ι n →₀ ℕ}

local notation "wt" => Finsupp.weight (normalizedWeight p (ι := ι) (n := n) 1)

/-! ### Changing one coordinate

`Pairing` removes one coordinate at a time: it puts constants for `X β` in two polynomials and
integrates the product (`axisPairing_monomial`). -/

section

variable [DecidableEq ι] (β) (w : ι → WittVector p K) (s : K)

local notation "τ" => translate (K := K) n w

/-- The substitution of the constant `s` for the coordinate `β` in a polynomial. -/
def substitute : JetRing K ι n →ₐ[K] JetRing K ι n := aeval (Function.update X β (C s))

variable {β}

/-- In characteristic `p` the only nonzero coordinate of `π` in the block `β` is a one at `β`. So
the value at `π` of a polynomial in this block comes from putting `X β = 1` and then `X = 0`. -/
theorem eval_lastPoint [CharP K p] {V} (hV : V ∈ supported K (Set.Iic β)) :
    eval K n (lastPoint p β : ι → WittVector p K) V =
      eval K n (0 : ι → WittVector p K) (substitute β 1 V) := by
  -- Both sides are algebra maps in `V`, so compare them at the variables below `β = (l, i)`.
  refine (AlgHom.eqOn_adjoin_iff (ψ := (eval K n 0).comp (substitute β 1))).2 ?_ hV
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨l, j, i, -⟩ : v ≤ β := hv
  obtain rfl | ne := eq_or_ne j i
  · simp [substitute, lastPoint, WittVector.coeff_p_pow]
  · simp [substitute, WittVector.coeff_p_pow_eq_zero, ne, Fin.val_inj]

theorem substitute_mem_supported {T G} (hG : G ∈ supported K T) :
    substitute β s G ∈ supported K (T \ {β}) := by
  refine Algebra.adjoin_le (S := (supported K _).comap (substitute β s)) ?_ hG
  rintro _ ⟨v, hv, rfl⟩
  by_cases eq : v = β <;> simp [substitute, eq, hv, mem_supported]

omit [DecidableEq ι] in
/-- Carries go up: the coordinate `β` of `w + X` is `X β` plus a polynomial free of `X β`. -/
theorem notMem_vars_translate_X_sub : β ∉ (τ (X β) - X β).vars := fun mem ↦ by
  -- A monomial with `X β` has at least the degree of `X β`, and translation keeps the coefficients
  -- of such monomials.
  obtain ⟨a, ha, hβ⟩ := (mem_vars_iff_mem_support β).1 mem
  have heavy : coordWeight p n 1 β ≤ monomialWeight p a :=
    Finsupp.le_weight_of_ne_zero' _ (Finsupp.mem_support_iff.1 hβ)
  have same : (τ (X β)).coeff a = (X β).coeff a := by
    simp [coeff_translate, hasseDeriv_eq_C_of_le_monomialWeight (X_mem_weightLE β) heavy]
  simp [same] at ha

/-- Let `τ` be the translation `G ↦ G(w + X)` by the Witt vectors `w` (`translate`), and `X ^ L` a
monomial with no variable `v > β`, that is, no later coordinate of the same vector. Putting
`X β = s` in `τ (X ^ L)` gives `(x + s) ^ L β` times the translate of `X ^ L` with its power of
`X β` removed. Here `x = τ (X β) - X β`, which is free of `X β` (`notMem_vars_translate_X_sub`). -/
theorem substitute_translate_monomial (top : ∀ v ∈ L.support, ¬β < v) :
    substitute β s (τ (monomial L 1)) =
      (τ (X β) - X β + C s) ^ L β * τ (monomial (L.erase β) 1) := by
  have fixed {G} (free : β ∉ G.vars) : substitute β s G = G :=
    hom_congr_vars (f₁ := (substitute β s).toRingHom) (f₂ := .id _) (by ext; simp)
      (fun u hu _ ↦ by simp [substitute, ne_of_mem_of_not_mem hu free]) rfl
  have axis : substitute β s (τ (X β)) = τ (X β) - X β + C s := by
    rw [← fixed (notMem_vars_translate_X_sub w)]
    simp [substitute]
  -- The other factors have no variable `≥ β`, and neither have their translates.
  have rest : τ (monomial (L.erase β) 1) ∈ supported K (Set.Ici β)ᶜ := by
    refine translate_mem_supported (IsUpperSet.Ici β).compl (mem_supported.2 fun v hv le ↦ ?_) w
    obtain ⟨mem, ne⟩ : v ∈ L.support ∧ v ≠ β := by simpa [vars_monomial] using hv
    exact top v mem (ne.lt_of_le' le)
  conv_lhs => rw [← L.single_add_erase β, monomial_single_add]
  simp [axis, fixed fun mem ↦ mem_supported.1 rest mem Set.self_mem_Ici]

end

/-! ### Degrees -/

variable (p K) in
/-- The polynomials of degree at most `c` in the coordinates that lie in `T`. The argument `1` gives
every variable the factor one, so `(l, j)` has the degree `p ^ (j + 1 - n)`. -/
def supportedWeightLE (T : Set (WittIndex ι n)) (c : ℝ) : Submodule K (JetRing K ι n) :=
  (supported K T).toSubmodule ⊓ weightLE K (normalizedWeight p 1) c

variable {T : Set (WittIndex ι n)} {c : ℝ} {G : JetRing K ι n}

omit [Fact p.Prime] in
theorem mem_supportedWeightLE :
    G ∈ supportedWeightLE p K T c ↔ ∀ I ∈ G.support, ↑I.support ⊆ T ∧ wt I ≤ c := by
  -- A variable of `G` is a variable of one of its monomials.
  simp [supportedWeightLE, mem_supported, mem_weightLE, Set.subset_def, mem_vars_iff_mem_support]
  grind

/-- Translation keeps the polynomials of degree at most `c` in a lower set of coordinates. -/
theorem translate_mem_supportedWeightLE (lower : IsLowerSet T) (w : ι → WittVector p K)
    (hG : G ∈ supportedWeightLE p K T c) : translate n w G ∈ supportedWeightLE p K T c :=
  ⟨translate_mem_supported lower hG.1 w,
    translate_mem_weightLE_normalizedWeight zero_le_one w hG.2⟩

/-- A monomial about any point keeps the block and the degree bound of its exponent. -/
theorem translate_monomial_mem_supportedWeightLE (w : ι → WittVector p K)
    (light : ↑I.support ⊆ Set.Iic β ∧ wt I ≤ c) :
    translate n w (monomial I (1 : K)) ∈ supportedWeightLE p K (Set.Iic β) c :=
  translate_mem_supportedWeightLE (.Iic β) w <| by
    classical simpa [mem_supportedWeightLE, support_monomial] using light

theorem _root_.Finsupp.weight_erase {σ : Type*} (w : σ → ℝ) (I : σ →₀ ℕ) (v) :
    (I.erase v).weight w = I.weight w - I v * w v := by
  rw [eq_sub_iff_add_eq', ← nsmul_eq_mul, ← Finsupp.weight_single, ← map_add, I.single_add_erase]

omit [Fact p.Prime] in
/-- A monomial has at least the degree of its power of `X β`. -/
theorem mul_normalizedWeight_le (I : WittIndex ι n →₀ ℕ) : I β * normalizedWeight p 1 β ≤ wt I := by
  simpa [Finsupp.weight_erase] using weight_nonneg (p := p) (I.erase β)

end WittJet
