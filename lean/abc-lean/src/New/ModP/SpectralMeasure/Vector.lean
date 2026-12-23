import New.ModP.SpectralMeasure.Laws
import Lib.Polynomial.ProjectiveLine.JetFamily
import Lib.Probability.Shear

/-!
# Digit filtrations of tuples of residues

This file extends the laws of `SpectralMeasure.Laws` from one residue mod `p ^ n` to tuples, such as
the coefficients of the random polynomials in `OsculatingCurve`, `Lift.DigitPoint` and
`WittVanishing.JetDuality` (step 5 of the overview). A digit profile `a` gives the base-`p` digit
`i` a weight `a i μ ≥ 0`, decreasing in `i`, at each real parameter `μ`, and `ζ(a)(E)` is the
filtration that records a uniform residue `E` with these weights (`SpectralMeasure.filtration`). For
a tuple `A` of digit profiles and a uniform tuple `E`, `ζ(A)(E)` (`piFiltration`) is the sum under
`∔` of the `ζ(A α)(E α)`.

Main results: the coordinates are orthogonal (`inner_piFiltration`), so that `ζ` is additive; in the
order of families `ζ(A)` is the join of its terms (`piFiltration_leAlong_iff`); and the *linear law*
(`piFiltration_leAlong`): if each nonzero entry `T β α` of a matrix has `A' β ≤ A α`, then
`ζ(A')(E + T D) ∔ ζ(A)(D) = ζ(A')(E) ∔ ζ(A)(D)` for independent uniform `E, D`. For `A' = A` and
invertible `T` this gives `ζ(A)(T E) = ζ(A)(E)` (`comap_eq_self_of_leAlong` in `Family.Lattice`).
For example `ζ(A)(E₀ + z E₁, E₁) = ζ(A)(E₀, E₁)` if `A 0 ≤ A 1`; and on the coefficients of a
polynomial, `f(X) ↦ f(X + s)` fixes `ζ(A)` if the weights increase with the exponent
(used for `inner_taylorFlag_of_le` in `OsculatingCurve`).
-/

open Function Discrete CatZeroCone Matrix
open scoped NNReal RealInnerProductSpace

noncomputable section

open Classical in
/-- The entry `i` of the linear map `g` involves only the entries `j` whose weight `a j` is at least
`d i`: the matrix of `g` is triangular for the order of weights. Example: for `(X, V) ↦ (X + V, V)`
and `d = a` this says that the weight of `X` is at most that of `V`. Such maps respect the
order of digit filtrations (`piFiltration_leAlong`). -/
@[simp] def DependsOnHeavier {R σ τ ω : Type} [CommRing R] [Fintype σ] [LE ω]
    (g : (σ → R) →ₗ[R] τ → R) (d : τ → ω) (a : σ → ω) : Prop :=
  ∀ i j, g.toMatrix' i j ≠ 0 → d i ≤ a j

namespace ModP.SpectralMeasure

open DigitProfile CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  (S : SpectralMeasure W 𝔥) {n : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ] {A A' : σ → DigitProfile}
  {E : SampleSpace → σ → ZMod (p ^ n)} {ϱ : ℝ≥0}

/-- **Gram law.** The coordinates are orthogonal: `⟪ζ(A), ζ(A')⟫ = ∑_α ⟪ζ(A α), ζ(A' α)⟫`. The terms
are given by `inner_filtration`. -/
theorem inner_piFiltration (A A' : σ → DigitProfile) : ⟪S.piFiltration n A, S.piFiltration n A'⟫ =
    ∑ α, ⟪S.filtration n (A α), S.filtration n (A' α)⟫ := by
  have hE := uniform_uniformVariable (σ → ZMod (p ^ n))
  rw [← inner_coneSum_apply hE, ← S.piFiltration_eq_coneSum _ _ hE,
    ← S.piFiltration_eq_coneSum _ _ hE, inner_apply]

/-- The inner product with a digit filtration is additive in the weights. -/
theorem inner_piFiltration_add (B A A' : σ → DigitProfile) :
    ⟪S.piFiltration n B, S.piFiltration n (A + A')⟫ =
      ⟪S.piFiltration n B, S.piFiltration n A⟫ + ⟪S.piFiltration n B, S.piFiltration n A'⟫ := by
  simp [inner_piFiltration, inner_filtration_add, Finset.sum_add_distrib]

/-- Additivity: `ζ(A + A') = ζ(A) ∔ ζ(A')`. -/
theorem piFiltration_add (A A' : σ → DigitProfile) :
    S.piFiltration n (A + A') = S.piFiltration n A ∔ S.piFiltration n A' := by
  apply eq_coneAdd_of_inner_eq_add <;> apply inner_piFiltration_add

/-- Homogeneity: `ζ(t A) = t ζ(A)` for `t ≥ 0`. -/
theorem piFiltration_smul (t : ℝ≥0) (A : σ → DigitProfile) :
    S.piFiltration n (t • A) = t • S.piFiltration n A := by
  simp [piFiltration, filtration_smul, map_coneSum _ (smul_coneAdd t)]

theorem piFiltration_zero : S.piFiltration (σ := σ) n 0 = 0 := by
  simpa using S.piFiltration_smul (σ := σ) 0 0

variable (E) in
/-- The filtrations `ζ(A)(E)` of one tuple `E` of residues, for all choices of the weights `A`, form
a flat set (`IsFlat`): it is closed under sums, and the inner product is additive on it, as on a
convex cone in `L²`. -/
theorem isFlat_range_piFiltration : IsFlat (Set.range (S.piFiltration n · E)) :=
  isFlat_range ⟨0, by simp [piFiltration_zero]⟩ (· + ·) fun _ _ _ => by
    simp only [inner_apply, inner_piFiltration_add]

/-- With all weights equal to `1` the family `ζ` is the family `𝓘` that records all of `E`, also
written `1`. -/
theorem piFiltration_one_eq : S.piFiltration (σ := σ) n 1 = 1 := CenteredFamily.ext fun E hE => by
  simp [S.piFiltration_eq_coneSum _ _ hE, filtration_one, hE, hE.apply, info_tuple hE]

/-- If only the coordinate `α` has a weight, `ζ` of the tuple is `ζ(A α)(E α)`. -/
theorem piFiltration_eq_filtration (α : σ) (zero : ∀ β ≠ α, A β = 0) (hE : Uniform E) :
    S.piFiltration n A E = S.filtration n (A α) (E · α) := by
  rw [S.piFiltration_eq_coneSum _ _ hE, coneSum_eq_single (Finset.mem_univ α)]
  simp +contextual [zero, filtration_zero]

/-! ### Order

Write `x ≤_f y` (`LeAlong`) if `x(E + f D) ∔ y(D) = x(E) ∔ y(D)` for independent uniform `E`, `D`;
one says that `y` *absorbs* `f` in `x`, and writes `x ≤ y` if `f` is the identity. The first three
theorems say that in this order `ζ(A)` is the join of its terms `ζ(A α)`. -/

section Join

variable {S} {Θ : Type} [Finite Θ] [Nonempty Θ] {y : CenteredFamily W.M.Filtration Θ}

/-- If `z ≤_f ζ(A α)` for one coordinate `α`, then `z ≤ ζ(A)` along `v ↦ f (v α)`. -/
theorem _root_.ModP.CenteredFamily.LeAlong.piFiltration {Γ : Type} [Finite Γ] [AddCommGroup Γ]
    {z : CenteredFamily W.M.Filtration Γ} {f : ZMod (p ^ n) → Γ} {α : σ}
    (h : LeAlong f z (S.filtration n (A α))) :
    LeAlong (fun v => f (v α)) z (S.piFiltration n A) := by
  -- Compare `z` with the term at `α` and `0` with the other terms.
  classical
  rw [← coneSum_single α z]
  refine .coneSum_coneSum _ fun β => ?_
  obtain rfl | ne := eq_or_ne β α
  · simpa using! h.comap_right (isBalanced_eval β)
  · simpa [ne] using .zero_left

/-- If `ζ(A α) ≤_g y` for one coordinate `α`, then `ζ(A) ≤ y` along the map with the entry `g` at
`α` and `0` elsewhere. -/
theorem _root_.ModP.CenteredFamily.LeAlong.single_piFiltration [DecidableEq σ]
    {g : Θ → ZMod (p ^ n)} {α : σ} (h : LeAlong g (S.filtration n (A α)) y) :
    LeAlong (fun d => Pi.single α (g d)) (S.piFiltration n A) y := by
  -- The translation moves the term at `α`, which lies below `y`, and fixes the others.
  rw [← coneSum_single α y]
  refine .coneSum_coneSum _ fun β => ?_
  refine .comap_left ?_ (Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) β) _ rfl
  obtain rfl | ne := eq_or_ne β α
  · simpa [comp_def] using h
  · exact LeAlong.zero.congr (by simp [ne])

/-- A family absorbs a tuple `f` in `ζ(A)` if and only if it absorbs each entry `f α` in
`ζ(A α)`. -/
theorem piFiltration_leAlong_iff {f : Θ → σ → ZMod (p ^ n)} :
    LeAlong f (S.piFiltration n A) y ↔ ∀ α, LeAlong (f · α) (S.filtration n (A α)) y := by
  refine ⟨fun h α => (LeAlong.trans (g := Pi.evalAddMonoidHom _ α) le_self.piFiltration h :),
    fun h => ?_⟩
  -- `f` is the sum of the maps that keep one coordinate and put `0` in the others.
  classical
  exact .congr (.sum fun α => (h α).single_piFiltration) (by simp [Finset.univ_sum_single])

/-- Only entries of nonzero weight matter: let each such entry of `g` be an entry of `f` of the same
weight. A family that absorbs `f` absorbs `g`. -/
theorem _root_.ModP.CenteredFamily.LeAlong.piFiltration_of_forall_eq {f : Θ → σ → ZMod (p ^ n)}
    {g : Θ → τ → ZMod (p ^ n)} {B : τ → DigitProfile} (h : LeAlong f (S.piFiltration n A) y)
    (among : ∀ t, B t ≠ 0 → ∃ s, B t = A s ∧ ∀ d, f d s = g d t) :
    LeAlong g (S.piFiltration n B) y := by
  refine piFiltration_leAlong_iff.2 fun t => ?_
  by_cases zero : B t = 0
  · simpa [zero, filtration_zero] using .zero_left
  · obtain ⟨s, weight, entry⟩ := among t zero
    exact weight ▸ (piFiltration_leAlong_iff.1 h s).congr entry

end Join

/-- `ζ` is monotone in the weights. -/
theorem piFiltration_mono (h : A ≤ A') : S.piFiltration n A ≤ S.piFiltration n A' :=
  piFiltration_leAlong_iff.2 fun α =>
    LeAlong.piFiltration (f := id) (S.filtration_mono fun i _ => h α i)

/-- If all weights are at most `ϱ`, then `ζ(A) ≤ ϱ 𝓘`. -/
theorem piFiltration_le_smul_one (h : A ≤ ϱ • 1) : S.piFiltration n A ≤ ϱ • 1 := by
  simpa only [piFiltration_smul, piFiltration_one_eq] using S.piFiltration_mono (n := n) h

/-- `ζ(A)` is *self-absorbing* (`IsSelfAbsorbing`): `ζ(A) ≤ ζ(A)` and `ζ(A) ≤ ϱ 𝓘` for some `ϱ`. The
first says `ζ(A)(E + D) ∔ ζ(A)(D) = ζ(A)(E) ∔ ζ(A)(D)` for independent uniform `E`, `D`, which can
fail for other families. -/
instance isSelfAbsorbing_piFiltration (A : σ → DigitProfile) :
    (S.piFiltration n A).IsSelfAbsorbing :=
  ⟨S.piFiltration_mono le_rfl, (exists_le_smul_one A).imp fun _ => S.piFiltration_le_smul_one⟩

/-! ### Linear changes of the variables -/

variable {S} in
/-- **The linear law.** If the row `t` of a linear map `T` involves only coordinates `s` with
`A' t ≤ A s`, then `ζ(A')(E + T D) ∔ ζ(A)(D) = ζ(A')(E) ∔ ζ(A)(D)` for independent uniform `E`, `D`
(`LeAlong`): what is added to `E t` is already recorded with at least the weight of `E t`.
Characters move the other way, by `x ↦ x ∘ T`, and this map takes each step of `ζ(A')` into that of
`ζ(A)`. -/
theorem piFiltration_leAlong {A' : τ → DigitProfile}
    (T : (σ → ZMod (p ^ n)) →ₗ[ZMod (p ^ n)] τ → ZMod (p ^ n))
    (le : DependsOnHeavier T A' A) :
    (S.piFiltration n A').LeAlong T (S.piFiltration n A) := by
  -- Row `t` of `T v` is the sum of the terms `T t s * v s`.
  classical
  refine piFiltration_leAlong_iff.2 fun t =>
    .congr (.sum (f := fun s v => T.toMatrix' t s * v s) fun s => ?_) fun v => ?_
  · by_cases zero : T.toMatrix' t s = 0
    · simpa only [zero, zero_mul] using! LeAlong.zero
    · exact (leAlong_const_mul_of_le (S.filtration_mono fun i _ => le t s zero i) _).piFiltration
  · rw [← LinearMap.toMatrix'_mulVec, Finset.sum_apply, mulVec, dotProduct]

/-- Coordinates without weight may be left out: if the weights `A` vanish off the range of an
embedding `i` of index sets, then `ζ(A ∘ i)` at the sub-tuple `E ∘ i` is `ζ(A)(E)`. -/
theorem piFiltration_comp_comap (i : τ ↪ σ) (zero : ∀ s ∉ Set.range i, A s = 0) :
    (S.piFiltration n (A ∘ i)).comap (· ∘ i) (isBalanced_restrict i.injective) =
      S.piFiltration n A := by
  -- Both sides are the join of the terms `ζ(A (i t))(E (i t))`.
  refine eq_of_le_of_ge ?_ ?_
  · have terms : LeAlong (· ∘ i) (S.piFiltration n (A ∘ i)) (S.piFiltration n A) :=
      le_self.piFiltration_of_forall_eq fun t _ => ⟨i t, rfl, fun _ => rfl⟩
    exact terms.comap_left (LinearMap.funLeft ℕ _ i).toAddMonoidHom _ rfl
  · refine (le_self.comap_right (π := (· ∘ i)) _).piFiltration_of_forall_eq fun s ne => ?_
    obtain ⟨t, rfl⟩ := not_imp_comm.1 (zero s) ne
    exact ⟨t, rfl, fun _ => rfl⟩

end ModP.SpectralMeasure
