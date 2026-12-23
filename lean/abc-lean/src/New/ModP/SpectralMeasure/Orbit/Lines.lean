import New.ModP.SpectralMeasure.Orbit.Subspaces

/-!
# The pencil of lines modulo `p ^ n`

This file finds the first subspace with an orbit, for `Orbit.Diagonal`, and the symmetry that gives
the addition of scalars in `Orbit.Scalars` (step 5 of the overview; glossary in `Orbit.Subspaces`).
Let `V(D)` be the filtration with the weight `δ` on all digits of a uniform residue `D` mod `p ^ n`.
The orbit map `N_t`, `t ∈ Kˣ`, for the degrees `(0, 1)` imitates the scaling of slopes in `𝒳 ^ 2` by
`t`. The line `x_c = {(u, c u)}` (`line`) has the family `V(E₀ + c E₁)`; so `x_0` has the weights
`(δ, 0)` on `(E₀, E₁)`, and `x_∞ = {(0, v)}` is `V(E₁)`, with the weights `(0, δ)`. Let `h(t)` be
the fibre at `t` of the Harder–Narasimhan (HN) filtration for `x_0, x_c, x_∞` at `0, 1, ∞`. Then,
for `ϱ ≥ δ`, `N_t x_c ∔ ϱ 𝓘 = h(t) ∔ T'`, where `T'` has the weights `(ϱ - δ, ϱ - δ)`
(`family_orbitMap_line`). So for `s + t = 1` the reflection that exchanges `x_0` and `x_c` maps
`N_t x_c` into `N_s x_c`.

Main result (`hasOrbit_line`): `N_1 x_c = x_c` if `⌈V⌉ ≤ V` along `c` (`leastSaturating`). Then the
HN filtration of the lines `x_{a c}` at `a ∈ 𝔽_p` and `x_∞` at `∞` has the largest possible norm
(`Saturates`). In a plane over `K` this holds as the subbundle `O(-1)` spanned by `(1, c X)` passes
through all these lines. Proof: modulo `x_c` the fibre at `1` then has only the weight `δ` of `x_∞`.
Fewer lines give a smaller fibre, so the same holds for `h(1)` (`fibre_one_leAlong`), and `N_1 x_c`
is `0` modulo `x_c`.
-/

open Function Discrete CatZeroCone ParabolicBundle RealFiltration ModP.DigitProfile
  MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily

variable {p n : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {δ : Profile}

local notation "K" => 𝔽̄_[p]

/-- Exchanging the filtrations at `0` and `1` exchanges the fibres of the Harder–Narasimhan
filtration at `s` and `t` with `s + t = 1`. -/
theorem _root_.ParabolicBundle.fibre_hnFiltration_swap {Y : Type*} [CatZeroCone Y]
    [WeightCone K W.M Y] (x y z : Y) {s t : K} (sum : s + t = 1) :
    (hnFiltration (zeroOneInfty K) ![y, x, z]).fibre t =
      (hnFiltration (zeroOneInfty K) ![x, y, z]).fibre s := by
  have data : ![y, x, z] = (![x, y, z] <| Equiv.swap 0 1 ·) :=
    (Matrix.cons_cons_comp_swap_zero_one ..).symm
  have point : -1 * t + 1 = s := by linear_combination -sum
  rw [data, fibre_hnFiltration_comp_equiv _ _ (neg_ne_zero.2 one_ne_zero) 1, point]
  simp [Fin.forall_fin_succ, coe_zeroOneInfty, Equiv.swap_apply_def]

open Matrix ValuedModule MetricLattice IsSelfAbsorbing

variable {c : ZMod (p ^ n)} {ϱ : ℝ≥0} {s t : 𝔽̄_[p]ˣ}

local notation "R" => ZMod (p ^ n)
local notation "ζ" a:max => S.piFiltration n (onAllDigits ∘ a)
-- The family with the weight `δ` on all digits of one residue.
local notation "V" => S.filtration n (onAllDigits δ)

omit [Fact p.Prime] in
/-- The form `(d₀, d₁) ↦ d₀ + c d₁` has fibres of equal size (`IsBalanced`), so it takes uniform
pairs to uniform residues. -/
theorem isBalanced_vecMul_col (c : R) :
    IsBalanced (replicateCol Unit ![1, c]).vecMulLinear.toAddMonoidHom :=
  .of_surjective_addMonoidHom _ fun v => ⟨![v (), 0], by simp [funext_iff, vecHead]⟩

variable (S δ c) in
/-- The line `x_c = {(u, c u)}` in `𝒳 ^ 2`, the graph of the multiplication by `c`. -/
def line : (S.characters n δ).Sub (Fin 2) := .map (replicateCol Unit ![1, c]) ⊤

@[simp] theorem mem_line {a} : a ∈ S.line δ c ↔ c • a 0 = a 1 := by
  trans ∃ u, u = a 0 ∧ c • u = a 1
  · simp [line, Sub.mem_map, funext_iff, onTuples_apply, (Equiv.funUnique ..).exists_congr_left]
  · exact exists_eq_left

-- Notation: `ℓ c` is the family of the line `x_c`, and `ζ ![0, δ]` is `x_∞`; `N t` is the orbit map
-- for the degrees `(0, 1)`; `h t` is the fibre at `t` for the lines `x_0`, `x_c`, `x_∞` (in this
-- file `h` is not the scale).
local notation "ℓ" c:max => Sub.family (S.line δ c)
local notation "N" => orbitMap ![0, 1]
local notation "h" t:max =>
  LimitBundleFiltration.fibre (hnFiltration (zeroOneInfty K) ![ℓ 0, ℓ c, ζ ![0, δ]]) (t : K)

/-- The family of the line takes a uniform pair `E` to the filtration with the weight `δ` on all
digits of `E 0 + c E 1`. -/
theorem family_line : ℓ c = (ζ fun _ => δ).comap _ (isBalanced_vecMul_col c) := by
  rw [line, family_map_eq_comap, family_top]
  rfl

/-- The line of slope `c` is the family `V(E₀ + c E₁)`. So a family absorbs the pair of maps
`f = (f₀, f₁)` in the line (`LeAlong`) if and only if it absorbs `f₀ + c f₁` in `V`. -/
theorem line_leAlong_iff {Θ : Type} [Finite Θ] [Nonempty Θ] {f : Θ → Fin 2 → R}
    {y : CenteredFamily W.M.Filtration Θ} :
    (ℓ c).LeAlong f y ↔ LeAlong (fun d => f d 0 + c * f d 1) V y := by
  rw [family_line, ← restrict_eq_comap, restrict_leAlong_iff, piFiltration_leAlong_iff]
  simp [vecMul, dotProduct, mul_comm]

/-- The line of slope `0` is the first axis. -/
theorem family_line_zero : ℓ 0 = ζ ![δ, 0] := by
  -- Both sides read only the first coordinate.
  rw [family_line, ← S.piFiltration_comp_comap (σ := Fin 2) (.punit 0)
    (by simp [Embedding.punit, DigitProfile.ext_iff])]
  congr 1
  ext
  simp [Embedding.punit, vecMul, dotProduct]

variable (le : ∀ μ, δ μ ≤ ϱ)
include le

-- The weights `δ` and `ϱ - δ` on all digits of all coordinates; they add up to `ϱ 𝓘`. So `T` is `V`
-- in each coordinate.
local notation "T" => ζ fun _ => δ
local notation "T'" => ζ fun _ => ϱ • 1 - δ

/-- Let `δ ≤ ϱ`, and let `T`, `T'` have the weights `δ`, `ϱ - δ` on all digits of both coordinates,
so that `T ∔ T' = ϱ 𝓘`. This pair splits the family `ℓ c` of the line of slope `c` (`Splits`):
`⟪ℓ c, T ∔ T'⟫ = ⟪ℓ c, T⟫ + ⟪ℓ c, T'⟫`. -/
theorem splits_line : Splits T T' (ℓ c) := by
  -- This holds for `U`, that is `V` on tuples of length one, and a weight on two coordinates lies
  -- above that on one.
  let U := ζ fun _ : Unit => δ
  have seen (γ) : ⟪U, ζ fun _ => γ⟫ ≤ ⟪ℓ c, ζ fun _ => γ⟫ := by
    rw [family_line]
    exact (piFiltration_onAllDigits_leAlong (by simp)).inner_le_inner_comap le_self _
  exact .of_le <| calc ⟪ℓ c, T ∔ T'⟫
    -- Both sums are `ϱ 𝓘`, and the line has the mass of `U`.
    _ = ⟪U, T ∔ T'⟫ := by
        simp [piFiltration_coneAdd_sub, le, family_line, U, CatZeroCone.inner_smul_right]
    _ = ⟪U, T⟫ + ⟪U, T'⟫ := by rw [← piFiltration_add, inner_piFiltration_add]
    _ ≤ ⟪ℓ c, T⟫ + ⟪ℓ c, T'⟫ := add_le_add (seen _) (seen _)

/-- **The orbit of a line, from three lines.** Place the lines of slopes `0, c, ∞` as parabolic
weights at `0, 1, ∞`, and let `h t` be the fibre at `t` of their Harder–Narasimhan filtration. Up to
terms that do not depend on `t`, this is the image `y` of the line of slope `c` under the orbit map
at `t` for the degrees `(0, 1)`: the sum of `y` and the weight `ϱ ≥ δ` on all digits is the sum of
`h t` and the weight `ϱ - δ`. -/
theorem family_orbitMap_line : (N t (S.line δ c)).family ∔ ϱ • 1 = h t ∔ T' := by
  -- The products with the three lines `z v` are additive on `T ∔ T' = ϱ 𝓘`, and the masses of the
  -- lines add up in the fibre.
  let z := ![ℓ 0, ℓ c, ζ ![0, δ]]
  have splits : ∀ v, Splits T T' (z v)
    | 0 | 1 => splits_line le
    | 2 => by simp [z, Splits, ← piFiltration_add, inner_piFiltration_add]
  have masses : ⟪h t, T ∔ T'⟫ = ∑ v, ⟪z v, T ∔ T'⟫ := by
    simp only [piFiltration_coneAdd_sub fun _ => le, CatZeroCone.inner_smul_right, z,
      inner_fibre_hnFiltration_one, Finset.mul_sum]
  -- So `T'` may be added to the first line. This gives the weights `(ϱ, ϱ - δ)` of the orbit map.
  have bound : ∀ i μ, (![0, 1] i • δ) μ ≤ ϱ := by simp [le]
  have weights (i) : ![0, 1] i • δ = ![0, δ] i := by fin_cases i <;> simp
  have first : (ζ fun i => ϱ • 1 - ![0, δ] i) = ℓ 0 ∔ T' := by
    rw [family_line_zero, ← piFiltration_add]
    congr 1 with i
    fin_cases i <;> simp [le]
  calc _ = (hnFiltration (zeroOneInfty K) ![ℓ 0 ∔ T', ℓ c, ζ ![0, δ]]).fibre (t : K) := by
        simp only [family_orbitMap_coneAdd bound, weights, first]
    _ = _ := fibre_hnFiltration_triple_coneAdd splits masses

omit le

/-- **Symmetry `s ↔ 1 - s`**, which yields the addition of scalars. Let `s + t = 1`. The reflection
`(u, v) ↦ (u, c u - v)` maps the image of the line of slope `c` under the orbit map at `t` for the
degrees `(0, 1)` into that at `s`. In the model of a torus action these are the lines `v = t c u`
and `v = s c u`. -/
theorem reflection_mem_hom (sum : (s : K) + t = 1) :
    !![1, 0; c, -1] ∈ (N t (S.line δ c)).hom (N s (S.line δ c)) := by
  -- The reflection exchanges the lines at `0` and `c`, and keeps the other filtrations.
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have fibres : (h t).LeAlong !![1, 0; c, -1].vecMulLinear (h s) := by
    rw [← fibre_hnFiltration_swap _ _ _ sum]
    exact .fibre_hnFiltration _ _ fun
      | 0 | 1 => mem_hom_iff_leAlong.1 <| Sub.mem_hom.2 fun a mem => by
        simp [onTuples_apply, ← mem_line.1 mem]
      | 2 => piFiltration_onAllDigits_leAlong fun i j _ μ => by
        fin_cases i <;> fin_cases j <;> simp_all
  refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
  rw [family_orbitMap_line le, family_orbitMap_line le]
  exact fibres.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))

-- The marked points `ℙ¹(𝔽_p)` in `ℙ¹(K)`.
local notation "ℙ" => OnePoint.primeFieldPoint p

/-- Let `V(D)` give the weight `δ` to all base-`p` digits of a uniform residue `D`, and let the
least saturating family `⌈V⌉` lie below `V` along the multiplication by `c` (`LeAlong`). Let `h 1`
be the fibre at `1` of the Harder–Narasimhan filtration for the lines of the slopes `0, c, ∞` at
`0, 1, ∞`, a family of uniform pairs `E`. Then `h 1 (E) ∔ V(D)` does not change if `E` is translated
by `(-c D, D)`, which fixes `E₀ + c E₁`: modulo the line of slope `c` the fibre has only the weight
`δ`.
-/
theorem fibre_one_leAlong (rounded : (leastSaturating V).LeAlong (AddMonoidHom.mulLeft c) V) :
    (h (1 : Kˣ)).LeAlong (fun d => ![-c * d, d]) V := by
  -- The weight `V(D)` at `∞` saturates the translates `y a = V(E + a c D)`, the lines of the slopes
  -- `a c`. The three lines of `h` are among these `p + 1` lines.
  have saturates : Saturates ℙ (multiples p (.mulLeft c)) V V :=
    saturates_leastSaturating.mono_right rounded
  let y := translates (multiples p (.mulLeft c)) V 0 V
  -- The `y a` live on pairs and the lines on vectors; `e (d₀, d₁) = ![d₀, d₁]` identifies them.
  let e : R × R →+ Fin 2 → R := .pi ![.fst R R, .snd R R]
  have line (a : ZMod p) : (ℓ (a.val • c)).LeAlong e (y a) :=
    line_leAlong_iff.2 (le_self.shear_right .zero (by simp [e, mul_assoc]))
  have among : ∀ k, (![ℓ 0, ℓ c, ζ ![0, δ]] k).LeAlong e (y (zeroOneInfty (ZMod p) k))
    | 0 => by simpa using! line 0
    | 1 => by simpa [ZMod.val_one] using! line 1
    | 2 => piFiltration_leAlong_iff.2 fun
      | 0 => S.filtration_zero ▸ .zero_left
      | 1 => le_self.prod_snd
  -- So `h 1` lies below the fibre at `1` for all of them.
  have fewer : (h (1 : Kˣ)).LeAlong e ((hnFiltration ℙ y).fibre (ℙ (.some 1))) := by
    have nodes : zeroOneInfty K = (zeroOneInfty (ZMod p)).trans ℙ :=
      DFunLike.ext _ _ fun k => (map_zeroOneInfty (ZMod.castHom (dvd_refl p) K) k).symm
    have one : ℙ (.some 1) = .some 1 := (DFunLike.congr_fun nodes 1).symm
    rw [one, nodes]
    exact .fibre_hnFiltration_of_embedding _ _ _ among
  -- By saturation this fibre is `p V(E + c D) ∔ V(D)`, and the translation moves only `V(D)`.
  have graph : ((hnFiltration ℙ y).fibre (ℙ (.some 1))).LeAlong (fun d => (-c * d, d)) V := by
    rw [saturates.fibre_hnFiltration_eq]
    exact LeAlong.zero.shear_left le_self (by simp [ZMod.val_one])
  exact (fewer.trans graph).congr (by simp [e, funext_iff])

/-- **A line with an orbit.** Let `E`, `D` be independent, uniformly distributed residues modulo
`p ^ n`, and let `V(D)` be the filtration that gives the weight `δ` to all base-`p` digits of `D`.
Suppose that the least saturating family `⌈V⌉` lies below `V` along the multiplication by `c`. Then
the orbit map at `t = 1` for the degrees `(0, 1)` fixes the line `{(u, c u)}` (`HasOrbit`), as it
would under a true action of `Kˣ`.

The hypothesis holds for `c = p ^ (n - 1)` if `δ` is zero or `𝔥 μ` at each `μ`, with the unit `𝔥` of
`S` (`leastSaturating_filtration_leAlong`), and by Frobenius `δ` may be divided by any power of `p`.
`OsculatingCurve` divides by `p ^ n`, so that the degree `p ^ n` of `Orbit.Diagonal` has the weight
`𝔥 μ`. -/
theorem hasOrbit_line (rounded : (leastSaturating V).LeAlong (AddMonoidHom.mulLeft c) V) :
    HasOrbit (S.line δ c) ![0, 1] := by
  -- The form `J (u, v) = v - c u`, whose kernel is the line, maps `h 1` below the weight `δ`.
  let J : Matrix Unit (Fin 2) R := of fun _ => ![-c, 1]
  have along : (h (1 : Kˣ)).LeAlong J.vecMulLinear T :=
    ((fibre_one_leAlong rounded).piFiltration (α := ())).congr
      (by simp [J, funext_iff, vecMul, dotProduct, mul_comm])
  -- Add the weight `ϱ - δ` on both sides and cancel `ϱ 𝓘`: the form kills the image of the line.
  obtain ⟨ϱ, le⟩ := δ.exists_upper_bound
  have killed : J ∈ (N 1 (S.line δ c)).hom ⊥ := by
    refine mem_hom_iff_leAlong.2 (.of_add_smul_one (θ := ϱ) ?_)
    rw [family_orbitMap_line le, family_bot, zero_coneAdd, ← piFiltration_coneAdd_sub fun _ => le]
    exact along.leAlong_coneAdd (piFiltration_onAllDigits_leAlong (by simp))
  -- So the image lies in the line, and it has the same dimension.
  have below : N 1 (S.line δ c) ≤ S.line δ c := Sub.le_def.2 fun a mem => mem_line.2 <| by
    simpa [J, funext_iff, onTuples_apply, neg_add_eq_zero] using Sub.mem_hom.1 killed a mem
  exact .of_le below (by simpa)

end ModP.SpectralMeasure
