import Lib.Probability.Shear
import New.ModP.SpectralMeasure.Vector

/-!
# A distributive law for independent filtrations

Jet duality needs the subspace `⋂ {x β ≥ a β}` (order zero at `0`) to be large modulo a sum of steps
of `l β` (low order at a second point) and of `t β` (weight above order), two of the three parts of
`highSpan` (`DistributionModel`). This file bounds that sum, within the subspace, by steps of
`x β ∔ l β` and `t β`, for which `JetDuality.Cell` computes a probability. In a `GaussianModel` `W`
subspaces have a real dimension, `dim W = 1`, and a filtration `x` is read as a random variable with
the events `{x ≥ a}`. For flags with jumps `aᵢ`, `bᵢ` in a common adapted basis, `x ∔ y` has the
jumps `aᵢ + bᵢ` and `⟪x, y⟫` is the mean of `aᵢ bᵢ`. Unlike events, subspaces need not satisfy
`A ∩ (B + C) = A ∩ B + A ∩ C`: take three lines in a plane.

Main result (`iInf_step_inf_iSup_step_le`): let `x β`, `l β`, `t β` be the values of families
(`CenteredFamily`) at independent uniform variables `E β`; like variables of mean zero, those with
different `β` are orthogonal. If `⟪t, x ∔ l⟫ = ⟪t, x⟫ + ⟪t, l⟫`, then
`⋂ {x β ≥ a β} ∩ ∑ {l β ≥ c β} ⊆ ∑ {x β ∔ l β ≥ a β + c β}` modulo `∑ {t β ≥ d β}`. For then all
these filtrations lie in a set on which the inner product is additive (`IsFlat`), and
their steps distribute (`IsFlat.exists_isDistributive`). In use `x` and `l` are given
by the `m + 1` lowest digits of `X` and `X + p ^ m V`, in a block of depth `m + 1`, and `t` is `x`
plus the filtration of `V`; a count of digits gives the hypothesis (`inner_coneAdd_pow_mul`).
-/

open Function Discrete ModP CatZeroCone RealFiltration MeasureTheory
open scoped RealInnerProductSpace NNReal

variable {p n : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]}

namespace ModP

open CenteredFamily

/-- **A distributive law for independent blocks.** Let `E` be a uniform vector, and let `x β`,
`l β`, `t β` be families, to be taken at its coordinate `E β`. Let the inner product with `t β` be
additive on `x β`, `l β` (`central`); this fails for the indicators of three lines in a plane
(`Splits`). Read the filtrations as random variables and their steps as events: if all `x β ≥ a β`,
and `l β ≥ c β` or `t β ≥ d β` for some `β`, then `x β + l β ≥ a β + c β` or `t β ≥ d β` for some
`β`. Here 'or' is the sum of subspaces. -/
theorem iInf_step_inf_iSup_step_le {B Γ : Type} [Fintype B] [Finite Γ] [Nonempty Γ]
    {E : SampleSpace → B → Γ} (hE : Uniform E) {x l t : B → CenteredFamily W.M.Filtration Γ}
    (central : ∀ β, Splits (x β) (l β) (t β)) (a c d : B → ℝ) :
    (⨅ β, (x β (E · β)).step (a β)) ⊓
        ⨆ β, (l β (E · β)).step (c β) ⊔ (t β (E · β)).step (d β) ≤
      ⨆ β, ((x β ∔ l β) (E · β)).step (a β + c β) ⊔ (t β (E · β)).step (d β) := by
  -- The families `x β`, `l β`, `t β` lie in a flat set `K β`. Take a member of each `K β` and add
  -- over the blocks. The blocks are orthogonal, so these sums form a flat set.
  classical
  choose K flats x_mem l_mem t_mem using fun β => (central β).exists_isFlat
  let P (u : ∀ β, K β) := coneSum .univ fun β => (u β).1 (E · β)
  let zero (β) : K β := ⟨0, (flats β).zero_mem⟩
  have inner (u v) : ⟪P u, P v⟫ = ∑ β, ⟪(u β).1, (v β).1⟫ := inner_coneSum_apply hE ..
  let add (u v : ∀ β, K β) (β) : K β := ⟨u β ∔ v β, (flats β).coneAdd_mem (u β).2 (v β).2⟩
  have flat : IsFlat (Set.range P) :=
    isFlat_range ⟨zero, by simpa [zero, inner_self] using inner zero zero⟩ add fun w u v => by
      simp only [inner, add, (flats _).additive (w _).2 (u _).2 (v _).2, Finset.sum_add_distrib]
  -- It holds the values of `x β`, `l β`, `t β`. So their steps lie in a distributive lattice `D`.
  have mem {β u} (hu : u ∈ K β) : u (E · β) ∈ Set.range P := by
    refine ⟨update zero β ⟨u, hu⟩, (coneSum_eq_single (Finset.mem_univ β) ?_).trans ?_⟩ <;>
      simp +contextual [zero]
  obtain ⟨D, distrib, -, steps⟩ := flat.exists_isDistributive
  cases isEmpty_or_nonempty B
  · simp
  set V := ⨅ β, (x β (E · β)).step (a β)
  set T := ⨆ β, ((x β ∔ l β) (E · β)).step (a β + c β) ⊔ (t β (E · β)).step (d β)
  have hV : V ∈ D := D.infClosed.iInf_mem_of_nonempty fun β => steps _ (mem (x_mem β)) _
  -- The `J ∈ D` with `V ⊓ J ≤ T` are closed under joins, and the steps of `l β`, `t β` are among
  -- them.
  let 𝒥 := {J ∈ D | V ⊓ J ≤ T}
  have closed : SupClosed 𝒥 := fun J hJ J' hJ' =>
    ⟨D.sup_mem hJ.1 hJ'.1, (distrib V hV J hJ.1 J' hJ'.1).trans_le (sup_le hJ.2 hJ'.2)⟩
  have hl (β) : (l β (E · β)).step (c β) ∈ 𝒥 := ⟨steps _ (mem (l_mem β)) _,
    calc _ ≤ (x β (E · β)).step (a β) ⊓ (l β (E · β)).step (c β) := inf_le_inf_right _ (iInf_le _ β)
      _ ≤ ((x β ∔ l β) (E · β)).step (a β + c β) := by
          simp [step_inf_step_le_step_coneAdd]
      _ ≤ T := le_iSup_of_le β le_sup_left⟩
  have ht (β) : (t β (E · β)).step (d β) ∈ 𝒥 :=
    ⟨steps _ (mem (t_mem β)) _, inf_le_of_right_le (le_iSup_of_le β le_sup_right)⟩
  exact (closed.iSup_mem_of_nonempty fun β => closed (hl β) (ht β)).2

namespace SpectralMeasure

open DigitProfile

variable {𝔥 : ℝ≥0} (S : SpectralMeasure W 𝔥) (γ : Profile) {m : ℕ} (lt : m < n)
include lt

-- The filtration `ζ(a)` of step 5 of the overview for `a = (γ, …, γ, 0, …)`, with `j` entries `γ`.
-- The digit weight `γ` is a function of the parameter `μ` of the spectral measure (`Profile`,
-- not the profiles of step 3).
local notation "ζ" j:max => S.filtration n (onLowDigits j γ)

/-- Let `m < n`, and write `ζ_j` for the family attached to the `j` lowest base-`p` digits modulo
`p ^ n`, each with the weight `γ`. On uniform pairs `(X, V)`, the sum
`ζ_{m+1}(X) ∔ ζ_{m+1}(X + p ^ m V)` is `ζ_{m+1}(X) ∔ ζ_m(X) ∔ ζ_1(V)`. Indeed, modulo `p ^ (m + 1)`
the residues `X` and `X + p ^ m V` share their `m` lowest digits and together determine the lowest
digit of `V`. For `m = 1` their digits are `x₀, x₁` and `x₀, x₁ + v₀`: `x₀` counts twice, `x₁` and
`v₀` once. -/
theorem prod_zero_add_shear_pow :
    (ζ (m + 1)).prod 0 ∔ ζ (m + 1) ⊗[((p : ZMod (p ^ n)) ^ m * ·)] 0 =
      (ζ (m + 1) ∔ ζ m).prod (ζ 1) := by
  -- This is the splitting into a meet and a join. Along multiplication by `p ^ m`, the meet of
  -- `ζ_{m+1}` with zero is `ζ_m`, and the join, its restriction, is `ζ_1`.
  let g := nsmulAddMonoidHom (α := ZMod (p ^ n)) (p ^ m)
  have head : (ζ (m + 1)).kernel g = ζ m := S.kernel_pow fun _ lt => ite_eq_left (by omega)
  have tail : (ζ (m + 1)).joinAlong 0 g = ζ 1 := S.restrict_filtration_onLowDigits lt γ
  have sum_eq : (ζ (m + 1)).prod 0 ∔ ζ (m + 1) ⊗[g] 0 = (ζ (m + 1) ∔ ζ m).prod (ζ 1) := by
    rw [coneAdd_comm, shear_add_eq_meet_prod_join IsSelfAbsorbing.le_self, ← kernel, head, tail,
      coneAdd_comm]
  simpa [g] using sum_eq

/-- On uniform pairs `(X, V)`, let `x` and `l` be the filtrations by the `m + 1` lowest digits of
`X` and of `X + p ^ m V`, and `t` the sum (`∔`) of `x` and the filtration by all `n` digits of `V`.
The inner product of filtrations is only superadditive in general, but
`⟪t, x ∔ l⟫ = ⟪t, x⟫ + ⟪t, l⟫`. This is the hypothesis of `iInf_step_inf_iSup_step_le`. -/
theorem inner_coneAdd_pow_mul :
    let x := (ζ (m + 1)).prod 0
    let l := ζ (m + 1) ⊗[((p : ZMod (p ^ n)) ^ m * ·)] 0
    let t := (ζ (m + 1)).prod (ζ n)
    ⟪t, x ∔ l⟫ = ⟪t, x⟫ + ⟪t, l⟫ := by
  -- Count common digits; each contributes `c`, the squared norm of one digit, to an inner product.
  intro x l t
  let c := ‖S.filtration 1 (onAllDigits γ)‖ ^ 2
  have with_x : ⟪t, x⟫ = (m + 1 : ℕ) * c := by
    simp [t, x, c, S.inner_filtration_onLowDigits le_rfl lt]
  -- The shear `X ↦ X + p ^ m V` takes `x` to `l` and fixes `t`.
  have below : ζ (m + 1) ≤ ζ n := S.filtration_mono fun i _ => monotone_onLowDigits γ lt i
  have fixed : ζ (m + 1) ⊗[((p : ZMod (p ^ n)) ^ m * ·)] ζ n = t :=
    leAlong_iff_comap_shear_prod_eq.1 (leAlong_const_mul_of_le below _)
  have with_l : ⟪t, l⟫ = ⟪t, x⟫ := by
    nth_rw 1 [← fixed]
    exact inner_comap ..
  calc _ = ⟪t, (ζ (m + 1) ∔ ζ m).prod (ζ 1)⟫ := by rw [S.prod_zero_add_shear_pow γ lt]
    _ = (m + 1 : ℕ) * c + m * c + (1 : ℕ) * c := by
        rw [inner_prod, ← filtration_add, inner_filtration_add,
          S.inner_filtration_onLowDigits le_rfl lt, S.inner_filtration_onLowDigits m.le_succ lt.le,
          S.inner_filtration_onLowDigits lt.pos lt.pos]
    _ = _ := by
        rw [with_l, with_x, add_assoc, ← add_mul, ← Nat.cast_add]

end SpectralMeasure

end ModP
