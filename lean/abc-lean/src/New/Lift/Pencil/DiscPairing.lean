import New.Lift.Pencil.JetCongruence
import New.ModP.ParabolicBundle.Reduction
import New.Model.Adelic.Reduction

/-!
# The pairing at a residue disc

The folder `New.Lift.Pencil` (step 6, *Lift*) is the tool for studying digit points at one fixed
prime. The digit points `x_s` (`digitPoint`) of the pairs `(X + s Y, Y)` of random integers vary
like the members of a pencil of divisors: modulo large primes they are nearly the fibres of one
filtration of a trivial bundle on `ℙ¹` by subbundles. The folder finds such a filtration over the
number field and reduces it at the fixed prime, where congruent `s` fall on one point. Read
`DiscPairing` (with its lemma in `JetCongruence`), `Reduction`, `Conditions` (what survives
reduction), `CheapestLifts` (existence up to errors), `Profiles`, `Pairs` (the data of the pairs).

This file bounds the local degrees at all points congruent to `s` by one number. Think of `W = Fⁿ`
over a number field, a prime of `𝓞 F` with uniformiser `π`, a finite filtration `ξ` of `𝒪 ⊗ W` by
subbundles with its reduction `ξ̄` modulo `π`, and a weighted flag `z` in `W` placed at `s ∈ 𝓞 F`.
The *local degree* `con(s, z, ξ)` is the term of `z` in the parabolic degree of `ξ`, and `deg ξ ≥ 0`
counts `d` for a step `𝒪(-d)`; all numbers are divided by `n`. Let `ξ` be the line spanned by
`(1, f(T))`, with `f` integral at `π`, and `z` the weight `g ≥ 0` on the line of `(1, 0)`. Then
`con = min g (ord_s f)`. The
pairing `B_s(ξ, z)` (`discPairing`) is `min g (v f)` for the Gauss valuation `v` of the disc
`|T - s| ≤ |π|`, which adds `π`-adic depth to the order at `s` and depends only on `s` modulo `π`.

Main result (`localDegree_add_quotientDegree_le`): `con(s, z, ξ) + deg ξ̄ ≤ B_s(ξ, z) + deg ξ`. For
the line of `(π, T)`, `s = 0` and `g ≥ 1` it reads `1 + 0 ≤ 0 + 1`. In the code `W` is an adelic
model `A`, and the prime is `v`. `Pencil.Reduction` passes to
limits.
-/

open ParabolicBundle RankModule ValuedModule CatZeroCone RealFiltration PlaceModule
  MetricLattice Filter Topology Subbundle BundleFiltration NumberField IntegralStructure
open scoped ENNReal NNReal RealInnerProductSpace

noncomputable section

namespace AdelicModel

variable {F : Type} [Field F] [NumberField F] (A : AdelicModel F)
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) (s : 𝓞 F) (z : A.M.Filtration)

-- The lattices `S ↦ S ∩ 𝓞ⁿ` at the prime, the `π`-adic depth modulo powers of `π`, and the
-- reduction `S ↦ (S ∩ 𝓞ⁿ) mod π` of subspaces.
local notation "L" => LocalLattices.toIntegralStructure (A.lattices v)
local notation "Ξ" => adicFiltration (𝓞 F) _ (LocalLattices.place (A.lattices v))
local notation "r" => A.reductionAt v

/-- The pairing `B_s` of two filtrations by subbundles at the residue disc of `s`. For each integer
`e > 0` read them as filtrations `y`, `x` of the polynomials in `T` of degree less than `e`, with
coefficients in the lattice `L` modulo `π ^ e`. Let `Γ` be the Gauss valuation of the disc
`|T - s| ≤ |π|`, which gives `w (T - s) ^ j` the value `j` plus the `π`-adic depth `Ξ` of `w`. The
pairing is the ultralimit over `e` of `(⟪y, Γ ∔ x⟫ - ⟪y, Γ⟫) / e` (`jetPairing`), where `⟪·, ·⟫` is
the inner product of filtrations and `∔` adds weights: the gain of `y` when `x` is added to `Γ`.
The local degree at `s` is the same limit over `F`, with the order `j` alone for `Γ`. Example in
`F²`: the line of `(1, T)` and the weight `g ≥ 1` on the line of `(1, 0)` have the pairing `1 / 2`
at `s = 0` and at `s = π`, and the local degrees `1 / 2` and `0`. The index `1` of
`FiltrationPairing` says that the pairing is at least `1 * ⟪y, x⟫`. -/
def discPairing : FiltrationPairing (Subbundle A.M) 1 :=
  jetPairing ((L).reduction ·) (Ξ ·) s

/-- **The pairing at a disc depends only on the residue of the centre**, by Taylor's formula: the
`n`-th power of the difference of the two centres kills `o / π ^ n o`. -/
theorem discPairing_congr {s t} (congr : v.toResidue s = v.toResidue t) :
    A.discPairing v t = A.discPairing v s := by
  -- Multiplication by `(s - t) ^ n` raises the `π`-adic depth by `n`, so the jet filtrations agree.
  have mem : s - t ∈ v.asIdeal := by rwa [← v.ker_toResidue, RingHom.sub_mem_ker_iff]
  have kills (n) := (A.lattices v).pow_le_annihilator n (Ideal.pow_mem_pow mem n)
  unfold discPairing jetPairing
  simp only [jetFiltration_eq_of_map_step_le _ fun n => map_step_adicFiltration_le _ (kills n)]

local notation "J" => jetFiltration (M := A.M) (s : F)

/-- Let `J e z` give `w (T - s) ^ j` the weight of `w` in `z` plus `j`. Adding the `π`-adic depth
to this weight of polynomials (`reesFiltration`) is adding it to the weight `z` of the
coefficients. -/
theorem reesFiltration_jetFiltration (e n : ℕ) [NeZero n] :
    (L).reesFiltration (J e z) n = jetFiltration s e ((L).reesFiltration z n) :=
  calc _ = jetFiltration s e (z.map ((L).reduction n).subspaceHom) ∔
          Filtration.pow (Ξ n) _ := by
        rw [reesFiltration, coneAdd_comm, adicFiltration_eq_pow]
        exact congrArg (· ∔ _) (((L).reduction _).map_jetFiltration s e z)
    _ = _ := by rw [← jetFiltration_coneAdd, coneAdd_comm, reesFiltration]

/-- The case of `localDegree_add_quotientDegree_le` for one subbundle `x` of finite degree. The
local degree of `x` at `s` exceeds the pairing `B_s` of the indicator of `x` with the weighted flag
`z` by at most the drop of the quotient degree under the reduction `r` modulo `π`. Here
`quotientDegree` is `d / n` for `𝒪(-d) ⊂ 𝒪ⁿ`. Example of a drop: the line subbundle spanned by
`(π, T)` reduces to a constant one. -/
theorem localDegree_indicator_add_quotientDegree_le {x} (hx : x ∈ finiteDegree A.M) :
    localDegree (s : F) z (indicator x) + ((r).subbundleHom x).quotientDegree ≤
      (A.discPairing v s).pair (indicator x) (z.map (const _)) + x.quotientDegree := by
  -- Both pairings are limits of differences of total weights on the sections of degree less than
  -- `e`, divided by `e`; we compare these differences for each `e`. Let `y e` be these sections and
  -- `y' e` their reduction modulo `π ^ e`. The weights `J e w` add `gain e w` to the total `π`-adic
  -- depth of `y' e`.
  let y (e : ℕ+) := indicator (x.sections e)
  let y' (e : ℕ+) := (y e).map ((L).reduction e).subspaceHom
  let gain (e w) := ⟪y' e, (L).reesFiltration (J e w) e⟫ - ⟪y' e, Ξ e⟫
  -- The gain is at least the total weight over `F`.
  have lower (e : ℕ+) : ⟪y e, J e z⟫ ≤ gain e z := calc
    _ ≤ ⟪y' e, (J e z).map ((L).reduction e).subspaceHom⟫ :=
        (isNormPreservingContraction_map _).inner_le_inner_map ..
    _ ≤ gain e z := le_sub_iff_add_le'.2 (inner_add_inner_le ..)
  -- It is at most the total weight modulo `π`. For `w = 0` that is the order of vanishing `o`,
  -- which is nonnegative, so its total grows with the sections.
  have upper (e : ℕ+) : gain e 0 ≤ ∑ j ∈ .range e, dim (((r).subbundleHom x).sections j) := by
    let o := jetFiltration (M := (A.fibre v).M) (v.toResidue s) e 0
    have reduced : (J e 0).map (r).subspaceHom = o := by
      simpa [RealFiltration.map_zero] using (r).map_jetFiltration s e 0
    have nonneg : o.step 0 = ⊤ := step_jetFiltration_eq_top_of_step_eq_top (by simp [step_zero])
    calc gain e 0 ≤ ⟪indicator ((r).subspaceHom (x.sections e)), o⟫ := by
          rw [← reduced, ← RealFiltration.map_indicator]
          exact (L).inner_reesFiltration_sub_le ..
      _ ≤ ⟪indicator (((r).subbundleHom x).sections e), o⟫ :=
          monotone_inner_indicator nonneg ((r).app_le_sections x e)
      _ = _ := (isSaturatedAt_sections _ _).inner_jetFiltration_zero e
  -- So the gain over `F` exceeds that modulo `π ^ e` by at most the new sections of the reduction.
  have level (e : ℕ+) : ⟪y e, J e z⟫ - ⟪y e, J e 0⟫ - (gain e z - gain e 0) ≤
      ∑ j ∈ .range e, (x.sectionDeficit j - ((r).subbundleHom x).sectionDeficit j) := by
    have order : ⟪y e, J e 0⟫ = ∑ j ∈ .range e, dim (x.sections j) :=
      (x.isSaturatedAt_sections _).inner_jetFiltration_zero e
    simp only [sectionDeficit, MetricLatticeHom.val_map, Finset.sum_sub_distrib]
    linarith [lower e, upper e]
  -- Divide by `e`. Both pairings may be computed on the `y e`, since the deficit is bounded.
  have point : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (⟪y e, J e z⟫ - ⟪y e, J e 0⟫)) (hyperfilter ℕ+)
      (𝓝 (localDegree (s : F) z (indicator x))) :=
    tendsto_localDegree_indicator _ z le_rfl hx
  have disc : Tendsto (fun e : ℕ+ => (e : ℝ)⁻¹ * (gain e z - gain e 0)) (hyperfilter ℕ+)
      (𝓝 ((A.discPairing v s).pair (indicator x) (z.map (const _)))) := by
    -- Adding the depth to the jet weights is adding it to the weights of the coefficients, which
    -- is how the pairing at the disc is defined.
    simp only [gain, sub_sub_sub_cancel_right, reesFiltration_jetFiltration]
    simpa only [reesFiltration, RealFiltration.map_zero, coneAdd_zero, y', y,
      RealFiltration.map_indicator] using!
      tendsto_jetPairing_indicator z ((L).reduction ·) (Ξ ·) s le_rfl hx
  have degrees : Tendsto (fun e : ℕ => (e : ℝ)⁻¹ *
      ∑ j ∈ .range e, (x.sectionDeficit j - ((r).subbundleHom x).sectionDeficit j)) atTop
      (𝓝 (x.quotientDegree - ((r).subbundleHom x).quotientDegree)) :=
    ((tendsto_sectionDeficit hx).sub (tendsto_sectionDeficit ((r).subbundleHom_mem hx))).cesaro
  rw [add_comm _ x.quotientDegree, ← sub_le_sub_iff]
  refine le_of_tendsto_of_tendsto' (point.sub disc) (degrees.comp PNat.tendsto_hyperfilter_atTop)
    fun e => ?_
  grw [← mul_sub, level, Function.comp_apply]

/-- **Local degrees in a residue disc.** Let the filtration `ξ` have finitely many steps, each of
finite degree, let `ξ̄` be its reduction modulo `π` (the map `r`), and `z` a weighted flag. Then
`con(s, z, ξ) + deg ξ̄ ≤ B_s(ξ, z) + deg ξ`, for the local degree `con` at `s` and the pairing `B_s`
of `ξ` with the constant filtration `z` at the residue disc (`discPairing`). Each term is the
integral over the steps of `ξ` (`lovasz`) of the same term for one subbundle. As `B_s` depends only
on `s` modulo `π`, this bounds the local degrees at all points congruent to `s` by one number. -/
theorem localDegree_add_quotientDegree_le {ξ : BundleFiltration A.M} (hξ : ξ.HasFiniteDegreeSteps) :
    ξ.localDegree (s : F) z +
        BundleFiltration.quotientDegree (ξ.map (r).subbundleHom) ≤
      (A.discPairing v s).pair ξ (z.map (const _)) + ξ.quotientDegree := by
  -- Each side is the integral over the steps of `ξ` of the same side for one subbundle.
  let point (x) := localDegree (s : F) z (indicator x) + ((r).subbundleHom x).quotientDegree
  let disc (x) := (A.discPairing v s).pair (indicator x) (z.map (const _)) + x.quotientDegree
  have finite := hξ.isFinite
  have bot : point ⊥ = disc ⊥ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, BoundedOrderHom.map_bot']
  have top : point ⊤ = disc ⊤ := by
    simp [-OrderHom.toFun_eq_coe, point, disc, BoundedOrderHom.map_top', mean_map]
  calc _ = lovasz point ξ := by
        rw [localDegree, (localPairing _).eq_lovasz finite, BundleFiltration.quotientDegree,
          lovasz_map]
        exact (finite.lovasz_add ..).symm
    _ ≤ lovasz disc ξ := finite.lovasz_mono bot top fun a =>
        A.localDegree_indicator_add_quotientDegree_le v s z (hξ.stepsIn a)
    _ = _ := by
        rw [(A.discPairing v s).eq_lovasz finite]
        exact finite.lovasz_add ..

end AdelicModel
