import Lib.ValuedLattice.RealFiltration.Rescale
import New.Foundations.Sections.Parabolic
import New.Foundations.Sections.Subbundle
import New.Foundations.Filtration.Split

/-!
# Filtrations by subbundles and their quotient degree

This file defines the global term of the parabolic degree; `HarderNarasimhan` shows that the
Harder–Narasimhan filtration is the gradient of that degree, which lets step 5 (Digits) pass to real
jumps. `K` is an infinite field and `W` a `K`-module whose subspaces have a real dimension,
`dim W = 1`; think of `Kⁿ` with all dimensions, ranks and degrees divided by `n`. A
`BundleFiltration` `ξ` is a decreasing family of subbundles `ξ_a` of `O ⊗ W` on `ℙ¹`, `a` real, its
steps.

The sections of degree `< e` of a subbundle `x` fall short of the dimension `e · rank x` by the
section deficit. If this is bounded, `x` has finite degree, and the limit is the degree of the
quotient, `-deg x ≥ 0` (`x.quotientDegree`): it is `1 / 2` for `O(-1) ⊂ O²`. Its integral over the
steps is `ξ.quotientDegree`, which the parabolic degree subtracts. Main result: if `ξ` has finitely
many distinct steps, each of finite degree (`HasFiniteDegreeSteps`, automatic for `Kⁿ`), then
pull-back along `φ` multiplies `ξ.quotientDegree` by at most `deg φ` (`quotientDegree_pullback_le`).
The last section prepares `LocalDegree`: it enlarges the sections of `x` to a space of dimension
exactly `e · rank x` (`dim_interpolation`).
-/

open Filter Topology RankModule ValuedModule MetricLattice CatZeroCone RealFiltration
open scoped NNReal RealInnerProductSpace

namespace ParabolicBundle

variable {K : Type} [Field K] [Infinite K] {M : RankModule K}

/-! ### The quotient degree -/

namespace Subbundle

variable {x : Subbundle M}

variable (x) in
/-- The quotient degree of a subbundle: the supremum over `e` of the section deficit, `e · rank`
minus the dimension of the sections of degree `< e`. For `x` of finite degree it stands for the
degree of the quotient bundle `(O ⊗ W) / x`, which is the negative of the degree of `x`: it is
`d / n` for `O(-d) ⊂ Oⁿ`, as `dim W = 1`. It is `0` by convention if the deficit is unbounded. -/
noncomputable def quotientDegree : ℝ := ⨆ e, x.sectionDeficit e

/-- A constant subbundle `O ⊗ U` has quotient degree `0`. -/
theorem quotientDegree_const (U : M.Sub Unit) : (const M U).quotientDegree = 0 := by
  simp only [quotientDegree, sectionDeficit, sections_const, MetricLatticeHom.val_map]
  simp [dim_pow]

@[simp] theorem quotientDegree_bot :
    quotientDegree (⊥ : Subbundle M) = 0 := (const M).map_bot' ▸ quotientDegree_const ⊥

@[simp] theorem quotientDegree_top :
    quotientDegree (⊤ : Subbundle M) = 0 := (const M).map_top' ▸ quotientDegree_const ⊤

/-- For a subbundle of finite degree the section deficit tends to the quotient degree. -/
theorem tendsto_sectionDeficit (hx : x ∈ Subbundle.finiteDegree M) :
    Tendsto x.sectionDeficit atTop (𝓝 x.quotientDegree) :=
  tendsto_atTop_ciSup x.monotone_sectionDeficit hx

end Subbundle

namespace BundleFiltration

open Subbundle

variable (ξ : BundleFiltration M) (z : M.Filtration)

/-- The quotient degree of a filtration by subbundles: the integral over all real `a` of the
quotient degree of the step `ξ_a` (the Lovász extension `lovasz`; nothing is
subtracted for `a ≤ 0`, as `⊤` has quotient degree `0`). For the indicator of `x` it is `-deg x`;
for weight `c ≥ 0` on `O(-d) ⊂ O²` and `0` on the quotient it is `c d / 2`. It measures how much the
weighted flag `ξ(s)` moves with `s`, and is subtracted in the parabolic degree. -/
noncomputable def quotientDegree : ℝ := lovasz Subbundle.quotientDegree ξ

/-- The quotient degree of a filtration by subbundles is nonnegative. -/
theorem quotientDegree_nonneg : 0 ≤ ξ.quotientDegree := MeasureTheory.integral_nonneg fun _ => by
  simpa [step_zero, apply_ite Subbundle.quotientDegree] using!
    Real.iSup_nonneg fun _ => Subbundle.sectionDeficit_nonneg _

/-- Multiplying the weights by `c` multiplies the quotient degree by `c`. -/
theorem quotientDegree_smul (c : ℝ≥0) : quotientDegree (c • ξ) = c * ξ.quotientDegree :=
  lovasz_smul ..

/-- A filtration by constant subbundles has quotient degree `0`. -/
theorem quotientDegree_const : quotientDegree (z.map (Subbundle.const M)) = 0 := by
  simp only [quotientDegree, lovasz_map, Subbundle.quotientDegree_const]
  simp [lovasz]

/-! ### Finitely many steps of finite degree -/

/-- The filtration has finitely many distinct steps, each a subbundle of finite degree. This does
not mean globally generated: `O(-d) ⊂ O²` is allowed, being spanned by sections of `O(d) ⊗ W`. For
`W = Kⁿ` every filtration is of this kind; in general limits need not be (think of infinitely many
summands, of ranks `2 ^ (-k)` and quotient degree `1` each). For these filtrations degrees are
computed from dimensions of spaces of sections. -/
structure HasFiniteDegreeSteps : Prop where
  /-- There are finitely many distinct steps. -/
  isFinite : ξ.IsFinite
  /-- Each step has finite degree: its section deficit is bounded. -/
  stepsIn : ξ.StepsIn (Subbundle.finiteDegree M)

namespace HasFiniteDegreeSteps

variable {ξ z} (hξ : ξ.HasFiniteDegreeSteps)

include hξ in
/-- Multiples keep finitely many steps of finite degree. -/
protected theorem smul (c : ℝ≥0) : HasFiniteDegreeSteps (c • ξ) :=
  ⟨hξ.isFinite.smul c, hξ.stepsIn.smul top_mem_finiteDegree bot_mem c⟩

/-- The constant filtration given by a finite filtration of `W` has steps of finite degree. -/
protected theorem const (finite : z.IsFinite) : HasFiniteDegreeSteps (z.map (Subbundle.const M)) :=
  ⟨finite.map _, fun _ => const_mem _⟩

include hξ in
/-- Pull-backs keep finitely many steps of finite degree. -/
protected theorem pullback (φ : RationalMap K) : HasFiniteDegreeSteps (ξ.map (pullback φ)) :=
  ⟨hξ.isFinite.map _, fun a => pullback_mem_finiteDegree φ (hξ.stepsIn a)⟩

include hξ in
/-- **Degree of a pull-back.** For `ξ` with finitely many steps of finite degree and a rational map
`φ`, the quotient degree of `φ^* ξ` is at most `deg φ` times that of `ξ`. -/
theorem quotientDegree_pullback_le (φ : RationalMap K) :
    quotientDegree (ξ.map (pullback φ)) ≤ φ.degree * ξ.quotientDegree := by
  rw [quotientDegree, quotientDegree, lovasz_map, ← lovasz_const_mul]
  exact hξ.isFinite.lovasz_mono
    (by simp [BoundedOrderHom.map_bot']) (by simp [BoundedOrderHom.map_top'])
    fun a => ciSup_le fun e => by
      grw [sectionDeficit_pullback_le, le_ciSup (hξ.stepsIn a) e, Subbundle.quotientDegree]

end HasFiniteDegreeSteps

end BundleFiltration

/-! ### Interpolation

The local degree reads a filtration by subbundles as a filtration of the polynomials of degree
`< e`. For this it needs a monotone map from all subbundles to spaces of polynomials that multiplies
ranks by exactly `e`. The sections do not give one: for `O(-1) ⊂ O²` they have the dimension
`(e - 1) / 2` in place of `e / 2`. So impose the fibres of `x` at `e` points only. This adds the
section deficit to the dimension. For finite degree that is at most the quotient degree, and does
not count in the local degree, which divides by `e`.
-/

open Subbundle

variable (e : ℕ) (z : M.Filtration) {x : Subbundle M}

local notation "τ" => Fin.valEmbedding.trans (Infinite.natEmbedding (OnePoint K))

variable (x) in
/-- Fix distinct points `τ 0, τ 1, …` of `ℙ¹`. These are the sections of `O(e - 1) ⊗ W` whose values
at the first `e` points lie in the fibres of `x`. The space contains `x.sections e` and, unlike it,
has the dimension `e · rank x` for every `x` and `e`. -/
noncomputable def Subbundle.interpolation : M.Sub (Fin e) :=
  (Sub.box fun i : Σ _ : Fin e, Fin 1 => fibre (τ i.1) x).comap (jointJetMatrix τ _ e)

/-- **Lagrange interpolation.** The space `x.interpolation e` has the dimension `e · rank x`, since
the values at `e` points are free. -/
theorem dim_interpolation : dim (x.interpolation e) = e * val x :=
  (dim_comap_jointJetMatrix τ (by simp) _).trans
    (by simp [-OrderHom.toFun_eq_coe, dim_box, MetricLatticeHom.val_map])

/-- The sections of `x` lie in the interpolation. -/
theorem sections_le_interpolation : x.sections e ≤ x.interpolation e :=
  fun f hf => Sub.mem_comap.2 <| Sub.mem_box.2 fun ⟨_, 0⟩ =>
    Sub.mem_toSubmodule.2 (valuesAt_sections_le _ e _ (Sub.mem_map.2 ⟨f, hf, rfl⟩))

/-- The interpolation of `O ⊗ S` consists of the polynomials with coefficients in `S`. -/
theorem interpolation_const (S : M.Sub Unit) : (const M S).interpolation e = S.pow (Fin e) := by
  refine .symm (eq_of_le_of_val_le ((sections_const S).ge.trans (sections_le_interpolation e)) ?_)
  simp only [dim_interpolation, MetricLatticeHom.val_map, dim_pow, Fintype.card_fin, le_rfl]

variable {O : Type} [CommRing O] [Algebra O K] {N : RankModule O} (r : M.Reduction (.id O) N)
  (e : ℕ+)

/-- The map `x ↦ x.interpolation e` from subbundles to spaces of polynomials of degree less than
`e`, followed by a reduction `r`. It preserves ranks if dimensions are divided by `e` (`Rescaled`),
so it carries filtrations by subbundles to filtrations of polynomials. A reduction to an `O`-module
is a map on subspaces that preserves dimensions (`ValuedModule.Reduction`). For the local degree `r`
is the identity; `New.Lift.Pencil.DiscPairing` takes `S ↦ (S ∩ Oⁿ) mod π ^ e`, to compare points
congruent modulo a prime `π`. -/
noncomputable def reducedInterpolation :
    MetricLatticeHom (Subbundle M) (Rescaled (N.Sub (Fin e)) e) where
  toFun x := r.subspaceHom (x.interpolation e)
  monotone' _ _ le :=
    r.isLax.monotone (Sub.comap_mono _ (Sub.box_mono fun _ => (fibre _).mono le))
  val_map x := show val (r.subspaceHom _) / _ = _ by
    rw [MetricLatticeHom.val_map]
    simp [dim_interpolation]
  map_top' := by
    rw [← (const M).map_top', interpolation_const, Sub.top_pow]
    exact r.subspaceHom.map_top'

/-- A constant filtration becomes the filtration of polynomials by their coefficients. -/
theorem map_const_map_reducedInterpolation : (z.map (const M)).map (reducedInterpolation r e) =
    (Filtration.pow (z.map r.subspaceHom) (Fin e)).rescale e := by
  rw [← r.map_pow]
  exact RealFiltration.ext fun _ => congrArg r.subspaceHom (interpolation_const ..)

end ParabolicBundle
