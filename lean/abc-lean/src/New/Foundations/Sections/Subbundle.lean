import Lib.Analysis.TensorPowerTrick
import Lib.Topology.Ultralimit
import Lib.ValuedLattice.Closure
import New.Foundations.RankModule.Completion
import New.Foundations.Sections.Saturated

/-!
# Subbundles of the trivial bundle on the projective line

This file builds the subbundles of `O ⊗ W` on `ℙ¹` that form the steps of the Harder–Narasimhan
filtration. `K` is an infinite field and `M` a rank module: a `K`-module `W` whose subspaces have a
real dimension, `dim W = 1`. A subspace `A` of `W ^ e` is a space of sections of `O(e - 1) ⊗ W`,
with values `A(s) ⊆ W`. Example: for `W = K²`, with dimensions halved, the section `(X, Y)`
generates `O(-1) ⊂ O²`, of rank `1 / 2`.

As `W ⊗ K(t)` has no dimension function, subbundles are built from the families `s ↦ A(s)`, along an
ultrafilter. The construction may be skipped; later files use these properties.

* The subbundles `x` form a complete metric lattice, with the rank as `val x`. Each `A` generates
  one, `span A`, and `x.sections e` is the largest `A` with `span A ≤ x`; it plays `H⁰(x(e - 1))`.
* The `x` of finite degree, `dim (x.sections e) = e · val x - O(1)`, are dense
  (`dense_finiteDegree`).
* So an operation on sections that preserves ranks induces a map on subbundles
  (`PreservesRank.induced`). Taking values at `s` gives a subspace `fibre s x` of `W`, of dimension
  `val x` (`preservesRank_valuesAt`; for a span see `fibre_span`).
* Substituting a rational map `φ` gives the pull-back. It has at `s` the fibre of `x` at `φ s`
  (`fibre_pullback`), and lacks at most `deg φ` times as many sections as `x`
  (`sectionDeficit_pullback_le`).
-/

open Polynomial Filter Topology RankModule ValuedModule MetricLattice CompleteMetricLattice

noncomputable section

/-- As `i` runs through `0, …, m n - 1`, the integer quotient `i / m` takes each value below `n`
exactly `m` times. -/
theorem Finset.sum_range_mul_div (f : ℕ → ℝ) (m n : ℕ) :
    ∑ i ∈ .range (m * n), f (i / m) = m * ∑ j ∈ .range n, f j := by
  -- Sum over the pairs of quotient and remainder.
  rw [mul_comm m n]
  simpa [sum_range, Fintype.sum_prod_type, mul_sum] using!
    finProdFinEquiv.symm.sum_comp fun p : Fin n × Fin m => f p.1

namespace ParabolicBundle

variable {K : Type} [Field K] {M : RankModule K} [Infinite K] {s : OnePoint K} {e : ℕ}
  {A : M.Sub (Fin e)} {S : M.Sub Unit} {r : ℝ}

local notation "generic" => hyperfilter (OnePoint K)

/-! ### The generic fibre -/

/-- The generic dimension of a family `y s` of subspaces of `W ^ ι` indexed by `ℙ¹(K)`: the limit of
`dim (y s)` along the free ultrafilter `hyperfilter`, which plays the role of the generic point. If
`dim (y s) = r` off a finite set, it is `r`. -/
def genericDim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) : ℝ :=
  limUnder generic fun s => dim (y s)

/-- The dimensions `dim (y s)` are bounded, so they converge along the ultrafilter. -/
theorem tendsto_dim {ι : Type} [Fintype ι] (y : OnePoint K → M.Sub ι) :
    Tendsto (fun s => dim (y s)) generic (𝓝 (genericDim y)) :=
  (generic).tendsto_limUnder_of_norm_le <| .of_forall fun _ =>
    (Real.norm_of_nonneg (val_nonneg _)).trans_le (dim_mono le_top)

variable (M) in
/-- The families of subspaces indexed by `ℙ¹(K)`, valued by the generic dimension. For families `A`,
`B` and a matrix `t` over `K`, the relative image `tA + B` (`mapSup`) and preimage `A ∩ t⁻¹B`
(`infComap`) are taken pointwise, and `hom A B` consists of the matrices that map `A s` into `B s`
for all `s`. This is a premodule, a system of stand-ins for subspaces with these two operations and
a monotone modular valuation; distinct families may be at distance zero. Its completion gives the
generic fibre. -/
def familyPremodule : Premodule K where
  Obj ι _ := OnePoint K → M.Sub ι
  hom y y' := ⨅ s, (y s).hom (y' s)
  mapSup y t y' s := (y s).mapSup t (y' s)
  infComap y t y' s := (y s).infComap t (y' s)
  val := genericDim
  nonempty _ _ := inferInstance
  one_mem := by simp [M.one_mem]
  mul_mem := by
    simp only [Submodule.mem_iInf]
    exact fun h h' s => M.mul_mem (h s) (h' s)
  mem_mapSup := by simp [M.mem_mapSup, forall_and]
  mem_infComap := by simp [M.mem_infComap, forall_and]
  val_mono le := le_of_tendsto_of_tendsto' (tendsto_dim _) (tendsto_dim _) fun s =>
    M.val_mono ((Submodule.mem_iInf _).1 le s)
  modular y t y' := tendsto_nhds_unique ((tendsto_dim _).add (tendsto_dim _))
    (((tendsto_dim y).add (tendsto_dim y')).congr fun s => (M.modular (y s) t (y' s)).symm)

variable (M) in
/-- The generic fibre: the completion of the lattice of families `y s`, `s ∈ ℙ¹(K)`, of subspaces of
the module `W` of `M`, valued by the limit of `dim (y s)` along the ultrafilter. For `W = Kⁿ` it is
the lattice of subspaces of `Lⁿ`, where the ultrapower `L` of `K` contains `K(t)`. It is thus a
whole lattice, whereas `Subbundle.fibre` is one subspace of `W`, and it serves only as the ambient
lattice of the subbundles. -/
abbrev GenericFibre : Type 1 := (familyPremodule M).completion.Sub Unit

/-- The class of a family of subspaces in the generic fibre (`toSub` is the map from a premodule to
its completion). It depends only on the members of the family near the generic point. -/
def germ : LatticeHom (OnePoint K → M.Sub Unit) (GenericFibre M) where
  toFun := (familyPremodule M).toSub
  map_sup' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_mapSup y y' 1
  map_inf' y y' := by simpa [familyPremodule] using! (familyPremodule M).toSub_infComap y y' 1

/-- The valuation of the germ of `y` is the limit of `dim (y s)` along the ultrafilter. -/
theorem tendsto_val_germ (y : _ → M.Sub Unit) :
    Tendsto (fun s => dim (y s)) generic (𝓝 (val (germ y))) :=
  (tendsto_dim y).trans_eq (congrArg 𝓝 ((familyPremodule M).val_toSub y).symm)

/-- The distance of two germs is the limit of the distances along the ultrafilter. -/
theorem tendsto_dist_germ (y y' : _ → M.Sub Unit) :
    Tendsto (fun s => dist (y s) (y' s)) generic (𝓝 (dist (germ y) (germ y'))) := by
  simp only [MetricLattice.dist_eq, ← SupHomClass.map_sup, ← InfHomClass.map_inf]
  exact (tendsto_val_germ (y ⊔ y')).sub (tendsto_val_germ (y ⊓ y'))

/-- Families that agree at all but finitely many points have the same germ. -/
theorem germ_congr {y y' : _ → M.Sub Unit} (eq : y =ᶠ[cofinite] y') : germ y = germ y' :=
  dist_eq_zero.1 <| tendsto_nhds_unique (tendsto_dist_germ y y') <|
    tendsto_nhds_of_eventually_eq (hyperfilter_le_cofinite (eq.mono fun _ => dist_eq_zero.2))

/-- If `dim (y s) = r` for all but finitely many `s`, the germ of `y` has the valuation `r`. -/
theorem val_germ {y : _ → M.Sub Unit} (eq : ∀ᶠ s in cofinite, dim (y s) = r) : val (germ y) = r :=
  tendsto_nhds_unique (tendsto_val_germ y)
    (tendsto_nhds_of_eventually_eq (hyperfilter_le_cofinite eq))

/-- The generic fibre is a complete metric lattice. Its least and greatest elements are the germs of
the constant families `⊥` and `⊤`, since the germs are dense. -/
instance : CompleteMetricLattice (GenericFibre M) :=
  have dense : DenseRange germ := (familyPremodule M).denseRange_toSub Unit
  { top := germ ⊤
    bot := germ ⊥
    le_top x := dense.induction_on x isClosed_Iic fun _ => OrderHomClass.mono germ le_top
    bot_le x := dense.induction_on x isClosed_Ici fun _ => OrderHomClass.mono germ bot_le
    val_bot := val_germ (y := ⊥) (by simp [dim_bot]) }

/-! ### The lattice of subbundles -/

variable (M) in
/-- The subbundles: the closed sublattice of the generic fibre generated by the families of values
of spaces of sections, with the rank as valuation `val`. Its elements stand for the subbundles of
`O ⊗ W` on `ℙ¹` and their limits. The simplest one is `Subbundle.const M S`. For `W = K²`, with
dimensions halved, the section `(X, Y)` of `O(1) ⊗ W` generates `O(-1) ⊆ O²`: the rank is `1 / 2`,
the fibre at a finite `s` is the line through `(s, 1)`, and the sections are the multiples of
`(X, Y)`. -/
def Subbundle : Type 1 :=
  closure (latticeClosure {germ A.valuesAt | (e : ℕ) (A : M.Sub (Fin e))})

namespace Subbundle

instance : CompleteMetricLattice (Subbundle M) :=
  -- The constant families `⊥` and `⊤` are the values of spaces of constant sections.
  .ofClosure ⟨1, .pow ⊥ _, congrArg germ (funext (valuesAt_pow_one ⊥))⟩
    ⟨1, .pow ⊤ _, congrArg germ (funext (valuesAt_pow_one ⊤))⟩

/-- The greatest subbundle `O ⊗ W` has rank one, as `dim W = 1`. -/
theorem val_top_eq_one : val (⊤ : Subbundle M) = 1 := val_germ (y := ⊤) (by simp [dim_top])

variable (A) in
/-- The subbundle generated by a space `A` of sections of `O(e - 1) ⊗ W`: the germ of the family of
its values `A(s)`. It imitates the `K(t)`-span of `A` in `W ⊗ K(t)`, and is the least subbundle
whose sections contain `A` (`gc_span_sections`). -/
def span : Subbundle M := ⟨_, subset_closure (subset_latticeClosure ⟨e, A, rfl⟩)⟩

variable {n : ℕ} {B : M.Sub (Fin n)} (x : Subbundle M) {x' : Subbundle M}

variable (A) in
/-- The rank of `span A` is the limit of `dim A(s)` along the ultrafilter. -/
theorem tendsto_val_span : Tendsto (fun s => dim (A.valuesAt s)) generic (𝓝 (val (span A))) :=
  tendsto_val_germ _

/-- If `A(s) ≤ B(s)` for all but finitely many `s`, the span of `A` lies in that of `B`. -/
theorem span_le_span (le : ∀ᶠ s in cofinite, A.valuesAt s ≤ B.valuesAt s) : span A ≤ span B :=
  le_of_inf_eq (α := GenericFibre M) <|
    (germ.map_inf' ..).symm.trans (germ_congr (le.mono fun _ => inf_eq_left.2))

/-- Spaces of sections with the same values at all but finitely many points have the same span. -/
theorem span_congr (eq : ∀ᶠ s in cofinite, A.valuesAt s = B.valuesAt s) : span A = span B :=
  Subtype.ext (germ_congr eq)

@[gcongr] theorem span_mono {A' : M.Sub (Fin e)} (le : A ≤ A') : span A ≤ span A' :=
  span_le_span (.of_forall fun _ => Sub.map_mono _ le)

variable (s A) in
/-- Multiplication by a local parameter keeps the span, as it keeps the values at all other
points. -/
theorem span_map_localParameter :
    span (A.map (mulLocalParameter s e)) = span A :=
  span_congr ((eventually_cofinite_ne s).mono fun _ ne => valuesAt_map_localParameter ne A)

section Saturated

variable {c : ∀ e, M.Sub (Fin e)} (hc : ∀ᶠ s in cofinite, IsSaturatedAt c s)
include hc

/-- If `c` is saturated at all but finitely many points, the span of `c e` increases with `e`. -/
theorem monotone_span : Monotone fun e => span (c e) := fun _ _ le =>
  let ⟨s, hs⟩ := hc.exists
  span_le_span ((eventually_cofinite_ne s).mono fun _ ne => hs.monotone_valuesAt ne le)

/-- If `c` is saturated at all but finitely many points, the span of `c e` has the rank
`dim (c e) - dim (c (e - 1))`. -/
theorem val_span_eq_dim_sub (e : ℕ) : val (span (c e)) = dim (c e) - dim (c (e - 1)) :=
  val_germ (hc.mono fun _ hs => hs.dim_valuesAt e)

/-- If `c` is saturated at all but finitely many points, the dimension of `c e` is the sum of the
ranks of the spans of `c 1, …, c e`. -/
theorem dim_eq_sum_val_span (e : ℕ) : dim (c e) = ∑ j ∈ .range e, val (span (c (j + 1))) := by
  simpa [val_span_eq_dim_sub hc, dim_of_isEmpty] using! (Finset.sum_range_sub (dim <| c ·) e).symm

end Saturated

/-! ### Sections -/

/-- The sections of a subbundle `x`: the largest space of sections of `O(e - 1) ⊗ W` whose span lies
in `x` (`gc_span_sections`). It imitates `H⁰(E(e - 1))` for a subbundle `E`. -/
def sections (e : ℕ) : M.Sub (Fin e) := sSup {A | span A ≤ x}

/-- The span of `A` lies in `x` if and only if `A ≤ x.sections e`. -/
theorem gc_span_sections (e : ℕ) : GaloisConnection span (sections (M := M) · e) := by
  -- `span` is continuous and preserves finite joins. So the spaces with span in `x` form a closed
  -- set that is directed upwards, and such a set contains its supremum.
  have lipschitz : LipschitzWith 1 (span : M.Sub (Fin e) → _) := .mk_one fun A B =>
    le_of_tendsto' (tendsto_dist_germ _ _) fun _ => RankModule.dist_map_le _ A B
  have sup (A B : M.Sub (Fin e)) : span (A ⊔ B) = span A ⊔ span B := Subtype.ext <|
    (congrArg germ (funext fun _ => (Sub.gc_map_comap _).l_sup)).trans (germ.map_sup' ..)
  have bot : span (⊥ : M.Sub (Fin e)) = ⊥ := eq_bot_of_val_nonpos (val_germ (by simp [dim_bot])).le
  have attained (x : Subbundle M) : span (x.sections e) ≤ x := by
    let S := {A : M.Sub (Fin e) | span A ≤ x}
    have closed : IsClosed S := isClosed_le lipschitz.continuous continuous_const
    have joins : SupClosed S := fun A hA B hB => (sup A B).trans_le (sup_le hA hB)
    have nonempty : S.Nonempty := ⟨⊥, bot.trans_le bot_le⟩
    show sSup S ∈ S
    exact closed.sInf_mem_of_directedOn (L := (M.Sub _)ᵒᵈ) subset_rfl nonempty joins.directedOn
  exact fun A x => ⟨fun le => le_sSup le, fun le => (span_mono le).trans (attained x)⟩

variable (e) in
theorem span_sections_le : span (x.sections e) ≤ x := (gc_span_sections e).l_u_le x

variable (s) in
/-- The sections of `x` are saturated at every point `s`: a section lies in `x.sections e` exactly
when its product with the local parameter at `s` lies in `x.sections (e + 1)`. -/
theorem isSaturatedAt_sections : IsSaturatedAt x.sections s := fun e =>
  eq_of_forall_le_iff fun A => by
    rw [← Sub.map_le_iff_le_comap, ← gc_span_sections, span_map_localParameter, gc_span_sections]

theorem monotone_span_sections : Monotone fun e => span (x.sections e) :=
  monotone_span (.of_forall x.isSaturatedAt_sections)

variable (s) in
theorem monotone_valuesAt_sections : Monotone fun e => (x.sections e).valuesAt s :=
  let ⟨t, ne⟩ := exists_ne s
  (x.isSaturatedAt_sections t).monotone_valuesAt ne.symm

variable (s e) in
/-- At every point the values of `x.sections e` have the generic dimension, the rank of their
span. -/
theorem dim_valuesAt_sections : dim ((x.sections e).valuesAt s) = val (span (x.sections e)) := by
  rw [val_span_eq_dim_sub (.of_forall x.isSaturatedAt_sections),
    (x.isSaturatedAt_sections s).dim_valuesAt]

/-! ### The section deficit -/

/-- The section deficit `e * val x - dim (x.sections e)`: how many fewer sections in `O(e - 1) ⊗ W`
the subbundle `x` has than a trivial bundle of the same rank. For `W = Kⁿ`, with dimensions divided
by `n`, and a subbundle `E` of `Oⁿ` it equals `-deg E / n` for large `e`, by Riemann–Roch; for
`O(-1) ⊆ O²` and `e ≥ 1` it is `e / 2 - (e - 1) / 2 = 1 / 2`. -/
def sectionDeficit (e : ℕ) : ℝ := e * val x - dim (x.sections e)

/-- The section deficit at `e` is the sum over `1 ≤ j ≤ e` of the rank that the span of
`x.sections j` lacks. -/
theorem sectionDeficit_eq_sum :
    x.sectionDeficit e = ∑ j ∈ .range e, (val x - val (span (x.sections (j + 1)))) := by
  simp [sectionDeficit, dim_eq_sum_val_span (.of_forall x.isSaturatedAt_sections)]

/-- The section deficit is monotone in `e`. -/
theorem monotone_sectionDeficit : Monotone x.sectionDeficit := monotone_nat_of_le_succ fun e => by
  simp only [sectionDeficit_eq_sum, Finset.sum_range_succ]
  linarith [val_mono (x.span_sections_le (e + 1))]

/-- The section deficit is nonnegative. -/
theorem sectionDeficit_nonneg : 0 ≤ x.sectionDeficit e := by
  simpa [sectionDeficit_eq_sum (e := 0)] using x.monotone_sectionDeficit e.zero_le

/-- A space of sections of `O(e - 1) ⊗ W` has dimension at most `e` times the rank of its span. -/
theorem dim_le_mul_val_span : dim A ≤ e * val (span A) :=
  (dim_mono ((gc_span_sections e).le_u_l A)).trans (sub_nonneg.1 (span A).sectionDeficit_nonneg)

/-- The section deficit is submodular in the subbundle. -/
theorem sectionDeficit_sup_add_sectionDeficit_inf_le : (x ⊔ x').sectionDeficit e +
    (x ⊓ x').sectionDeficit e ≤ x.sectionDeficit e + x'.sectionDeficit e := by
  have join := dim_mono (M := M) ((gc_span_sections e).monotone_u.le_map_sup x x')
  simp only [sectionDeficit, (gc_span_sections e).u_inf]
  linear_combination join + e * val_sup_add_val_inf x x' -
    val_sup_add_val_inf (x.sections e) (x'.sections e)

variable (M) in
/-- The subbundles of finite degree, those whose section deficit is bounded in `e`. They are closed
under `⊔` and `⊓` as the deficit is nonnegative and submodular, and they are dense. Classically
every subbundle has finite degree; limits need not: think of a direct sum of bundles `O(-dₙ) ⊗ Sₙ`
with `∑ dim Sₙ` finite and `∑ dₙ dim Sₙ` infinite. -/
def finiteDegree : Sublattice (Subbundle M) where
  carrier := {x | BddAbove (.range x.sectionDeficit)}
  supClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊓ x').sectionDeficit_nonneg, add_zero]
  infClosed' x hx x' hx' := (hx.range_add hx').range_mono _ fun e => by
    grw [← sectionDeficit_sup_add_sectionDeficit_inf_le, ← (x ⊔ x').sectionDeficit_nonneg, zero_add]

/-- The subbundle generated by a space of sections of `O(e - 1) ⊗ W` has finite degree. -/
theorem span_mem : span A ∈ finiteDegree M := by
  -- From `e` on the sections span `x`, so the deficit is constant.
  set x := span A
  have spans (j) (le : e ≤ j) : span (x.sections (j + 1)) = x :=
    (x.span_sections_le _).antisymm <|
      calc x = span (x.sections e) := ((gc_span_sections e).l_u_l_eq_l A).symm
        _ ≤ _ := x.monotone_span_sections (le.trans j.le_succ)
  refine (tendsto_atTop_of_eventually_const (x := x.sectionDeficit e) (i₀ := e)
    fun n le => ?_).bddAbove_range
  simp only [sectionDeficit_eq_sum]
  exact Finset.eventually_constant_sum (by simp +contextual [spans]) le

/-- **Density.** The subbundles of finite degree are dense, as they form a sublattice that contains
the spans. -/
theorem dense_finiteDegree : Dense (finiteDegree M : Set (Subbundle M)) := by
  -- Their image in the generic fibre is a sublattice. It contains the spans, hence the sublattice
  -- that the spans generate, whose closure is the set of all subbundles.
  let incl : LatticeHom (Subbundle M) (GenericFibre M) :=
    ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have generated : latticeClosure {germ A.valuesAt | (e : ℕ) (A : M.Sub (Fin e))} ⊆
      (finiteDegree M).map incl :=
    latticeClosure_min (fun _ ⟨_, A, eq⟩ => ⟨span A, span_mem, eq⟩) (Sublattice.isSublattice _)
  exact Subtype.dense_iff.2 (closure_mono generated)

/-! ### Constants -/

variable (M) in
/-- The constant subbundle `O ⊗ S` for a subspace `S` of `W`: the span of the constant sections with
value in `S`. All its fibres are `S` (`fibre_const`). -/
def const : MetricLatticeHom (M.Sub Unit) (Subbundle M) where
  toFun S := span (S.pow (Fin 1))
  monotone' _ _ le := span_mono (Sub.box_mono fun _ => le)
  val_map _ := val_germ (by simp [valuesAt_pow_one])
  map_top' := Subtype.ext <| congrArg germ <| funext (valuesAt_pow_one ⊤)

/-- A constant subbundle has finite degree. -/
theorem const_mem (S : M.Sub Unit) : const M S ∈ finiteDegree M := span_mem

/-- The subbundle `O ⊗ W` has finite degree. -/
theorem top_mem_finiteDegree : ⊤ ∈ finiteDegree M := (const M).map_top' ▸ const_mem ⊤

/-- The zero subbundle has finite degree. -/
theorem bot_mem : ⊥ ∈ finiteDegree M := (const M).map_bot' ▸ const_mem ⊥

/-- The sections of `O ⊗ S` in `O(e - 1) ⊗ W` are the polynomials with coefficients in `S`, the
subspace `S ^ e` of `W ^ e`. -/
theorem sections_const (S : M.Sub Unit) : (const M S).sections e = S.pow (Fin e) := by
  have values : span (S.pow (Fin e)) ≤ const M S := span_le_span <| .of_forall fun s => by
    grw [valuesAt_pow_one, Sub.valuesAt, Sub.map_pow_le, Sub.pow_unit]
  have dim_le : dim ((const M S).sections e) ≤ dim (S.pow (Fin e)) := by
    grw [sub_nonneg.1 (sectionDeficit_nonneg _), MetricLatticeHom.val_map, dim_pow,
      Fintype.card_fin]
  exact (eq_of_le_of_val_le ((gc_span_sections e).le_u values) dim_le).symm

/-! ### Maps induced by operations on sections -/

/-- An operation `g` from spaces of sections to a complete metric lattice `L` that preserves the
ranks of subbundles in the limit of large degrees. It induces a map on subbundles (`induced`).
Fibres, pull-backs and reductions all arise so; for the fibre at `s`, `g` is `A ↦ A(s)`. -/
structure PreservesRank {L : Type*} [CompleteMetricLattice L] (g : ∀ e, M.Sub (Fin e) → L) :
    Prop where
  /-- The lattice `L` is no larger than that of the subbundles: `val ⊤ ≤ 1`. -/
  top_le : val (⊤ : L) ≤ 1
  mono e : Monotone (g e)
  /-- The images of the sections of a subbundle increase with the degree. -/
  grows x : Monotone fun e => g e (sections x e)
  /-- Their `val` is at least `dim (x.sections e) / e`. -/
  dim_le x e : dim (sections x e) ≤ e * val (g e (sections x e))
  /-- It is at most the rank of the subbundle. -/
  val_le x e : val (g e (sections x e)) ≤ val x

namespace PreservesRank

variable {L : Type*} [CompleteMetricLattice L] {g : ∀ e, M.Sub (Fin e) → L} (hg : PreservesRank g)
include hg

/-- Taking the join over `e` of the `g (x.sections e)`, for `x` of finite degree, extends to a
monotone map on all subbundles that preserves `val` and `⊤` (a `MetricLatticeHom`). -/
theorem exists_extension : ∃ F : MetricLatticeHom (Subbundle M) L,
    ∀ x ∈ finiteDegree M, F x = ⨆ e, g e (x.sections e) := by
  -- The join has the rank of `x`, since `dim (x.sections e) / e` tends to that rank.
  let join (x) := ⨆ e, g e (sections x e)
  have upper (x) : val (join x) ≤ val x :=
    le_of_tendsto' ((continuous_val.tendsto _).comp (tendsto_atTop_iSup (hg.grows x))) (hg.val_le x)
  have lower (x) (hx : x ∈ finiteDegree M) : val x ≤ val (join x) :=
    le_of_forall_nat_mul_le_add fun e =>
      calc e * val x = dim (x.sections e) + x.sectionDeficit e := (add_sub_cancel ..).symm
        _ ≤ e * val (join x) + ⨆ e, x.sectionDeficit e := by
          grw [hg.dim_le, val_mono (le_iSup (fun e => g e (x.sections e)) e), ← le_ciSup hx e]
  have mono : Monotone join := fun _ _ le =>
    iSup_mono fun e => hg.mono e ((gc_span_sections e).monotone_u le)
  exact MetricLatticeHom.exists_extension_of_dense dense_finiteDegree mono
    (hg.top_le.trans val_top_eq_one.ge) fun x hx => (upper x).antisymm (lower x hx)

/-- **The map on subbundles induced by an operation on sections.** It takes an `x` of finite degree
to the join of the `g (x.sections e)`, and is extended by continuity. -/
def induced : MetricLatticeHom (Subbundle M) L := hg.exists_extension.choose

variable {x} in
/-- The image of a subbundle of finite degree is the join of the images of its sections. -/
theorem induced_eq_iSup (hx : x ∈ finiteDegree M) : hg.induced x = ⨆ e, g e (x.sections e) :=
  hg.exists_extension.choose_spec x hx

variable {x} in
/-- The image of a subbundle contains the image of every space of sections whose span lies in it, as
spans have finite degree. -/
theorem le_induced (le : span A ≤ x) : g e A ≤ hg.induced x :=
  calc g e A ≤ g e ((span A).sections e) := hg.mono e ((gc_span_sections e).le_u_l A)
    _ ≤ hg.induced (span A) := (le_iSup _ e).trans (hg.induced_eq_iSup span_mem).ge
    _ ≤ hg.induced x := hg.induced.mono le

/-- If the image of `A` has the rank of the span of `A`, it is the image of that span. -/
theorem induced_span (large : val (span A) ≤ val (g e A)) : hg.induced (span A) = g e A :=
  (eq_of_le_of_val_le (hg.le_induced le_rfl) (by rwa [hg.induced.val_map])).symm

/-- The image of a constant subbundle is that of its constant sections. -/
theorem induced_const (S : M.Sub Unit) : hg.induced (const M S) = g 1 (S.pow (Fin 1)) :=
  have large : dim S ≤ val (g 1 (S.pow (Fin 1))) := by
    simpa [↓sections_const, dim_pow] using hg.dim_le (const M S) 1
  hg.induced_span (((const M).val_map S).trans_le large)

end PreservesRank

/-! ### Fibres -/

variable (M s) in
/-- Taking the values at `s` preserves ranks: the values of `x.sections e` have the rank of their
span. -/
theorem preservesRank_valuesAt : PreservesRank fun e (A : M.Sub (Fin e)) => A.valuesAt s where
  top_le := by simp
  mono _ _ _ le := valuesAt_mono le s
  grows := monotone_valuesAt_sections s
  dim_le x e := dim_le_mul_val_span.trans_eq (congrArg _ (x.dim_valuesAt_sections s e).symm)
  val_le x e := (x.dim_valuesAt_sections s e).trans_le (val_mono (x.span_sections_le e))

variable (s) in
/-- The fibre at `s` of a subbundle, a subspace of `W` whose dimension is the rank. For finite
degree it is spanned by the values at `s` of the sections (for a span see `fibre_span`); in general
it is the extension by continuity. It is monotone but need not keep `⊔` and `⊓`: two distinct line
subbundles of `O²` can have the same fibre at `s`. -/
def fibre : MetricLatticeHom (Subbundle M) (M.Sub Unit) := (preservesRank_valuesAt M s).induced

variable {x} in
/-- The values at `s` of a space of sections lie in the fibre of every subbundle that contains its
span. -/
theorem valuesAt_le_fibre (le : span A ≤ x) : A.valuesAt s ≤ fibre s x :=
  (preservesRank_valuesAt M s).le_induced le

variable (s e) in
/-- The values at `s` of the sections of a subbundle lie in its fibre at `s`. -/
theorem valuesAt_sections_le : (x.sections e).valuesAt s ≤ fibre s x :=
  valuesAt_le_fibre (x.span_sections_le e)

variable {x}

/-- The fibre at `s` of `span A`, for `A ⊆ W ^ e`, consists of the values of all the sections of
`span A` in `O(e - 1) ⊗ W`. It may be larger than `A(s)`: if `A` is spanned by `X • w`, then
`A(0) = 0`, but `Y • w` is a section of `span A` too, and the fibre at `0` is `K w`. -/
theorem fibre_span : fibre s (span A) = ((span A).sections e).valuesAt s := by
  nth_rw 1 [← (gc_span_sections e).l_u_l_eq_l A]
  exact (preservesRank_valuesAt M s).induced_span (dim_valuesAt_sections ..).ge

/-- Every fibre of `O ⊗ S` is `S`. -/
theorem fibre_const (S : M.Sub Unit) : fibre s (const M S) = S :=
  ((preservesRank_valuesAt M s).induced_const S).trans (valuesAt_pow_one S s)

/-! ### Pull-backs -/

variable (φ : RationalMap K)

variable (x e) in
/-- Substituting `φ` in the sections of a subbundle keeps the rank of their span, which is the
dimension of their values at every point. -/
theorem val_span_map_substitutionMatrix :
    val (span ((x.sections e).map (φ.substitutionMatrix e))) = val (span (x.sections e)) :=
  val_germ <| .of_forall fun s => by rw [valuesAt_map_substitutionMatrix, dim_valuesAt_sections]

variable (M) in
/-- Substituting `φ` in sections and taking the span preserves ranks. -/
theorem preservesRank_substitution :
    PreservesRank fun e (A : M.Sub (Fin e)) => span (A.map (φ.substitutionMatrix e)) where
  top_le := val_top_eq_one.le
  mono _ _ _ le := span_mono (Sub.map_mono _ le)
  grows x _ _ le := span_le_span <| .of_forall fun s => by
    simpa only [valuesAt_map_substitutionMatrix] using x.monotone_valuesAt_sections (φ s) le
  dim_le x e := val_span_map_substitutionMatrix e x φ ▸ dim_le_mul_val_span
  val_le x e := val_span_map_substitutionMatrix e x φ ▸ val_mono (x.span_sections_le e)

/-- The pull-back `φ^* x` of a subbundle along a rational map `φ` of `ℙ¹`, induced by substituting
`φ` in the sections. It has the rank of `x`, and at `s` the fibre of `x` at `φ s`
(`fibre_pullback`). -/
def pullback : MetricLatticeHom (Subbundle M) (Subbundle M) :=
  (preservesRank_substitution M φ).induced

variable (x e) in
/-- Substituting the rational map `φ` in a section of `x` gives a section of `φ^* x`. -/
theorem map_substitutionMatrix_sections_le :
    (x.sections e).map (φ.substitutionMatrix e) ≤ (pullback φ x).sections _ :=
  (gc_span_sections _).le_u ((preservesRank_substitution M φ).le_induced (x.span_sections_le e))

/-- Pull-back fixes the constant subbundles. -/
theorem pullback_const : pullback φ (const M S) = const M S :=
  ((preservesRank_substitution M φ).induced_const S).trans <| span_congr <|
    .of_forall fun s => by rw [valuesAt_map_substitutionMatrix, valuesAt_pow_one, valuesAt_pow_one]

/-- **Fibres of a pull-back**: the fibre of `φ^* x` at `s` is the fibre of `x` at `φ s`. -/
theorem fibre_pullback : fibre s (pullback φ x) = fibre (φ s) x := by
  -- By density let `x` have finite degree. The values of its sections at `φ s` span its fibre, and
  -- they are values at `s` of sections of the pull-back.
  refine dense_finiteDegree.induction (fun x hx => ?_)
    (isClosed_eq ((fibre s).continuous.comp (pullback φ).continuous) (fibre _).continuous) x
  have le : fibre (φ s) x ≤ fibre s (pullback φ x) := by
    refine ((preservesRank_valuesAt M _).induced_eq_iSup hx).trans_le (iSup_le fun e => ?_)
    grw [← valuesAt_map_substitutionMatrix, map_substitutionMatrix_sections_le,
      valuesAt_sections_le]
  exact (eq_of_le_of_val_le le (by simp only [MetricLatticeHom.val_map, le_rfl])).symm

variable (x e) in
/-- The section deficit at `e` of the pull-back of `x` along `φ` is at most `deg φ` times that of
`x` at `e`. -/
theorem sectionDeficit_pullback_le :
    (pullback φ x).sectionDeficit e ≤ φ.degree * x.sectionDeficit e := by
  -- Sections of degree `j` pull back to the degree `d j`. So their span serves the `d` degrees `i`
  -- with `i / d = j`.
  set y := pullback φ x
  set d := φ.degree
  have rank_le (i) : val (span (x.sections (i / d + 1))) ≤ val (span (y.sections (i + 1))) := by
    rw [← val_span_map_substitutionMatrix _ x φ]
    exact val_mono <| (span_mono (map_substitutionMatrix_sections_le ..)).trans <|
      y.monotone_span_sections (Nat.succ_le_succ (Nat.mul_div_le i d))
  calc y.sectionDeficit e ≤ y.sectionDeficit (d * e) :=
        y.monotone_sectionDeficit (Nat.le_mul_of_pos_left e φ.degree_pos)
    _ ≤ ∑ i ∈ .range (d * e), (val x - val (span (x.sections (i / d + 1)))) := by
        grw [sectionDeficit_eq_sum, ← rank_le, MetricLatticeHom.val_map]
    _ = d * x.sectionDeficit e := by rw [sectionDeficit_eq_sum, ← Finset.sum_range_mul_div]

/-- The pull-back of a subbundle of finite degree has finite degree. -/
theorem pullback_mem_finiteDegree (hx : x ∈ finiteDegree M) : pullback φ x ∈ finiteDegree M :=
  ⟨_, Set.forall_mem_range.2 fun e => (sectionDeficit_pullback_le ..).trans
    (mul_le_mul_of_nonneg_left (le_ciSup hx e) φ.degree.cast_nonneg)⟩

end Subbundle

variable (M) in
/-- Filtrations by subbundles: decreasing families of subbundles indexed by the reals, from `O ⊗ W`
to `0` (`RealFiltration`). The Harder–Narasimhan filtration is one. -/
abbrev BundleFiltration : Type 1 := RealFiltration (Subbundle M)

/-- The fibre `ξ(s)` at the point `s` of a filtration by subbundles: the filtration of `W` by the
fibres of the steps. -/
protected noncomputable def BundleFiltration.fibre (ξ : BundleFiltration M) (s : OnePoint K) :
    M.Filtration :=
  ξ.map (Subbundle.fibre s)

end ParabolicBundle

