import New.Foundations.Sections.Saturated
import Lib.ValuedLattice.RealFiltration.IntegerJumps

/-!
# Parabolic sections

This file, the second of the folder, defines the sections of the bundle that filtrations at marked
points of `ℙ¹` cut out of `O(e - 1) ⊗ W`; they generate the Harder–Narasimhan filtration in
`HarderNarasimhan`. `M` is a rank module over a field `K` (a module `W` whose subspaces have a real
dimension), and the jets of a section are its Taylor coefficients. A filtration `z` has the steps
`z.step a`, `a` real.

A section is parabolic at `s` for `z` and the level `a`, a required order of vanishing, if its
`j`-th jet lies in the step `a - j` for all `j`. These sections form the step `a` of a filtration,
`jetFiltration`; `parabolicSections` imposes the condition at all marked points. `HarderNarasimhan`
takes for the level a bound `R` on the jumps of `z`. Results:

* The main one: these spaces are saturated off the marked points
  (`isSaturatedAt_parabolicSections`). This gives the ranks of the steps of the Harder–Narasimhan
  filtration.
* Pull-back along a map ramified to order `m` multiplies filtration and level by `m`
  (`map_substitutionMatrix_step_jetFiltration_le`), and reduction keeps sections parabolic
  (`map_jetFiltration`). These two give the naturality of that filtration.
-/

open Polynomial Filter Topology RankModule RealFiltration ValuedModule
open scoped NNReal

namespace ParabolicBundle

/-! ### One point -/

section Ring

variable {A : Type} [CommRing A] {M : RankModule A} (s : OnePoint A) (e : ℕ) (z : M.Filtration)

/-- The map that sends a space `U` of coefficient vectors to the sections of `O(e - 1) ⊗ W` whose
expansion at `s` lies in `U`. It preserves dimensions since the expansion is invertible, so it
transports filtrations of coefficient vectors to filtrations of sections. -/
noncomputable def expansionHom : MetricLatticeHom (M.Sub (Fin e)) (M.Sub (Fin e)) where
  toFun U := U.comap (jetMatrix s e)
  monotone' _ _ := Sub.comap_mono _
  val_map := by simp [dim_comap_of_right_inverse (isUnit_jetMatrix s e).exists_right_inv]
  map_top' := Sub.comap_top _

/-- The filtration of the sections of `O(e - 1) ⊗ W` in which the term `w t ^ j` of the expansion at
`s` has the weight of `w` plus `j`; here `t` is the local parameter. Its step `a` consists of the
*parabolic sections at `s`* of level `a`: the sections of the bundle that is unchanged off `s` and
has the lattice `∑ j ≥ 0, t ^ j · z.step (a - j)` at `s` (a Hecke modification). For `z = 0` it is
the filtration by the order of vanishing at `s`. If `z.step b` is `W` for `b ≤ 0`, a subspace `S`
for `0 < b ≤ 1` and zero for `b > 1`, the step `1` holds the sections with value in `S`, and the
step `2` those with value zero and first jet in `S`. The scalars may be any commutative ring `A`.
-/
noncomputable def jetFiltration : RealFiltration (M.Sub (Fin e)) :=
  (Filtration.box fun j : Fin e => z.shift j).map (expansionHom s e)

/-- A section has weight at least `a` if and only if its `j`-th jet at `s` lies in the step `a - j`
of `z` for all `j < e`. -/
theorem step_jetFiltration (a : ℝ) : (jetFiltration s e z).step a =
    (Sub.box fun j : Fin e => z.step (a - j)).comap (jetMatrix s e) :=
  rfl

/-- The total weight of all sections: the `j`-th coefficient contributes the total weight `z.mean`
of `W` (the sum of the jumps of `z`, counted with dimension) plus `j = j · dim W`. -/
theorem mean_jetFiltration : (jetFiltration s e z).mean = e * z.mean + ∑ j : Fin e, (j : ℝ) := by
  simp [jetFiltration, mean_map, Filtration.mean_pi, mean_shift, Finset.sum_add_distrib]

end Ring

variable {K : Type} [Field K] {M : RankModule K} {e e' : ℕ}

section Point

variable {s s' : OnePoint K} {z z' : M.Filtration} {a a' : ℝ} {m : ℕ}

/-- A section is parabolic exactly when its `j`-th jet lies in the step `a - j` for every order `j`:
the jets of order at least `e` are zero. -/
theorem mem_step_jetFiltration {x : Fin e → M.Carrier} :
    x ∈ (jetFiltration s e z).step a ↔
      ∀ j : ℕ, moduleJet s x j ∈ (z.step (a - j)).toSubmodule := by
  refine Sub.mem_comap.trans (Sub.mem_box.trans ⟨fun hx j => ?_, fun hx j => hx j⟩)
  obtain lt | le := lt_or_ge j e
  · exact hx ⟨j, lt⟩
  · simp [moduleJet, jetRow_eq_zero le]

/-- The `j`-th jets at `s` of parabolic sections of level `a` lie in the step `a - j` of `z`. -/
theorem map_jetRow_step_jetFiltration_le (j : ℕ) :
    ((jetFiltration s e z).step a).map (jetRow s e j) ≤ z.step (a - j) :=
  Sub.map_le_iff_forall_onTuples_mem.2 fun _ hx => mem_step_jetFiltration.1 hx j

/-- If the step `a - m` of `z` is all of `W`, the conditions on the jets of order at least `m` are
void. -/
theorem mem_step_jetFiltration_of_step_eq_top (top : z.step (a - m) = ⊤) {x : Fin e → M.Carrier} :
    x ∈ (jetFiltration s e z).step a ↔
      ∀ j < m, moduleJet s x j ∈ (z.step (a - j)).toSubmodule := by
  refine mem_step_jetFiltration.trans ⟨fun hx j _ => hx j, fun hx j => ?_⟩
  obtain lt | le := lt_or_ge j m
  · exact hx j lt
  · exact z.antitone_step (by gcongr) (top.ge (Sub.mem_top _))

/-- If the step `a` of `z` is all of `W`, every section is parabolic of level `a`. -/
theorem step_jetFiltration_eq_top_of_step_eq_top (top : z.step a = ⊤) :
    (jetFiltration s e z).step a = ⊤ :=
  top_unique fun _ _ => (mem_step_jetFiltration_of_step_eq_top (m := 0) (by simpa)).2 nofun

/-- **Reduction commutes with jet filtrations.** Let `K` be an algebra over a ring `O` and `r` a
reduction along `σ : O → k` (a map on subspaces like `S ↦ (S ∩ Oⁿ) mod 𝔭`); `k` may be any ring,
such as `O / 𝔭 ^ n`. Then `r` takes the jet filtration of `z` at a point `b` of `O ∪ {∞}` to the jet
filtration at `σ b` of the reduction of `z`. -/
theorem _root_.ValuedModule.Reduction.map_jetFiltration {O k : Type} [CommRing O] [Algebra O K]
    [CommRing k] {σ : O →+* k} {N : RankModule k} (r : M.Reduction σ N) (b : OnePoint O) (e z) :
    (jetFiltration (b.map (algebraMap O K)) e z).map r.subspaceHom =
      jetFiltration (b.map σ) e (z.map r.subspaceHom) := by
  -- The means agree, so one inclusion is enough. It holds as `r` is lax and keeps products.
  refine eq_of_le_of_mean_le (fun a => ?_) (by simp [mean_map, mean_jetFiltration])
  simp only [step_map, step_jetFiltration, ← jetMatrix_map]
  exact (r.app_comap_le _ _).trans_eq (congrArg _ (r.isLax.map_box _))

/-- **Triangularity.** Let `T` be a linear map on the polynomials `K[X,Y]` that takes sections of
`O(e - 1)` (`IsSection e`: forms of degree `e - 1`) to sections of `O(e' - 1)`. Let it take zeros of
order `j` at `s` to zeros of order at least `f j` at `s'`; this is the hypothesis `order`, in which
`localExpansion s'` is the Taylor expansion at `s'` and `X` is its variable. If each step `a - j` of
`z` lies in the step `a' - f j` of `z'`, then `T` (by its matrix `formMatrix T e e'`) maps sections
parabolic at `s` for `z` and `a` to sections parabolic at `s'` for `z'` and `a'`. Example: `T` is
the pull-back along a map ramified to order `m` at `s'` over `s`, and `f j = m j`. -/
theorem map_formMatrix_step_jetFiltration_le {T : K[X,Y] →ₗ[K] K[X,Y]} {f : ℕ → ℕ}
    (hT : ∀ F, IsSection e F → IsSection e' (T F))
    (order : ∀ (j : ℕ) F, X ^ f j ∣ localExpansion s' (T (localParameter s ^ j * F)))
    (steps : ∀ j : ℕ, z.step (a - j) ≤ z'.step (a' - f j)) :
    ((jetFiltration s e z).step a).map (formMatrix T e e') ≤ (jetFiltration s' e' z').step a' := by
  -- By Taylor's formula the jet `i` of `T x` is a combination of the jets `j` of `x` with
  -- `f j ≤ i`.
  refine Sub.map_le_iff_forall_onTuples_mem.2 fun x hx => mem_step_jetFiltration.2 fun i => ?_
  rw [moduleJet, ← Matrix.onTuples_mul, jetRow, formRows_mul_formMatrix _ hT,
    formRows_eq_sum s]
  simp only [map_sum, LinearMap.map_smul, LinearMap.sum_apply, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  obtain le | lt := le_or_gt (f j) i
  · have lower : z.step (a - j) ≤ z'.step (a' - i) := (steps j).trans (z'.antitone_step (by gcongr))
    exact lower (Submodule.smul_mem _ _ (mem_step_jetFiltration.1 hx j))
  · simp [jetAt_frame, X_pow_dvd_iff.1 (order ..) i lt]

/-- A section times the local parameter at `s` is parabolic at `s` of level `a` exactly when the
section is parabolic of level `a - 1`, as the product has the shifted jets. -/
theorem comap_localParameter_step_jetFiltration :
    ((jetFiltration s (e + 1) z).step a).comap (mulLocalParameter s e) =
      (jetFiltration s e z).step (a - 1) := by
  -- The jet `0` of the product is zero, and its jet `j + 1` is the jet `j` of the section.
  ext x
  rw [Sub.mem_comap, mem_step_jetFiltration, ← Nat.and_forall_add_one]
  simp [-Sub.mem_toSubmodule, mem_step_jetFiltration, moduleJet_mul_localParameter,
    sub_add_eq_sub_sub_swap]

/-- The sections whose `j`-th jet at `s` lies in the step `a - j` of `z` are saturated at every
point `s' ≠ s`: a section has this property exactly when its product with the local parameter at
`s'` has it. -/
theorem isSaturatedAt_step_jetFiltration (ne : s ≠ s') :
    IsSaturatedAt (fun e => (jetFiltration s e z).step a) s' := by
  -- By Leibniz's rule a jet of the product `y` is a nonzero multiple of that of `x` plus a
  -- combination of the lower jets of `x`, which lie in smaller steps. Use induction on the order.
  intro e
  ext x
  rw [Sub.mem_comap]
  set y := (mulLocalParameter s' e).onTuples x
  let c := (localExpansion s (localParameter s')).coeff
  let S (j : ℕ) := (z.step (a - j)).toSubmodule
  have value_ne : c 0 ≠ 0 := by simpa [c]
  have step (j) (below : ∀ i < j, moduleJet s x i ∈ S i) :
      moduleJet s y j ∈ S j ↔ moduleJet s x j ∈ S j := by
    have lower : ∑ i ∈ .range j, c (j - i) • moduleJet s x i ∈ S j := sum_mem fun i hi =>
      have lt := Finset.mem_range.1 hi
      Submodule.smul_mem _ _ (z.antitone_step (by gcongr) (below i lt))
    have leibniz : moduleJet s y j = ∑ i ∈ .range (j + 1), c (j - i) • moduleJet s x i := by
      simp [y, c, moduleJet, ← Matrix.onTuples_mul,
        jetRow_mul_mulMatrix_eq_sum (isHomogeneous_localParameter s')]
    rw [leibniz, Finset.sum_range_succ, Submodule.add_mem_iff_right _ lower, Nat.sub_self,
      Submodule.smul_mem_iff _ value_ne]
  simp only [mem_step_jetFiltration]
  exact ⟨fun hy j => j.strong_induction_on fun j ih => (step j ih).1 (hy j),
    fun hx j => (step j fun i _ => hx i).2 (hx j)⟩

/-- **Pull-back.** Let `s'` have multiplicity at least `m` in the fibre of `φ` over `s`. Then
sections parabolic at `s` for `z` and the level `a` pull back to sections parabolic at `s'` for
`m • z` (the jumps multiplied by `m`) and the level `m * a`, as pull-back multiplies orders of
vanishing by at least `m`. -/
theorem map_substitutionMatrix_step_jetFiltration_le (φ : RationalMap K)
    (ramified : m ≤ φ.multiplicity s' s) :
    ((jetFiltration s e z).step a).map (φ.substitutionMatrix e) ≤
      (jetFiltration s' _ ((m : ℝ≥0) • z)).step (m * a) := by
  have steps (j : ℕ) : z.step (a - j) ≤ ((m : ℝ≥0) • z).step (m * a - (m * j : ℕ)) := by
    simpa [mul_sub] using step_le_step_smul m z (a - j)
  refine map_formMatrix_step_jetFiltration_le φ.isSection_bind₁ (fun j F => ?_) steps
  simpa only [pow_mul, AlgHom.toLinearMap_apply, map_mul, map_pow] using!
    (pow_dvd_pow_of_dvd (φ.le_multiplicity_iff.1 ramified) j).mul_right _

end Point

/-! ### Several points -/

variable {ι : Type} {ν : ι → OnePoint K} {z : ι → M.Filtration} {r : ι → ℝ}

variable (ν z r) in
/-- The *parabolic sections* for marked points `ν v` of `ℙ¹`: the sections of `O(e - 1) ⊗ W` whose
`j`-th jet at each `ν v` lies in the step `r v - j` of the filtration `z v`, for all `j`.
`HarderNarasimhan` uses the case where the points are distinct, `z v` has integer jumps in
`[-R v, R v]` and `r v = R v`. -/
noncomputable def parabolicSections (e : ℕ) : M.Sub (Fin e) :=
  ⨅ v, (jetFiltration (ν v) e (z v)).step (r v)

/-- Only the jets of order less than `e` have to be checked, as the others are zero. -/
theorem mem_parabolicSections [Finite ι] {x : Fin e → M.Carrier} :
    x ∈ parabolicSections ν z r e ↔
      ∀ v, ∀ j < e, moduleJet (ν v) x j ∈ ((z v).step (r v - j)).toSubmodule :=
  RankModule.mem_iInf.trans <| forall_congr' fun _ =>
    Sub.mem_comap.trans (Sub.mem_box.trans Fin.forall_iff)

/-- If each step `r v - j` of `z v` lies in the step `r' v - j` of `z' v`, sections parabolic for
`z` and `r` are parabolic for `z'` and `r'`. -/
theorem parabolicSections_mono {z' : ι → M.Filtration} {r' : ι → ℝ}
    (h : ∀ v (j : ℕ), (z v).step (r v - j) ≤ (z' v).step (r' v - j)) :
    parabolicSections ν z r e ≤ parabolicSections ν z' r' e :=
  iInf_mono fun v => Sub.comap_mono _ (Sub.box_mono fun j => h v j)

/-- **Saturation off the marked points.** If `s` is not a marked point, a section is parabolic
exactly when its product with the local parameter at `s` is. -/
theorem isSaturatedAt_parabolicSections {s : OnePoint K} (hs : s ∉ Set.range ν) :
    IsSaturatedAt (parabolicSections ν z r) s :=
  .iInf fun v => isSaturatedAt_step_jetFiltration fun eq => hs ⟨v, eq⟩

/-- The parabolic sections are saturated at all but finitely many points; the exceptions are among
the marked points. This gives the ranks of their spans (`val_span_eq_dim_sub`). -/
theorem eventually_isSaturatedAt_parabolicSections [Finite ι] :
    ∀ᶠ s in cofinite, IsSaturatedAt (parabolicSections ν z r) s :=
  (Set.finite_range ν).eventually_cofinite_notMem.mono fun _ => isSaturatedAt_parabolicSections

/-- If the points `ν v` and `ν' v` are the images of the same points of `O ∪ {∞}`, a reduction takes
parabolic sections to parabolic sections for the reduced filtrations and the same levels. -/
theorem _root_.ValuedModule.Reduction.app_parabolicSections_le {O k : Type} [CommRing O]
    [Algebra O K] [Field k] {σ : O →+* k} {N : RankModule k} (f : M.Reduction σ N)
    {b : ι → OnePoint O} (hν : ∀ v, ν v = (b v).map (algebraMap O K)) {ν' : ι → OnePoint k}
    (hν' : ∀ v, ν' v = (b v).map σ) :
    f.app (parabolicSections ν z r e) ≤ parabolicSections ν' (z · |>.map f.subspaceHom) r e := by
  refine le_iInf fun v => (f.isLax.monotone (iInf_le _ v)).trans ?_
  simpa only [hν, hν'] using! (f.map_jetFiltration (b v) e (z v)).le (r v)

/-- Let each point `ν' w` have multiplicity at least `m w` in the fibre of `φ` over the marked point
`ν (j w)`. Substituting `φ` takes parabolic sections to parabolic sections at the `ν' w`, for the
filtrations below them, with jumps and levels multiplied by `m w`. -/
theorem map_substitutionMatrix_parabolicSections_le {φ : RationalMap K} {κ : Type}
    {ν' : κ → OnePoint K} {j : κ → ι} {m : κ → ℕ}
    (ramified : ∀ w, m w ≤ φ.multiplicity (ν' w) (ν (j w))) :
    (parabolicSections ν z r e).map (φ.substitutionMatrix e) ≤
      parabolicSections ν' (fun w => (m w : ℝ≥0) • z (j w)) (fun w => m w * r (j w)) _ :=
  le_iInf fun w => (Sub.map_mono _ (iInf_le _ (j w))).trans
    (map_substitutionMatrix_step_jetFiltration_le φ (ramified w))

variable [Fintype ι]

/-- At each marked point `v` let the step `r v - m v` of the filtration be all of `W`. Then the
conditions on the jets of order at least `m v` are void: the sections are the preimage of a product
of steps under the jets of order less than `m v`. -/
theorem parabolicSections_eq_comap {m : ι → ℕ} (top : ∀ v, (z v).step (r v - m v) = ⊤) :
    parabolicSections ν z r e =
      (Sub.box fun c : Σ v, Fin (m v) => (z c.1).step (r c.1 - c.2)).comap
        (jointJetMatrix ν m e) := by
  ext x
  rw [Sub.mem_comap, Sub.mem_box, Sigma.forall]
  exact RankModule.mem_iInf.trans <| forall_congr' fun v =>
    (mem_step_jetFiltration_of_step_eq_top (top v)).trans Nat.forall_lt_iff_fin

/-- If the steps of the filtrations are definable from a set `𝒰` of subspaces of `W`, so are the
spaces of parabolic sections: they are intersections of preimages of boxes of steps. -/
theorem isDefinableFrom_parabolicSections {𝒰 : Set (M.Sub Unit)}
    (hz : ∀ v, (z v).StepsIn {U | IsDefinableFrom 𝒰 U}) :
    IsDefinableFrom 𝒰 (parabolicSections ν z r e) :=
  .iInf fun v => .comap (.box fun _ => hz v _) _

/-- For `e ≥ ∑ m v` the first `m v` jets at the distinct points `ν v` can be prescribed (Hermite
interpolation). So the sections of `O(e - 1) ⊗ W` with these jets in `B` have the dimension
`e - ∑ m v + dim B`, as `dim W = 1`. -/
theorem dim_comap_jointJetMatrix (ν : ι ↪ OnePoint K) {m : ι → ℕ}
    (he : ∑ v, m v ≤ e) (B : M.Sub (Σ v, Fin (m v))) :
    dim (B.comap (jointJetMatrix ν m e)) = e - ∑ v, m v + dim B := by
  classical
  simp [dim_comap_of_right_inverse (exists_jointJetMatrix_mul_eq_one ν he)]

end ParabolicBundle

