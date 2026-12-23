import New.Foundations.Filtration.FiltrationPairing
import New.Foundations.Place.Reduction

/-!
# The pairing of two filtrations at a place

This is the main file of the folder (*Basics* of the overview). It defines the local term `b (y, x)`
at one place of a height pairing of two filtrations. The model: `K` is a discretely valued field
with ring `o` and uniformiser `π`, and `x` has the steps `x_a ⊆ K ^ ι`. If a basis `e_i` of `o ^ ι`
is adapted to `x`, with integer jumps `a_i`, the *Rees lattice* is
`E = ⨁ π ^ (-a_i) o e_i = ∑_k π ^ (-k) (x_k ∩ o ^ ι)`. The *degree change* of a subspace `S` is the
length `val (S ∩ E) - val (S ∩ o ^ ι)`, and `b (y, x)` integrates it over the steps of `y`. In the
file only the lattices `lat S n` of an `IntegralStructure` exist, so `b` is a limit of inner
products modulo `π ^ n` (`pairing`). Hats are reductions modulo `π ^ n`, bars modulo `π`.

Main results: `b (y, x) ≤ ⟪ȳ, x̄⟫` (`pairing_le_inner_reduction`; step 6,
`Lift.FiltrationCone.LocalPairing`); and the local term of the slope inequality of step 4
(`pair_indicator_add_index_le`), which imitates `(S ∩ E) + (T ∩ E) ⊆ (S + T) ∩ E`. In the simplest
case, with `χ` the degree change, it reads `χ S + χ T ≤ χ (S ∩ T) + χ (S + T) + i`, where `i` is the
length of `lat (S + T) / (lat S + lat T)`. Step 4 sums this over the primes with the weights `log N𝔭
/ [K : ℚ]`; the indices are part of the degree there, and the sum is the finite part of
`AdelicModel.slope_inequality`. The theorem is for a filtration `x` of a rank module `W`, taken in
each coordinate of `W ^ ι`, and allows a matrix that maps one such Rees lattice into another
(`reesHom`). The indices are assumed to be finite, as they are in the model. In finite rank the part
that does not involve the index is known (Cornut 2018, 5.2.12–14).
-/

open Filter Topology Set MeasureTheory MetricLattice CatZeroCone RealFiltration
  ValuedModule RankModule FiltrationPairing
open scoped NNReal RealInnerProductSpace

namespace PlaceModule.IntegralStructure

variable {O K R ι κ : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
    [Fintype ι] [Fintype κ]
  {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M)
  (y x : RealFiltration (M.Sub ι))

/-! ### The pairing modulo `π ^ n` -/

section Level

/-- The *Rees filtration* of a filtration `x` records its Rees lattice
`E = ∑_k π ^ (-k) (x_k ∩ o ^ ι)` modulo `π ^ n`. It is a filtration of `(o / π ^ n o) ^ ι`: in the
model of a valued field its step at an integer `a` is the image of `π ^ (n + a) E ∩ o ^ ι`. It is
defined as the sum `Ξ ∔ x̂` of the adic filtration `Ξ` (images of the `π ^ k o ^ ι`) and the
reduction `x̂` (images of the `x_k ∩ o ^ ι`, given by `L.lattice`). The sum adds jumps, so its step
at `a` contains all `Ξ_k ∩ x̂_(a - k)`. In rank one, if `x` has the jump `c`, then `E = π ^ (-c) o`,
and `Ξ ∔ x̂` is `Ξ` with all jumps raised by `c`. Example: `n = 2`, and `x` has the jump `1` on the
line through `e₁` and `0` on the quotient of `K ^ 2`. Then `E = π⁻¹ o e₁ + o e₂`. The steps of `Ξ`
at `-2, -1, 0` are the images of `o ^ 2`, `π o ^ 2`, `0`, and those of `Ξ ∔ x̂` at `-2, -1, 0, 1`
are the images of `o ^ 2`, `o e₁ + π o e₂`, `π o e₁`, `0`. -/
noncomputable def reesFiltration (n : ℕ) [NeZero n] :
    RealFiltration ((P.adicQuotient O n).Sub ι) :=
  P.adicFiltration O ι n ∔ x.map (L.reduction n).subspaceHom

/-- The Rees filtration of `x + c` is that of `x`, with all jumps raised by `c`. -/
theorem reesFiltration_shift (c : ℝ) (n : ℕ) [NeZero n] :
    L.reesFiltration (x.shift c) n = (L.reesFiltration x n).shift c := by
  rw [reesFiltration, map_shift, coneAdd_shift, reesFiltration]

/-! Below, a ring `k` acts on `o / π o` through `ℓ`, and `σ a` acts like `a ∈ O` (`above`). The
notation `red` is the reduction `y ↦ ȳ` of filtrations modulo `π`, `gr` the passage to the graded
module, and `directSum` a sum of `n` filtrations, with dimensions divided by `n`. -/

variable (n : ℕ+) {k : Type} [CommRing k] {σ : O →+* k}
  {ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator} (above : ℓ.comp σ = algebraMap O _)

local notation "gr" => RealFiltration.map (graded O ι ℓ n)
local notation "red" => RealFiltration.map (Reduction.subspaceHom (reductionAlong L 1 above))
local notation "Ξ" => adicFiltration O ι P n
local notation "directSum" u => rescale n (Filtration.pi (J := Fin n) (Equiv.refl _) u)

/-- The graded module of a reduced filtration is the direct sum of `n` copies of the filtration
reduced modulo `π`, since all layers of thickness one of a ray agree. -/
theorem map_graded : gr (y.map (L.reduction n).subspaceHom) = directSum fun _ => red y :=
  RealFiltration.ext fun _ => congrArg (Sub.pi _) <| funext fun j =>
    Subtype.ext ((L.isRay _).layer_eq j.2)

/-- **The pairing modulo `π ^ n` is bounded by the reductions modulo `π`**:
`⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫ ≤ ⟪ȳ, x̄⟫`. Hats are reductions modulo `π ^ n`, and bars are reductions modulo
`π`, over any ring that acts on `o / π o`. The filtration `Ξ ∔ x̂` (`reesFiltration`) adds the
jumps of `x̂` to those of the adic filtration `Ξ`. The limit `n → ∞` is
`pairing_le_inner_reduction`. -/
theorem inner_reesFiltration_sub_le : letI y' := y.map (L.reduction n).subspaceHom
    ⟪y', L.reesFiltration x n⟫ - ⟪y', Ξ⟫ ≤ ⟪red y, red x⟫ := by
  -- Pass to the graded module, which can only raise inner products. There the bound is an
  -- equality: on the summand of order `j` the filtration `Ξ` is the constant `j - n`, and adding
  -- it translates.
  let f := (L.reduction n).subspaceHom (ι := ι)
  have contracts := isNormPreservingContraction_map (graded O ι ℓ n)
  have graded_inner (v w) := calc ⟪gr (map f v), gr Ξ ∔ gr (map f w)⟫
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, ⟪red v, const (j - n) ∔ red w⟫ := by
        rw [L.map_graded v n above, L.map_graded w n above, map_graded_adicFiltration,
          ← rescale_coneAdd, ← Filtration.pi_coneAdd, inner_rescale, Filtration.inner_pi]
    _ = (n : ℝ)⁻¹ * ∑ j : Fin n, (⟪red v, red w⟫ + (j - n) * v.mean) := by
        simp only [coneAdd_comm (const _), coneAdd_const, inner_shift, mean_map]
    _ = ⟪red v, red w⟫ + ⟪v.map f, Ξ⟫ := by
        simp [f, inner_map_adicFiltration, meanAdicJump, Finset.sum_add_distrib, ← Finset.sum_mul,
          mul_add, mul_assoc]
  -- The case `w = 0`: the product of `Ξ` with `x̂` is preserved, and hence their sum.
  have preserved : ⟪gr Ξ, gr (x.map f)⟫ ≤ ⟪Ξ, x.map f⟫ := by
    simpa [RealFiltration.map_zero, coneAdd_zero, inner_comm] using (graded_inner x 0).le
  refine sub_le_iff_le_add.2 <| calc ⟪y.map f, Ξ ∔ x.map f⟫
    _ ≤ ⟪gr (y.map f), gr (Ξ ∔ x.map f)⟫ := contracts.inner_le_inner_map ..
    _ = ⟪red y, red x⟫ + ⟪y.map f, Ξ⟫ := by
        rw [contracts.map_coneAdd_of_inner_le preserved, graded_inner]

end Level

/-! ### The limit -/

/-- **The pairing at a place** of two filtrations `y`, `x` by subspaces: `b (y, x)` is the limit of
`⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫` as `n → ∞`. Here hats are reductions modulo `π ^ n`, `Ξ` is the adic
filtration, and `Ξ ∔ x̂` records the Rees lattice `E` of `x`. The terms are bounded by `‖x‖ ‖y‖`, so
a limit along an ultrafilter exists. The pairing has the factor `ν = 1`: it counts lengths.

In the model, let `x` have integer jumps in `[0, r]` and `y = 1_S`. The term is the sum over `c ≥ 1`
of `1 / n` times the difference of the lengths of the parts of `Ŝ` in the steps `c - n` of `Ξ ∔ x̂`
and of `Ξ`. For `r ≤ c ≤ n` this difference is the length of `(S ∩ π ^ c E) / (S ∩ π ^ c o ^ ι)`,
which does not depend on `c`, and the other `c` contribute `O(1 / n)`. So
`b (1_S, x) = val (S ∩ E) - val (S ∩ o ^ ι)`; for example `b (1_S, 1_T) = dim (S̄ ∩ T̄)`. -/
noncomputable def pairing : FiltrationPairing (M.Sub ι) 1 :=
  .ofTower (L.reduction · |>.subspaceHom) (P.adicFiltration O ι ·)

variable {x}

/-- **The pairing is bounded by the reductions.** One has `b (y, x) ≤ ⟪ȳ, x̄⟫` for the reductions
modulo `π`, over any ring `k` that acts on `o / π o` through a map `ℓ` such that `σ a` acts like
`a ∈ O` (`above`). With `⟪y, x⟫ ≤ b (y, x)` this confines the pairing between two inner products. -/
theorem pairing_le_inner_reduction {k : Type} [CommRing k] {σ : O →+* k} {ℓ : k →+* _}
    (above : ℓ.comp σ = _)
    (y x : RealFiltration (M.Sub ι)) : letI r := (L.reductionAlong 1 above).subspaceHom
    L.pairing.pair y x ≤ ⟪y.map r, x.map r⟫ :=
  le_of_tendsto' (tendsto_ofTower ..) fun _ => L.inner_reesFiltration_sub_le y x _ above

/-- The pairing at a place of two filtrations `y`, `x` of the space itself (`ι = Unit`) does not
change when both are moved by a map `φ` on subspaces, if the integral structure `L` turns `φ` into a
symmetry `g` of the place module: `lat (φ S) n = g (lat S n)`. -/
theorem pairing_action {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) (y x : M.Filtration) :
    L.pairing.pair (y.map φ.subspaceHom) (x.map φ.subspaceHom) = L.pairing.pair y x := by
  -- The terms `⟪ŷ, Ξ ∔ x̂⟫ - ⟪ŷ, Ξ⟫` of the two limits agree: modulo `π ^ n`, `g` acts by a map
  -- `f` that preserves sums, inner products and `Ξ`.
  refine tendsto_nhds_unique ((tendsto_ofTower ..).congr fun n => ?_) (tendsto_ofTower ..)
  let ψ : (P.adicQuotient O n).Hom (P.adicQuotient O n) := P.quotientAction _ g
  let f := ψ.subspaceHom (ι := Unit)
  have fixed : (P.adicFiltration O Unit n).map f = P.adicFiltration O Unit n :=
    -- The steps are balls.
    RealFiltration.ext fun _ => Subtype.ext (app_ball ..)
  have commutes : (L.reduction n).IsEquivariant φ ψ :=
    isEquivariant_reductionAlong n rfl equivariant
  have embeds := isConeEmbedding_map f ψ.app_inf
  simp only [f, Reduction.map_action _ commutes, ← embeds.map_inner (y.map _), embeds.map_coneAdd,
    fixed]

/-! ### Matrices that map one Rees lattice into another

A filtration `x` of `W` has a Rees lattice `E` in `W`, and so the lattice `E ^ ι` in each `W ^ ι`.
The matrices that map one such lattice into another form a module (`reesHom`). Membership in it is
the hypothesis of `pair_indicator_add_index_le`, and so of the slope inequality of step 4. For
example a scalar of order one maps `E` into `π E`, the Rees lattice of `x - 1`
(`smul_mem_reesHom`). -/

/-- The matrices `t` over `O` with `t (S ∩ E ^ ι) ≤ F ^ κ`, where `S` is a subspace of `W ^ ι`,
`E = ∑_k π ^ (-k) (x_k ∩ o)` is the Rees lattice of the filtration `x` of `W` and `F` is that of
`z`. Modulo `π ^ n` the lattices `E ^ ι` and `F ^ κ` are recorded by their Rees
filtrations (`reesFiltration`). So this asks, for all `n ≥ 1` and on the reduction of `S`, that `t`
map each step of the first filtration into the same step of the second. For example every matrix
does so if `x = z` (`mem_reesHom_self`). In the model this condition implies the inclusion, and for
`S = W ^ ι` and integer jumps it is equivalent to it. For other `S` it can be stronger, as small `n`
count too. -/
noncomputable def reesHom (S : M.Sub ι) (x z : M.Filtration) : Submodule O (Matrix κ ι O) :=
  ⨅ (n : ℕ+) (a : ℝ), ((L.reduction n).app S ⊓ (L.reesFiltration (x.pow ι) n).step a).hom
    ((L.reesFiltration (z.pow κ) n).step a)

section ReesHom

variable {t : Matrix κ ι O} {S : M.Sub ι} {x z : M.Filtration}

/-- The condition on vectors: if `v` lies in the reduction of `S` and in the step `a` for `x`, then
`t v` lies in the step `a` for `z`. -/
theorem mem_reesHom : t ∈ L.reesHom S x z ↔ ∀ (n : ℕ+) a, ∀ v ∈ (L.reduction n).app S,
    v ∈ (L.reesFiltration (x.pow ι) n).step a →
      t.onTuples v ∈ (L.reesFiltration (z.pow κ) n).step a := by
  simp [reesHom, Sub.mem_hom]

/-- Every matrix over `O` maps `E ^ ι` into `E ^ κ`, for the Rees lattice `E` of a filtration. -/
theorem mem_reesHom_self : t ∈ L.reesHom S x x := L.mem_reesHom.2 fun n a v _ => by
  have power (ι) [Fintype ι] : L.reesFiltration (x.pow ι) n =
      Filtration.pow (L.reesFiltration x n) ι := by
    rw [reesFiltration, adicFiltration_eq_pow, Reduction.map_pow, ← Filtration.pi_coneAdd]
    rfl
  -- The steps are powers `U ^ ι`, `U ^ κ` of one submodule, which every matrix respects.
  rw [power, power]
  exact Sub.mem_hom.1 (Sub.mem_pow_hom_pow ..) v

/-- Let `E`, `F` be Rees lattices, and let the matrix `i` have a left inverse `g` over `O`, so that
`i S ∩ E ^ μ = i (S ∩ E ^ ι)`. If `r i` maps `S ∩ E ^ ι` into `F ^ κ`, then `r` maps `i S ∩ E ^ μ`
into `F ^ κ`. -/
theorem mem_reesHom_map_of_mul_eq_one {μ : Type} [Fintype μ] [DecidableEq ι] {r : Matrix κ μ O}
    {i : Matrix μ ι O} {g : Matrix ι μ O} (inverse : g * i = 1) (maps : r * i ∈ L.reesHom S x z) :
    r ∈ L.reesHom (S.map (i.mapAlgebraMap K)) x z := L.mem_reesHom.2 fun n a v hv depth => by
  -- A matrix `u` maps `i S` onto `u i S`, so it takes `v` into the reduction of `u i S`.
  have reduces {ρ} [Fintype ρ] (u : Matrix ρ μ O) :
      u.onTuples v ∈ (L.reduction n).app (S.map ((u * i).mapAlgebraMap K)) := by
    simpa [← Sub.map_map] using! (L.reduction n).map_app_le u _ (Sub.mem_map.2 ⟨v, hv, rfl⟩)
  -- For `u = g` this is the reduction of `S`, and for `u = r - r i g` it is zero, as `u i = 0`.
  have back : g.onTuples v ∈ (L.reduction n).app S := by simpa [inverse] using reduces g
  have same : r.onTuples v = (r * i * g).onTuples v := by
    simpa [Matrix.sub_mul, Matrix.mul_assoc, inverse, sub_eq_zero] using reduces (r - r * i * g)
  rw [same, Matrix.onTuples_mul]
  exact L.mem_reesHom.1 maps n a _ back (L.mem_reesHom.1 L.mem_reesHom_self n a v hv depth)

/-- A scalar factor `a` that kills `o / π ^ e o` makes the values divisible by `π ^ e`. Let `E`, `F`
be the Rees lattices of `x`, `z` and let `t (S ∩ E ^ ι) ≤ F ^ κ`. Then `a t` has its values in
`π ^ e F`, the Rees lattice of `z - e`. -/
theorem smul_mem_reesHom (maps : t ∈ L.reesHom S x z) {a : O} {e : ℕ}
    (mem : algebraMap O R a ∈ (P.ballInterval e).annihilator) :
    a • t ∈ L.reesHom S x (z.shift (-e)) := L.mem_reesHom.2 fun n c v hv depth => by
  -- The scalar raises the adic filtration `Ξ` by `e` and keeps the steps of the reduction `w` of
  -- `z ^ κ`. So it maps the steps of `Ξ ∔ w` into those of `(Ξ - e) ∔ w = (Ξ ∔ w) - e`.
  classical
  let Ξ := P.adicFiltration O κ n
  let w := (z.pow κ).map (L.reduction n).subspaceHom
  have raises (b : ℝ) : (Ξ.step b).map (a • 1) ≤ (Ξ.shift (-e)).step b := by
    simpa [step_shift] using map_step_adicFiltration_le n mem b
  have keeps (b : ℝ) : (w.step b).map (a • 1) ≤ w.step b :=
    Sub.map_le_iff_mem_hom.2 (Submodule.smul_mem _ a ((P.adicQuotient O n).one_mem _))
  have scalar : ((Ξ ∔ w).step c).map (a • 1) ≤ (Ξ.shift (-e) ∔ w).step c :=
    map_step_coneAdd_le (fun _ _ => (Sub.gc_map_comap _).l_sup) raises keeps c
  rw [Filtration.shift_pow, reesFiltration_shift, reesFiltration, ← shift_coneAdd]
  exact scalar (Sub.mem_map.2 ⟨_, L.mem_reesHom.1 maps n c v hv depth, by simp⟩)

/-- Let `x` be a filtration of `W` and `α, e ≥ 0`, `c` real; `α x` is `x` with its jumps multiplied
by `α`, and `E` is its Rees lattice. A row `t` over `O` that maps `S` into the step at `c` of `e x`
maps `S ∩ E ^ ι` into the Rees lattice `F` of `(α + e) x` with all jumps lowered by `c`, in the
sense of `reesHom`. For an integer `c`, `F` plays `π ^ c` times the Rees lattice of `(α + e) x`. -/
theorem mem_reesHom_of_map_le {t : Matrix Unit ι O} {α e : ℝ≥0} {c : ℝ}
    (le : S.map (t.mapAlgebraMap K) ≤ (e • x).step c) :
    t ∈ L.reesHom S (α • x) (((α + e) • x).shift (-c)) :=
    L.mem_reesHom.2 fun n a v hv depth => by
  -- Modulo `π ^ n` let `Ξ` record `E`, and let `w` be the reduction of `e x`. The values lie in a
  -- step of each. Jumps add in `Ξ ∔ w`, which records the lattice of `(α + e) x`.
  let Ξ := L.reesFiltration (α • x) n
  let w := (e • x).map (L.reduction n).subspaceHom
  have reduced : t.onTuples v ∈ w.step c :=
    Sub.mem_hom.1 ((L.reduction n).isLax.mem_hom t (Sub.map_le_iff_mem_hom.1 le)) v hv
  have keeps : t.onTuples v ∈ Ξ.step a := by
    simpa only [Filtration.pow_unit] using
      L.mem_reesHom.1 (L.mem_reesHom_self (t := t)) n a v hv depth
  have target : L.reesFiltration ((α + e) • x) n = Ξ ∔ w := by
    simp [Ξ, w, reesFiltration, RealFiltration.map_smul, coneAdd_smul_coneAdd_smul]
  rw [Filtration.pow_unit, reesFiltration_shift, target, step_shift, sub_neg_eq_add]
  exact step_inf_step_le_step_coneAdd Ξ w a c (Sub.mem_inf.2 ⟨keeps, reduced⟩)

end ReesHom

/-! ### Degree change plus index

This section proves `pair_indicator_add_index_le`; `p` and `q` are matrices. Call `⟪1_X, w⟫` the
*total weight* of a submodule `X` for a filtration `w`. Modulo `π ^ n` the total weights for a Rees
lattice are supermodular (`inner_indicator_supermodular`). For the image `p Â` of a reduction it is
the degree change of `S = p A`, plus the index of `p` on `A`, plus `-(n + 1) / 2 * dim S`, up to
`o(1)` (`tendsto_pair_indicator_add_index`). In the inequality the dimensions cancel. -/

section Index

/-! The local notation `I[p, A, n]` is `p Â`, the image under the matrix `p` of the reduction of `A`
modulo `π ^ n`, and `w[X, n]` is the total weight of `X` for the adic filtration `Ξ`. In the
comments `c = -(n + 1) / 2` is the mean of the jumps of `Ξ` (`meanAdicJump`). -/

local notation "I[" p ", " A ", " n "]" => Sub.map p (Reduction.app (reduction L n) A)
local notation "w[" X ", " n "]" => ⟪RealFiltration.indicator X, adicFiltration O _ P n⟫

section Image

variable {p : Matrix κ ι O} {A : M.Sub ι} (bounded : L.HasFiniteIndex p A)
include bounded

local notation "S" => Sub.map (Matrix.mapAlgebraMap K p) A

/-- **The index as a limit of total weights.** Let the index of `p` on `A` (`index`, the length of
the integral points of `S = p A` modulo the images of those of `A`) be finite. The total weight of
`p Â` for the adic filtration exceeds `c dim S`, that of `Ŝ`, and the difference tends to the
index, along the ultrafilter. -/
theorem tendsto_index : Tendsto (fun n : ℕ+ => w[I[p, A, n], n] - meanAdicJump n * dim S)
    (hyperfilter ℕ+) (𝓝 (L.index p A)) := by
  -- The number is the mean of the indices `i k` modulo `π ^ (k + 1)`, `k < n`, which increase to
  -- the index. So it is a Cesàro mean, with the same limit.
  let i (k) := L.truncatedIndex p A (k + 1)
  have limit : Tendsto i atTop (𝓝 (L.index p A)) :=
    (tendsto_atTop_ciSup (L.truncatedIndex_mono p A) bounded).comp (tendsto_add_atTop_nat 1)
  refine (limit.cesaro.comp PNat.tendsto_hyperfilter_atTop).congr fun n => ?_
  rw [inner_indicator_map_reduction, add_sub_cancel_left, Function.comp, ← Finset.sum_range_reflect]
  exact congrArg _ (Finset.sum_congr rfl fun k mem => congrArg (L.truncatedIndex p A) (by grind))

/-- The image `p Â` is within `index / n` of the reduction of `S = p A`, if the index is finite. -/
theorem mul_dist_le_index (n : ℕ+) : n * dist ((L.reduction n).app S) I[p, A, n] ≤ L.index p A :=
  (L.mul_dist_map_eq_truncatedIndex (σ := .id O) n rfl p A).trans_le (le_ciSup bounded _)

/-- **Degree change plus index as a limit.** Let the index of `p` on `A` be finite, and let `Â` be
the reduction of `A` modulo `π ^ n`. Let `Ξ` be the adic filtration and `E = Ξ ∔ x̂`. Then, along
the ultrafilter `hyperfilter ℕ+`, `⟪1_(p Â), E⟫ - c dim S` tends to the degree change of `S = p A`
plus the index. -/
theorem tendsto_pair_indicator_add_index (x) :
    Tendsto
      (fun n : ℕ+ => ⟪indicator I[p, A, n], L.reesFiltration x n⟫ - meanAdicJump n * dim S)
      (hyperfilter ℕ+) (𝓝 (L.pairing.pair (indicator S) x + L.index p A)) := by
  -- Take off and add the total weight of `p Â` for `Ξ`.
  refine .congr (fun n => sub_add_sub_cancel _ w[I[p, A, n], n] _) ?_
  exact (tendsto_ofTower_indicator x _ (L.mul_dist_le_index bounded)).add
    (L.tendsto_index bounded)

end Image

/-- **Degree change plus index is supermodular.** Let `E` be the Rees lattice of a filtration `x` of
`W`, taken in each coordinate. For a subspace presented as an image `S = p A`, let `j p A x` be the
degree change of `S` for `E` plus the index of `p` on `A`; in the model this is the length of
`S ∩ E` relative to `p (lat A)`. Let `T = q B`, and let `t` map `S ∩ E` into the Rees lattice of
`z`, in the sense of `reesHom`.
Then `j S + j T ≤ j (S ∩ t⁻¹ T) + j (t S + T)`, for `x` in the source of `t` and `z` in its
target, if the four indices are finite. The last two subspaces are presented as `t S + T = r D` and
`S ∩ t⁻¹ T = (p, 0) Z`, where `r = (t p, q)`, `D = A ⊕ B` and `Z = D ∩ ker r`.

For `p = q = t = 1` and `z = x`, with `χ` the degree change, it reads
`χ S + χ T ≤ χ (S ∩ T) + χ (S + T) + i`, where `i` is the length of `lat (S + T) / (lat S + lat T)`.
The index is needed: for distinct lines `S`, `T` of a plane that agree modulo `π`, and `x = 1_S`,
this is `1 + 1 ≤ 0 + 1 + i`. Step 4 computes an analogue of the Arakelov degree of a subspace from
a presentation, and this is the term of one prime in its slope inequality
(`Model.Adelic.Degree.SlopeInequality`). -/
theorem pair_indicator_add_index_le {μ ν : Type} [Fintype μ] [Fintype ν] {p : Matrix ι μ O} {A}
    {q : Matrix κ ν O} {B} {t : Matrix κ ι O} {x z : M.Filtration} :
    let j {ι μ : Type} [Fintype ι] [Fintype μ] (p : Matrix ι μ O) (A : M.Sub μ)
        (x : M.Filtration) :=
      L.pairing.pair (indicator (A.map (p.mapAlgebraMap K))) (x.pow ι) + L.index p A
    let r := (t * p).fromCols q
    let D := A.directSum B
    let Z := D.infKer (r.mapAlgebraMap K)
    t ∈ L.reesHom (A.map (p.mapAlgebraMap K)) x z → L.HasFiniteIndex p A → L.HasFiniteIndex q B →
      L.HasFiniteIndex (p.fromCols 0) Z → L.HasFiniteIndex r D →
    j p A x + j q B z ≤ j (p.fromCols 0) Z x + j r D z := by
  -- Modulo `π ^ n` let `X`, `Y` be the images of the reductions of `A`, `B`. That of `D` is
  -- `t X + Y`, and `X ∩ t⁻¹ Y` is the image `C` of the solutions `N` of `r x = 0`.
  intro j r D Z maps hA hB hZ hD
  set u := p.fromCols (0 : Matrix ι ν O) with u_eq
  let N (n : ℕ+) := ((L.reduction n).app D).infKer r
  let C (n : ℕ+) := (N n).map u
  let E (n : ℕ+) := L.reesFiltration (x.pow ι) n
  let F (n : ℕ+) := L.reesFiltration (z.pow κ) n
  have supermodular (n : ℕ+) : ⟪indicator I[p, A, n], E n⟫ + ⟪indicator I[q, B, n], F n⟫ ≤
      ⟪indicator (C n), E n⟫ + ⟪indicator I[r, D, n], F n⟫ := by
    have sum : (L.reduction n).app D = ((L.reduction n).app A).directSum ((L.reduction n).app B) :=
      (L.reduction n).isLax.map_directSum A B
    have meet : C n = I[p, A, n].infComap t I[q, B, n] := by
      simp only [C, N, sum, r, u_eq, Sub.map_infKer_directSum]
    have join : I[r, D, n] = I[p, A, n].mapSup t I[q, B, n] := by
      simp only [sum, r, Sub.map_directSum_mul_fromCols]
    -- The image `X` lies in the reduction of `p A`, on which `t` maps steps of `E` into steps of
    -- `F`.
    have inside : I[p, A, n] ≤ (L.reduction n).app (A.map (p.mapAlgebraMap K)) :=
      (L.reduction n).map_app_le p A
    simp only [reesHom, Submodule.mem_iInf] at maps
    have steps (a) : t ∈ (I[p, A, n] ⊓ (E n).step a).hom ((F n).step a) :=
      Sub.hom_mono (inf_le_inf_right _ inside) le_rfl (maps n a)
    rw [meet, join]
    exact inner_indicator_supermodular steps _
  -- The solutions `N` contain the reduction of `Z`, so `C` has the smaller total weight.
  have antitone (n : ℕ+) : w[C n, n] ≤ w[I[u, Z, n], n] :=
    antitone_inner_indicator_adicFiltration (Sub.map_mono u ((L.reduction n).app_infKer_le r D))
  -- By rank–nullity they exceed it by what the image `r D̂` lacks in the reduction of `r D`.
  have excess (n : ℕ+) := calc n * dist I[u, Z, n] (C n)
    _ ≤ n * dist ((L.reduction n).app Z) (N n) := by grw [RankModule.dist_map_le]
    _ = n * dist ((L.reduction n).app (D.map (r.mapAlgebraMap K))) I[r, D, n] :=
        congrArg _ <| by
          simpa only [Reduction.app_bot] using! (L.reduction n).dist_app_infComap D r ⊥
    _ ≤ L.index r D := L.mul_dist_le_index hD n
  -- So the `C n` are within `O(1 / n)` of the reductions of `U = u Z`, and give its degree change.
  let U := Z.map (u.mapAlgebraMap K)
  have near (n : ℕ+) : n * dist ((L.reduction n).app U) (C n) ≤ L.index u Z + L.index r D := by
    grw [dist_triangle _ I[u, Z, n], mul_add, L.mul_dist_le_index hZ n, excess n]
  have cut : Tendsto (fun n => ⟪indicator (C n), E n⟫ - w[C n, n]) (hyperfilter ℕ+)
      (𝓝 (L.pairing.pair (indicator U) (x.pow ι))) := tendsto_ofTower_indicator _ _ near
  -- The dimension formula for `S = p A` and `T = q B`, with `U = S ∩ t⁻¹ T` and
  -- `V = r D = t S + T`.
  let S := A.map (p.mapAlgebraMap K)
  let T := B.map (q.mapAlgebraMap K)
  let V := D.map (r.mapAlgebraMap K)
  have meet : U = S.infComap (t.mapAlgebraMap K) T := by
    simp [S, T, U, Z, D, r, u_eq, Matrix.fromCols_map, Sub.map_infKer_directSum]
  have join : V = S.mapSup (t.mapAlgebraMap K) T := by
    simp [S, T, V, D, r, Matrix.fromCols_map, Sub.map_directSum_mul_fromCols]
  have rank : dim V + dim U = dim S + dim T := by rw [meet, join, val_mapSup_add_val_infComap]
  -- Both sides are limits. Compare the `n`-th terms, in which the dimensions cancel.
  have left : Tendsto (fun n : ℕ+ => (⟪indicator I[p, A, n], E n⟫ - meanAdicJump n * dim S) +
      (⟪indicator I[q, B, n], F n⟫ - meanAdicJump n * dim T))
      (hyperfilter ℕ+) (𝓝 (j p A x + j q B z)) :=
    (L.tendsto_pair_indicator_add_index hA _).add (L.tendsto_pair_indicator_add_index hB _)
  have right : Tendsto (fun n : ℕ+ =>
      (⟪indicator (C n), E n⟫ - w[C n, n] + (w[I[u, Z, n], n] - meanAdicJump n * dim U)) +
      (⟪indicator I[r, D, n], F n⟫ - meanAdicJump n * dim V))
      (hyperfilter ℕ+) (𝓝 (j u Z x + j r D z)) :=
    (cut.add (L.tendsto_index hZ)).add (L.tendsto_pair_indicator_add_index hD _)
  refine le_of_tendsto_of_tendsto' left right fun n => ?_
  linear_combination supermodular n + antitone n + meanAdicJump n * rank

end Index

end PlaceModule.IntegralStructure

