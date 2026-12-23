import New.Model.Adelic.Lattices.StepLattice

/-!
# Hadamard's bound for products of steps

This file proves the one inequality from which the degree of the step *Adelic model* (step 4) is
built. By Hadamard's inequality and the product formula, an invertible integral matrix `v` over a
number field `K` has `∑ w_𝔭 ord_𝔭 (det v) ≤ ∑ log |vⱼ|`, where `w_𝔭 = log N𝔭 / [K : ℚ]` and `|vⱼ|`
sums the houses in row `j`; the left side is the index of `v` on the whole space. The analogue is
for the Gaussian model `W` with its lattices `lat S` at the primes (`Lattices.StepLattice`).

Main result (`LocalLogVolumeFamily.hadamardBound`): take `k` steps and cut their product `Z₀` by
integral equations in turn, `Zᵢ = Zᵢ₋₁ ∩ ker pᵢ`. The size of `p` is `∑ log (|pⱼ| + 1)`, and the
index of `pᵢ` is the sum of `w_𝔭` times the length of `lat (pᵢ Zᵢ₋₁) / pᵢ (lat Zᵢ₋₁)`. Then
`∑ (index of pᵢ - size of pᵢ) ≤ k log 2`, also if coordinates are dropped on the way (`Builds`).
In the words of `Builds`, zero is not built from zero at a negative price.

Idea: attach to a subspace `A` numbers, its *Hadamard constants*, that are `≥ 0` and that equations
and selections raise by at most their price; the steps are all taken at the start.
A system of congruences `v x ≡ 0` imposes some number of conditions on
the lattices of `A` for the trivial valuation of `K`, and another number on those at `𝔭`. The
differences, summed with the weights `w_𝔭`, are the *count defect* (`countDefect`), and `y` is a
Hadamard constant if the defect never exceeds `y` plus the size of `v`. Step 3 gives `k log 2` for
`Z₀`. Congruences on `A ∩ ker p` are congruences on `A`, with `p` read modulo a higher power of `π`;
then the primes lose the index of `p`, while the trivial valuation loses nothing. `Adelic.Main` uses
the result.
-/

open NumberField IsDedekindDomain ValuedModule RankModule Discrete Gaussian PlaceModule Matrix
  Finset GlobalLattices MetricLattice

noncomputable section

namespace Gaussian.LocalLogVolumeFamily

open ConvexLogVolume GaussianModel.Definable

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι] (h : LocalLogVolumeFamily K)

/-! ### The trivial valuation -/

/-- The lattices `lat S n` for the trivial valuation of `K`. A subspace `S` of the model is by
construction a ray (`IsRay`): a sequence of lattices in the place module of the log volume `J` of
`h` over `K`, with base lattice `o` and uniformiser `π`. Take `lat S n` to be its `n`-th member
(the inclusion `toRays`). It imitates `S ⊗ K⟦π⟧ + π ^ n o ^ ι` for `o = K⟦π⟧`. -/
def trivialLattices : h.placeModule.IntegralStructure (𝓞 K) h.model.M where
  __ := h.toRays
  isLax := ⟨fun t _ _ => h.toRays.isLax.mem_hom (t.mapAlgebraMap K)⟩

/-- For the trivial valuation the ray of a product of steps of the model is the product of the steps
of `J` with the same labels. -/
theorem trivialLattices_app_box (a : ι → Label) :
    h.trivialLattices.app (.box fun i => h.stepInClosure (a i)) = .box fun i => h.step (a i) :=
  h.trivialLattices.isLax.map_box _

/-- **For the trivial valuation no index is lost**: the index modulo `π ^ n` of an integral matrix
`p` on a definable subspace `A` is at most `0`. -/
theorem truncatedIndex_trivialLattices_le (A : h.model.Definable) (p : Matrix ι A.ι (𝓞 K)) (n) :
    h.trivialLattices.truncatedIndex p A.sub n ≤ 0 := by
  -- Write `A = out (V ∩ ker eqn)` for a product `V` of steps and integral matrices. The index of
  -- `p` on `A` is at most that of `v = (eqn, p out)` on `V`, which vanishes.
  obtain ⟨w, defines⟩ : ∃ w : PPFormula (𝓞 K) Label A.ι,
      w.eval (algebraMap _ K) h.stepInClosure = A.sub :=
    PPFormula.exists_eval_eq (h.model.steps_union_bot_top.trans h.steps_model).le A.mem
  set L := h.trivialLattices
  let V : h.model.M.Sub _ := .box (h.stepInClosure <| w.label ·)
  let v := w.eqn.fromRows (p * w.out)
  -- On `V` counts are multiples of dimensions, as `J` is homogeneous.
  have count : (L.lattice V n).conditions (v.mapAlgebraMap K) (ball _ n _) =
      n * dim (V.map (v.mapAlgebraMap K)) := by
    rw [IntegralStructure.lattice, trivialLattices_app_box, h.conditions_eq_mul]
    exact congrArg _ (h.dim_span_step ..).symm
  calc
    _ ≤ L.truncatedIndex (p * w.out) (V.infKer (w.eqn.mapAlgebraMap K)) n :=
        defines ▸ L.truncatedIndex_map_le ..
    _ ≤ L.truncatedIndex v V n := L.truncatedIndex_infKer_le ..
    -- The count is `n dim (v V)` less the index (`conditions_lattice`), so the index vanishes.
    _ = 0 := by linarith [L.conditions_lattice v V n]

/-! ### Hadamard constants -/

variable (L : GlobalLattices h.model)

-- The count defect on the lattices `lat A n` of `A`, at the primes of `s`.
local notation "δ[" s ", " A ", " n "]" =>
  countDefect h s (IntegralStructure.lattice (trivialLattices h) (sub A) n) fun 𝔭 =>
    IntegralStructure.lattice (LocalLattices.toIntegralStructure (L 𝔭)) (sub A) n

/-- A number `y` is a *Hadamard constant* of the definable subspace `A`, for the lattices `L` at the
primes, if the count defect (`countDefect`) of any congruences `vⱼ x ≡ 0` modulo `π ^ dⱼ` on the
lattices `lat A n`, `n ≥ dⱼ`, is at most `y + ∑ log (|vⱼ| + 1)` for all large finite sets `s` of
primes. Example: for the line through a primitive vector `(a, b)` in `ℚ ^ 2` a row `v` with
`v (a, b) ≠ 0` has the defect at most `log |v (a, b)|`, and `log max (|a|, |b|)` is a Hadamard
constant. -/
def IsHadamardConst (A : h.model.Definable) (y : ℝ) : Prop :=
  ∀ ⦃ρ : Type⦄ [Fintype ρ] (v : Matrix ρ A.ι (𝓞 K)) (n : ℕ) (d : ρ → ℕ), (∀ j, d j ≤ n) →
    ∀ᶠ s in .atTop, δ[s, A, n] v d ≤ y + v.hadamardSize

/-- A product of `k` steps has the Hadamard constant `k log 2`. -/
theorem isHadamardConst_box (U : ι → h.model.steps) :
    h.IsHadamardConst h.localLattices (box U) (Fintype.card ι * Real.log 2) := by
  -- Let `a i` be the label of `U i`. The rays of the product, over `K` and at the primes, are the
  -- products of the steps with these labels, whose defect `abs_countDefect_le` bounds.
  intro _ _ v n d le
  choose a ha using fun i => h.steps_model.le (U i).2
  have over_K : h.trivialLattices.app (box U).sub = .box fun i => h.step (a i) := by
    simpa only [← ha] using h.trivialLattices_app_box a
  have at_prime (𝔭) : (h.localLattices 𝔭).app (box U).sub =
      .box fun i => (h.Δ 𝔭).step (a i) :=
    ((Reduction.isLax _).map_box _).trans (by simp only [← ha, localLattices_step])
  filter_upwards with s
  simpa only [IntegralStructure.lattice, over_K, at_prime] using!
    le_of_abs_le (h.abs_countDefect_le s v a le)

namespace IsHadamardConst

variable {h L} {A B : h.model.Definable} {y : ℝ} (bound : h.IsHadamardConst L A y)
include bound

/-- A Hadamard constant is not negative: impose nothing. -/
theorem nonneg : 0 ≤ y := by
  obtain ⟨s, le⟩ := (bound (0 : Matrix Empty A.ι _) 0 0 nofun).exists
  simpa [countDefect, Sub.conditions_eq, hadamardSize] using le

/-- Selecting coordinates keeps a Hadamard constant: if `y` is one for `A` and `B` is the image of
`A` under `x ↦ x ∘ f`, then `y` is one for `B`. The map `f` may omit or repeat coordinates. -/
theorem map (f : B.ι → A.ι) (eq : B.sub = A.sub.map (selectionMatrix K f)) :
    h.IsHadamardConst L B y := fun _ _ v n d le => by
  -- Read the congruences on `A`, through the matrix `w` of `f`.
  let w := selectionMatrix (𝓞 K) f
  rw [← selectionMatrix_map (algebraMap (𝓞 K) K)] at eq
  filter_upwards [bound (v * w) n d le] with s bound
  calc δ[s, B, n] v d
    _ ≤ δ[s, A, n] (v * w) d := by
        -- The count of `v` on `B = w A` less that of `v w` on `A` lies between `0` and the index of
        -- `w`. So it is at most `0` over `K`, where the index vanishes, and at least `0` at `𝔭`.
        rw [eq]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        obtain ⟨-, le_index⟩ :=
          h.trivialLattices.conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        obtain ⟨nonneg, -⟩ := (L 𝔭).conditions_map_sub_mem_Icc w A.sub (ball_le_box le) v
        linarith [h.truncatedIndex_trivialLattices_le A w n]
    _ ≤ y + (v * w).hadamardSize := bound
    _ ≤ y + v.hadamardSize := by grw [hadamardSize_mul_selectionMatrix_le]

/-- **Equations raise a Hadamard constant by at most their size less their index.** If `A` has the
constant `y`, then `A ∩ ker p` has `∑ log (|pⱼ| + 1) - (index of p on A) + y`, the index taken
modulo `π ^ k` at the primes of the finite set `s`. -/
theorem infKer (p : Matrix ι A.ι (𝓞 K)) (s k) : h.IsHadamardConst L (A.infKer p)
    (p.hadamardSize - L.index s k p A.sub + y) := fun _ _ v n d le => by
  -- On `A` impose the congruences for `v` and `p x ≡ 0` modulo `π ^ (n + k)`; `w` has all rows.
  let w := p.fromRows v
  let d' : ι ⊕ _ → ℕ := Sum.elim (fun _ => n + k) d
  have le' : ∀ j, d' j ≤ n + k := by simpa [d'] using fun j => le_add_right (le j)
  filter_upwards [bound w (n + k) d' le', Filter.eventually_ge_atTop s]
    with s' bound subset
  calc δ[s', A.infKer p, n] v d
    _ ≤ δ[s', A, n + k] w d' - L.index s' k p A.sub := by
        -- All three terms are sums over `𝔭 ∈ s'` with the weights `w_𝔭`: compare prime by prime.
        simp only [countDefect, index, ← sum_sub_distrib, ← mul_sub]
        refine sum_le_sum fun 𝔭 _ => mul_le_mul_of_nonneg_left ?_ 𝔭.normalizedLogNorm_pos.le
        -- One expects `(n + k) dim (p A)` conditions from `p`, then those of `v` on the kernel.
        -- None is lost over `K`, and the index modulo `π ^ k` or more at `𝔭`. Subtract; the number
        -- `(n + k) dim (p A)` cancels.
        linarith! [(h.trivialLattices.conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).2,
          h.truncatedIndex_trivialLattices_le A p (n + k),
          ((L 𝔭).conditions_infKer_sub_mem_Icc (k := k) p A.sub le v).1]
    _ ≤ y + w.hadamardSize - L.index s k p A.sub := by grw [bound, index_mono _ subset]
    _ = p.hadamardSize - L.index s k p A.sub + y + v.hadamardSize := by
        linarith! [hadamardSize_fromRows p v]

end IsHadamardConst

attribute [local simp] Sub.ext_iff Sum.forall_fun_iff_forall_elim Sum.exists_fun_iff_exists_elim
  Sub.mem_map_selectionMatrix Sum.elim_eq_iff Sum.comp_elim Sum.elim_comp_map

/-- **A bound of Hadamard type.** Let `h` consist of a log volume `J` over `K` and log volumes
`Δ 𝔭 ≤ J` at the primes with `∑ w_𝔭 (J - Δ 𝔭) (v) ≤ ∑ log |vⱼ|` for integral `v` that are surjective
over `𝓞 K` (`LocalLogVolumeFamily`). If a chain of moves (`Builds`) in the model of `J` leads from
zero, the subspace of `W ^ ∅`, back to zero, then its price `x` is at least `0`. For a chain that
adds `k` steps and imposes the equations `pᵢ` the price is `k log 2 + ∑ (size - index of pᵢ)`, so
this says `∑ (index of pᵢ - size of pᵢ) ≤ k log 2`. Analogy with `W = ℚ`: add `W ^ k`, impose a
nonsingular `k × k` matrix `p`, of index `log |det p|`, and drop all coordinates. The price
`k log 2 + ∑ log (|pⱼ| + 1) - log |det p|` is `≥ 0` as `|det p| ≤ ∏ |pⱼ|` (Hadamard). -/
theorem hadamardBound (x) (built : Builds h.localLattices zero zero x) : 0 ≤ x := by
  -- Say `C A y` if `A ⊕ V` has the Hadamard constant `y + k log 2` for all products `V` of `k`
  -- steps.
  let C (A : h.model.Definable) (y : ℝ) := ∀ ⦃μ : Type⦄ [Fintype μ] (V : μ → h.model.steps),
    h.IsHadamardConst h.localLattices (A.directSum (box V)) (y + Fintype.card μ * Real.log 2)
  -- A move raises `y` by its price.
  have moves {A B x y} (built : Builds h.localLattices A B x) (bound : C A y) : C B (x + y) := by
    induction built generalizing y with
    | trans _ _ first second => simpa only [add_assoc] using second (first bound)
    | @box ν _ B U =>
      -- Up to the names of the coordinates `(B ⊕ U) ⊕ V = B ⊕ (U ⊕ V)`: count the new steps `U`
      -- with those of `V`.
      intro μ _ V
      have regrouped : h.IsHadamardConst h.localLattices ((B.directSum (box U)).directSum (box V))
          (y + Fintype.card (ν ⊕ μ) * Real.log 2) :=
        (bound (Sum.elim U V)).map (Equiv.sumAssoc ..)
          (by simp [Equiv.sumAssoc, ← Function.comp_assoc, and_assoc])
      simpa [add_mul, add_assoc, add_left_comm y] using regrouped
    | map f eq =>
      -- Select by `f` in the first summand, and keep all coordinates of `V`.
      intro μ _ V
      simpa only [zero_add] using (bound V).map _ (directSum_eq_map eq (box V))
    | infKer p s n =>
      -- The rows `(p 0)` cut `B ⊕ V` down to `(B ∩ ker p) ⊕ V`, at the price of `p` on `B`.
      intro μ _ V
      rw [← infKer_fromCols_zero, ← price_fromCols_zero p s n (box V), add_assoc]
      exact (bound V).infKer ..
  -- At the start `y = 0`, and at the end take no steps.
  have start : C zero 0 := fun μ _ V => by
    rw [zero_add]
    exact (h.isHadamardConst_box V).map _ (zero_directSum_eq_map _)
  simpa using (moves built start (nofun : Empty → _)).nonneg

end Gaussian.LocalLogVolumeFamily
