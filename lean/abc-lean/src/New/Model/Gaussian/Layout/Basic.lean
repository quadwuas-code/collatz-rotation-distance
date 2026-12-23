import New.Model.Gaussian.Layout.GHZRate

/-!
# Layouts and their size

This file, in step 3 (the Gaussian model), extends a functional to tensors whose legs fill a region
of the plane. The folder `Rank` draws labelled matrices in the plane and takes these sizes as their
ranks. `Gaussian.Main` has the reading order of step 3 and what it needs from step 2. Notation of
steps 1 and 2: `TensorClass K V` holds the classes of tensors with legs at points of `V`, `classOf`
is the class of weighted samples with partitions, `push g` moves legs along `g`, and `+` is the
Kronecker product, as logarithms of values add.

Let `K` be a ring with a non-archimedean absolute value (`ValuedSeminormedRing`) and `F` a
geodesic functional (`GeodesicFunctional`): a multiplicative, monotone real function of tensors over
`K` with legs at points of the plane, like a point of Strassen's asymptotic spectrum. A *layout* on
a finite set `Ω` of samples gives a partition of `Ω` at each point, trivial outside a compact set,
the *support* `L.support`. With weights `μ : Ω → K`, a finite set of points carries the tensor
whose leg at `p` is indexed by the classes at `p`; `Layout.size` is the supremum of `F` over these
(in this folder "size" has no other sense). Main results, marked in bold below: the size does not
grow if indices are dropped or identified (`size_le_of_isSimulatedBy`), it is multiplicative
(`size_prod`) and log-convex in the positions (`size_le_rpow_mul_rpow`). Let `V` be the GHZ rate
(`ghzRateOn`): the discrete partition on `S`, with `Ω` nonempty and all weights one, has size
`#Ω ^ V(S)` (`size_discreteOn`), and a sum of `m` terms has at most `m ^ V(L.support)` times the
largest size (`size_sum_le_mul_exp_rate_of_size_le`).
-/

open Finset Tensor Partitions Filter Topology TopologicalSpace Real
open Fintype (card)

noncomputable section

namespace Gaussian

/-- A layout: a partition of the samples `Ω` at every point of the plane, trivial outside a compact
set. Picture: the partition at `p` says which samples an observer at `p` can tell apart. The point
`p` *knows* a function `c` of the sample if `c` is constant on the classes at `p`, in Lean
`L.partitionAt p ≤ .ker c` (for partitions `≤` means finer). Example: an `m × n` matrix is a family
of weights on the layout on pairs `(i, j)` in which one point knows `i`, another `j`,
and the others nothing. -/
structure Layout (Ω : Type) : Type where
  /-- The support: a compact set of points of the plane (not places of a field) outside which all
  partitions are trivial. -/
  support : NonemptyCompacts Plane
  /-- The equivalence relation on the samples at a point. -/
  partitionAt : Partitions Plane Ω
  /-- Outside `support` all samples are equivalent. -/
  partitionAt_of_notMem {p : Plane} (hp : p ∉ support) (s t : Ω) : partitionAt p s t

namespace Layout

variable {Ω Θ W : Type} (L : Layout Ω) (S : NonemptyCompacts Plane)

/-! ### Constructions -/

/-- The layout with partition `Y p` at each point `p` of `S`, trivial elsewhere. -/
@[simps] def on (Y : Plane → Setoid Ω) : Layout Ω where
  support := S
  partitionAt p :=
    ⟨fun s t => p ∈ S → Y p s t, fun _ _ => (Y p).refl' _, fun h hp => (Y p).symm' (h hp),
    fun h h' hp => (Y p).trans' (h hp) (h' hp)⟩
  partitionAt_of_notMem hp _ _ := (absurd · hp)

/-- The layout that is discrete at the points of `S` and trivial elsewhere: a sample in `Ω` shared
by the points of `S`. With all weights one its tensors are unit (GHZ) tensors. -/
abbrev discreteOn (Ω : Type) : Layout Ω := on S fun _ => ⊥

/-- The pointwise common refinement of two layouts, on the union of their supports. -/
@[simps support] def commonRefinement (L L' : Layout Ω) : Layout Ω where
  support := L.support ⊔ L'.support
  partitionAt := L.partitionAt ⊓ L'.partitionAt
  partitionAt_of_notMem hp s t :=
    ⟨L.partitionAt_of_notMem (hp <| .inl ·) s t, L'.partitionAt_of_notMem (hp <| .inr ·) s t⟩

/-- The layout on `Θ` whose partitions are the pullbacks of those of `L` along `f : Θ → Ω`. -/
@[simps support] def comap (f : Θ → Ω) : Layout Θ :=
  { L with
    partitionAt p := (L.partitionAt p).comap f
    partitionAt_of_notMem hp _ _ := L.partitionAt_of_notMem hp _ _ }

/-- The layout `L` refined, at the points of `S`, by the fibres of a function `c` of the sample: the
points of `S` are *told* the value of `c`, and then know it. -/
abbrev refineByFibres (c : Ω → Θ) (S : NonemptyCompacts Plane) : Layout Ω :=
  L.commonRefinement ((discreteOn S Θ).comap c)

/-- The layout on pairs of samples with the product partition at each point. -/
abbrev prod (L' : Layout Θ) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (L'.comap Prod.snd)

/-- The layout on `n`-tuples of samples with the `n`-th power of the partition at each point. -/
@[simps support] def pow (n : ℕ) : Layout (Fin n → Ω) :=
  { L with
    partitionAt := .pi fun _ => L.partitionAt
    partitionAt_of_notMem hp _ _ _ := L.partitionAt_of_notMem hp _ _ }

section Knowledge

variable {L} {p : Plane}

@[simp] theorem partitionAt_commonRefinement {L' : Layout Ω} {s t} :
    (L.commonRefinement L').partitionAt p s t ↔ L.partitionAt p s t ∧ L'.partitionAt p s t := .rfl

@[simp] theorem partitionAt_comap {f : Θ → Ω} {s t} :
    (L.comap f).partitionAt p s t ↔ L.partitionAt p (f s) (f t) := .rfl

@[simp] theorem partitionAt_pow {n s t} :
    (L.pow n).partitionAt p s t ↔ ∀ l, L.partitionAt p (s l) (t l) := .rfl

/-- The points that are told `c` know it. -/
theorem refineByFibres_le_ker {c : Ω → Θ} {S} (hp : p ∈ S) :
    (L.refineByFibres c S).partitionAt p ≤ .ker c :=
  fun _ _ known => known.2 hp

/-- To show that two samples are equivalent at `p`, one may assume that `p` lies in the support. -/
theorem partitionAt_of_mem_imp {s t} (h : p ∈ L.support → L.partitionAt p s t) :
    L.partitionAt p s t :=
  (em _).elim h (L.partitionAt_of_notMem · s t)

end Knowledge

/-! ### The size

Notation from `Lib.AsymptoticSpectrum.Tensor`. For `κ : Partitions W Ω`, a partition of `Ω` for each
leg `w : W`, and weights `μ`, the tensor is `classOf κ μ : TensorClass K W`; `HasFiniteSupport` says
that almost all partitions are trivial. On `TensorClass` the Kronecker product is written `+`, and
`μ ⊠ ν` are its weights. `F.comap y T` is the value of `T` with the leg `w` placed at `y w`.
`abv K` is the absolute value. -/

variable {K : Type} [ValuedSeminormedRing K] [Fintype Ω] [Fintype Θ]

/-- The tensor `∑ s, μ s • ⨂ p ∈ P, (class of s at p)` that the layout and the weights `μ`
define on a finite set `P` of points. -/
abbrev tensorOn (μ : Ω → K) (P : Finset Plane) : TensorClass K Plane :=
  classOf (L.partitionAt.restrict P) μ

/-- The size of the layout with weights `μ`: the supremum, over finite sets `P` of points, of the
values of `F` on the tensors on `P`. It extends `F` to tensors whose legs fill a region. The
supremum is finite (`apply_tensorOn_le_mul_exp`). Example: `m` samples of weight one, told apart at
`p` and `q` only, form the `m × m` identity matrix, of size `m ^ F.norm (q - p)` (`size_discreteOn`,
`ghzRateOn_pair`). -/
def size (F : GeodesicFunctional K) (μ : Ω → K) : ℝ := ⨆ P, F (L.tensorOn μ P)

variable {L S} {L' L'' : Layout Ω} {X : Layout Θ} (F : GeodesicFunctional K) {μ : Ω → K} {ν : Θ → K}
  {P : Finset Plane} {b : ℝ}

@[bound] theorem size_nonneg (L : Layout Ω) (μ : Ω → K) : 0 ≤ L.size F μ :=
  iSup_nonneg fun _ => F.nonneg _

/-! ### The size as a limit -/

/-- The value of the tensor on `P` grows with the set of the points of `P` in the support. -/
theorem apply_tensorOn_mono {Q : Finset Plane} (h : ∀ p ∈ P, p ∈ L.support → p ∈ Q) :
    F (L.tensorOn μ P) ≤ F (L.tensorOn μ Q) :=
  F.isAsympMonotone.monotone <| IsSimulatedBy.of_le fun p _ _ known => restrict_apply.2 fun hp =>
    partitionAt_of_mem_imp fun mem => restrict_apply.1 known (h p hp mem)

/-- The sum rule (`apply_sum_le`) for the tensors of a layout. Let `F` be at most `b ≥ 0` on the
tensors that the weights `μ i`, `i ∈ s`, define on finite sets of points. Then it is at most
`b * exp (V log #s)` on those of the sum of the `μ i`, for the GHZ rate `V = F.ghzRateOn L.support`.
The bound is `b * #s ^ V` for nonempty `s`, and `b` for empty `s`, as `log 0 = 0`. -/
theorem apply_tensorOn_sum_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ∀ Q, F (L.tensorOn (μ i) Q) ≤ b) (P : Finset Plane) :
    F (L.tensorOn (∑ i ∈ s, μ i) P) ≤ b * exp (F.ghzRateOn L.support * log #s) := by
  -- Pass to a nonempty finite subset `Q` of the support, and use the sum rule there.
  classical
  obtain ⟨o, ho : o ∈ L.support⟩ := L.support.nonempty
  let Q := insert o {p ∈ P | p ∈ L.support}
  have : Nonempty Q := (insert_nonempty ..).to_subtype
  have inside : ∀ p ∈ Q, p ∈ L.support := by simp [Q, ho]
  calc _ ≤ F (L.tensorOn (∑ i ∈ s, μ i) Q) := apply_tensorOn_mono F (by simp +contextual [Q])
    _ ≤ b * exp (F.ghzRate ((↑) : Q → Plane) * log #s) := F.apply_sum_le _ s hb (h · · Q)
    _ ≤ _ := by grw [F.ghzRate_le_ghzRateOn fun p : Q => inside p p.2]

/-- If the weights have absolute value at most `b`, every tensor of the layout has the value at
most `b * #Ω ^ V`, for the rate `V` of `L.support`. -/
theorem apply_tensorOn_le_mul_exp (L : Layout Ω) {b : NNReal} (le : ∀ s, abv K (μ s) ≤ b) (P) :
    F (L.tensorOn μ P) ≤ b * exp (F.ghzRateOn L.support * log (card Ω)) := by
  -- The tensor is a sum of single samples, each below a scalar in the order `≤` of classes.
  classical
  rw [← univ_sum_single μ]
  refine apply_tensorOn_sum_le F univ _ b.coe_nonneg (fun s _ Q => ?_) P
  grw [F.isAsympMonotone.monotone (IsSimulatedBy.single ..).classOf_le, F.apply_scalar_le, le]

/-- With weights of absolute value at most one the size is at most `#Ω ^ V`, for the rate `V` of
`L.support`. -/
theorem size_le_exp (L : Layout Ω) (integral : ∀ s, abv K (μ s) ≤ 1) :
    L.size F μ ≤ exp (F.ghzRateOn L.support * log (card Ω)) :=
  ciSup_le (by simpa using apply_tensorOn_le_mul_exp F L integral)

/-- The tensors of a layout have bounded values, so each is at most the size. -/
theorem apply_tensorOn_le_size (P : Finset Plane) : F (L.tensorOn μ P) ≤ L.size F μ :=
  have ⟨_, le⟩ := Finite.exists_le (abv K ∘ μ)
  le_ciSup ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_mul_exp F L le)⟩ P

/-- Multiplying the weights by `c` multiplies the size at most by the absolute value of `c`. -/
theorem size_smul_le (L : Layout Ω) (c : K) (μ : Ω → K) :
    L.size F (c • μ) ≤ abv K c * L.size F μ := ciSup_le fun P => by
  grw [tensorOn, classOf_smul, F.apply_add, F.apply_scalar_le, apply_tensorOn_le_size]
  bound

/-- The values of the tensors tend to the size of the layout as the finite set of points grows. -/
theorem tendsto_size (L : Layout Ω) (μ : Ω → K) :
    Tendsto (fun P => F (L.tensorOn μ P)) atTop (𝓝 (L.size F μ)) :=
  tendsto_atTop_ciSup (fun _ _ le => apply_tensorOn_mono F fun _ hp _ => le hp)
    ⟨_, Set.forall_mem_range.2 (apply_tensorOn_le_size F)⟩

/-! ### Simulation

An *image* of a tensor is obtained by applying a matrix with entries `0` and `1` to each leg; for a
matrix `M` the images are the `P M Q`. The tensor `(κ, ν)` is *simulated* by `(κ', μ)`, in Lean
`IsSimulatedBy κ ν κ' μ`, if after any merging of legs each image of the first is an image
of the second. This holds if the first arises from the second by matrices with entries `0`, `1` and
at most one `1` for each old index, that is, by dropping or identifying indices on each leg.
Example: the matrix with the rows `(a b)`, `(c d)` simulates `(a b)` and `(a + c, b + d)`. -/

/-- A finite set `Ω` has finitely many partitions. -/
instance : Finite (Setoid Ω) := .of_injective (fun Y => Y.r) fun _ _ => Setoid.eq_iff_rel_eq.2

/-- Take a tensor with the weights `ν` and the partitions `κ`, trivial at all but finitely many
points of the plane. Let the layout `L` with the weights `μ` simulate it (`IsSimulatedBy`): after
any merging of legs, whatever arises from the tensor by 0-1 matrices arises from `L` and `μ`. Then
the value of `F` on the tensor is at most the size of the layout. -/
theorem le_size_of_isSimulatedBy {κ : Partitions Plane Θ} [κ.HasFiniteSupport]
    (h : IsSimulatedBy κ ν L.partitionAt μ) : F (classOf κ ν) ≤ L.size F μ := by
  -- Let `Q` hold the points `P` that carry legs of `κ` and one point for each partition that occurs
  -- in `L`. Send each other point to the point of `Q` chosen for its partition.
  classical
  obtain ⟨P, support⟩ := κ.exists_restrict_eq
  let Q := P ∪ (Set.finite_range L.partitionAt.invFun).toFinset
  let r (p : Plane) := if p ∈ Q then p else L.partitionAt.invFun (L.partitionAt p)
  have same (p) : r p ∈ Q ∧ L.partitionAt (r p) = L.partitionAt p := by
    unfold r
    split <;> simp_all [Q, Function.apply_invFun_apply]
  -- Merging points along `r` refines `κ`, as `r` fixes `P`. It makes `L` coarser than its
  -- restriction to `Q`, as `r p ∈ Q` has the partition of `p`.
  have fixed : κ.push r ≤ κ.restrict P :=
    le_push_iff.2 fun p _ _ known => push_apply.1 known p (by simp [r, Q])
  have restricted : L.partitionAt.restrict Q ≤ L.partitionAt.push r :=
    le_push_iff.2 fun p _ _ known => (same p).2.le (restrict_apply.1 known (same p).1)
  -- So `κ` is simulated by `κ.push r`, this by the merged `L`, and this by `L` on `Q`.
  have simulated : IsSimulatedBy κ ν (L.partitionAt.restrict Q) μ :=
    .trans (.of_le (fixed.trans_eq support)) (.trans (h.push r) (.of_le restricted))
  exact (F.isAsympMonotone.monotone simulated.classOf_le).trans (apply_tensorOn_le_size F Q)

/-- **Monotonicity.** The size is monotone for simulation. So it does not grow if samples are
renamed or identified, partitions are coarsened, or the weights are set to zero outside a union of
classes at one point. -/
theorem size_le_of_isSimulatedBy (h : IsSimulatedBy X.partitionAt ν L.partitionAt μ) :
    X.size F ν ≤ L.size F μ :=
  ciSup_le fun _ => le_size_of_isSimulatedBy F (.trans (.of_le le_restrict) h)

/-- Place the legs of a tensor at points `y v` where `L` refines their partitions. Its value is at
most the size of the layout. -/
theorem comap_le_size {κ : Partitions W Ω} [κ.HasFiniteSupport] {y : W → Plane}
    (h : ∀ v, L.partitionAt (y v) ≤ κ v) : F.comap y (classOf κ μ) ≤ L.size F μ :=
  le_size_of_isSimulatedBy F (.of_le (le_push_iff.2 h))

/-- If at every point the partition of `L` refines that of `L'`, the size of `L'` is at most that of
`L`. -/
theorem size_le_of_partitionAt (h : ∀ p s t, L.partitionAt p s t → L'.partitionAt p s t) :
    L'.size F μ ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.of_le h)

/-- Let `f` be injective, with all samples with `μ ≠ 0` in its image, and `ν = μ ∘ f`. If on the
samples with `ν ≠ 0` the partitions of `X` are the pull-backs of those of `L`, the two sizes are
equal. -/
theorem size_eq_of_injective {f : Θ → Ω} (hf : f.Injective)
    (support : ∀ s, μ s ≠ 0 → s ∈ Set.range f) (coeff : ∀ t, ν t = μ (f t))
    (known : ∀ p s t, ν s ≠ 0 → ν t ≠ 0 → (L.partitionAt p (f s) (f t) ↔ X.partitionAt p s t)) :
    L.size F μ = X.size F ν :=
  have ⟨le, ge⟩ := IsSimulatedBy.and_of_injective hf support coeff known
  (size_le_of_isSimulatedBy F ge).antisymm (size_le_of_isSimulatedBy F le)

/-- Restricting the weights to an event that is a union of classes at one point does not
increase the size. -/
theorem size_ite_le_of_le_ker {E : Ω → Prop} [DecidablePred E] {p : Plane}
    (hE : L.partitionAt p ≤ .ker E) :
    L.size F (fun s => if E s then μ s else 0) ≤ L.size F μ :=
  size_le_of_isSimulatedBy F (.ite hE)

/-! ### Products and convexity -/

/-- **Products.** The size is multiplicative for products of layouts and weights. -/
theorem size_prod (L : Layout Ω) (X : Layout Θ) (μ : Ω → K) (ν : Θ → K) :
    (L.prod X).size F (μ ⊠ ν) = L.size F μ * X.size F ν := by
  have product (P) : (L.prod X).tensorOn (μ ⊠ ν) P = L.tensorOn μ P + X.tensorOn ν P :=
    classOf_congr (.refl _) (by simp) (by simp [imp_and])
  refine tendsto_nhds_unique (tendsto_size F _ (μ ⊠ ν)) ?_
  simpa [product] using (tendsto_size F L μ).mul (tendsto_size F X ν)

/-- The size is multiplicative for finite products. Here the samples of `X` correspond by `e` to
tuples of samples of the layouts `L i`, and at each point `X` has the product partition. -/
theorem size_eq_prod {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : ι → Type} [∀ i, Fintype (Ω i)]
    (L : ∀ i, Layout (Ω i)) (μ : ∀ i, Ω i → K) (e : Θ ≃ ∀ i, Ω i)
    (known : ∀ p s t, X.partitionAt p s t ↔ ∀ i, (L i).partitionAt p (e s i) (e t i)) :
    X.size F (fun s => ∏ i, μ i (e s i)) = ∏ i, (L i).size F (μ i) := by
  have product (P) : X.tensorOn (fun s => ∏ i, μ i (e s i)) P = ∑ i, (L i).tensorOn (μ i) P :=
    (classOf_congr e (by simp) (by simp [known, forall_comm (α := ι)])).trans (classOf_pi ..)
  refine tendsto_nhds_unique (tendsto_size ..) ?_
  simpa [product] using tendsto_finsetProd _ fun i _ => tendsto_size F (L i) (μ i)

theorem size_pow (L : Layout Ω) (μ : Ω → K) (n : ℕ) :
    (L.pow n).size F (fun s => ∏ l, μ (s l)) = L.size F μ ^ n :=
  (size_eq_prod F (fun _ : Fin n => L) (fun _ => μ) (.refl _) fun _ _ _ => .rfl).trans (by simp)

section Mean

omit [Fintype Ω] [Fintype Θ]
variable {θ θ' : ℝ} {M M' : Layout Θ}

variable (θ θ' L L') in
/-- The *mean* of `L` and `L'` in the proportions `θ`, `θ'`: the point `p` knows what both `L` knows
at `a` and `L'` at `b`, for all pairs with `θ a + θ' b = p`. The join `⊔` is the finest partition
that both refine. Example: if `L`, `L'` have the partition `Y` on `S`, `S'` and the trivial one
elsewhere, the mean has `Y` on `θ S + θ' S'`. -/
@[instance_reducible]
def mean : Partitions Plane Ω :=
  push (fun v : Plane × Plane => L.partitionAt v.1 ⊔ L'.partitionAt v.2) fun v => θ • v.1 + θ' • v.2

/-- If `L` at `a` and `L'` at `b` refine `Y`, so does the mean at `θ a + θ' b`. -/
theorem mean_le {a b p Y} (eq : θ • a + θ' • b = p) (ha : L.partitionAt a ≤ Y)
    (hb : L'.partitionAt b ≤ Y) : L.mean L' θ θ' p ≤ Y :=
  fun _ _ known => sup_le ha hb (push_apply.1 known (a, b) eq)

/-- Let the mean of `L` and `L'` refine `L''`. If `M` and `M'` refine the pullbacks of `L` and `L'`,
their mean refines the pullback of `L''`. -/
theorem mean_le_comap (h : L.mean L' θ θ' ≤ L''.partitionAt) (f : Θ → Ω)
    (left : M.partitionAt ≤ (L.comap f).partitionAt)
    (right : M'.partitionAt ≤ (L'.comap f).partitionAt) :
    M.mean M' θ θ' ≤ (L''.comap f).partitionAt := by
  -- For `θ a + θ' b = p`, both `M` at `a` and `M'` at `b` refine the pullback of the join.
  refine fun p _ _ known => h p (push_apply.2 fun (a, b) eq => ?_)
  exact mean_le eq ((left a).trans (Setoid.comap_monotone f le_sup_left))
    ((right b).trans (Setoid.comap_monotone f le_sup_right)) known

end Mean

/-- **Log-convexity.** Let `θ, θ' ≥ 0` have sum one. If the mean of `L` and `L'` refines `L''`, then
`size L'' ≤ size L ^ θ * size L' ^ θ'`. -/
theorem size_le_rpow_mul_rpow {θ θ' : ℝ} (hθ : 0 ≤ θ) (hθ' : 0 ≤ θ') (add_eq : θ + θ' = 1)
    (h : L.mean L' θ θ' ≤ L''.partitionAt) : L''.size F μ ≤ L.size F μ ^ θ * L'.size F μ ^ θ' := by
  -- Put a leg at `p ∈ P` for each partition that `L` and `L'` refine at two points with the mean
  -- `p`. Together these legs determine the class at `p`, and the value of their tensor is
  -- log-convex in their positions.
  refine ciSup_le fun P => ?_
  let Leg := {v : P × Setoid Ω //
    ∃ a b, θ • a + θ' • b = (v.1 : Plane) ∧ L.partitionAt a ≤ v.2 ∧ L'.partitionAt b ≤ v.2}
  choose a b centre left right using fun v : Leg => v.2
  let T := classOf (fun v : Leg => v.1.2) μ
  have sees : L''.tensorOn μ P ≤ T.push (θ • a + θ' • b) := by
    refine IsSimulatedBy.of_le fun p s t same => ?_
    -- For each pair of points with the mean `p`, the join of the two partitions is a leg at `p`.
    refine restrict_apply.2 fun hp => h p (push_apply.2 fun (x, y) eq => ?_)
    let join : Leg :=
      ⟨(⟨p, hp⟩, L.partitionAt x ⊔ L'.partitionAt y), x, y, eq, le_sup_left, le_sup_right⟩
    exact push_apply.1 same join (centre join)
  calc _ ≤ F.comap (θ • a + θ' • b) T := F.isAsympMonotone.monotone sees
    _ ≤ F.comap a T ^ θ * F.comap b T ^ θ' := F.comap_le_rpow_mul_rpow T a b hθ hθ' add_eq
    _ ≤ _ := by grw [comap_le_size F left, comap_le_size F right] <;> bound

/-! ### Sums and shared samples -/

/-- **Sums.** If `m` families of weights give sizes at most `b`, their sum gives a size at most
`b * m ^ V`, for the rate `V` of `L.support`. -/
theorem size_sum_le_mul_exp_rate_of_size_le {ι : Type} (s : Finset ι) (μ : ι → Ω → K) (hb : 0 ≤ b)
    (h : ∀ i ∈ s, L.size F (μ i) ≤ b) :
    L.size F (∑ i ∈ s, μ i) ≤ b * exp (F.ghzRateOn L.support * log #s) :=
  ciSup_le <| apply_tensorOn_sum_le F s μ hb fun i hi Q =>
    (apply_tensorOn_le_size F Q).trans (h i hi)

/-- If all points of `S` tell all samples apart, the size for the weights one is at least
`#Ω ^ V`, for the rate `V = F.ghzRateOn S`. -/
theorem exp_le_size [Nonempty Ω] (discrete : ∀ p ∈ S, L.partitionAt p ≤ ⊥) :
    exp (F.ghzRateOn S * log (card Ω)) ≤ L.size F (1 : Ω → K) := by
  -- Each finite sequence of points of `S` carries a GHZ tensor.
  have carried (y : Σ n, Fin (n + 1) → S) :
      exp (F.ghzRate (y.2 · : _ → Plane) * log (card Ω)) ≤ L.size F 1 :=
    (F.comap_ghz ..).ge.trans (comap_le_size F fun i => discrete _ (y.2 i).2)
  have pos : 0 < L.size F 1 := (exp_pos _).trans_le (carried (Classical.arbitrary _))
  rw [← le_log_iff_exp_le pos, GeodesicFunctional.ghzRateOn, iSup_mul_of_nonneg (by positivity)]
  exact ciSup_le fun y => (le_log_iff_exp_le pos).2 (carried y)

/-- **Shared samples.** The discrete partition on `S`, with all weights one, has the size
`#Ω ^ V`, for the rate `V = F.ghzRateOn S`: its tensors are unit (GHZ) tensors. -/
theorem size_discreteOn [Nonempty Ω] (S) :
    (discreteOn S Ω).size F 1 = exp (F.ghzRateOn S * log (card Ω)) :=
  (size_le_exp F _ (by simp)).antisymm (exp_le_size F fun _ hp _ _ known => known hp)

/-- A further index in `Θ`, shared by the points of `S`, multiplies the size by
`#Θ ^ F.ghzRateOn S`. -/
theorem size_prod_discreteOn [Nonempty Θ] (L : Layout Ω) (μ : Ω → K) (S) :
    (L.prod (discreteOn S Θ)).size F (fun s => μ s.1) =
      L.size F μ * exp (F.ghzRateOn S * log (card Θ)) := by
  rw [← size_discreteOn, ← size_prod, kron_one]

end Layout

end Gaussian
