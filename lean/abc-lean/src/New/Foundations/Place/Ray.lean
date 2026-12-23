import New.Foundations.Place.Basic

/-!
# Rays of lattices

At a place only lattices are given (`Place.Basic`). This file defines the families of lattices that
stand for subspaces; `Place.GenericFibre` makes a rank module of them. Let `P` be a place module
(lattices with a log volume `val`, a base lattice `o`, powers `π ^ s`). A subspace `V` of `K ^ ι` is
seen through the lattices `A n = (V ∩ o ^ ι) + π ^ n o ^ ι`, `n ∈ ℕ`, of log volume
`n (dim V - |ι|)`. Each `A n` is a layer of all deeper ones (`layer`: divide by a power of `π`, keep
the integral points, reduce modulo `π ^ n`). A *depth shift* (`depthShift`, one for each pair
`k, l ∈ ℕ`) replaces the members of a family by layers of deeper ones, and a *ray* (`IsRay`) is a
family that all depth shifts fix.

For rays `A`, `B` and a matrix `t`, the families `t (A n) + B n` and `A n ∩ t⁻¹ (B n)` need not be
rays. Depth shifts enlarge the first and shrink the second, so they converge to rays
(`isRay_limitRay`), called `t A + B` and `A ∩ t⁻¹ B`. Main results: these are the least ray above
the first family and the greatest ray below the second (`mem_hom_limitRay_iff`), and their log
volumes grow at the same rates as those of the families (`IsRay.tendsto_val_mapSup_div`,
`IsRay.tendsto_val_infComap_div`). Convergence is depth by depth. In this file `B` is a ray, and
balls are written `π ^ n o ^ ι`.
-/

open Filter Topology Set ValuedModule MetricLattice

variable {O : Type} [CommRing O] {ι κ : Type} [Fintype ι] [Fintype κ]

namespace PlaceModule

variable {P : PlaceModule O} {A X : ℕ → P.Sub ι} {B X' : ℕ → P.Sub κ} {t : Matrix κ ι O}
  {s m n : ℕ}

/-! ### Depth shifts and their limits -/

/-- The depth shift by `(k, l)` of a family `X` of lattices: its member at the depth `n` is the
layer of `X (k + n + l)` between the depths `k` and `k + n`. Of the `k + n + l` digits in base `π`
it drops the first `k` and the last `l`. For example, take the map `t = π ^ a` on a line.
* The index `k` saturates. The images `X n = π ^ a o + π ^ n o` are shifted, for `k ≥ a`, to the
  constant family `o`, which stands for the image of `t`, the whole line.
* The index `l` keeps only the points that lift to deeper members. The solutions
  `X n = π ^ (n - a) o ∩ o` of `t x ≡ 0` modulo `π ^ n` are shifted, for `l ≥ a`, to the family
  `π ^ n o`, which stands for the kernel of `t`, the zero subspace. -/
noncomputable def depthShift (q : ℕ × ℕ) (X : ℕ → P.Sub ι) (n : ℕ) : P.Sub ι :=
  layer q.1 n (X (q.1 + n + q.2))

/-- Depth shifts compose by adding. -/
theorem depthShift_depthShift (q q') :
    depthShift q (depthShift q' X) = depthShift (q' + q) X := funext fun n => by
  simp only [depthShift, layer_layer _ le_self_add, Prod.fst_add, Prod.snd_add]
  ring_nf

theorem depthShift_mono (q) : Monotone (depthShift (P := P) (ι := ι) q) :=
  fun _ _ le _ => (isLax_layer ..).monotone (le _)

theorem continuous_depthShift (q) : Continuous (depthShift (P := P) (ι := ι) q) := by
  unfold depthShift
  fun_prop

/-- A ray: a family of lattices that all depth shifts fix. It imitates `(V ∩ o ^ ι) + π ^ n o ^ ι`
for a subspace `V`; if `V` is proper, this is a geodesic ray in the building of `GL` from `o ^ ι`
towards `V`. For the line `V = K (1, 1)` it is `o (1, 1) + π ^ n o²`. -/
def IsRay (A : ℕ → P.Sub ι) : Prop := ∀ q, depthShift q A = A

/-- A limit of families is a ray if each depth shift of the families has the same limit, as depth
shifts are continuous. -/
theorem isRay_of_tendsto {α} {l : Filter α} [l.NeBot] {u : α → ℕ → P.Sub ι}
    (limit : Tendsto u l (𝓝 X)) (shifted : ∀ q, Tendsto (depthShift q <| u ·) l (𝓝 X)) : IsRay X :=
  fun q => tendsto_nhds_unique (((continuous_depthShift q).tendsto X).comp limit) (shifted q)

/-- The balls `π ^ n o ^ ι` form a ray, that of the zero subspace. -/
theorem isRay_ball : IsRay (P.ball · ι) := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))

/-- The constant family `o ^ ι` is a ray, that of the whole space. -/
theorem isRay_const : IsRay fun _ => P.ball 0 ι := fun q => funext fun n =>
  (layer_ball ..).trans (congrArg (P.ball · ι) (by omega))

/-- A monotone or antitone net of families, with members between `π ^ n o ^ ι` and `o ^ ι`,
converges depth by depth. -/
theorem exists_tendsto_of_mem_Icc {α : Type} [SemilatticeSup α] [Nonempty α] {u : α → ℕ → P.Sub ι}
    (mono : Monotone u ∨ Antitone u) (mem : ∀ i (n : ℕ), u i n ∈ Icc (P.ball n ι) (P.ball 0 ι)) :
    ∃ Y, Tendsto u atTop (𝓝 Y) := by
  suffices ∀ n, ∃ Y, Tendsto (u · n) atTop (𝓝 Y) by simpa [tendsto_pi_nhds, Classical.skolem]
  obtain mono | anti := mono
  · exact fun n => exists_tendsto_of_monotone (mono.apply₂ n) fun i => val_mono (mem i n).2
  · exact fun n => exists_tendsto_of_antitone (anti.apply₂ n) fun i => val_mono (mem i n).1

variable (X) in
/-- The limit, depth by depth and if it exists, of the depth shifts of a family by `(k, l)` as
`k, l → ∞`. For the reductions modulo `π ^ n` of a submodule of `o ^ ι` it imitates the integral
points of the span; for the solutions of linear equations modulo `π ^ n`, those that lift to exact
solutions. Both cases are worked out on a line at `depthShift`. -/
noncomputable def limitRay : ℕ → P.Sub ι := limUnder atTop (depthShift · X)

section Limit

variable (h : (∀ q, X ≤ depthShift q X) ∨ ∀ q, depthShift q X ≤ X)
include h

/-- If all depth shifts enlarge a family, or all shrink it, they converge. -/
theorem tendsto_limitRay : Tendsto (depthShift · X) atTop (𝓝 (limitRay X)) := by
  -- A later depth shift is an earlier one applied to a depth shift of `X`. So the net is monotone.
  have later {q q'} (le : q ≤ q') : depthShift q' X = depthShift q (depthShift (q' - q) X) := by
    rw [depthShift_depthShift, tsub_add_cancel_of_le le]
  refine tendsto_nhds_limUnder (exists_tendsto_of_mem_Icc ?_ fun _ _ => layer_mem_Icc ..)
  obtain rises | falls := h
  · exact .inl fun q _ le => (depthShift_mono q (rises _)).trans_eq (later le).symm
  · exact .inr fun q _ le => (later le).trans_le (depthShift_mono q (falls _))

/-- If all depth shifts enlarge a family, or all shrink it, their limit is a ray. -/
theorem isRay_limitRay : IsRay (limitRay X) :=
  isRay_of_tendsto (tendsto_limitRay h) fun q => by
    -- The depth shift by `q` moves the net from `q'` on to `q' + q`.
    simpa only [depthShift_depthShift] using!
      (tendsto_limitRay h).comp (tendsto_atTop_mono (fun _ => le_self_add) tendsto_id)

/-- **The limit ray keeps the growth rate of the log volume.** Let all depth shifts enlarge the
family `X`, or all shrink it, and let `Y` be its limit ray. Suppose that
`val (depthShift (k, k) X 1) = val (X (k + 1)) - val (X k)` for all `k` (`layers`). Then
`val (X m) / m`, the Cesàro mean of these increments plus `val (X 0) / m`, tends to `val (Y 1)`.
This is the growth rate of `Y`, as `val (Y m) = m val (Y 1)` (`IsRay.val_eq`). The hypothesis
holds for the two families made from rays and a matrix (`IsRay.tendsto_val_mapSup_div`,
`IsRay.tendsto_val_infComap_div`). -/
theorem tendsto_val_div_val_limitRay
    (layers : ∀ k, val (layer k 1 (X (k + 1 + k))) = val (X (k + 1)) - val (X k)) :
    Tendsto (fun m : ℕ => val (X m) / m) atTop (𝓝 (val (limitRay X 1))) := by
  -- The increments are log volumes of the depth shifts by `(k, k)`. They converge, hence so do
  -- their means.
  have shifts : Tendsto (fun k => layer k 1 (X (k + 1 + k))) atTop (𝓝 (limitRay X 1)) :=
    ((tendsto_pi_nhds.1 (tendsto_limitRay h) 1).comp tendsto_atTop_diagonal :)
  have increments :
      Tendsto (fun k => val (X (k + 1)) - val (X k)) atTop (𝓝 (val (limitRay X 1))) :=
    ((continuous_val.tendsto _).comp shifts).congr layers
  simpa [Finset.sum_range_sub (val <| X ·), inv_mul_eq_div, sub_div] using
    increments.cesaro.add (tendsto_const_div_atTop_nhds_zero_nat (val (X 0)))

end Limit

/-- **Universal property of limit rays.** Let all depth shifts enlarge the family `X` and shrink the
family `X'`. A matrix maps the limit ray of `X` into that of `X'` if and only if it maps `X` into
`X'`, depth by depth. Take the identity matrix, and a ray for one of the two families: the limit ray
of `X` is the least ray above `X`, and that of `X'` is the greatest ray below `X'`. -/
theorem mem_hom_limitRay_iff (rises : ∀ q, X ≤ depthShift q X) (falls : ∀ q, depthShift q X' ≤ X') :
    (∀ n, t ∈ (limitRay X n).hom (limitRay X' n)) ↔ ∀ n, t ∈ (X n).hom (X' n) := by
  have limit := tendsto_pi_nhds.1 (tendsto_limitRay (.inl rises))
  have limit' := tendsto_pi_nhds.1 (tendsto_limitRay (.inr falls))
  refine ⟨fun maps n => ?_, fun maps n => ?_⟩
  · -- The first limit contains `X`, and the second lies in `X'`.
    exact Sub.hom_mono (ge_of_tendsto' (limit n) (rises · n))
      (le_of_tendsto' (limit' n) (falls · n)) (maps n)
  · -- The relation `t S ≤ T` is closed, and it passes to layers.
    have closed : IsClosed {Z : P.Sub ι × P.Sub κ | t ∈ Z.1.hom Z.2} := by
      simpa [Sub.mapSup_le_iff] using
        isClosed_le (continuous_mapSup (M := P.toValuedModule) t) continuous_snd
    exact closed.mem_of_tendsto ((limit n).prodMk_nhds (limit' n))
      (.of_forall fun q => (isLax_layer ..).mem_hom t (maps _))

/-! ### Rays -/

namespace IsRay

variable (h : IsRay A)
include h

/-- The member of a ray at the depth `n` is each layer of thickness `n` of a deeper member. -/
theorem layer_eq (le : s + n ≤ m) : layer s n (A m) = A n := by
  obtain ⟨l, rfl⟩ := exists_add_of_le le
  exact congrFun (h (s, l)) n

/-- The member of a ray at the depth `n` lies between `π ^ n o ^ ι` and `o ^ ι`. -/
theorem mem_Icc (n : ℕ) : A n ∈ Icc (P.ball n ι) (P.ball 0 ι) := h 0 ▸ layer_mem_Icc ..

/-- The member of a ray at the depth `n` is the reduction modulo `π ^ n` of the deeper ones. -/
theorem sup_ball (le : n ≤ m) : A m ⊔ P.ball n ι = A n := by
  simpa [layer, (h.mem_Icc m).2] using h.layer_eq ((zero_add n).trans_le le)

/-- The points of `A (s + n)` that are divisible by `π ^ s`, divided by it, form `A n`. -/
theorem ball_inf_twist (s n : ℕ) : P.ball 0 ι ⊓ (P.twist (-s)).app (A (s + n)) = A n := by
  rw [← h.layer_eq (le_refl (s + n)), PlaceModule.layer_eq, h.sup_ball le_rfl]

/-- The log volume of a ray is linear in the depth, as all layers of thickness one of `A n` are
`A 1`. -/
theorem val_eq (n : ℕ) : val (A n) = n * val (A 1) := by
  have layers : ∀ j ∈ Finset.range n, val (layer j 1 (A n)) = val (A 1) :=
    fun j lt => congrArg val (h.layer_eq (Finset.mem_range.1 lt))
  simp [← sum_val_layer n (h.mem_Icc n), Finset.sum_congr rfl layers]

/-- The log volume of a ray grows at the rate `val (A 1)`. -/
theorem tendsto_val_div : Tendsto (fun m : ℕ => val (A m) / m) atTop (𝓝 (val (A 1))) :=
  tendsto_nhds_of_eventually_eq
    ((eventually_ne_atTop 0).mono fun m ne => by simp [h.val_eq m, ne])

/-- A ray is its own limit ray, as its depth shifts are constant. -/
theorem limitRay_eq : limitRay A = A := (tendsto_const_nhds.congr (h · |>.symm)).limUnder_eq

/-! ### Two rays and a matrix

Below, `A` and `B` are rays and `t` is a matrix. The local notation `image` is the family
`t (A n) + B n`, and `preimage` is the family `A n ∩ t⁻¹ (B n)`. -/

variable (hB : IsRay B) (t)
include hB

local notation "image" => fun n => Sub.mapSup (A n) t (B n)
local notation "preimage" => fun n => Sub.infComap (A n) t (B n)

/-- Depth shifts enlarge the family `t (A n) + B n`. -/
theorem mapSup_le_depthShift (q) : image ≤ depthShift q image := fun n =>
  calc image n = (depthShift q A n).mapSup t (depthShift q B n) := by rw [h, hB]
    _ ≤ depthShift q image n := (isLax_layer ..).mapSup_le ..

/-- Depth shifts shrink the family `A n ∩ t⁻¹ (B n)`. -/
theorem depthShift_le_infComap (q) : depthShift q preimage ≤ preimage := fun n =>
  calc depthShift q preimage n
    _ ≤ (depthShift q A n).infComap t (depthShift q B n) := (isLax_layer ..).le_infComap ..
    _ = preimage n := by rw [h, hB]

/-- The lattice `t (A n) + B n` is the reduction modulo `π ^ n` of the deeper ones. -/
theorem mapSup_sup_ball (le : n ≤ m) : image m ⊔ P.ball n κ = image n := by
  -- Both sides are `t (A m) + B m + π ^ n o ^ κ`, as `t` maps the ball into the ball.
  simp only [← hB.sup_ball le, ← h.sup_ball le, sup_ball_mapSup _ _ le_sup_right]
  exact eq_of_forall_ge_iff (by simp [Sub.mapSup_le_iff, and_assoc])

/-- The log volume of the lattice `t (A m) + B m` (`mapSup`), divided by `m`, tends to the log
volume at the depth one of the ray `t A + B`, the limit ray of these lattices. -/
theorem tendsto_val_mapSup_div :
    Tendsto (fun m : ℕ => val (image m) / m) atTop (𝓝 (val (limitRay image 1))) :=
  tendsto_val_div_val_limitRay (.inl (h.mapSup_le_depthShift t hB)) fun k => by
    rw [val_layer, h.mapSup_sup_ball t hB le_self_add, h.mapSup_sup_ball t hB le_add_self]

/-- The log volume of `A r ∩ t⁻¹ (B r)` modulo `π ^ s`: its points that are divisible by `π ^ s` are
`π ^ s` times those of `A m ∩ t⁻¹ (B m)`, where `s + m = r`. -/
theorem val_infComap_sup_ball {r} (sum : s + m = r) :
    val (preimage r ⊔ P.ball s ι) = val (preimage r) - val (preimage m) := by
  have divided : P.ball 0 ι ⊓ (P.twist (-s)).app (preimage (s + m)) = preimage m := by
    rw [Hom.app_infComap, ← ball_inf_infComap, h.ball_inf_twist, hB.ball_inf_twist]
  rw [← sum, ← divided, val_ball_inf_twist, sub_sub_cancel]

/-- The log volume of the lattice `A m ∩ t⁻¹ (B m)` (`infComap`), divided by `m`, tends to the log
volume at the depth one of the ray `A ∩ t⁻¹ B`, the limit ray of these lattices. -/
theorem tendsto_val_infComap_div :
    Tendsto (fun m : ℕ => val (preimage m) / m) atTop (𝓝 (val (limitRay preimage 1))) := by
  -- The layer has the log volume modulo `π ^ (k + 1)` less that modulo `π ^ k`.
  refine tendsto_val_div_val_limitRay (.inr (h.depthShift_le_infComap t hB)) fun k => ?_
  rw [val_layer, h.val_infComap_sup_ball t hB rfl, h.val_infComap_sup_ball t hB (add_comm ..),
    sub_sub_sub_cancel_left]

end IsRay

end PlaceModule
