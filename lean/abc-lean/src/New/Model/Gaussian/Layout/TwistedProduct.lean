import New.Model.Gaussian.Layout.Comparison

/-!
# Twisted products, and telling a function to more points

This file, in step 3 (the Gaussian model), bounds how the size of a layout changes when more points
learn a function of the sample. A layout `L` is a partition of a finite set `Ω` of samples at each
point of `ℝ²`; its size `Z(L)`, for given weights, is the supremum of the values of a geodesic
functional `F`, a kind of rank, on the tensors that it defines on finite sets of points
(`Layout.Basic`). A point *knows* `c : Ω → M` if `c` is
constant on its classes; to *tell* `c` to a set `A` is to refine the partitions on `A` by the fibres
of `c` (`refineByFibres`). An index with `m` values known exactly on `S` has the size `m ^ V(S)`,
where `V` is the GHZ rate. `F` is homogeneous: dilating by `t` raises values to the power `t`. It
is the functional of step 2, over a ring of integers `𝓞 K` with the trivial absolute value.

* `continuous_size_refineByFibres`: `Z(L with c told to S)` is continuous in `S`, for any `F`.
* `size_mul_size_le_twisted`, the tool for the next two. Sizes of products multiply. In a *twisted
  product* of `L` and `X` the partitions of the second factor depend on the value of a function `c`
  known at one point of `L`, and refine `X` for each fixed value. Example: for bits, a set knows
  `x + c` in place of `x`. Still `Z(L) Z(X) ≤ Z(twisted product)`.
* `size_refineByFibres_le_mul_exp_sub`: if all points of `A ⊆ B` know `c`, then
  `Z(L with c told to B) ≤ Z(L) #M ^ (V(B) - V(A))`. It gives submodularity (`RateAdditivity`).
* `size_mul_exp_le_size_refineByFibres_of_smul`: let `B` contain the support, let some point know
  `c`, and let a group of symmetries permute the values of `c` transitively. Then
  `Z(L) #M ^ (V(B ∪ A) - V(B)) ≤ Z(L with c told to A)`.

The folder `Spreading` uses all four. In Lean `≤` means finer for partitions, so
`L.partitionAt o ≤ .ker c` says that `o` knows `c`; `B ⊔ A` is the union.
-/

open Tensor Real MulAction Partitions TopologicalSpace NonemptyCompacts NumberField
open Fintype (card)

namespace Gaussian.Layout

variable {K Ω M Γ : Type} [Field K] [NumberField K] [Fintype Ω]
  (F : GeodesicFunctional (𝓞 K)) {L : Layout Ω} {μ : Ω → 𝓞 K} {c : Ω → M} {o : Plane}
  {A B : NonemptyCompacts Plane}

/-- **Continuity.** The size of `L` with `c` told to `S` is continuous in `S` for the Hausdorff
distance, as it is monotone and convex for Minkowski means. -/
@[fun_prop] theorem continuous_size_refineByFibres :
    Continuous fun S => (L.refineByFibres c S).size F μ := by
  -- For convexity, the mean of the layouts for `S` and `T` refines the layout for `a S + b T`: it
  -- refines `L` (case `old`), and at the points of `a S + b T` it knows `c` (case `told`).
  refine continuous_of_convexOn (fun _ => size_nonneg ..) (fun S T le => ?monotone)
    (convexOn_size F fun S T a b sum p s t known => ⟨?old, fun hp => ?told⟩)
  case monotone =>
    exact size_le_of_partitionAt F fun _ _ _ known => ⟨known.1, fun hp => known.2 (le hp)⟩
  case old => exact mean_le (Convex.combo_self sum p) inf_le_left inf_le_left known
  case told =>
    obtain ⟨x, hx, y, hy, eq⟩ := mem_smul_add_smul.1 hp
    exact mean_le (Y := .ker c) eq (refineByFibres_le_ker hx) (refineByFibres_le_ker hy) known

variable [F.IsHomogeneous]

/-! ### Twisted products -/

omit [Fintype Ω] in
variable (L c) in
/-- The product of `L` with a layout that depends on the value of `c`: on pairs `(s, x)`, the common
refinement of `L` at `s` and `Y` at `(c s, x)`. -/
abbrev twistedProd {Θ : Type} (Y : Layout (M × Θ)) : Layout (Ω × Θ) :=
  (L.comap Prod.fst).commonRefinement (Y.comap (.map c id))

section Twisted

variable (knows : L.partitionAt o ≤ .ker c) {Θ : Type} [Fintype Θ] {X : Layout Θ}
  {Y : Layout (M × Θ)} (slice : ∀ p a x y, Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y)
  (μ : Ω → 𝓞 K) (ν : Θ → 𝓞 K)
include knows slice

/-- The case of `size_mul_size_le_twisted` from which it follows as `θ → 0`. Let `Y` be at least as
fine as `X` for each value of `c` (`slice`). Let `c` be known in `L` at `o` and at all points
`θ q + (1 - θ) o`, `q` in the support of `X`: the support shrunk towards `o` by `0 < θ ≤ 1`. Then
the twisted product has, with product weights, at least the size of `L` times that of `X`. -/
theorem size_mul_size_le_twisted_of_shrunk {θ : ℝ} (pos : 0 < θ) (le_one : θ ≤ 1)
    (near : ∀ p ∈ θ • X.support + (1 - θ) • {o}, L.partitionAt p ≤ .ker c) :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F (μ ⊠ ν) := by
  -- Let `X'` be `X` shrunk by `θ`. The product of `L` and `X'`, of size at least `Z(L) Z(X) ^ θ`,
  -- is refined by the mean (`mean`) of the twisted product `T` and the product of `L` with a vector
  -- at `o`, of size at most `Z(L)`. By log-convexity, `Z(L) Z(X) ^ θ ≤ Z(L) ^ (1 - θ) Z(T) ^ θ`.
  set T := L.twistedProd c Y
  obtain zero | L_pos := (size_nonneg F L μ).eq_or_lt'
  · simp [zero, size_nonneg]
  let shrink (q : Plane) := θ • q + (1 - θ) • o
  let X' := on (θ • X.support + (1 - θ) • {o}) (X.partitionAt.push shrink)
  have dilated : X.size F ν ^ θ ≤ X'.size F ν :=
    rpow_le_size_of_smul_add F pos _ fun q x y known => partitionAt_of_mem_imp fun hq =>
      push_apply.1 (known (mem_smul_add_smul.2 ⟨q, hq, o, rfl, rfl⟩)) q rfl
  let vector := discreteOn {o} Θ
  have free : vector.size F ν ≤ 1 := by
    -- A point has rate zero, and the absolute value is trivial.
    classical
    simpa [vector] using size_le_exp F vector fun _ => Valuation.one_apply_le_one _
  -- Both layouts refine `L`, and they refine `Y` at `q`, the second from `o`, which knows
  -- `(c s, x)`.
  have at_centre (q) : (L.prod vector).partitionAt o ≤ (Y.comap (.map c id)).partitionAt q :=
    fun _ _ ⟨old, same⟩ => bot_le (a := Y.partitionAt q) (Prod.ext (knows old) (same rfl))
  have refines : (L.prod vector).mean T (1 - θ) θ ≤ (L.prod X').partitionAt := by
    intro p (s, x) (t, y) known
    have first : (L.comap Prod.fst).partitionAt p (s, x) (t, y) :=
      mean_le (by module) inf_le_left inf_le_left known
    have second (q) (eq : shrink q = p) : Y.partitionAt q (c s, x) (c t, y) :=
      mean_le ((add_comm ..).trans eq) (at_centre q) inf_le_right known
    exact ⟨first, fun hp => push_apply.2 fun q eq => slice q _ x y (near p hp first ▸ second q eq)⟩
  have convex := calc L.size F μ ^ (1 - θ) * (L.size F μ * X.size F ν) ^ θ
    _ = L.size F μ * X.size F ν ^ θ := by
        simp [mul_rpow, size_nonneg, ← mul_assoc, ← rpow_add L_pos]
    _ ≤ (L.prod X').size F (μ ⊠ ν) := by grw [size_prod, dilated]
    _ ≤ (L.prod vector).size F (μ ⊠ ν) ^ (1 - θ) * T.size F (μ ⊠ ν) ^ θ :=
        size_le_rpow_mul_rpow F (sub_nonneg.2 le_one) pos.le (sub_add_cancel ..) refines
    _ ≤ L.size F μ ^ (1 - θ) * T.size F (μ ⊠ ν) ^ θ := by
        grw [size_prod, free, mul_one] <;> bound
  -- Cancel and take the root.
  rwa [mul_le_mul_iff_right₀ (by positivity), rpow_le_rpow_iff (by bound) (by bound) pos] at convex

/-- **Twisted products.** Let the point `o` know the function `c : Ω → M` in `L`. Let the layout `Y`
on pairs `(a, x)` be at least as fine as `X` for each fixed `a ∈ M` (`slice`); between different `a`
it is arbitrary. On pairs `(s, x)` take `L` at `s` and `Y` at `(c s, x)` (`twistedProd`).
For a homogeneous functional it has, with product weights, at least the size of `L` times that of
`X`. Example: `a` and `x` are bits, in `X` a set `A` knows `x`, and in `Y` it knows only `x + a`.
For constant `c` this is the product (`size_prod`). -/
theorem size_mul_size_le_twisted :
    L.size F μ * X.size F ν ≤ (L.twistedProd c Y).size F (μ ⊠ ν) := by
  -- Tell `c` to the shrunk support of `X`. As `θ → 0` it tends to `o`, which knows `c` already.
  let small (θ : ℝ) := θ • X.support + (1 - θ) • {o}
  let told (S) := ((L.twistedProd c Y).refineByFibres (c ·.1) S).size F (μ ⊠ ν)
  have shrunk (θ) (hθ : θ ∈ Set.Ioc 0 1) := calc L.size F μ * X.size F ν
    _ ≤ (L.refineByFibres c (small θ)).size F μ * X.size F ν :=
        mul_le_mul_of_nonneg_right (size_le_of_partitionAt F fun _ _ _ => And.left) (size_nonneg ..)
    _ ≤ ((L.refineByFibres c (small θ)).twistedProd c Y).size F (μ ⊠ ν) :=
        size_mul_size_le_twisted_of_shrunk F (inf_le_left.trans knows) slice μ ν hθ.1 hθ.2
          fun _ => refineByFibres_le_ker
    _ ≤ told (small θ) :=
        size_le_of_partitionAt F fun _ _ _ ⟨⟨old, twist⟩, new⟩ => ⟨⟨old, new⟩, twist⟩
  calc _ ≤ told {o} := by
        simpa [small] using
          ContinuousWithinAt.closure_le (x := 0) (by simp) (by fun_prop) (by fun_prop) shrunk
    _ ≤ _ := size_le_of_partitionAt F fun _ _ _ known => ⟨known, by rintro rfl; exact knows known.1⟩

end Twisted

/-- **Telling a larger set.** Let `c : Ω → M` be constant on the classes of `L` at all points of a
subset `A` of `B`. For a homogeneous functional, refining the partitions on `B` by the fibres of `c`
(telling `c` to `B`) multiplies the size by at most `#M ^ (V(B) - V(A))`, for the GHZ rate
`V = F.ghzRateOn`. There is equality for the discrete partition of `M` on `A`, all weights one and
`c = id`. -/
theorem size_refineByFibres_le_mul_exp_sub [Fintype M] [Nonempty M]
    (knows : ∀ p ∈ A, L.partitionAt p ≤ .ker c) (le : A ≤ B) : (L.refineByFibres c B).size F μ ≤
      L.size F μ * exp ((F.ghzRateOn B - F.ghzRateOn A) * log (card M)) := by
  -- Make `M` a group, and tell `B` the sum `a + c s` with an index `a` known on `A`. For fixed `a`
  -- the sum tells `c s`, so this layout `N` is a twisted product.
  let := (Fintype.equivFin M).addCommGroup
  let index (S) := discreteOn S M
  let Y := (L.comap Prod.snd).refineByFibres (fun (a, s) => a + c s) B
  have slice (p a s t) : Y.partitionAt p (a, s) (a, t) → (L.refineByFibres c B).partitionAt p s t :=
    .imp_right fun sum hp => add_left_cancel (sum hp)
  let N := (index A).twistedProd id Y
  -- The sum is an independent index on `B`, from which the points of `A` recover `a`.
  let add : M × Ω ≃ M × Ω := .prodCongrLeft (.addRight <| c ·)
  have finer (p) : ∀ z z', ((index B).prod L).partitionAt p (add z) (add z') →
      N.partitionAt p z z' := by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨sum : p ∈ B → a + c s = b + c t, old⟩
    exact ⟨fun hp => by simpa [show c s = c t from knows p hp old] using sum (le hp), old, sum⟩
  have sizes := calc (index A).size F 1 * (L.refineByFibres c B).size F μ
    _ ≤ N.size F (1 ⊠ μ) := size_mul_size_le_twisted F (L := index A)
        (fun _ _ known => known A.nonempty.some_mem) slice ..
    _ ≤ ((index B).prod L).size F (1 ⊠ μ) :=
        size_le_of_isSimulatedBy F (.of_equiv add (fun _ => rfl) finer)
    _ = (index B).size F 1 * L.size F μ := size_prod ..
  rwa [size_discreteOn, size_discreteOn, ← le_div_iff₀' (exp_pos _), mul_div_right_comm, ← exp_sub,
    ← sub_mul, mul_comm] at sizes

/-! ### Telling a symmetric function -/

variable [Group Γ] [MulAction Γ M] [IsPretransitive Γ M]

variable (Γ) in
/-- **Orbit–stabiliser**, for all points of a transitive action at once: the map `u ↦ u • a` is the
first projection of a bijection between `Γ` and `M × H`, with one stabiliser `H` for all `a`. -/
theorem exists_equiv_smul_eq (a₀ a : M) :
    ∃ e : M × stabilizer Γ a₀ ≃ Γ, ∀ z, e z • a = z.1 := by
  -- Take `a` to `a₀` first.
  obtain ⟨g, rfl⟩ := exists_smul_eq Γ a a₀
  let all := Equiv.subtypeUnivEquiv (p := (· ∈ orbit Γ (g • a))) (by simp [orbit_eq_univ])
  let e := (orbitProdStabilizerEquivGroup Γ (g • a)).symm.trans (all.prodCongr (.refl _))
  have first (u) : (e u).1 = u • g • a := rfl
  exact ⟨e.symm.trans (.mulRight g), fun z => by simp [mul_smul, ← first]⟩

/-- **Telling a symmetric function.** Let `F` be homogeneous, and let a finite group `Γ` act on the
samples, preserving all partitions and the weights, and transitively on `M`, with `c : Ω → M`
equivariant. Let `B` contain `L.support` (`places`), and let some point `o` know `c`.
Then refining the partitions on `A` by the fibres of `c` (telling `c` to `A`) multiplies the size by
at least `#M ^ (V(B ∪ A) - V(B))`, for the GHZ rate `V = F.ghzRateOn`. There is equality for the
discrete partition of `M` on `B` and `c = id`. -/
theorem size_mul_exp_le_size_refineByFibres_of_smul [Fintype M] [Nonempty M] [Fintype Γ]
    [MulAction Γ Ω] {c : Ω →[Γ] M} (knows : L.partitionAt o ≤ .ker c) (places : L.support ≤ B)
    (knownAt_smul : ∀ (g : Γ) p s t, L.partitionAt p s t ↔ L.partitionAt p (g • s) (g • t))
    (coeff_smul : ∀ (g : Γ) s, μ (g • s) = μ s) :
    L.size F μ * exp ((F.ghzRateOn (B ⊔ A) - F.ghzRateOn B) * log (card M)) ≤
      (L.refineByFibres c A).size F μ := by
  -- Add a random key `u ∈ Γ`, as in a one-time pad. Tell it to `B`, and tell `u • c` to `A`. For
  -- each value `a` of `c` the key is a pair of independent indices, `u • a` on `B ∪ A` and an
  -- element of a stabiliser `H` on `B`: a twisted product of `L` with a layout `X` of unit tensors.
  classical
  inhabit M
  let H := stabilizer Γ (default : M)
  choose e first using exists_equiv_smul_eq Γ (default : M)
  let key (z : Ω × M × H) := e (c z.1) z.2
  let X := (discreteOn (B ⊔ A) M).prod (discreteOn B H)
  -- On `(a, b, h)` the set `A` knows `b`, and `B` knows the key, which gives `(b, h)` if `a` is
  -- fixed.
  let Y := ((discreteOn A M).comap fun (_, b, _) => b).refineByFibres (fun (a, x) => e a x) B
  have slice (p a x y) : Y.partitionAt p (a, x) (a, y) → X.partitionAt p x y := by
    simp +contextual [X, Y, or_imp]
  -- Pass from `s` to `u • s`, where `c` has the value `u • c s`. Now `A` is told `c` itself, so
  -- the product `P` of the refined `L` with the key on `B` is at least as fine.
  let move : Ω × M × H ≃ Ω × Γ :=
    ((Equiv.refl Ω).prodShear (e <| c ·)).trans (.prodCongrLeft toPerm)
  let N := L.twistedProd c Y
  let P := (L.refineByFibres c A).prod (discreteOn B Γ)
  have finer (p z z') : P.partitionAt p (move z) (move z') → N.partitionAt p z z' := by
    rintro ⟨⟨moved : L.partitionAt p (key z • z.1) (key z' • z'.1),
      label : p ∈ A → c (key z • z.1) = c (key z' • z'.1)⟩, same : p ∈ B → key z = key z'⟩
    simp only [key, map_smul, first] at label
    refine ⟨partitionAt_of_mem_imp fun place => ?_, label, same⟩
    rwa [same (places place), ← knownAt_smul] at moved
  have sizes := calc L.size F μ * (exp (F.ghzRateOn (B ⊔ A) * log (card M)) *
        exp (F.ghzRateOn B * log (card H)))
    _ = L.size F μ * X.size F (1 ⊠ 1) := by
        rw [← size_discreteOn, ← size_discreteOn, size_prod]
    _ ≤ N.size F (μ ⊠ (1 ⊠ 1)) := size_mul_size_le_twisted F knows slice ..
    _ ≤ P.size F (μ ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv move (fun z => by simpa using! (coeff_smul (key z) z.1).symm) finer
    _ = (L.refineByFibres c A).size F μ * exp (F.ghzRateOn B * log (card (M × H))) :=
        Fintype.card_congr (e default) ▸ size_prod_discreteOn ..
  -- Cancel the factor `#H ^ V(B)`.
  rw [sub_mul, exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _)]
  simpa [log_mul, mul_add, exp_add, ← mul_assoc, exp_pos] using sizes

end Gaussian.Layout

