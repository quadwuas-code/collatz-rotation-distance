import Lib.Combinatorics.FermionSplit
import Lib.LinearAlgebra.Rank.Factorization
import New.Model.Geodesic.RandomPoint

/-!
# Functionals are convex along geodesics

This file proves the convexity on which the plane geometry of step 2 rests (plan in
`Geodesic.Main`): the value of a tensor is a log-convex function of the positions of its legs. `F`
is a functional on tensors with legs at points of `P`, over any ring `K` with a non-archimedean
absolute value and a seminorm (`ValuedSeminormedRing`), such as a ring of integers. A wire is an
identity matrix with its legs at two points (`wire`); its value is its size raised to the distance
`F.dist`.

Main results. If each leg moves the fraction `r` along a geodesic, the value is at most the
geometric mean, with weights `1 - r` and `r`, of the values at the ends (`comap_le_of_isBetween`).
So the metric is Busemann convex (`dist_le_of_isBetween`), which makes geodesics line up into a
normed plane. Approximate midpoints are as close as in a Hilbert space, up to a constant
(`uniform_convexity`), which excludes metrics like `ℓ¹` and makes the unit circle curved. Proof:
extend `F` to random points. At the random point `m` that is `q` with probability `r` and else `p`,
convexity holds by construction. A point `c` at the fraction `r` from `p` to `q` has distance 0 from
`m`: in the product of a small wire from `c` to `m` and a large one across it, the small one can
almost be removed. This splitting is an identity between integer matrices, proved in full in
`Lib.Combinatorics.FermionSplit`; no claim of the references is used. Used in `Basic`.

Reference: Claude, VP≠VNP over every field, Nov 2026 (convexity of the wire metric, over a field);
splitting: Claude, A 2^{o(n)} time algorithm for 3-SAT, Oct 2026, Thm B (both at second hand).
-/

open Finset Filter Real
open Fintype (card)

namespace Tensor.Functional

open TensorClass Partitions RandomPoint

variable {K : Type} [ValuedSeminormedRing K] {P : Type} {r : ℝ} {F : Functional K P}
    {p c c' q : P}

/-! ### The product of two wires

Let `c` be nearly between `p` and `q`, and let `m` be `q` with probability `r` and else `p`. Take a
small wire, the identity matrix on the set `W` of words of `n` bits, with the leg `1` at `m` and the
leg `3` at `c`. Take a large one, on a finite set `A`, whose legs `0`, `2` are at `p`, `c` if `m` is
`p` and at `c`, `q` if `m` is `q`. They are the diagonals of a square, whose corners fall on two
points only:
```
  leg 0   leg 1        p   p        c   q
       ╲ ╱              ╲ ╱          ╲ ╱
       ╱ ╲              ╱ ╲    or    ╱ ╲
  leg 3   leg 2        c   c        c   q
                    chance 1 - r   chance r
```
So a tensor with these four legs is read as a matrix in two ways: from the legs `0`, `1` to `2`,
`3`, and from `2`, `1` to `0`, `3` (the partial transpose). The product of the wires is the identity
matrix on `A × W` and has the rank `#A * 2 ^ n` in both ways. This bounds `dist c m` only by about
the mean of `dist c p` and `dist c q`.

**Splitting** (`Fermion.eventually_exists_crossingDecomposition`): let `0 < β ≤ 1` be a free error
parameter and `n` large. For some `A` with `α = log #A ≤ 24 n / β` the product is a sum of
`(n + 1) ^ 4` integer matrices `T i`, and the logarithms of the two ranks of a term add up to at
most `2 α + β n`, in place of `2 α + 2 n log 2`. So on average over the two readings the small wire
costs almost nothing.

**The count.** Let `dist p c ≤ r d` and `dist c q ≤ (1 - r) d`. With the weights `1 - r` and `r` of
the two outcomes both logarithms of ranks get the factor `r (1 - r) d`, so a term has the log value
at most `r (1 - r) d (2 α + β n)`. The product has the log value `α ℓ + n δ log 2`, where `ℓ` and
`δ` are the lengths of the wires. Go from `p` to `q` through the legs `0` and `2`:
`dist p q ≤ r ^ 2 d + ℓ + (1 - r) ^ 2 d`, so `ℓ ≥ 2 r (1 - r) d - (d - dist p q)`. The terms in `α`
cancel up to `α (d - dist p q)`, and this bounds `δ` (`dist_along_mul_log_two_le`).

The smallest case. Let the *states* be the four subsets of two letters, let the `4 × 4` matrix
`a† y` put the letter `y` into a state and `a x` take `x` out, with signs such that
`a x * a† y + a† y * a x = δ x y` (fermionic creation and annihilation). With rows `(g, x)` and
columns `(h, y)` this writes the `8 × 8` identity as a sum of two terms. The first factors through
the three nonempty states, so it has rank at most `3`; the second does so through the three states
that are not full after a partial transpose. Operators on several levels give terms that factor in
both readings.

The splitting serves for all functionals and does not make them trees: the large wire may have
`24 / β` nats for each bit of the small one, so the gain survives only if `c` lies nearly on a
geodesic from `p` to `q`. It gives convexity, not the four-point condition.

Notation (`Lib.AsymptoticSpectrum.Tensor.Classes`): `classOf κ μ` is the tensor with weights `μ` on
a finite set of samples, whose leg `v` is indexed by the blocks of the partition `κ v`; in
`single X v` only the leg `v` has an index; `+` is the Kronecker product; `S ≤ T` says that all that
arises from `S` by merging legs and applying 0-1 matrices arises from `T`, as for a subtensor. -/

section Crossing

variable {A W : Type} [Fintype A] [Fintype W]

variable (K) in
/-- An integer matrix indexed by `A × W`, as a tensor over `K` with four legs: the two indices of
the row (legs `0` and `1`) and the two indices of the column (legs `2` and `3`). -/
noncomputable abbrev fourLegs (M : Matrix (A × W) (A × W) ℤ) : TensorClass K (Fin 4) :=
  classOf (((single A 0).prod (single W 1)).prod ((single A 2).prod (single W 3)))
    fun z => M z.1 z.2

variable (F)

/-- The Kronecker product (`+`) of the identity matrix on `A` with the legs `0`, `2` and that on `W`
with the legs `1`, `3` is simulated (`≤`, see `IsSimulatedBy`) by the identity matrix on `A × W`,
read as a tensor with row indices at the legs `0`, `1` and column indices at `2`, `3`. -/
theorem wire_add_wire_le_fourLegs_one [DecidableEq A] [DecidableEq W] :
    wire K 0 2 A + wire K 1 3 W ≤ fourLegs K (1 : Matrix (A × W) _ ℤ) := by
  -- Send a sample `a` of the wires to the diagonal entry `(a, a)`. The weights agree there, the
  -- identity has no other entries, and each leg reads the same index on both sides.
  have diagonal (a a' : A × W) (ne : ((1 : Matrix _ _ ℤ) a a' : K) ≠ 0) : a = a' := by
    by_contra off
    simp [Matrix.one_apply_ne off] at ne
  simp only [wire, ghz]
  refine IsSimulatedBy.of_injective (h := fun a => (a, a)) (fun _ _ => congrArg Prod.fst)
    ?weights (fun z ne _ => ⟨z.1, Prod.ext rfl (diagonal _ _ ne)⟩) ?legs
  case weights => simp
  case legs => simp +contextual

/-- The partial transpose exchanges the legs `0` and `2`, so it has the same value if their points
are exchanged too. -/
theorem comap_fourLegs_partialTranspose (M : Matrix (A × W) (A × W) ℤ) (p q m c : P) :
    F.comap ![p, m, q, c] (fourLegs K M) =
      F.comap ![q, m, p, c] (fourLegs K M.partialTranspose) := by
  let swap : Function.End ((A × W) × A × W) := fun ((a, w), a', w') => ((a', w), a, w')
  have involutive : Function.Involutive swap := fun _ => rfl
  refine congrArg F (classOf_congr involutive.toPerm (fun _ => rfl) ?_)
  simp [swap, Fin.forall_fin_succ, and_left_comm]

/-- **Matrices of small rank.** Read an integer matrix `M` as a tensor (`fourLegs`) with both
indices of the row at the point `p` and both of the column at `c`. Its value for `F` is at most
`rank M ^ dist p c`, the value of the identity matrix of that size. -/
theorem comap_fourLegs_le (M : Matrix (A × W) (A × W) ℤ) :
    F.comap ![p, p, c, c] (fourLegs K M) ≤ exp (F.dist p c * log M.rank) := by
  -- It is a sum of `rank M` products of two integer vectors, and these have value at most one.
  obtain ⟨u, w, factor⟩ := M.exists_mul_eq_of_rank_le le_rfl
  have eq : (fun z => (M z.1 z.2 : K)) = ∑ b, (u · b : _ → K) ⊠ (w b ·) :=
    funext fun z => by simpa [Matrix.mul_apply] using congr(($factor.symm z.1 z.2 : K))
  let G := F.comap ![p, c]
  let κ : Partitions (Fin 2) _ := (single (A × W) 0).prod (single (A × W) 1)
  have vector (v) (μ : A × W → ℤ) : G (classOf (single _ v) (μ ·)) ≤ 1 :=
    G.le_one_of_rel (single_isAsympRestriction_scalar_one (by simp) v)
  have rank_one (b) : G (classOf κ ((u · b) ⊠ (w b ·))) ≤ 1 := by
    grw [classOf_prod, apply_add, vector, one_mul, vector]
    exact G.nonneg _
  calc _ = G (classOf κ fun z => M z.1 z.2) := by
        -- Two legs at one point are one leg.
        refine congrArg F (classOf_congr (.refl _) (by simp) ?_)
        simp [κ, Prod.ext_iff, imp_and, and_assoc, Fin.forall_fin_succ]
    _ ≤ 1 * exp (F.dist p c * log (card (Fin M.rank))) := by
        -- The sum rule charges this factor for the number of terms.
        rw [eq]
        exact F.apply_sum_le ![p, c] univ zero_le_one fun b _ => rank_one b
    _ = _ := by simp

end Crossing

/-! ### Convexity -/

/-- Let `G` extend the functional `F` from the points of `P` to random points (`IsMeanExtension`);
each has its wire metric `dist`. Let `c` be within `r d` of `p` and within `(1 - r) d` of `q`, and
call `d - dist p q ≥ 0` the detour. Let `δ` be the distance of `c` from `along p q r`, the random
point that is `q` with probability `r` and else `p`. If the detour is small, so is `δ`:
`δ log 2 ≤ (24 / β) detour + β d` for all `0 < β ≤ 1`. The number `24` comes from
`Fermion.eventually_exists_crossingDecomposition`; `uniform_convexity` chooses `β`. -/
theorem IsMeanExtension.dist_along_mul_log_two_le {G} (hG : F.IsMeanExtension G)
    (hr : r ∈ Set.Icc 0 1) {d β : ℝ} (left : F.dist p c ≤ r * d) (right : F.dist c q ≤ (1 - r) * d)
    (hβ : β ∈ Set.Ioc 0 1) :
    G.dist (of c) (along p q r) * log 2 ≤ 24 / β * (d - F.dist p q) + β * d := by
  -- Take a wire of size `2 ^ n` from `c` to the random point, and across it one of size `exp α` and
  -- length `ℓ`. Their product has the log value `α ℓ + n δ log 2`. Each term of the splitting has
  -- the log value at most `r (1 - r) d (2 α + β n)`, and `α ≤ 24 n / β`.
  set δ := G.dist (of c) (along p q r)
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have nonneg : 0 ≤ d := by linarith [F.dist_nonneg p q]
  obtain ⟨hr₀, hr₁, hβ₀⟩ : 0 ≤ r ∧ 0 ≤ 1 - r ∧ 0 < β := by simp [hr.1, hr.2, hβ.1]
  -- The legs are at `y v`. The ends of the large wire are on the way from `p` through `c` to `q`.
  let y (v) := along (![p, p, c, c] v) (![c, q, q, c] v) r
  let ℓ := G.dist (y 0) (y 2)
  have long := calc F.dist p q
    _ ≤ G.dist (of p) (y 0) + ℓ + G.dist (y 2) (of q) := by
        grw [← G.dist_triangle, ← G.dist_triangle, hG.dist_of]
    _ = r * F.dist p c + ℓ + (1 - r) * F.dist c q := by
        simp [y, (hG.isBetween_along hr ..).left, (hG.isBetween_along hr ..).right, hG.dist_of]
    _ ≤ r * (r * d) + ℓ + (1 - r) * ((1 - r) * d) := by gcongr
  -- As `r ^ 2 + 2 r (1 - r) + (1 - r) ^ 2 = 1`, it is `2 r (1 - r) d` long, up to the detour.
  have deficit : 2 * (r * (1 - r)) * d - ℓ ≤ d - F.dist p q := by linear_combination long
  -- For large `n` write the product of the wires as a sum of the `T i`. We show `n` times the
  -- claim, up to a multiple of `log (n + 1)`.
  refine le_of_frequently_nat_mul_le_add_log (c := 0) (d := G.ghzRate y * 4)
    ((Fermion.eventually_exists_crossingDecomposition hβ).frequently.mono ?_)
  intro n ⟨A, _, _, _, T, heavy, sum_eq, thin⟩
  set α := log (card A)
  replace heavy : α ≤ n * (24 / β) := heavy
  replace thin (i) : log (T i).rank + log (T i).partialTranspose.rank ≤ 2 * α + β * n := thin i
  -- The two ranks of a term bound its values at the two outcomes.
  have term (i) : G.comap y (fourLegs K (T i)) ≤ exp (r * (1 - r) * d * (2 * α + β * n)) := by
    have first : F.comap ![p, p, c, c] (fourLegs K (T i)) ≤ exp (r * d * log (T i).rank) := by
      grw [← left, comap_fourLegs_le]
    have last : F.comap ![c, q, q, c] (fourLegs K (T i)) ≤
        exp ((1 - r) * d * log (T i).partialTranspose.rank) := by
      grw [← right, comap_fourLegs_partialTranspose, comap_fourLegs_le, F.dist_comm]
    -- With the weights `1 - r` and `r` both logarithms of ranks get the factor `r (1 - r) d`.
    refine (hG.comap_along_le hr first last).trans (exp_le_exp.2 ?_)
    linear_combination r * (1 - r) * d * thin i
  -- The product of the wires lies below the sum of the `(n + 1) ^ 4` terms (`sum_eq`).
  have total : ℓ * α + δ * (n * log 2) ≤
      r * (1 - r) * d * (2 * α + β * n) + G.ghzRate y * 4 * log (n + 1) := exp_le_exp.1 <| calc
    _ = G.comap y (wire K 0 2 A + wire K 1 3 (Fin n → Fin 2)) := by
        simp [y, ℓ, δ, α, G.dist_comm (of c), exp_add]
    _ ≤ G.comap y (fourLegs K (∑ i, T i)) := by
        rw [sum_eq]
        exact (G.comap y).isAsympMonotone.monotone wire_add_wire_le_fourLegs_one
    _ ≤ exp _ * exp (G.ghzRate y * log (card (Fin _))) := by
        simpa only [fourLegs, sum_fn, Matrix.sum_apply, Int.cast_sum] using!
          G.apply_sum_le y univ (exp_nonneg _) fun i _ => term i
    _ = _ := by simp [← exp_add, mul_assoc]
  -- So the terms in `α` cancel up to `α` times the detour.
  set error := G.ghzRate y * 4 * log (n + 1)
  calc n * (δ * log 2)
    _ ≤ (2 * (r * (1 - r)) * d - ℓ) * α + r * (1 - r) * (β * d * n) + error := by
        linear_combination total
    _ ≤ (d - F.dist p q) * (n * (24 / β)) + 1 * (β * d * n) + error := by
        -- Use `deficit`, `heavy` and `r (1 - r) ≤ 1`.
        gcongr
        bound
    _ = _ := by ring

/-- **Uniform convexity.** Let `c` and `c'` both be within `r d` of `p` and within `(1 - r) d` of
`q`. Then the square of their distance is at most a constant times `d (d - dist p q)`, as in a
Hilbert space. So exact midpoints have distance 0, unlike the midpoints `(1, 0)` and `(0, 1)` of
`(0, 0)` and `(1, 1)` in the `ℓ¹` plane. The constant exceeds `192 / (log 2 - 1 / 2)`; it is
crude. -/
theorem uniform_convexity (hr : r ∈ Set.Icc 0 1) {d : ℝ}
    (hc : F.dist p c ≤ r * d ∧ F.dist c q ≤ (1 - r) * d)
    (hc' : F.dist p c' ≤ r * d ∧ F.dist c' q ≤ (1 - r) * d) :
    F.dist c c' ^ 2 ≤ 32 ^ 2 * d * (d - F.dist p q) := by
  -- The ways through `p` and through `q` show that this distance `δ` is at most `d`.
  set δ := F.dist c c'
  have detour : 0 ≤ d - F.dist p q := by linarith [F.dist_triangle p c q]
  have near : δ ≤ d := by
    linarith [F.dist_triangle c p c', F.dist_triangle c q c', F.dist_comm c p, F.dist_comm q c']
  obtain zero | pos : δ = 0 ∨ 0 < δ := (F.dist_nonneg ..).eq_or_lt'
  · simpa [zero] using mul_nonneg (by linarith : 0 ≤ 32 ^ 2 * d) detour
  -- Both points are close to the random point `m`. Take `β = δ / (4 d)`.
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m := along p q r
  have hd : 0 < d := by linarith
  let β := δ / (4 * d)
  have hβ : β ∈ Set.Ioc 0 1 := ⟨by positivity, by bound⟩
  have bound := calc δ * log 2
    _ ≤ (G.dist (of c) m + G.dist (of c') m) * log 2 := by
        grw [G.dist_comm (of c'), ← G.dist_triangle, hG.dist_of]
    _ ≤ 2 * (24 / β * (d - F.dist p q) + β * d) := by
        linarith [hG.dist_along_mul_log_two_le hr hc.1 hc.2 hβ,
          hG.dist_along_mul_log_two_le hr hc'.1 hc'.2 hβ]
    _ = 192 * d * (d - F.dist p q) / δ + δ / 2 := by
        simp only [β]
        field
  -- Multiply by `δ` and use `log 2 - 1 / 2 ≥ 192 / 32 ^ 2`.
  rw [← sub_le_iff_le_add, le_div_iff₀ pos] at bound
  nlinarith [log_two_gt_d9, sq_nonneg δ]

variable (F)

/-- **Convexity along geodesics.** Let `a`, `e`, `c` be three placements of the legs of a tensor `x`
such that each `e v` lies at the fraction `r` between `a v` and `c v` for `F.dist` (`IsBetween`;
here `e` is the middle placement). Then the value of `F` on `x` at `e` is at most the geometric
mean, with the weights `1 - r` and `r`, of the values at `a` and at `c`. -/
theorem comap_le_of_isBetween {V : Type} (x : TensorClass K V) {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.comap e x ≤ F.comap a x ^ (1 - r) * F.comap c x ^ r := by
  -- For the extension `G` both `e v` and the random point `m v` lie at the fraction `r` between
  -- `a v` and `c v`. So their distance is 0, by uniform convexity of `G`.
  obtain ⟨G, hG⟩ := F.exists_isMeanExtension
  let m (v) := along (a v) (c v) r
  have same (v) : G.dist (m v) (of (e v)) = 0 := by
    obtain ⟨left, right⟩ := hG.isBetween_along hr (a v) (c v)
    simpa using uniform_convexity hr ⟨left.le, right.le⟩
      (by simp [hG.dist_of, (h v).left, (h v).right])
  -- The value changes by a factor that is bounded by the distances the legs move.
  obtain ⟨Q, b, moved⟩ : ∃ Q : Finset V, ∃ b, ∀ y y',
      G.comap y' x ≤ G.comap y x * exp (∑ v : Q, b * G.dist (y v) (y' v)) :=
    (exists_le_mul_exp_sum_dist _ x).imp fun _ => .imp fun _ h => h.2 G
  have constant (y) : F.comap y x = G.comap (of ∘ y) x := by rw [← hG.comap_eq, comap_comap]
  obtain zero | value : F.comap e x = 0 ∨ 0 < F.comap e x := (nonneg ..).eq_or_lt'
  · exact zero.trans_le (by bound)
  -- So if the value at `e` is not zero, no value is. And it is at most the value at `m`.
  have pos (y) : 0 < F.comap y x := by
    rw [constant] at value ⊢
    exact pos_of_mul_pos_left (value.trans_le (moved ..)) (exp_nonneg _)
  calc F.comap e x ≤ G.comap m x := by simpa [constant, same] using moved m (of ∘ e)
    _ ≤ exp ((1 - r) * log (F.comap a x) + r * log (F.comap c x)) :=
        hG.comap_along_le hr (le_exp_log _) (le_exp_log _)
    _ = _ := by simp [rpow_def_of_pos, pos, exp_add, mul_comm]

/-- The GHZ rate is convex along geodesics. -/
theorem ghzRate_le_of_isBetween {V : Type} [Fintype V] [Nonempty V] {a e c : V → P}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (h : ∀ v, F.IsBetween r (a v) (e v) (c v)) :
    F.ghzRate e ≤ (1 - r) * F.ghzRate a + r * F.ghzRate c := by
  simpa [comap_ghz, ← exp_mul, ← exp_add, mul_right_comm _ (log 2), ← add_mul, log_pos, mul_comm r,
    mul_comm (1 - r)] using F.comap_le_of_isBetween (ghz Bool) hr h

/-! ### Geodesics of the wire metric -/

/-- The wire metric is convex in the sense of Busemann: if `c` and `c'` lie at the fraction `r`
between `p`, `q` and between `p'`, `q'`, their distance is at most the weighted mean of the
distances of the ends. -/
theorem dist_le_of_isBetween {p c q p' c' q' : P} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : F.IsBetween r p c q) (h' : F.IsBetween r p' c' q') :
    F.dist c c' ≤ (1 - r) * F.dist p p' + r * F.dist q q' :=
  F.ghzRate_le_of_isBetween hr (Fin.forall_fin_two.2 ⟨h, h'⟩)

end Tensor.Functional
