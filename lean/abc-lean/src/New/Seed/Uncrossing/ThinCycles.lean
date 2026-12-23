import Lib.GeometryOfNumbers.Transference
import New.Seed.Tensor.Duality
import New.Seed.Uncrossing.Network

/-!
# Crossings and thin cycles

This file is the heart of `Uncrossing` and the only place in step 1 (Seed) where the four-point
inequality is used: two crossing bundles of one-bit *chords* are replaced by chords that do not
cross. Let `𝓞 K` be the ring of integers of a number field, and assume
`¬HasNonTreeFunctional K`: for every functional `F` (a rank-like size of tensors), the distances
given by identity matrices have `d₀₂ + d₁₃ ≤ max (d₀₁ + d₂₃) (d₀₃ + d₁₂)`. The four points are the
corners of a square. A *network* (`IsNetwork`) counts the ways to put bits on the chords that pass a
test at each corner. Let `U` be a network on `n` chords along each diagonal, `n = O(r)`, `r` large.
It is compared with networks `Y i` on *thin cycles*: multigraphs on the sides of the square with at
most `n + r` chords at each corner, where plain routing round the sides needs `2 n`.

1. Duality (`diagonals_isAsympRestriction_sides`). The tensor of two chords has
   `log F = (d + d') log 2`. So if `log F ≤ 1` on both pairs of opposite sides, then also on the
   diagonals. As this holds for all `F`, the diagonals lie below the sides for asymptotic
   restriction `≼`. The log bound `1` is a counter: a product of pairs of sides with a total log
   bound at most `n + r` has at most `n + r` factors.
2. The same for networks (`eventually_exists_thinCycles`): there are fewer than `2 ^ r` networks
   `Y i` such that each short integer vector orthogonal to them is orthogonal to `U`. This is what
   `≼` says of networks (`IsNetwork.exists_orthogonal_of_imagesInHull`), if `ℤ` is read inside
   `𝓞 K`.
3. Transference gives the main result (`eventually_hasThinApproximation`, used in `PatchLemma`):
   if `b = O(r)` and `U` has `2 ^ O(r)` families of inputs, then modulo `2 ^ b` each multiple of `U`
   is an integer combination of fewer than `2 ^ r` networks on thin cycles, which may depend on the
   multiple, plus an error whose bound does not depend on `b`.
-/

open Finset Filter Real Tensor TensorClass NumberField
open Fintype (card)

namespace PlaneNet

variable {K : Type} [Field K] [NumberField K]

/-! ### Cycles on a square

```
  0 ─── 1      diagonals = {02, 13}
  │  ╳  │      sides 0   = {01, 23}
  3 ─── 2      sides 1   = {03, 12}
```
Each pair of opposite sides is one of the two ways to join the corners in pairs without the
crossing. -/

/-- The two diagonals of a square, as chords of a multigraph on the corners `Fin 4`. -/
abbrev diagonals : Multiset (Sym2 (Fin 4)) := {s(0, 2)} + {s(1, 3)}

/-- The two pairs of opposite sides of a square, as chords of a multigraph on the corners. -/
abbrev sides : Fin 2 → Multiset (Sym2 (Fin 4)) := ![{s(0, 1)} + {s(2, 3)}, {s(0, 3)} + {s(1, 2)}]

/-- The sums of at most `n` pairs of opposite sides of a square: `k 0` chords on each of the sides
`01`, `23` and `k 1` on each of `03`, `12`, where `k 0 + k 1 ≤ n`. So each corner has at most `n`
chords. One of the two numbers may be zero, and then there are just two parallel bundles. To send
`n` bits along each diagonal round the sides, half of them each way, takes `k 0 = k 1 = n`, twice
as many chords; hence *thin*. Below, `thinCycles (n + r)` replaces `n` chords on each diagonal, and
`r` is the slack. -/
def thinCycles (n : ℕ) : Set (Multiset (Sym2 (Fin 4))) :=
  (∑ p, · p • sides p) '' {k : Fin 2 → ℕ | ∑ p, k p ≤ n}

/-! ### Approximating a crossing -/

variable (h : ¬HasNonTreeFunctional K)
include h

/-- **Use of the four-point inequality.** Suppose that every functional over `𝓞 K` gives four points
the distances of a tree (`¬HasNonTreeFunctional K`). Take the tensors (`wires`) that are products of
identity matrices of size two along chords of a square. For `ε > 0` the tensor of the two diagonals,
scaled by `exp (-1 - ε)`, lies, for `≼`, below the products of the tensors of the two pairs
of opposite sides, each scaled by `exp (-1)`. -/
theorem diagonals_isAsympRestriction_sides {ε : ℝ} (hε : 0 < ε) : (wires (𝓞 K) diagonals, 1 + ε) ≼
    AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ))) := by
  set U := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have given (p) : (wires (𝓞 K) (sides p), 1) ∈ U := AddSubmonoid.subset_closure ⟨p, rfl⟩
  -- The four sides form a ring, which shares a bit among all corners. So `U` implies a bound for
  -- each wire, and then for each class.
  have wire_le (p) : wire (𝓞 K) 0 p ≤ wires (𝓞 K) (sides 0) + wires (𝓞 K) (sides 1) :=
    calc _ ≤ push id (ghz Bool) := by grw [wire, push_ghz_le, push_id]
      _ ≤ wires (𝓞 K) (∑ i, {s(i, i + 1)}) := push_ghz_le_wires id
      _ = _ := (congrArg _ (by decide)).trans (map_add ..)
  have finite (a : TensorClass (𝓞 K) (Fin 4)) : ∃ x, (a, x) ≼ U :=
    exists_rel_of_wire_le 0 (fun p => ⟨_, add_mem (given 0) (given 1), wire_le p⟩) a
  -- By the four-point condition a functional with `log F` below the bounds `U` has `log F ≤ 1` on
  -- the two diagonals.
  have diagonals_le (F : Functional (𝓞 K) (Fin 4)) (obeys : U ≤ F.logBounds) :
      F (wires (𝓞 K) diagonals) ≤ exp 1 := by
    have pair (u v u' v') :
        F (wires (𝓞 K) ({s(u, v)} + {s(u', v')})) = exp ((F.dist u v + F.dist u' v') * log 2) := by
      simp [add_mul, exp_add, -Multiset.singleton_add]
    have sides_le (p) : F (wires (𝓞 K) (sides p)) ≤ exp 1 := by
      simpa only [Functional.mem_logBounds] using obeys (given p)
    have tree : F.dist 0 2 + F.dist 1 3 ≤ max (F.dist 0 1 + F.dist 2 3) (F.dist 0 3 + F.dist 1 2) :=
      le_of_not_gt fun lt => h ⟨F, lt⟩
    calc F (wires (𝓞 K) diagonals)
      _ ≤ max (F (wires (𝓞 K) ({s(0, 1)} + {s(2, 3)})))
          (F (wires (𝓞 K) ({s(0, 3)} + {s(1, 2)}))) := by
        simp only [pair]
        grw [tree, max_mul_of_nonneg _ _ (by positivity), exp_monotone.map_max]
      _ ≤ exp 1 := max_le (sides_le 0) (sides_le 1)
  exact rel_of_forall_lt finite fun F obeys => (diagonals_le F obeys).trans_lt (by simpa)

omit h in
/-- A network lies in the span of few networks on cheap multigraphs, as far as short integer vectors
can tell. Here a tensor is paired with a real price (its *log bound*), and `hull` says that the
images of the tensor of `m`, at the price `t`, lie in the span of at most `exp e` images of members
of `B`; for linear forms with coefficients of total size `exp c` only the members with a price of at
most `t + e + δ c` are needed (`ImagesInHull`). Let these cheap members be tensors of multigraphs in
`M`. Then for each network `U` on `m` there are at most `exp e` networks `Y i` on multigraphs in
`M`, such that an integer vector `y` of mass `∑ |y x| ≤ 2 ^ c` that is orthogonal to them is
orthogonal to `U`. -/
theorem IsNetwork.exists_orthogonal_of_imagesInHull {V A : Type} [Fintype V] [DecidableEq V]
    [Fintype A] {m : Multiset (Sym2 V)} {U : (V → A) → ℤ} (network : IsNetwork m U)
    {δ e t : ℝ} {B : Set (TensorClass (𝓞 K) V × ℝ)} (hull : ImagesInHull δ e (wires (𝓞 K) m, t) B)
    {c : ℕ} {M : Set (Multiset (Sym2 V))}
    (cheap : ∀ q ∈ B, q.2 ≤ t + e + δ * c → ∃ m' ∈ M, q.1 = wires (𝓞 K) m') :
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι ≤ exp e ∧
      (∀ i, ∃ m' ∈ M, IsNetwork m' (Y i)) ∧
        ∀ y : (V → A) → ℤ, mass y ≤ 2 ^ c → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  -- Read in `𝓞 K`, the network `U` is an image of the tensor of `m`. So it is bounded by images
  -- `R j` of members `q j` of `B`. As `abv` is trivial, this says that a form of small mass
  -- vanishes on `U` if it vanishes on the `R j` with a small log bound.
  have U_mem : (↑) ∘ U ∈ (wires (𝓞 K) m).images (knowing Function.eval) :=
    mem_images_wires_iff.2 ⟨U, network, rfl⟩
  obtain ⟨J, _, q, R, few, mem, image, bound⟩ := hull id _ _ (by simpa using U_mem)
  let ι := {j // (q j).2 ≤ t + e + δ * c}
  have span (φ) (light : mass φ ≤ exp c) (kills : ∀ j : ι, φ ⬝ᵥ R j = 0) :
      φ ⬝ᵥ (↑) ∘ U = 0 :=
    forall_abv_lt_exp_iff.1 (bound φ c light) fun j small => kills ⟨j, small⟩
  -- These `R j` are images of tensors of multigraphs in `M`, that is, networks `Y j`.
  choose m' m'_mem wires_eq using fun j : ι => cheap (q j) (mem j) j.2
  have counts (j : ι) : ∃ Y, IsNetwork (m' j) Y ∧ (↑) ∘ Y = R j :=
    mem_images_wires_iff.1 (by simpa only [push_id, wires_eq] using image j)
  choose Y networks value_eq using counts
  refine ⟨ι, inferInstance, Y, by grw [Fintype.card_subtype_le, few],
    fun j => ⟨m' j, m'_mem j, networks j⟩, fun y short orthogonal => ?_⟩
  -- Read `y` as a form `φ` over `𝓞 K`. Its log mass is at most `c`, as an integer `a` has the house
  -- `|a|`.
  let φ : _ → 𝓞 K := (↑) ∘ y
  have vanishes_iff (T : _ → ℤ) : φ ⬝ᵥ (↑) ∘ T = 0 ↔ y ⬝ᵥ T = 0 := by
    simp [← Int.cast_eq_zero (α := 𝓞 K), φ, dotProduct]
  have entry (x) : ‖φ x‖ ≤ ‖y x‖ := by simp [φ, Int.norm_eq_abs]
  have light := calc mass φ
    _ ≤ mass y := sum_le_sum fun x _ => entry x
    _ ≤ 2 ^ c := short
    _ ≤ exp c := by grw [← exp_one_pow, ← add_one_le_exp, one_add_one_eq_two]
  have kills (j : ι) : φ ⬝ᵥ R j = 0 := by rw [← value_eq, vanishes_iff, orthogonal]
  exact (vanishes_iff U).1 (span φ light kills)

open scoped Pointwise in
/-- Counts on two crossing bundles of chords lie in the span of few counts without the crossing, as
far as short integer vectors can tell. Suppose that every functional over `𝓞 K` gives four points
the distances of a tree (`¬HasNonTreeFunctional K`), fix `C`, let `r` be large and `n ≤ C r`. Let
`U` be a network (`IsNetwork`) on `n` chords along each diagonal of a square. There are fewer than
`2 ^ r` networks `Y i` on thin cycles with at most `n + r` chords at each corner, such that an
integer vector `y` of mass `∑ |y x| ≤ 2 ^ (C r)` that is orthogonal to them is orthogonal to
`U`. -/
theorem eventually_exists_thinCycles (C : ℕ) : ∀ᶠ r in atTop, ∀ n ≤ C * r,
    ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ}, IsNetwork (n • diagonals) U →
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → _), card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
          ∀ y : (Fin 4 → A) → ℤ, mass y ≤ 2 ^ (C * r) → (∀ i, y ⬝ᵥ Y i = 0) → y ⬝ᵥ U = 0 := by
  -- Use duality with a rate `ε < 1 / (4 C)`. It gives a constant `D`, and for large `r` the terms
  -- `ε n`, `ε C r` and `D` are at most `r / 4` each.
  obtain ⟨ε, ε_pos, small⟩ : ∃ ε > 0, C * ε < (1 / 4 : ℝ) := exists_pos_mul_lt (by norm_num) _
  obtain ⟨D, hull⟩ := (diagonals_isAsympRestriction_sides h ε_pos).exists_forall_imagesInHull ε_pos
  filter_upwards [(eventually_gt_atTop (4 * D)).natCast_atTop] with r large n hn A _ U network
  have quarter : ε * (C * r : ℕ) ≤ r / 4 := by
    grw [Nat.cast_mul, ← mul_assoc, mul_comm ε, small, mul_comm, mul_one_div]
  have share : ε * n ≤ r / 4 := by grw [hn, quarter]
  -- The `n`-th power of the diagonals lies in the hull of products of pairs of sides.
  set S := AddSubmonoid.closure (.range fun p => (wires (𝓞 K) (sides p), (1 : ℝ)))
  have power : ImagesInHull ε (ε * n + D) (wires (𝓞 K) (n • diagonals), n + ε * n) (n • S) := by
    simpa [mul_add, mul_comm] using hull n _ (Set.nsmul_mem_nsmul rfl)
  -- The log bound of a product is the number of its factors. So those that count are thin cycles.
  have thin (q) (mem : q ∈ n • (S : Set (TensorClass (𝓞 K) _ × ℝ)))
      (cheap : q.2 ≤ n + ε * n + (ε * n + D) + ε * (C * r : ℕ)) :
      ∃ m ∈ thinCycles (n + r), q.1 = wires (𝓞 K) m := by
    obtain ⟨k, factors⟩ : ∃ k : Fin 2 → ℕ, q = ∑ p, k p • (wires (𝓞 K) (sides p), 1) :=
      AddSubmonoid.mem_closure_range_iff_of_fintype.1 (AddSubmonoid.nsmul_subset le_rfl mem)
    have number := calc ((∑ p, k p : ℕ) : ℝ)
      _ = q.2 := by simp [factors]
      _ ≤ n + r := by linarith only [cheap, quarter, share, large]
    refine ⟨∑ p, k p • sides p, ⟨k, mod_cast number, rfl⟩, ?_⟩
    simp [factors, -Multiset.singleton_add]
  obtain ⟨ι, _, Y, few, networks, span⟩ := network.exists_orthogonal_of_imagesInHull power thin
  refine ⟨ι, inferInstance, Y, ?_, networks, span⟩
  -- There are fewer than `2 ^ r` of them, as `1 / 2 < log 2`.
  exact_mod_cast calc (card ι : ℝ)
    _ ≤ exp (ε * n + D) := few
    _ < exp (r * log 2) := exp_lt_exp.2 (by nlinarith [log_two_gt_d9, r.cast_nonneg (α := ℝ)])
    _ = 2 ^ r := by rw [exp_nat_mul, exp_log two_pos]

/-! ### Multiples of a crossing -/

/-- The rule by which crossings are removed. Take a network `U` on `n` chords along each diagonal of
a square, with an input from `A` at each corner and at most `2 ^ k` possible families of inputs.
For each integer `μ` there are fewer than `2 ^ r` networks `Y i` on thin cycles with at most `n + r`
chords at each corner, and integers `μ' i`, with `μ U = X + ∑ i, μ' i Y i + 2 ^ b Z` for some `Z`,
where the error `X` has absolute values at most `2 ^ (3 k + 1)`. This bound does not depend on `b`,
and the rule has content when `2 ^ b` is much larger: in `PatchLemma`, for data of `N` to `3 N` bits
(`N` is `n` there), the bound is at most `2 ^ (61 N)`, while `b / N` may be any constant. Multiples
are needed as the `μ' i` are arbitrary and the rule is applied again to the `μ' i Y i`. -/
def HasThinApproximation (n r k b : ℕ) : Prop :=
  ∀ {A : Type} [Fintype A] {U : (Fin 4 → A) → ℤ},
    IsNetwork (n • diagonals) U → card (Fin 4 → A) ≤ 2 ^ k → ∀ μ : ℤ,
      -- Networks `Y i`, their coefficients `μ' i`, the error `X` and the quotient `Z` by `2 ^ b`:
      ∃ (ι : Type) (_ : Fintype ι) (Y : ι → (Fin 4 → A) → ℤ) (μ' : ι → ℤ)
        (X Z : (Fin 4 → A) → ℤ),
        card ι < 2 ^ r ∧
        (∀ i, ∃ m ∈ thinCycles (n + r), IsNetwork m (Y i)) ∧
        (∀ x, |X x| ≤ 2 ^ (3 * k + 1)) ∧
        μ • U = X + ∑ i, μ' i • Y i + 2 ^ b • Z

/-- **Crossing.** Suppose that every functional over `𝓞 K` gives four points the distances of a tree
(`¬HasNonTreeFunctional K`). Fix `C`, let `r` be large, and let `n + r ≤ k` and `k + b ≤ C r`.
Modulo `2 ^ b`, each multiple of a network on `n` chords along each diagonal of a square, with at
most `2 ^ k` possible families of inputs, is a combination of fewer than `2 ^ r` networks on thin
cycles plus an error with absolute values at most `2 ^ (3 k + 1)` (`HasThinApproximation`). The
condition `n + r ≤ k` bounds the number and the values of these networks in terms of `k`, and
`k + b ≤ C r` keeps the integer vectors to be tested within the range of
`eventually_exists_thinCycles`. -/
theorem eventually_hasThinApproximation (C : ℕ) : ∀ᶠ r in atTop, ∀ n k b : ℕ,
    n + r ≤ k → k + b ≤ C * r → HasThinApproximation n r k b := by
  -- Let `I` be the set of inputs, and `H ⊆ ℝ ^ I` the sum of the lattice `2 ^ b ℤ ^ I` and the real
  -- span of the networks `Y i`. Its dual group consists of the `y / 2 ^ b` with `y ∈ ℤ ^ I`
  -- orthogonal to all `Y i`. Those with entries at most `1` have `∑ |y x| ≤ 2 ^ (k + b)`, so they
  -- are orthogonal to `μ U`. By transference `μ U` is within `(card I) ^ 3 ≤ 2 ^ (3 k)` of `H`, and
  -- rounding the real coefficients adds at most `∑ |Y i x| ≤ 2 ^ k 2 ^ (2 k)`.
  filter_upwards [eventually_exists_thinCycles h C]
    with r cycles n k b hk bits A _ U network inputs μ
  let I := Fin 4 → A
  obtain ⟨ι, _, Y, few, thin, orthogonal⟩ := cycles n (by omega) network
  -- Apply transference to the multiple `μ • U`.
  have relations (y : I → ℤ) (hy : ∀ x, |y x| ≤ (2 ^ b : ℕ)) (zero : ∀ i, y ⬝ᵥ Y i = 0) :
      y ⬝ᵥ μ • U = 0 := by
    have short := calc mass y
      _ = (∑ x, |y x| : ℤ) := by simp [mass, Int.norm_eq_abs]
      _ ≤ (card I * 2 ^ b : ℕ) := by grw [hy]; simp
      _ ≤ (2 ^ (C * r) : ℕ) := by grw [inputs, ← pow_add, bits]
    rw [dotProduct_smul, orthogonal y (mod_cast short) zero, smul_zero]
  obtain ⟨μ', Z, small⟩ := exists_abs_sub_le_of_orthogonal b.two_pow_pos relations
  -- There are fewer than `2 ^ k` networks, with at most `2 k` chords each.
  have value (i x) : |Y i x| ≤ 2 ^ (2 * k) := by
    obtain ⟨_, ⟨κ, le, rfl⟩, network⟩ := thin i
    exact (network.abs_le x).trans (pow_le_pow_right₀ one_le_two (by simp at le ⊢; omega))
  let X (x) := μ * U x - (∑ i, μ' i * Y i x + Z x * (2 ^ b : ℕ))
  have error (x) := calc |X x|
    _ ≤ card I ^ 3 + ∑ i, |Y i x| := small x
    _ ≤ (2 ^ k) ^ 3 + 2 ^ k * 2 ^ (2 * k) := by
      grw [value, sum_const, card_univ, nsmul_eq_mul, inputs, few, show r ≤ k by omega]
      simp
    _ = 2 ^ (3 * k + 1) := by ring
  exact ⟨ι, inferInstance, Y, μ', X, Z, few, thin, error, funext fun x => by simp [X]; ring⟩

end PlaneNet
