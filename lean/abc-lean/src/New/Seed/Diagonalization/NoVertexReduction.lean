import Lib.Growth.Exponential
import New.Seed.Diagonalization.NodeSurface
import New.Seed.Diagonalization.Evaluator
import New.Seed.Diagonalization.PatchEvaluation

/-!
# The diagonal argument: vertices cannot always be reduced

This file has the main theorem of the folder `Diagonalization`, the second half of step 1 (Seed).
`ReducesVertices g t₀ t` says that values modulo one of planar vertex models (`DiscModel`) of size
`t₀`, the number of bits of names and exponents, are close to such values for size `t` with `g`
times fewer sites. Main result (`exists_not_reducesVertices`): for some `g` it is false that, for
all large sizes and all `l`, the sites can be divided by `g ^ l` while the size grows by the factor
`z = 16 ^ l`. `New.Seed.Main` sets this against `VertexReduction.Main`.

*Why a ring of nodes.* The idea is Cantor's, as in the time hierarchy theorem: a circuit evaluates a
model given by its table of sites and adds `1/4`; being a disc model itself, it can be reduced and
fed its own table. The reduced model is only shown to exist, so its table is an input. But a reduced
model of size `t` has up to `2 ^ (t ^ 4 / 4)` sites, and a disc model of a smaller size has fewer
than `2 ^ t` legs to receive them. Nor can its own table be built into the gates, as gates of
`t ^ 4 + 8` bits make a model of size `16 t`, whose reduction has a longer table still. So take
`2 ^ k` processors (*nodes*) with `k = t ^ 4`, which run one circuit of size polynomial in `z` and
hold one row each. All copies reduce to copies of one model, so one table describes the whole: its
rows are *tiles*, sites placed at every node. To test that edges match, nodes exchange *words* of
bits. These become edges between the copies, so the glued graphs are not planar, but have one handle
for each word at most; such a table is a *surface*.

*The two maps.* A *local value* (`IsLocalValue`) is a number modulo one that the nodes compute from
their data by guessing, exchanging words and running small circuits. If vertices can be reduced,
each local value is within `1/8` of the value of a surface (`exists_isSurface_of_isLocalValue` in
`NodeSurface`). Conversely, the value of a surface plus `1/4` is a local value: the nodes guess a
sorted list of the sites of each graph (`Diagonalization.Defs`, `Listing`).

*Why two reductions.* Let each node list `b` entries. Its words have more than `b` bits, each bit is
a leg of a copy, and a reduction stops at four sites for each leg. So the surface may have `C b`
sites for each node, for a fixed factor `C > 1`, and an evaluator that lists all sites cannot
evaluate its own reduction. A second evaluator with a much shorter list closes the loop:

    Φ  —reduce→  𝒬₁  —add 1/4→  Ψ  —reduce→  𝒬₂.

| object | for each node            | value at the table `𝒬₂`                              |
|--------|--------------------------|------------------------------------------------------|
| `Φ`    | lists `long` entries     | `x₂ + 1/4`, as the sites of `𝒬₂` fit into the list   |
| `𝒬₁`   | up to `C * long` sites   | `x₁`, near that of `Φ`                               |
| `Ψ`    | lists `short` entries    | `x₁ + 1/4`, as only the ports of `𝒬₁` are listed     |
| `𝒬₂`   | up to `C * short` sites  | `x₂`, near that of `Ψ`                               |

`Φ` lists *long* entries, and `Φ 𝒬` is the value of the surface `𝒬` at its own table, plus `1/4`, if
all sites fit into the list (`exists_isLocalValue_add_quarter` in `Evaluator`). They need not for
`𝒬₁`, with up to `C * long`. But its graphs have small genus, so they fall into small patches with
few ports. `Ψ`, the value of `𝒬₁` plus `1/4`, lists only these, in *short* entries
(`PeriodicVertexModel.isLocalValue` in `PatchEvaluation`). It has the table of `𝒬₁` in its gates,
which is allowed as `𝒬₁` is fixed before and `𝒬₂` gets a larger size. Now `𝒬₂` has up to `C * short`
sites, which fit into the long list. Let `x₁, x₂` be the values of `𝒬₁, 𝒬₂` at the table `𝒬₂`. The
first reduction puts `x₁` within `1/8` of `Φ 𝒬₂ = x₂ + 1/4`, the second `x₂` within `1/8` of
`Ψ 𝒬₂ = x₁ + 1/4`. This is absurd modulo one. Read `Diagonalization.Defs` (with the glossary),
`Listing`, `Evaluator`, `PatchEvaluation`, `NodeSurface` and this file.
-/

open Circuit

namespace PlaneNet

/-! ### Sizes

All bounds are levels of a scale `σ` (`GrowthScale`), powers of `z` with `σ s ^ 2 ≤ σ (s + 1)`. As
`z ^ 8 ≤ k ≤ z ^ 24`, polynomial in `z` and polynomial in `k` mean the same. If the nodes sort `b`
letters each, words have `b * σ 40` bits, and the local value reduces to a surface with `b * σ 43`
sites for each node (`exists_isSurface_of_isLocalValue`); so `C = σ 43`. The levels up to `52`
depend on each other, and those from `60` to `1000` only leave room.

| level         | what it bounds                                | what forces it                 |
|---------------|-----------------------------------------------|--------------------------------|
| `0`           | `k`, bits of a datum, variables of a term     | `k ≤ z ^ 24`                   |
| `40`          | input bits, words read and genus of a node    | holds a row and its number     |
| `43`          | sites left for each sorted letter             | four sites for each leg        |
| `44`          | `long / short`                                | above `σ 43`                   |
| `45`          | sites of `𝒬₁` for each letter that `Ψ` sorts  | at least `σ 44 * σ 43`         |
| `47`          | the gain `G` of the patches, from below       | far above `σ 45` and `σ 40`    |
| `52`          | `short`; letters of a patch                   | polynomial in `G`              |
| `60`          | `b`                                           | room                           |
| `70`          | bits of a word, power of `1/2` at a node      | room; at most `2 ^ k`          |
| `900`, `1000` | bits of a guess; gates of a node              | room                           |
| `1100`        | vertices that draw the circuit of a node      | the factor of reduction        |

Here `b` is *short* `= σ 52` for `Ψ`, which sorts the ports of patches, and *long* `= σ 52 * σ 44`
for `Φ`, which sorts all letters. All other levels bound parts of circuits and codes. Two
inequalities carry the argument. `Φ` needs `4 v < long` for a surface with `v` sites at each node;
this fails for `𝒬₁`, where `v = long * σ 43`, and holds for `𝒬₂`, where `v = short * σ 43`. And `Ψ`
needs only `v ≤ short * σ 45`, as there are about `8 v / G` ports
(`PeriodicVertexModel.isLocalValue`). -/

/-! ### The diagonal -/

/-- Two points of `ℝ / ℤ` are not both within `1/8` of the other one plus `1/4`. -/
theorem not_near_add_quarter {x y : UnitAddCircle} (near : ‖y - (x + (1 / 4 : ℝ))‖ ≤ 1 / 8) :
    ¬‖x - (y + (1 / 4 : ℝ))‖ ≤ 1 / 8 := by
  intro near'
  have sum : y - (x + (1 / 4 : ℝ)) + (x - (y + (1 / 4 : ℝ))) = -(1 / 2 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, AddCircle.coe_add]
    abel
  have half := norm_add_le_of_le near near'
  rw [sum, norm_neg, AddCircle.norm_half_period_eq] at half
  norm_num at half

/-- **The diagonal argument.** Let `t₀ ≤ t₁ ≤ t₂` be sizes, and let the bounds `σ s` of a scale
(`GrowthScale`) run from `t₂ ^ 4 ≤ σ 0` to `σ 1100 ≤ 2 ^ t₀`. Then the number of sites of disc
models cannot be divided by `σ 1100` twice, while the size goes from `16 t₀` to `t₁` and from
`16 t₁` to `t₂` (`ReducesVertices`).

The circuit at a node is drawn with at most `σ 1100` vertices, so it is a disc model of size `16 t`
for each `t ≥ t₀` (`exists_eq_sum_valueModOne`). In the words of the head of this file, the first
reduction is for `Φ` and the second for `Ψ`, whose gates read the number of a tile of `𝒬₁`. There
are `2 ^ k` nodes for `k = t₂ ^ 4`, one for each row of `𝒬₂`. The number `σ 40` of input bits of a
node is a power of two, so that they can be numbered in binary. -/
theorem not_reducesVertices_twice {σ : GrowthScale} {t₀ t₁ t₂ : ℕ} (le_t₁ : t₀ ≤ t₁)
    (le_t₂ : t₁ ≤ t₂) (bottom : t₂ ^ 4 ≤ σ 0) (top : σ 1100 ≤ 2 ^ t₀) (power : (σ 40).isPowerOfTwo)
    (reduces₁ : ReducesVertices (σ 1100) (16 * t₀) t₁) :
    ¬ReducesVertices (σ 1100) (16 * t₁) t₂ := by
  -- Take the function that adds `1/4` to the value of a surface. Reduce it, add `1/4` and reduce
  -- again: the new surface fits into the input, where it is near its value plus `1/2`.
  intro reduces₂
  -- The two surfaces have the sizes `t₁` and `t₂`, so data of about `t₁ ^ 4` and `k` bits. There
  -- are `2 ^ k` nodes.
  set k := t₂ ^ 4
  have ⟨le_k, narrow⟩ : t₂ ≤ k ∧ t₁ ^ 4 ≤ k :=
    ⟨Nat.le_self_pow four_ne_zero _, Nat.pow_le_pow_left le_t₂ 4⟩
  have small {t : ℕ} (ht : t₀ ≤ t) : σ 1100 ≤ 2 ^ t := by grw [top, ht]
  have room : σ 70 ≤ 2 ^ k := (σ.mono (by omega)).trans (small (by omega))
  -- The numbers below `σ 40` have binary codes.
  obtain ⟨_, leg⟩ : ∃ _ : HasCode (Fin (σ 40)), size (Fin (σ 40)) ≤ σ 0 := by
    obtain ⟨r, legs⟩ := power
    have r_le : r ≤ k := (Nat.pow_le_pow_iff_right one_lt_two).1 (legs ▸ room.trans' (by level))
    rw [legs]
    exact ⟨inferInstance, by grw [size_fin_two_pow, r_le, bottom]⟩
  -- A node has `σ 40` bits of input. Words have `short` or `long` items, and words of `b` items
  -- give `b * σ 43` sites for each node. A surface from long words is evaluated with short ones,
  -- and conversely.
  let short := σ 52
  let long := σ 52 * σ 44
  have short_mem : short ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨show σ 40 + 1 ≤ σ 52 by level, σ.mono (by omega)⟩
  have long_mem : long ∈ Set.Ioc (σ 40) (σ 60) :=
    ⟨short_mem.1.trans_le (Nat.le_mul_of_pos_right _ (σ.one_le _)), by level⟩
  have short_fits : short * σ 43 * 4 < long :=
    calc _ < short * (σ 43 * 5) := by grind [Nat.mul_pos (σ.one_le 52) (σ.one_le 43)]
      _ ≤ long := Nat.mul_le_mul_left _ (by level)
  have long_fits : long * σ 43 ≤ short * σ 45 :=
    (mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (by level))
  -- Local values with long words reduce to surfaces of size `t₁`. Those with short words, and
  -- gates that hold the number of a tile of these, reduce to surfaces of size `t₂`.
  obtain ⟨c₁, few₁ : c₁ ≤ t₁, cap₁, halves₁, shrink₁⟩ :=
    exists_isSurface_of_isLocalValue reduces₁ top ⟨narrow, bottom⟩ long_mem
  obtain ⟨c₂, few₂ : c₂ ≤ t₂, cap₂, halves₂, shrink₂⟩ :=
    exists_isSurface_of_isLocalValue (k := k) reduces₂ (small le_t₁) ⟨le_rfl, bottom⟩ short_mem
  have sizes₁ : HasEvaluatorSizes k (t₁ ^ 4) short σ cap₁ :=
    ⟨by omega, leg, short_mem, halves₁, room⟩
  have sizes₂ : HasEvaluatorSizes k k long σ cap₂ :=
    ⟨by omega, leg, long_mem, halves₂, room⟩
  -- The legs of a node have room to spell its number and a row of a table of tiles.
  have record_fits : size (TileRecord k (σ 40) c₂) ≤ σ 40 :=
    sizes₂.size_tileRecord_le.trans (σ.mono (by omega))
  -- Now the diagonal. The function `Φ` reads a surface of the second kind from its input and adds
  -- `1/4`. Reduce `Φ` to a surface `𝒬₁`, evaluate this with short words, and reduce again.
  obtain ⟨Φ, evaluator : IsLocalValue _ σ (long * σ 40) Φ, universal⟩ :=
    exists_isLocalValue_add_quarter sizes₂ short_fits
  obtain ⟨𝒬₁, surface₁ : 𝒬₁.IsSurface cap₁ (long * σ 43), near₁⟩ := shrink₁ record_fits evaluator
  have evaluated : IsLocalValue _ σ (short * σ 40)
      fun α : PeriodicVertexModel k (σ 40) k c₂ => 𝒬₁.valueModOne cap₁ α + (1 / 4 : ℝ) :=
    𝒬₁.isLocalValue sizes₁ long_fits surface₁
  obtain ⟨𝒬₂, surface₂ : 𝒬₂.IsSurface cap₂ (short * σ 43), near₂⟩ := shrink₂ record_fits evaluated
  -- At the input `𝒬₂`, the value of each surface is near that of the other plus `1/4`.
  let x₁ := 𝒬₁.valueModOne cap₁ 𝒬₂
  let x₂ := 𝒬₂.valueModOne cap₂ 𝒬₂
  have first : ‖x₁ - (x₂ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := universal 𝒬₂ surface₂ ▸ near₁ 𝒬₂
  have second : ‖x₂ - (x₁ + (1 / 4 : ℝ))‖ ≤ 1 / 8 := near₂ 𝒬₂
  exact not_near_add_quarter second first

open Filter in
/-- **Vertices cannot be reduced at every rate.** For some `g ≥ 2` it is false that, for all large
`t` and all `l`, the number of sites of planar vertex models (`DiscModel`) of size `t` can be
divided by `g ^ l` while the size grows to `16 ^ l * t` (`ReducesVertices`). Put `z = 16 ^ l` and
take the bounds `σ s = z ^ (24 τ s)` for any fixed scale `τ` (`GrowthScale.exp`). Then
`σ 1100 = g ^ l = 2 ^ (b l)` for `g = 2 ^ b` and `b = 96 τ 1100`. Use `not_reducesVertices_twice` at
the sizes `t₀ = b l`, `t₁ = 16 z t₀` and `t₂ = 16 z t₁`; for large `l` we have `t₂ ≤ z ^ 6`. -/
theorem exists_not_reducesVertices :
    ∃ g ≥ 2, ¬∀ᶠ t in atTop, ∀ l : ℕ, ReducesVertices (g ^ l) t (16 ^ l * t) := by
  -- Fix a scale `τ`. Take `z = 16 ^ l` for a large `l`, and the powers of `z ^ 24` with the
  -- exponents `τ s`. Then the top of the scale is `g ^ l` for a fixed `g = 2 ^ b`.
  obtain ⟨τ⟩ : Nonempty GrowthScale := ⟨.slowest⟩
  let b := 96 * τ 1100
  have pos : 1 ≤ b := by grind [τ.one_le 1100]
  refine ⟨2 ^ b, Nat.one_lt_two_pow (by omega), fun shrinks => ?_⟩
  obtain ⟨T, shrinks⟩ := eventually_atTop.1 shrinks
  let l := b + T + 16
  let z := 16 ^ l
  have large : l < z := Nat.lt_pow_self (by omega)
  obtain ⟨X, base⟩ : ∃ X, z ^ 24 = X + 2 :=
    Nat.exists_eq_add_of_le' (Nat.one_lt_pow (by omega) (by omega))
  let σ := τ.exp (X + 2)
  have binary (s) : σ s = 2 ^ (96 * τ s * l) := by
    change (X + 2) ^ τ s = _
    rw [← base, show 96 * τ s * l = 4 * l * 24 * τ s by ring, pow_mul, pow_mul, pow_mul]
    rfl
  -- Start at the size `b l`, as `σ 1100 = 2 ^ (b l)`, and reduce twice.
  have grows (t) : t ≤ z * (16 * t) := le_mul_of_one_le_of_le (by omega) (by omega)
  have reduces {t} (ht : b * l ≤ t) : ReducesVertices (σ 1100) (16 * t) (z * (16 * t)) := by
    rw [binary, pow_mul]
    exact shrinks _ (by grw [← ht, ← pos]; omega) l
  refine not_reducesVertices_twice (grows _) (grows _) ?_ (binary 1100).le ⟨_, binary 40⟩
    (reduces le_rfl) (reduces (grows _))
  -- The last size has six factors, each at most `z`.
  calc _ = (16 * 16 * b * l * z * z) ^ 4 := by ring
    _ ≤ (z * z * z * z * z * z) ^ 4 := by gcongr <;> omega
    _ = z ^ 24 := by ring
    _ ≤ σ 0 := base.trans_le (τ.add_two_le_pow 0 X)

end PlaneNet
