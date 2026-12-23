import Lib.NumberField.Prime.Weight
import New.Foundations.Place.Pairing
import New.Model.Gaussian.Model.Laws

/-!
# Lattices at the primes of a number field and the global index

This is the first file of step 4 (*Adelic model*); the plan and the glossary of the folder are in
the head of `Adelic.Main`. In `Lattices` read `Defs`, `BuiltFrom`, `StepLattice`, `Hadamard`.

This file defines the finite part of the slope inequality. `K` is a number field, and `W` is a
`K`-module whose subspaces `S ⊆ W ^ ι` have a real dimension with rank–nullity and `dim W = 1` (the
rank module of a Gaussian model `G`). The picture is `W = K ^ N` with dimensions and lengths divided
by `N`; at a prime `𝔭` with uniformiser `π`, `o` is the lattice of integral points of `W`, and
`lat S` is `S ∩ o ^ ι`. The weight of `𝔭` is `w_𝔭 = log N𝔭 / [K : ℚ]`. There are three definitions.
* `LocalLattices`, `GlobalLattices`: lattices `lat S n` in the role of `lat S + π ^ n o ^ ι`.
* `index`: the weighted length of `lat (t S) / t (lat S)` modulo `π ^ n`, for an integral matrix
  `t`.
* `pair`: the change in the degree of `S`, or of the steps of a filtration, if the Rees lattice
  `∑ π ^ (-a) lat x_a` of a filtration `x` of `W` replaces `o` in each coordinate.
-/

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule Matrix Finset
  Discrete.PartitionProfile

noncomputable section

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K}

/-- Lattices at the prime `𝔭`, the analogue of an integral model of `W` at `𝔭`. The picture is
`W = K ^ N` with `lat S n = S ∩ o ^ ι + π ^ n o ^ ι`, where `o` is the `N`-th power of a valuation
ring of `K̄` above `𝔭` and `ord_𝔭 π = 1`. The axioms are `π ^ n o ^ ι ≤ lat S n ≤ o ^ ι`,
`val (lat S n) = n (dim S - |ι|)`, compatibility in `n`, and `t (lat S n) ≤ lat T n` for integral
`t` with `t S ≤ T` (`IntegralStructure`). The lattices live in a `PlaceModule` over all algebraic
integers: a module with chosen submodules, their log volume `val` (the length relative to `o ^ ι`),
a base lattice `o` and operators `π ^ s` for integers `s`. All this commutes with the symmetries of
the Gaussian model `G`, whose module is `W`. -/
structure LocalLattices (G : GaussianModel K) (𝔭 : HeightOneSpectrum (𝓞 K))
    extends place : PlaceModule (𝓞 (AlgebraicClosure K)), place.IntegralStructure (𝓞 K) G.M where
  /-- The ideal `𝔭 ^ e` kills `o / π ^ e o`, that is, `𝔭 ^ e o ≤ π ^ e o`. -/
  pow_le_annihilator (e : ℕ) :
    𝔭.asIdeal ^ e ≤ (place.ballInterval e).annihilator.comap (algebraMap (𝓞 K) _)
  /-- The action of the symmetries on the lattices. -/
  placeAction : Symmetry →* place.symmetries
  /-- The map `S ↦ lat S n` commutes with the two actions. A sequence of lattices `lat S n` counts
  as a subspace of the `genericFibre`, as a subspace over the completion is the limit of such
  lattices. -/
  isEquivariant (g : Symmetry) :
    toIntegralStructure.IsEquivariant (G.action g) (place.rayAction (placeAction g))

/-- A factor `u ^ i` makes the values divisible by `π ^ (i e)`, where `e` is the order of `u` at `𝔭`
(`divisor`). Let `E`, `F` be the Rees lattices of `x`, `z` and let `t (S ∩ E ^ ι) ≤ F ^ κ`. Then
`u ^ i t` has its values in `π ^ (i e) F`, the Rees lattice of `z - i e`. -/
theorem LocalLattices.pow_smul_mem_reesHom {𝔭} (L : LocalLattices G 𝔭)
    {ι κ : Type} [Fintype ι] [Fintype κ] {t : Matrix κ ι (𝓞 K)}
    {S x z} (maps : t ∈ L.reesHom S x z) (u : 𝓞 K) (i : ℕ) :
    u ^ i • t ∈ L.reesHom S x (z.shift (-(i * divisor u 𝔭))) := by
  obtain ⟨e, order, mem⟩ := exists_divisor_eq u 𝔭
  have mem_pow : u ^ i ∈ 𝔭.asIdeal ^ (e * i) := by
    simpa only [pow_mul] using Ideal.pow_mem_pow mem i
  simpa [order, mul_comm] using L.smul_mem_reesHom maps (L.pow_le_annihilator _ mem_pow)

/-- A choice of lattices at each prime of the number field. -/
abbrev GlobalLattices (G : GaussianModel K) := ∀ 𝔭, LocalLattices G 𝔭

namespace GlobalLattices

variable (L : GlobalLattices G) {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The global index of the integral matrix `t` on `S`, read modulo `π ^ n` at the primes of the
finite set `s`: the sum `∑ w_𝔭 i_𝔭`, where `i_𝔭` (`truncatedIndex t S n`) is the length of
`lat (t S) n` modulo `t (lat S n) + π ^ n o ^ κ`. It imitates `log [lat (t S) : t (lat S)]`. For
`t = (a)`, `a ≠ 0`, and `S = W` the picture has `i_𝔭 = min (ord_𝔭 a) n`. -/
def index (s : Finset (HeightOneSpectrum (𝓞 K))) (n : ℕ) (t : Matrix κ ι (𝓞 K))
    (S : G.M.Sub ι) : ℝ :=
  ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).truncatedIndex t S n

variable {t : Matrix κ ι (𝓞 K)} {S : G.M.Sub ι}

/-- The index grows with the set of primes. -/
theorem index_mono {s s' n} (subset : s ⊆ s') : L.index s n t S ≤ L.index s' n t S :=
  sum_le_sum_of_subset_of_nonneg subset fun 𝔭 _ _ =>
    mul_nonneg 𝔭.normalizedLogNorm_pos.le ((L 𝔭).truncatedIndex_nonneg ..)

omit [NumberField K] in
/-- The index at a prime is invariant under the symmetries. -/
theorem truncatedIndex_app (𝔭) (g : Symmetry) :
    (L 𝔭).truncatedIndex t ((G.action g).app S) = (L 𝔭).truncatedIndex t S := funext fun n => by
  simp only [IntegralStructure.truncatedIndex, ← Hom.app_map, val_app,
    IntegralStructure.lattice_app ((L 𝔭).isEquivariant g)]
  rw [← app_ball ((L 𝔭).placeAction g), ← Hom.app_mapSup, val_app, app_ball]

theorem index_app (g : Symmetry) (s n) : L.index s n t ((G.action g).app S) = L.index s n t S := by
  simp only [index, truncatedIndex_app]

/-! ### Adelic boxes -/

variable (s : Finset (HeightOneSpectrum (𝓞 K))) (y : RealFiltration (G.M.Sub ι))
  (x : HeightOneSpectrum (𝓞 K) → G.M.Filtration)

/-- The sum `∑ w_𝔭 b_𝔭 (y, (x 𝔭) ^ ι)` of the local pairings over the primes of a finite set `s`.
Let the Rees lattice `Λ = ∑ π ^ (-a) lat (x 𝔭)_a` of a filtration `x 𝔭` of `W` take the place of
`o`. For `y = 1_S`, with the jump `1` on `S ⊆ W ^ ι` and `0` on the quotient, `b_𝔭` is the length of
`S ∩ Λ ^ ι` relative to `lat S`, and the sum is the change in the degree of `S`. If `x 𝔭` has the
single jump `a`, then `Λ = π ^ (-a) o` and the length is `a dim S`. In general these changes are
integrated over the steps of `y`, and the sum is the fall in the height of `y`. Example: in
`W = K ^ 2`, lengths divided by `2`, let `y` have the jump `1` on the line through `(1, 0)` and `x`
the jump `e ≥ 0` on that through `(1, c)`, with `0` on the quotients. Then
`b_𝔭 (y, x) = min e (ord_𝔭 c) / 2` for an integer `c ≠ 0`: the pairing measures how close two flags
are at `𝔭`. -/
def pair : ℝ := ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * (L 𝔭).pairing.pair y ((x 𝔭).pow ι)

/-- Raising the jumps of `y` by `c` adds `c` times the change in the degree of the whole space. -/
theorem pair_shift (c) :
    L.pair s (y.shift c) x = L.pair s y x + c * L.pair s (.indicator (⊤ : G.M.Sub ι)) x := by
  simp only [pair, FiltrationPairing.shift_left, mul_add, mul_sum, mul_left_comm c,
    sum_add_distrib]

/-- Lowering the jumps of `x 𝔭` by `c 𝔭` multiplies the lattice by `π ^ c 𝔭`, and so lowers the
degree by `∑ w_𝔭 c 𝔭` for each dimension. -/
theorem pair_indicator_shift_neg (c : _ → ℝ) (S : G.M.Sub ι) :
    L.pair s (.indicator S) (fun 𝔭 => (x 𝔭).shift (-c 𝔭)) =
      L.pair s (.indicator S) x - (∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * c 𝔭) * dim S := by
  simp [pair, Filtration.shift_pow, FiltrationPairing.shift_right,
    RealFiltration.mean_indicator, mul_sub, ← sub_eq_add_neg, sum_mul, mul_assoc]

end GlobalLattices


