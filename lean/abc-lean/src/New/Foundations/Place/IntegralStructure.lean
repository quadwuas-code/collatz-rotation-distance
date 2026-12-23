import New.Foundations.RankModule.Filtration
import New.Foundations.Place.GenericFibre

/-!
# Integral structures and the index of a matrix

In step 4 (adelic model) each subspace over a number field gets its integral points at a prime. This
file defines such an assignment, an *integral structure* `L`, and the *index*, which measures its
failure to commute with images and enters the term of a prime in the slope inequality. The model: a
subspace `S` of `ℚ ^ ι` has the lattices `lat S n = (S ∩ o ^ ι) + π ^ n o ^ ι`, with `o = ℤ_p`,
`π = p`. In general a ring `O` (here `ℤ`) maps to a ring `K` (here `ℚ`), the scalars of the
subspaces (`M`, a rank module), and to a ring `R` (here `ℤ_p`), the scalars of the lattices (`P`, a
place module). So a matrix `t` over `O` acts on both sides, as `t.mapAlgebraMap K` and
`t.mapAlgebraMap R`. In step 4, `K` is a number field, `O = 𝓞 K`, and `R` holds all algebraic
integers, so that `𝔽̄_p` acts on `o / π o`. Then `o` is no discrete valuation ring: picture a
valuation ring `V` of `K̄` above the prime, with `V / π ^ s V` of length `s`. The ring `V / π V` is
no field, but it contains `𝔽̄_p`.

One has `t (lat S n) + π ^ n o ^ κ ≤ lat (t S) n`, and the index of `t` on `S` modulo `π ^ n` is the
length of the quotient (`truncatedIndex`). Main results: it grows with `n` (`truncatedIndex_mono`),
its supremum is the index (`index`), and it bounds the error when conditions on `t S` or on
`S ∩ ker t` are counted on `S` (`conditions_map_sub_mem_Icc`, `conditions_infKer_sub_mem_Icc`).
`Place.Reduction` comes next.
-/

open ValuedModule RankModule MetricLattice Matrix

variable {O K R : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

namespace PlaceModule

variable (O) in
/-- Let `M` be a rank module over a ring `K` and `P` a place module over a ring `R`, both
`O`-algebras. An integral structure imitates `S ↦ S ∩ ℤ_(p) ^ ι` for subspaces `S` of `ℚ ^ ι`, read
modulo the powers of `p`. It is a `Reduction` of `M` to the generic fibre of `P`. Here that word
only names the following three fields; the map itself plays the passage from `ℚ` to `ℚ_p`.
* `app`: each subspace `S` has a ray (`IsRay`) of lattices `lat S n`.
* `isLax`: a matrix over `O` that maps `S` into `T` maps `lat S n` into `lat T n`.
* `val_sub`: differences of dimensions are preserved, so the ray of `S` has the rank `dim S`. -/
structure IntegralStructure (P : PlaceModule R) (M : RankModule K) extends
  M.Reduction (algebraMap O R) P.genericFibre

namespace IntegralStructure

variable {P : PlaceModule R} {M : RankModule K} (L : P.IntegralStructure O M)

/-- The lattice `lat S n`, the member at depth `n` of the ray of `S`. It plays
`(S ∩ o ^ ι) + π ^ n o ^ ι`. -/
def lattice (S : M.Sub ι) : ℕ → P.Sub ι := (L.app S).1

theorem isRay (S : M.Sub ι) : IsRay (L.lattice S) := (L.app S).2

/-- The ray of `S` has the rank `dim S`: the log volume of `lat S n` is `n (dim S - |ι|)`. -/
theorem val_lattice (S : M.Sub ι) (n : ℕ) : val (L.lattice S n) = n * (dim S - Fintype.card ι) :=
  L.dim_app S ▸ val_ray (L.app S) n

/-- A matrix over `O` that maps one subspace into another does the same to their lattices. -/
theorem isLax_lattice (n : ℕ) : IsLax (algebraMap O R) (L.lattice · n) :=
  ⟨fun t _ _ maps => mem_hom_ray_iff.1 (L.isLax.mem_hom t maps) n⟩

variable {L} in
/-- If `L` is equivariant for a map `φ` on the subspaces and a symmetry `g` of the place module,
then `lat (φ S) n = g (lat S n)`. -/
theorem lattice_app {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) (S : M.Sub ι) (n : ℕ) :
    L.lattice (φ.app S) n = g.1.app (L.lattice S n) := congr(($(equivariant S)).1 n)

/-- The lattices of the zero subspace are the balls. -/
theorem lattice_bot (n : ℕ) : L.lattice (⊥ : M.Sub ι) n = P.ball n ι := congr(($L.app_bot).1 n)

/-! ### The index -/

section Index

variable (t : Matrix κ ι O) (S : M.Sub ι)

/-- The index modulo `π ^ n` of the matrix `t` on `S`:
`val (lat (t S) n) - val (t (lat S n) + B_n)`, with `B_n = π ^ n o ^ κ`. It imitates the length of
`lat (t S) / t (lat S)` modulo `π ^ n`. For `t = (a)`, `a ≠ 0`, on the line `S = K` it is the
minimum of `n` and the order of `a`. -/
noncomputable def truncatedIndex (n : ℕ) : ℝ :=
  val (L.lattice (S.map (t.mapAlgebraMap K)) n) - val
    ((L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ))

/-- The index of the matrix `t` on `S`, the supremum over `n` of the indices modulo `π ^ n`. It
imitates the length of `lat (t S) / t (lat S)`, so it is the logarithm of a group index, in the unit
in which `o / π o` has length one. For `t = (a)`, `a ≠ 0`, on `S = K` it is the order of `a`.

In finite rank the indices modulo `π ^ n` are bounded. With real dimensions they are means over
infinitely many lines, and the axioms give no bound. If there is none, `⨆` has the junk value `0`,
so the theorems on `index` assume `HasFiniteIndex`. Step 4 deduces the bound from its height on
subspaces (`AdelicModel.Presentation.hasFiniteIndex`). -/
noncomputable def index : ℝ := ⨆ n, L.truncatedIndex t S n

/-- The index of `t` on `S` is finite: the indices modulo the `π ^ n` are bounded. -/
abbrev HasFiniteIndex : Prop := BddAbove (.range (L.truncatedIndex t S))

-- `Y[m]`: the solutions of `t x ≡ 0` modulo `π ^ m` in `lat S m`. `Z[m]`: `lat (S ∩ ker t) m`.
local notation:max "Y[" m "]" =>
  Sub.infComap (lattice L S m) (Matrix.mapAlgebraMap R t) (ball P (m : ℕ) κ)
local notation:max "Z[" m "]" => lattice L (Sub.infKer S (Matrix.mapAlgebraMap K t)) m

/-- The image of the integral points of `S` lies in those of `t S`:
`t (lat S n) + π ^ n o ^ κ ≤ lat (t S) n`. -/
theorem mapSup_lattice_le (n : ℕ) : (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) ≤
    L.lattice (S.map (t.mapAlgebraMap K)) n := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).mapSup_le S t ⊥

/-- The integral points of `S ∩ ker t` solve `t x ≡ 0` modulo `π ^ n`. -/
theorem lattice_infKer_le (n : ℕ) : Z[n] ≤ Y[n] := by
  simpa only [lattice_bot] using! (L.isLax_lattice n).le_infComap S t ⊥

theorem truncatedIndex_nonneg (n : ℕ) : 0 ≤ L.truncatedIndex t S n :=
  sub_nonneg.2 (val_mono (L.mapSup_lattice_le t S n))

/-! ### The index in counts of conditions

In this section the index is always read modulo a power of `π` (`truncatedIndex`), modulo `π ^ n`
if no other power is named. -/

variable {n k : ℕ}

/-- The congruences `t x ≡ 0` modulo `π ^ n` impose `n dim (t S)` conditions, less the index. -/
theorem conditions_lattice (n : ℕ) : (L.lattice S n).conditions (t.mapAlgebraMap R) (P.ball n κ) =
    n * dim (S.map (t.mapAlgebraMap K)) - L.truncatedIndex t S n := by
  rw [Sub.conditions, truncatedIndex, val_lattice, val_ball, Int.cast_natCast]
  ring

/-- **Conditions on an image.** Let `D` contain `π ^ n o ^ ρ`. Then `u y ∈ D` imposes no fewer
conditions on `lat (t S)` than `u t x ∈ D` on `lat S`, and more by at most the index of `t`. -/
theorem conditions_map_sub_mem_Icc {D} (deep : P.ball n ρ ≤ D) (u : Matrix ρ κ O) :
    (L.lattice (S.map (t.mapAlgebraMap K)) n).conditions (u.mapAlgebraMap R) D -
      (L.lattice S n).conditions ((u * t).mapAlgebraMap R) D ∈
        Set.Icc 0 (L.truncatedIndex t S n) := by
  simp only [Matrix.map_mul, Sub.conditions, ← Sub.mapSup_mapSup (mem_hom_of_le_ball le_rfl deep _)]
  exact Sub.conditions_sub_mem_Icc (L.mapSup_lattice_le t S n)

/-- **The index on kernels.** The log volume of the solutions of `t x ≡ 0` modulo `π ^ n` in
`lat S n` exceeds that of `lat (S ∩ ker t) n` by the index, by rank–nullity. -/
theorem truncatedIndex_eq_val_infComap_sub (n : ℕ) :
    L.truncatedIndex t S n = val Y[n] - val Z[n] := by
  have count := L.conditions_lattice t S n
  rw [Sub.conditions_eq, val_lattice, ← dim_map_add_dim_infKer (t.mapAlgebraMap K) S] at count
  linear_combination count + L.val_lattice (S.infKer (t.mapAlgebraMap K)) n

/-- Modulo `π ^ n` the solutions of `t x ≡ 0` modulo `π ^ (n + k)` contain `lat (S ∩ ker t) n`. -/
theorem lattice_infKer_le_sup_ball (n k : ℕ) : Z[n] ≤ Y[n + k] ⊔ P.ball n ι := calc
  _ = Z[n + k] ⊔ P.ball n ι := ((L.isRay _).sup_ball le_self_add).symm
  _ ≤ Y[n + k] ⊔ P.ball n ι := sup_le_sup_right (L.lattice_infKer_le t S _) _

/-- Modulo `π ^ n` the solutions of `t x ≡ 0` modulo `π ^ (n + k)` exceed `lat (S ∩ ker t) n` by the
growth of the index from `k` to `n + k`. -/
theorem truncatedIndex_add_sub : L.truncatedIndex t S (n + k) - L.truncatedIndex t S k =
    val (Y[n + k] ⊔ P.ball n ι) - val Z[n] := by
  rw [(L.isRay S).val_infComap_sup_ball _ isRay_ball rfl]
  simp only [truncatedIndex_eq_val_infComap_sub, val_lattice, Nat.cast_add]
  ring

/-- **The index modulo `π ^ n` is monotone** in `n`, as its growth is an excess of lattices. -/
theorem truncatedIndex_mono : Monotone (L.truncatedIndex t S) := fun k m le => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' le
  rw [← sub_nonneg, truncatedIndex_add_sub, sub_nonneg]
  exact val_mono (L.lattice_infKer_le_sup_ball t S n k)

/-- **Conditions on a kernel.** On `lat S` impose `t x ≡ 0` modulo `π ^ (n + k)` and `uⱼ x ≡ 0`
modulo lower powers `π ^ dⱼ`, `dⱼ ≤ n`. One expects `(n + k) dim (t S)` conditions and those of `u`
on `lat (S ∩ ker t)`. There are fewer, by a number between the indices (`truncatedIndex`) of `t`
modulo `π ^ k` and modulo `π ^ (n + k)`. Example: for `t = (c)` of order `m`, `u = (1)` and `d = n`
on `S = K` one expects `n + k` and finds `max (n + k - m) n`. -/
theorem conditions_infKer_sub_mem_Icc {d : ρ → ℕ} (le : ∀ j, d j ≤ n) (u : Matrix ρ ι O) :
    (n + k : ℕ) * dim (S.map (t.mapAlgebraMap K)) +
        Z[n].conditions (u.mapAlgebraMap R) (.box fun j => P.ball (d j) Unit) -
      (L.lattice S (n + k)).conditions ((t.fromRows u).mapAlgebraMap R)
        (.box fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) ∈
        Set.Icc (L.truncatedIndex t S k) (L.truncatedIndex t S (n + k)) := by
  -- The lattice of the right sides is the ball for `t` beside the lattice `D` for `u`.
  set D : P.Sub ρ := .box fun j => P.ball (d j) Unit
  have split : .box (fun j => P.ball (Sum.elim (fun _ => n + k) d j : ℕ) Unit) =
      (P.ball (n + k : ℕ) κ).directSum D := by
    rw [ball_eq_box (ι := κ)]
    exact Sub.box_sum _
  -- Modulo `π ^ n` the solutions `Y[n + k]` contain `Z[n]` and exceed it by `i (n + k) - i k`. So
  -- the numbers `c` of conditions of `u` on the two differ by no more.
  set i := L.truncatedIndex t S
  let c (X : P.Sub ι) := X.conditions (u.mapAlgebraMap R) D
  have same : c (Y[n + k] ⊔ P.ball n ι) = c Y[n + k] := by
    simp only [c, Sub.conditions, sup_ball_mapSup _ _ (ball_le_box le), D]
  have near : c Y[n + k] - c Z[n] ∈ Set.Icc 0 (i (n + k) - i k) := by
    rw [← same, truncatedIndex_add_sub]
    exact Sub.conditions_sub_mem_Icc (L.lattice_infKer_le_sup_ball t S n k)
  -- Impose `t` on `lat S`, which costs `i (n + k)` conditions fewer than expected, then `u` on the
  -- solutions. The expected numbers `(n + k) dim (t S)` cancel.
  convert_to i (n + k) - (c Y[n + k] - c Z[n]) ∈ _
  · simp only [split, fromRows_map, Sub.conditions_fromRows, conditions_lattice, c, i]
    ring
  -- This lies between `i k` and `i (n + k)`.
  exact ⟨le_sub_comm.1 near.2, sub_le_self _ near.1⟩

/-- The index of `u` on `t S` is at most that of `u t` on `S`. -/
theorem truncatedIndex_map_le (u : Matrix ρ κ O) :
    L.truncatedIndex u (S.map (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (u * t) S n := by
  -- Both are excesses of the lattice of `u t S`. On the left it is over the image of `lat (t S)`,
  -- on the right over that of the smaller `t (lat S) + B_n`.
  simp only [truncatedIndex, Sub.map_map, Matrix.map_mul,
    ← Sub.mapSup_mapSup (mem_hom_of_le_ball (φ := n) le_rfl le_rfl _)]
  exact sub_le_sub_left (val_mono (Sub.mapSup_mono (L.mapSup_lattice_le t S n) le_rfl)) _

/-- The index of `u` on `S ∩ ker t` is at most that of `t` and `u` together on `S`. -/
theorem truncatedIndex_infKer_le (u : Matrix ρ ι O) :
    L.truncatedIndex u (S.infKer (t.mapAlgebraMap K)) n ≤ L.truncatedIndex (t.fromRows u) S n := by
  -- Both are excesses over the lattice of `S ∩ ker t ∩ ker u`. On the left `u x ≡ 0` is solved in
  -- `Z[n]`, on the right in the larger `Y[n]`.
  have split : P.ball n (κ ⊕ ρ) = (P.ball n κ).directSum (P.ball n ρ) := Sub.box_sum _
  simp only [truncatedIndex_eq_val_infComap_sub, fromRows_map, split, Sub.infKer_fromRows,
    Sub.infComap_fromRows]
  exact sub_le_sub_right (val_mono (Sub.infComap_mono (L.lattice_infKer_le t S n) le_rfl)) _

end Index

end IntegralStructure

end PlaceModule

