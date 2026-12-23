import New.Lift.DigitPoint.Frobenius
import New.Lift.DigitPoint.SmallIntegers

/-!
# Pairs of large boxes

This is the first file of `New.Lift.Residue` (step 6, *Lift*); the plan and the glossary of the
folder are in `Residue.Main`. By `DigitPoint.SmallIntegers`, random integers in large boxes, though
far smaller than a large prime `P`, act on digit filtrations nearly as uniform residues modulo
powers of `P`: weights on `j` digits over `(l, l']` have the squared norm at most a multiple of
`j log (l' / l)`, free of `P`, and a box of large but fixed side nearly supplies it
(`eventually_hasFullNorm_boxRep`). This file shows the same for pairs of boxes. Let `R` be a ring
with a `ℤ`-basis and a map to the integers of a number field `F`, in use `ℤ` or `𝓞 F`. Let
independent `X`, `Y` in `R` fill boxes of sides
`q ^ 6`, `q ^ 4` (`IsBoxPair`; the scale `q` is in use a large power of the fixed prime `p`).
Any short variable that depends on finitely many sites (`DependsOnFinite`) can be spread in this way
by adding noise (`exists_isBoxPair`). Main result (`eventually_hasFullNorm_taylorCoordsAt`): for
fixed digit weights of compact support, fixed `N` and `q = p ^ i` with `i` large, the pairs `(X + u
Y, Y)` have full norm up to `1 / i ^ N`, uniformly in `u ∈ 𝓞 F`.
-/

open NumberField Function Discrete ModP DigitProfile Filter Module LatticeBox
open scoped NNReal Topology

noncomputable section

namespace FiltrationCone

variable {R δ : Type} [CommRing R] [Fintype δ] {ω : Basis δ ℤ R} {q M r : ℕ}
  {S X Y : SampleSpace → R}

/-- A variable `S` that fills a box of side `M` with the margin `r` (`FillsBox`) is nearly
determined by its class `U` modulo `M`: the points `info A S` and `info A U`, whose squared norms
are the entropies, are within `2 √d / k` for every real `k ≥ 1` with `r ≤ M / k ^ 4`, where `d` is
the rank of `R`. -/
theorem _root_.LatticeBox.FillsBox.dist_info_le {F} [Field F] [NumberField F] {A : FiltrationCone F}
    [NeZero M] (fills : FillsBox ω M r S) {k : ℝ} (one_le : 1 ≤ k) (le : k ^ 4 * r ≤ M) :
    dist (info A S) (info A (coordMod ω M ∘ S)) ≤ 2 * √(Fintype.card δ) / k := by
  -- The class and the excess `Q` over its representative determine `S`, and `Q` has small entropy.
  set U := coordMod ω M ∘ S
  let excess (x : R) := x - boxRep ω (coordMod ω M x)
  let Q := excess ∘ S
  have parts : Function.Injective fun x => (excess x, coordMod ω M x) := fun _ _ eq => by
    simpa [excess] using congr(($eq).1 + boxRep ω ($eq).2)
  calc _ = dist (info A (pair Q U)) (info A U) := by
        rw [← info_comp_of_injective parts]
        rfl
    _ ≤ √(entropy Q) :=
      dist_info_pair_le (fills.dependsOnFinite.comp _) fills.uniform.dependsOnFinite
    _ ≤ _ := fills.sqrt_entropy_sub_boxRep_le one_le le

variable (ω q) in
/-- Two independent random elements of `R` that fill boxes of sides `q ^ 6` and `q ^ 4`. The second
is a uniform point of its box. The first is a uniform point of its box plus a variable `V` of size
at most `q ^ 5` that is independent of both points. The exponents: `s Y` for `s` of size at most `q`
is short against `X`, so that `X + s Y` still fills the box of side `q ^ 6`; and `q ^ 3 Y` is longer
than `X`, so that `X + q ^ 3 Y` fills the box of side `q ^ 7`. For `R = ℤ` in base `q`, `X` has the
digits `0` to `5`, `Y` has `0` to `3` and `q ^ 3 Y` has `3` to `6`. For the first residue,
`Residue.Supermodular` uses `q ^ 3 Y` to erase the digits `3` to `5` of `X`, then `p Y` to erase all
but `X mod p`. -/
inductive IsBoxPair : (SampleSpace → R) → (SampleSpace → R) → Prop
  | mk [NeZero q] {U K V} (joint : Uniform (pair U K)) (fresh : Independent (pair U K) V)
    (short : CoordLE ω V (q ^ 5)) :
    IsBoxPair (V + boxRep ω (q := q ^ 6) ∘ U) (boxRep ω (q := q ^ 4) ∘ K)

/-- **Spreading over a box.** Let the local variable `V` have coordinates at most `q ^ 5`. There are
`T`, `Y` independent of `V` such that `V + T` and `Y` are a pair of boxes (`IsBoxPair`). -/
theorem exists_isBoxPair [NeZero q] {V} (hV : DependsOnFinite V) (short : CoordLE ω V (q ^ 5)) :
    ∃ T Y, IsBoxPair ω q (V + T) Y ∧ Independent (pair T Y) V := by
  -- Take a uniform pair `E` of classes modulo `q ^ 6` and `q ^ 4`, independent of `V`.
  obtain ⟨E, joint, fresh⟩ :=
    hV.exists_uniform_independent ((δ → ZMod (q ^ 6)) × (δ → ZMod (q ^ 4)))
  -- Let `T`, `Y` be the points of these classes in the boxes; they are a function of `E`.
  refine ⟨boxRep ω ∘ Prod.fst ∘ E, boxRep ω ∘ Prod.snd ∘ E, .mk joint fresh short, ?_⟩
  exact fresh.comp_left (Prod.map (boxRep ω) (boxRep ω))

namespace IsBoxPair

variable (box : IsBoxPair ω q X Y)
include box

/-- The first member fills the box of side `q ^ 6` with the margin `q ^ 5`. -/
theorem left : FillsBox ω (q ^ 6) (q ^ 5) X := by
  obtain ⟨joint, fresh, short⟩ := box
  simpa [add_comm] using (fillsBox_boxRep ω joint.fst).add (fresh.comp_left (boxRep ω ·.1)) short

/-- The second member fills the box of side `q ^ 4` without a margin. -/
theorem right : FillsBox ω (q ^ 4) 0 Y := by
  obtain ⟨joint, -, -⟩ := box
  exact fillsBox_boxRep ω joint.snd

/-- The two members are independent. -/
theorem independent : Independent X Y := by
  -- The sum `X` is a function of `(V, U)`, which is independent of `K`.
  obtain ⟨joint, fresh, -⟩ := box
  exact (joint.swap.independent_pair (fresh.comp_left Prod.swap)).symm.comp
    (fun x => x.1 + boxRep ω x.2) _

/-- The class of `X` modulo `q ^ 6` is uniform and independent of `Y`. -/
theorem uniformMod_left : UniformMod (q ^ 6) X Y := box.left.of_independent box.independent

/-- The class of `Y` modulo `q ^ 4` is uniform and independent of `X`. -/
theorem uniformMod_right : UniformMod (q ^ 4) Y X := box.right.of_independent box.independent.symm

/-- The class of `X + s Y` modulo `q ^ 6` is uniform and independent of `Y`. -/
theorem uniformMod_add_smul (s : R) : UniformMod (q ^ 6) (X + s • Y) Y :=
  box.uniformMod_left.add (.comp_left .rfl (s * ·))

/-- For a natural number `v ≤ q` the coordinates of `v Y` are at most `q ^ 5`. -/
theorem coordLE_natCast_smul {v : ℕ} (le : v ≤ q) : CoordLE ω ((v : R) • Y) (q ^ 5) := by
  rw [Nat.cast_smul_eq_nsmul]
  exact (box.right.coordLE.nsmul v).mono (by grw [le, add_zero, pow_succ' q 4])

/-- If the coordinates of `s Y` are at most `q ^ 5` in absolute value, then `X + s Y` fills the box
of side `q ^ 6` with the margin `2 q ^ 5`. -/
theorem fillsBox_add_smul {s : R} (short : CoordLE ω (s • Y) (q ^ 5)) :
    FillsBox ω (q ^ 6) (2 * q ^ 5) (X + s • Y) :=
  two_mul (q ^ 5) ▸ box.left.add (box.independent.comp id (s * ·)) short

/-- The sum `X + q ^ 3 Y` fills the box of side `q ^ 7` with the margin `2 q ^ 6`. -/
theorem fillsBox_add_pow_smul [NeZero q] :
    FillsBox ω (q ^ 7) (2 * q ^ 6) (X + (q ^ 3 : R) • Y) := by
  refine ⟨⟨(box.uniformMod_add_smul _).dependsOnFinite, fun π onto kills => ?_⟩, fun o i => ?_⟩
  · -- The map `f (x, y) = π (x + q ^ 3 y)` is onto, and it kills the points `(q ^ 6 x, -q ^ 3 x)`
    -- and `(0, q ^ 4 y)`.
    let f := π.comp (.coprod (.id R) (.mulLeft (q ^ 3 : R)))
    have covers : Function.Surjective f := onto.comp fun x => ⟨(x, 0), by simp⟩
    have left (x : R) : (q ^ 6 • x, -(q ^ 3 * x)) ∈ f.ker := by simp [f, ← mul_assoc, ← pow_add]
    have right (y) : (0, q ^ 4 • y) ∈ f.ker := by simpa [f, ← mul_assoc, ← pow_add] using kills y
    have flat : Uniform (f ∘ pair X Y) :=
      box.uniformMod_left.uniform_comp_pair box.uniformMod_right covers (⟨_, left ·⟩) right
    exact ⟨flat, flat.dependsOnFinite.independent_unit⟩
  -- The point `q ^ 3 Y` lies in the box, and `X` is at most `2 q ^ 6`.
  have inside : ω.repr (q ^ 3 * Y o) i ∈ Set.Ico (0 : ℤ) (q ^ 3 * q ^ 4) := by
    rw [← Nat.cast_pow (α := R), ← nsmul_eq_mul, map_nsmul]
    simpa [NeZero.pos q] using box.right.near o i
  have short : |ω.repr (X o) i| ≤ 2 * q ^ 6 := by
    grw [box.left.coordLE o i, Nat.pow_le_pow_right (NeZero.pos q) (Nat.le_succ 5)]
    exact le_of_eq (by push_cast; ring)
  have near : ω.repr (X o) i + ω.repr (q ^ 3 * Y o) i ∈
      Set.Ico (-(2 * q ^ 6) : ℤ) (q ^ 7 + 2 * q ^ 6) := by grind
  simpa using near

end IsBoxPair

variable {F : Type} [Field F] [NumberField F] [Algebra R (𝓞 F)]

-- An element of `R` is read as a vector over `𝓞 F` with one entry.
local notation "ι" => algebraMap R (Unit → 𝓞 F)

/-- **A pair of large boxes loses little norm.** Let `X`, `Y` be as in `IsBoxPair` with `q = p ^ i`,
`p > 1`, read in `𝓞 F` by the map `ι`, and let the digit
weights `a`, `c` have compact support. Let `τ u` be the limit of the filtrations weighing the digits
of `X + u Y` by `a` and those of `Y` by `c`, and `ρ = ‖(a, c)‖` its norm for uniform residues. Then
for large `i` the pairs (`taylorCoordsAt u`) have full norm up to `1 / i ^ N`, that is,
`ρ ^ 2 ≤ ‖τ u‖ ^ 2 + (1 / i ^ N) ^ 2` for all `u ∈ 𝓞 F`. -/
theorem eventually_hasFullNorm_taylorCoordsAt (A : FiltrationCone F) {p : ℕ} (one_lt : 1 < p)
    {a c : Unit → DigitProfile} (compact : IsCompactlySupported (Sum.elim a c)) (N : ℕ) :
    ∀ᶠ i : ℕ in atTop, ∀ {X Y}, IsBoxPair ω (p ^ i) X Y → ∀ u : 𝓞 F,
      A.HasFullNorm (Sum.elim a c) (taylorCoordsAt u ∘ concat (ι ∘ X) (ι ∘ Y))
        ((i : ℝ≥0)⁻¹ ^ N) := by
  -- Let `X = V + T`. For large `i` the points `T`, `Y` of the boxes have full norm up to
  -- `1 / i ^ (2 N + 1)`.
  have boxes {b} hb := A.eventually_hasFullNorm_boxRep ω (a := b) hb one_lt (2 * N + 1)
  filter_upwards [boxes (b := a) (compact.comp .inl), boxes (b := c) (compact.comp .inr),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * profileNorm a + 2 * profileNorm c)]
    with i left right large
  rintro _ _ @⟨_, U, K, V, joint, fresh, -⟩ u
  set T := boxRep ω ∘ U
  set Y := boxRep ω ∘ K
  -- The pair is `(T + V', Y)`, where `T` is independent of `(V', Y)`. Apply the chain rule.
  let V' := ι ∘ V + u • ι ∘ Y
  have split : taylorCoordsAt u ∘ concat (ι ∘ (V + T)) (ι ∘ Y) = concat (ι ∘ T + V') (ι ∘ Y) := by
    simp [V', funext_iff, add_assoc, add_left_comm]
  have apart : Independent (ι ∘ T) (pair V' (ι ∘ Y)) := by
    refine (joint.independent_pair fresh).mono ?_ ?_ <;> simp +contextual [FactorsThrough, T, V', Y]
  rw [split]
  refine (left joint.fst (Nat.le_self_pow (by simp) _)).sumElim
    (right joint.snd (Nat.le_self_pow (by simp) _)) apart ?_
  calc _ = (2 * profileNorm a + 2 * profileNorm c) / i * ((i : ℝ≥0)⁻¹ ^ N : ℝ≥0) ^ 2 := by
        push_cast
        ring
    _ ≤ _ := by grw [div_le_one_of_le₀ large i.cast_nonneg, one_mul]

end FiltrationCone
