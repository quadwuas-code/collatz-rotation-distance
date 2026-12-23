import Lib.Entropy.Uniform
import Lib.Probability.LatticeBox

/-!
# Additivity up to a carry of small entropy

Taking least residues, from `(ℤ/q)^κ` to `[0, q)^κ ⊂ ℤ^κ`, is additive up to a carry; this file
shows that the carry has small Shannon entropy if the vector added is short. The filtration of a
random variable has the norm `√entropy` (step 5, Digits), so such a carry moves filtrations little.
This lets the upper bound for heights in step 7 (Castelnuovo–Severi) treat least residues as
additive; see `New.Zeta.HeightUpperBound.Charts`, whose namespace the file shares.

Let `φ : Γ → G` be a map of abelian groups, not necessarily additive, and let `ψ : Δ → Γ` and
`t : Δ → G` be maps on a set. For independent uniform variables `E` in `Γ` and `D` in `Δ`, the
`carry` is `φ E + t D - φ (E + ψ D)`, and `HasSmallCarry e φ ψ t` bounds its `√entropy` by `e`. Main
result (`hasSmallCarry_leastResidue_of_abs_le`): let `φ` be the least residue, `t` a family `τ` of
integer vectors with coordinates at most `q / K ^ 4` in absolute value, `K ≥ 1`, and `ψ = τ mod q`.
Then one may take `e = 2 √|κ| / K`. For a coordinate of the carry is `0` or `± q`, and is nonzero
with probability at most `2 / K ^ 4`; so it has entropy at most `4 / K ^ 2`
(`Lib.Probability.LatticeBox`).
-/

open Function Discrete LatticeBox

noncomputable section

namespace HeightUpperBound

variable {Γ Γ' Δ G G' κ : Type} [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup G]
  [AddCommGroup G'] {e e' : ℝ} {φ : Γ → G} {ψ : Δ → Γ} {t : Δ → G}

/-- The square root is subadditive, also at negative numbers, where it is zero. -/
theorem _root_.Real.sqrt_add_le (x y : ℝ) : √(x + y) ≤ √x + √y := by
  rw [Real.sqrt_le_left (by positivity), add_sq', Real.sq_sqrt', Real.sq_sqrt']
  grw [← le_max_left x, ← le_max_left y]
  exact le_add_of_nonneg_right (by positivity)

variable (φ ψ t) in
/-- The carry at `(x, d)` is `φ x + t d - φ (x + ψ d)`: the error in the claim that translating by
`ψ d` in `Γ` adds `t d` to `φ`. The model is the carry in the addition of least residues modulo `q`;
for an additive `φ` and `t = φ ∘ ψ` it is zero. -/
def carry (p : Γ × Δ) : G := φ p.1 + t p.2 - φ (p.1 + ψ p.2)

/-- The carry at a uniform point of `Γ × Δ` has an entropy whose square root is at most `e`. The
square root is taken because it is the norm of the filtration of the carry. Such bounds add
(`HasSmallCarry.prod`). -/
def HasSmallCarry (e : ℝ) (φ : Γ → G) (ψ : Δ → Γ) (t : Δ → G) : Prop :=
  ∀ ⦃P⦄, Uniform P → √(entropy (carry φ ψ t ∘ P)) ≤ e

namespace HasSmallCarry

/-- If the translation by `ψ d` adds exactly `t d` to `φ`, there is no carry. -/
theorem of_map_add (h : ∀ x d, φ (x + ψ d) = φ x + t d) : HasSmallCarry 0 φ ψ t := fun _ _ => by
  simp [comp_def, carry, h, entropy_const]

/-- A bound for the carry passes to the image under an additive map `T`. -/
theorem comp (h : HasSmallCarry e φ ψ t) {F : Type} [FunLike F G G'] [AddMonoidHomClass F G G']
    (T : F) : HasSmallCarry e (T ∘ φ) ψ (T ∘ t) := fun P hP => by
  -- The new carry is the image of the old one.
  grw [← h hP, ← entropy_le_of_factorsThrough (hP.dependsOnFinite.comp _)]
  exact fun _ _ eq => by simpa [carry] using congrArg T eq

/-- For the product of two maps, translated by functions of the same `d`, the bounds for the carries
add up. -/
theorem prod {φ' : Γ' → G'} {ψ' : Δ → Γ'} {t' : Δ → G'} (h : HasSmallCarry e φ ψ t)
    (h' : HasSmallCarry e' φ' ψ' t') :
    HasSmallCarry (e + e') (Prod.map φ φ') (pair ψ ψ') (pair t t') := fun P hP => by
  -- The new carry is the pair of the old ones.
  have fst : Uniform (Prod.map Prod.fst id ∘ P) := hP.comp (isBalanced_fst.prodMap isBalanced_id)
  have snd : Uniform (Prod.map Prod.snd id ∘ P) := hP.comp (isBalanced_snd.prodMap isBalanced_id)
  grw [← h fst, ← h' snd, ← Real.sqrt_add_le,
    ← entropy_pair_le (fst.dependsOnFinite.comp _) (snd.dependsOnFinite.comp _)]
  rfl

end HasSmallCarry

/-! ### Least residues

This is the box of `Lib.Probability.LatticeBox` for `ℤ^κ` with its standard basis: `leastResidue`
and `cubeMod` abbreviate `boxRep`, the representative of a class, and `coordMod`, the class modulo
`q`.
-/

variable {q m : ℕ} {τ : Δ → κ → ℤ}

variable [Fintype κ]

/-- The integer vector with coordinates in `[0, q)` that represents a class modulo `q > 0`. -/
abbrev leastResidue : (κ → ZMod q) → κ → ℤ := boxRep (Pi.basisFun ℤ κ)

/-- The coordinatewise reduction of integer vectors modulo `q`; `leastResidue` is a section of
it. -/
abbrev cubeMod (q : ℕ) : (κ → ℤ) →+ κ → ZMod q := coordMod (Pi.basisFun ℤ κ) q

/-- The coordinates of a least residue modulo `q` are at most `q` in absolute value. -/
theorem abs_leastResidue_le [NeZero q] (x : κ → ZMod q) (k : κ) : |(leastResidue x k : ℝ)| ≤ q :=
  mod_cast coordLE_boxRep (Pi.basisFun ℤ κ) x k

/-- If `E` is a uniform class modulo `q`, then the class of its least residue modulo each divisor
`m` of `q` is uniform (`UniformMod`). -/
theorem uniformMod_leastResidue (dvd : m ∣ q) ⦃E : SampleSpace → κ → ZMod q⦄
    (hE : Uniform E) : UniformMod m (leastResidue ∘ E) :=
  (uniformMod_boxRep _ hE hE.dependsOnFinite.independent_unit).mono dvd

/-! ### The carry of least residues -/

variable (κ) in
/-- The number `2 √|κ|`, a bound for the `√entropy` of the carry when least residues on the
coordinates `κ` are added (`hasSmallCarry_leastResidue`): each coordinate of the carry has entropy
at most `4`. This is the case `K = 1`; vectors with coordinates at most `q / K ^ 4` have the bound
divided by `K`. -/
noncomputable abbrev carryBound : ℝ := 2 * √(Fintype.card κ)

/-- The bound grows when the coordinates are doubled. -/
theorem carryBound_le_carryBound_sum : carryBound κ ≤ carryBound (κ ⊕ κ) := by
  grw [carryBound, carryBound, Fintype.card_sum, ← Nat.le_add_right]

/-- **Short vectors have a small carry.** Let the coordinates of the `τ d` be at most `q / K ^ 4` in
absolute value, with `1 ≤ K`. Adding the class of `τ D` to an independent uniform class modulo `q`
adds `τ D` to the least residue, up to a carry whose `√entropy` is at most `2 √|κ| / K`. For the
fourth power see `FillsBox.sqrt_entropy_sub_boxRep_le`. -/
theorem hasSmallCarry_leastResidue_of_abs_le [NeZero q] {K : ℝ} (hK : 1 ≤ K)
    (small : ∀ d k, K ^ 4 * |(τ d k : ℝ)| ≤ q) :
    HasSmallCarry (carryBound κ / K) leastResidue (cubeMod q ∘ τ) τ := fun P hE => by
  obtain ⟨E, D, rfl⟩ : ∃ E D, P = pair E D := ⟨_, _, rfl⟩
  -- The least residue plus `τ D` fills the box with the margin `B = ⌊q / K ^ 4⌋`.
  let ω := Pi.basisFun ℤ κ
  let B := ⌊q / K ^ 4⌋₊
  have pos : 0 < K ^ 4 := by positivity
  have budget : K ^ 4 * B ≤ q := (le_div_iff₀' pos).1 (Nat.floor_le (by positivity))
  have short : CoordLE ω (τ ∘ D) B := fun o k => by
    simpa [ω, B, Int.natCast_floor_eq_floor (div_nonneg q.cast_nonneg pos.le), Int.le_floor,
      le_div_iff₀' pos] using small (D o) k
  have fills : FillsBox ω q B (boxRep ω ∘ E + τ ∘ D) :=
    (fillsBox_boxRep ω hE.fst).add (hE.independent.comp _ τ) short
  simpa [comp_def, carry] using! fills.sqrt_entropy_sub_boxRep_le hK budget

/-- The least residue is additive up to a carry of entropy at most `4 |κ|`, for every `q > 0` and
every translation `ψ`. -/
theorem hasSmallCarry_leastResidue [NeZero q] (ψ : Δ → κ → ZMod q) :
    HasSmallCarry (carryBound κ) leastResidue ψ (leastResidue ∘ ψ) := by
  simpa [comp_def, coordMod_boxRep _ _ _] using hasSmallCarry_leastResidue_of_abs_le (q := q)
    (τ := leastResidue ∘ ψ) le_rfl fun d => by simpa using abs_leastResidue_le (ψ d)

/-- Finitely many integer vectors are determined by their classes modulo some power of two. -/
theorem exists_factorsThrough_cubeMod [Finite Δ] (τ : Δ → κ → ℤ) :
    ∃ B : ℕ, τ.FactorsThrough (cubeMod (2 ^ B) ∘ τ) := by
  -- Let `B` bound the differences. A multiple of `2 ^ B` of absolute value at most `B` is zero.
  obtain ⟨B, le⟩ :=
    exists_coordLE (Pi.basisFun ℤ κ) (Set.finite_range fun p : Δ × Δ => τ p.1 - τ p.2)
  refine ⟨B, fun d d' eq => funext fun k => sub_eq_zero.1 ?_⟩
  have dvd : ↑(2 ^ B : ℕ) ∣ τ d k - τ d' k :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun eq k).symm
  exact Int.eq_zero_of_abs_lt_dvd dvd ((le (d, d') k).trans_lt (mod_cast B.lt_two_pow_self))

end HeightUpperBound
