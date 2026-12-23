import New.ModP.Family.Steps
import New.ModP.Saturation.PencilFibre

/-!
# Keeping an arc

The folder `Arc` belongs to the mod `p` part of the proof (step 5, *Digits*). An indicator on a
finite abelian group `Γ` (`Indicator`) plays a subgroup of the characters of `Γ`, but has a real
dimension `val`; "character" is always meant in this figurative sense. The folder cuts the
characters of `ℤ / p ^ n` into parts over the subsets of a circle, with dimension proportional to
length; `SpectralMeasure.Main` unrolls the circle by `μ = p ^ u` (up to a unit), which turns length
into `dμ / μ` up to the factor `log p`. Read `KeepArc` (an operator for each arc, with laws modulo
`p`), then `ArcPart` (the main file: the parts).

Let `G` be a Gaussian model mod `p`. A self-absorbing family `f` amounts to the decreasing chain of
its steps, which are indicators; so it gives real weights to characters. The least saturating family
`⌈f⌉` (`leastSaturating`) has `f ≤ ⌈f⌉ ≤ p f` and `⌈p f⌉ = p ⌈f⌉`, as does rounding up to a class in
`ℝ₊ / p ^ ℤ`. This is the circle, `ℝ / ℤ` in the coordinate `log_p`. For an indicator `Y` let
`T s t Y` (`keepArc`) be the step `p ^ s` of `⌈p ^ (t - 1) Y⌉`; to be *kept* over the arc `[s, t)`
means to lie in it. A picture, not used in the proofs: each character has a class on the circle,
`⌈·⌉` rounds its weight up to the next member of this class, and `T s t Y` holds the characters of
`Y` with a class in the arc. It follows from `ArcPart` that on `ℤ / p` the indicator `T s 1 ⊤` has
the dimension `(1 - s) log p` for `0 ≤ s ≤ 1` (`keepArc_eq_outerPart_inf`,
`val_outerPart_arcPart`).

Main result (`keepArc_inf_keepArc_le_sup`): `T s t Y ⊓ T s' t' Y ≤ T s' t Y ⊔ T (s + 1) t' Y ⊔ p Y`
for all real `s`, `t`, `s'`, `t'`. Arcs meet in this way: on the circle `[0, 0.6)` and
`[0.4, 1.2)` have `[0.4, 0.6)` and `[1, 1.2)` in common. The proof is a diagram chase with pairs of
characters (`Saturation.PencilFibre`). It gives laws for adjacent arcs (`keepArc_le_sup`) and
disjoint arcs (`keepArc_inf_keepArc_le`). The term `p Y` pays for carries: elements of `𝔽_p` act on
`Γ` through integer representatives, additive only modulo `p`. `ArcPart` removes it by induction, as
`p ^ n` kills `ℤ / p ^ n`.

## Glossary

* `Y.restrict φ`, `Z.preimage φ`: image and preimage of indicators under `χ ↦ χ ∘ φ`; this map
  runs against `φ`. So `p Y` is `Y.restrict` along multiplication by `p`; for all characters of
  `ℤ / p²` it consists of those of `ℤ / p`.
* `x.step θ`: the greatest indicator `Z` with `θ Z ≤ x`, the characters of weight at least `θ`.
* `keepArc s t Y`: the step `p ^ s` of `⌈p ^ (t - 1) Y⌉`, what is *kept* of `Y` over `[s, t)`.
* `arcPart G n s t`: the greatest indicator on `ℤ / p ^ n` that `keepArc s t` fixes, the *part*
  over the arc.
-/

open CatZeroCone
open scoped NNReal

noncomputable section

namespace ModP.Indicator

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {Γ Δ : Type}
  [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {r s s' t t' : ℝ}

-- The power of `p` with a real exponent.
local notation:max "p^" s:max => (p : ℝ≥0) ^ (s : ℝ)

@[gcongr] theorem rpow_le_rpow (le : s ≤ t) : p^s ≤ p^t :=
  NNReal.rpow_le_rpow_of_exponent_le (mod_cast NeZero.one_le) le

theorem rpow_pos : 0 < p^s := NNReal.rpow_pos (NeZero.pos _)

theorem rpow_add_one : p^(s + 1) = p * p^s := by
  rw [NNReal.rpow_add_one (NeZero.ne _), mul_comm]

/-! ### Keeping an arc -/

variable (s t) in
/-- What is kept of an indicator `Y` over the arc `[s, t)` of `ℝ / ℤ`. Give `Y` the weight
`p ^ (t - 1)`, round this up to the filtration `⌈p ^ (t - 1) Y⌉` of `Y` (`leastSaturating`), and
take the step where the new weight is at least `p ^ s`. Picture: a character with a class in `ℝ / ℤ`
gets the weight `p ^ u`, where `u` is the member of the class in `[t - 1, t)`. This is at least
`p ^ s` exactly for the classes in the image of `[s, t)`. -/
def keepArc (Y : Indicator G.M.Filtration Γ) : Indicator G.M.Filtration Γ :=
  (leastSaturating (p^(t - 1) • Y.family)).step p^s

local notation "T" => keepArc

variable {Y Z : Indicator G.M.Filtration Γ}

/-- `⌈p ^ (t - 1) Y⌉ ≤ p ^ t Y`. -/
theorem leastSaturating_rpow_le : leastSaturating (p^(t - 1) • Y.family) ≤ p^t • Y.family := by
  grw [leastSaturating_le, smul_smul, ← rpow_add_one, sub_add_cancel]

theorem keepArc_le : T s t Y ≤ Y :=
  step_le_of_le_coneAdd (leastSaturating_rpow_le.coneAdd_right _) rpow_pos

/-- All of `Y` is kept over an arc `[s, t)` that makes a full turn. -/
theorem keepArc_eq_self (long : s + 1 ≤ t) : T s t Y = Y :=
  keepArc_le.antisymm <| le_step_iff.2 <| by
    grw [← le_leastSaturating, ← long, add_sub_cancel_right]

/-- Nothing is kept over `[s, t)` if `t < s`. -/
theorem keepArc_eq_bot (lt : t < s) : T s t Y = ⊥ :=
  step_eq_bot (by grw [leastSaturating_rpow_le, Y.le_one])
    (NNReal.rpow_lt_rpow_of_exponent_lt (mod_cast (Fact.out : p.Prime).one_lt) lt)

/-- A full turn changes nothing, as `⌈p f⌉ = p ⌈f⌉`. -/
theorem keepArc_add_one : T (s + 1) (t + 1) Y = T s t Y := by
  rw [keepArc, add_sub_right_comm, rpow_add_one, rpow_add_one, mul_smul, ← pow_one (p : ℝ≥0),
    leastSaturating_pow_smul, step_smul (NeZero.ne _), pow_one, keepArc]

/-- Of a larger indicator more is kept over a larger arc. -/
@[gcongr] theorem keepArc_le_keepArc (left : s' ≤ s) (right : t ≤ t') (le : Y ≤ Z) :
    T s t Y ≤ T s' t' Z := by
  have weights : p^(t - 1) • Y.family ≤ p^(t' - 1) • Z.family :=
    smul_mono (by gcongr) (family_mono le)
  exact step_le_step weights.leastSaturating (rpow_le_rpow left)

/-- If all of `Y` is kept over an arc, then so is all of its image under `χ ↦ χ ∘ φ`. -/
theorem restrict_le_keepArc (kept : Y ≤ T s t Y) (φ : Δ →+ Γ) :
    Y.restrict φ ≤ T s t (Y.restrict φ) := by
  have weights : LeAlong φ (p^(t - 1) • Y.family) (p^(t - 1) • (Y.restrict φ).family) :=
    (restrict_le_iff.1 le_rfl).smul _
  exact (restrict_mono kept).trans (weights.leastSaturating.step _)

/-! ### Intersections of arcs -/

/-! The law for intersections is proved with pairs `(x, y)` of characters of `Γ`, that is, with
families in two variables `A`, `B`. Let `c = ⌈p ^ (t - 1) Y⌉`. Put the parabolic weight `c(A - a B)`
at each `a ∈ 𝔽_p` and `c(B)` at `∞`, up to a term for carries that vanishes if `p Y = 0`. Let `η t`
be the fibre of their Harder–Narasimhan filtration at a root `α` of `α ^ p = α + 1` (`pencilFibre`),
and let `L s t` be its step `p ^ s`.

Pull-back along Frobenius multiplies all weights by `p`, so it adds `1` to both exponents `s` and
`t`, and it moves `α` to `α + 1`. Translating `ℙ¹` back by one replaces `a` by `a + 1` in the
weights. The shear `(A, B) ↦ (A + B, B)` undoes this, and it acts on characters by
`(x, y) ↦ (x, x + y)`.

Picture for `p Y = 0`: among the characters of weight `p ^ u` for `c`, the step `L s t` has all
pairs if `s ≤ u`, the graph of a map if `u < s ≤ u + 1`, and only `0` if `u + 1 < s`. The weight at
`a` lives on the graph of `x ↦ -a x`. Think of the map as `x ↦ -α x` for some `t`, and then as
`x ↦ -(α + 1) x` for `t + 1`: the two graphs differ by the shear, and meet only in `0`. -/

-- The filtration `η t` and its step `L s t`. The indicator `p Y` is written `p ⋆ Y`.
local notation "η" t:max => pencilFibre (p^(t - 1) • Y.family)
local notation "L" s:max t:max => step (η t) p^s

/-- The steps `L s t` fall with `s` and grow with `t`. -/
theorem step_pencil_mono (left : s' ≤ s) (right : t ≤ t') : L s t ≤ L s' t' :=
  step_le_step (pencilFibre_mono (by grw [right])) (rpow_le_rpow left)

/-- **Frobenius is a shear.** If `(x, y)` lies in `L (s + 1) (t + 1)`, then `(x, x + y)`, its
composite with the shear `(A, B) ↦ (A + B, B)`, lies in `L s t`. -/
theorem restrict_step_pencil_le : (L (s + 1) (t + 1)).restrict (shearHom (.id _)) ≤ L s t := by
  have frobenius : LeAlong (shearHom (.id _)) (η (t + 1)) ((p : ℝ≥0) • η t) := by
    simpa only [add_sub_right_comm, rpow_add_one, mul_smul] using pencilFibre_smul_leAlong
  grw [frobenius.step, rpow_add_one, step_smul (NeZero.ne _)]

/-- **The image of the first projection.** Every `x` kept over `[s, t)` occurs in a pair `(x, y)` of
`L (s + 1) t`. The shift by one comes from the factor `p` in `smul_leastSaturating_le_im`. -/
theorem keepArc_le_im_step_pencil : T s t Y ≤ (L (s + 1) t).im :=
  -- Scale weight and level by `p`, then use `p ⌈f⌉ ≤ im (η t)` for `f = p ^ (t - 1) Y`.
  calc T s t Y
    _ = step ((p : ℝ≥0) • leastSaturating (p^(t - 1) • Y.family)) (p * p^s) :=
      (step_smul (NeZero.ne _)).symm
    _ ≤ (η t).im.step p^(s + 1) := step_le_step smul_leastSaturating_le_im rpow_add_one.le
    _ = _ := step_restrict rpow_pos

/-- **The kernel of the first projection.** If the pair `(0, y)` has weight at least `p ^ s` for the
filtration `η t`, that is, lies in `L s t`, then `y` lies in the span of `p Y` and the piece
`T s t Y` of `Y` over `[s, t)`. -/
theorem ker_step_pencil_le : (L s t).ker ≤ T s t Y ⊔ p ⋆ Y := by
  -- The kernel of the filtration `η t` is at most `⌈p ^ (t - 1) Y⌉` up to a multiple of `p Y`.
  -- Take the step `p ^ s` on both sides.
  have kernel : (η t).ker ≤
      leastSaturating (p^(t - 1) • Y.family) ∔ (p * (p * p^(t - 1))) • family (p ⋆ Y) := by
    simpa [restrict, smul_joinAlong, mul_smul] using ker_pencilFibre_le (f := p^(t - 1) • Y.family)
  grw [ker_step_le rpow_pos, kernel, step_coneAdd_smul_le rpow_pos, keepArc]

/-- **Intersection of arcs.** On the circle `ℝ / ℤ` the arcs `[s, t)` and `[s', t')` meet inside
the union of `[s', t)` and `[s + 1, t')`. Likewise, what is kept of `Y` over both of the first two
lies in the span of `p Y` and what is kept over the last two. -/
theorem keepArc_inf_keepArc_le_sup :
    T s t Y ⊓ T s' t' Y ≤ T s' t Y ⊔ T (s + 1) t' Y ⊔ p ⋆ Y := by
  -- Unless `s ≤ s' ≤ s + 1` and `t ≤ t' ≤ t + 1`, one of the first arcs lies in one of the last.
  obtain le | left := le_total s' s
  · grw [← le_sup_left, ← le_sup_left, inf_le_left, le]
  obtain le | left' := le_total (s + 1) s'
  · grw [← le_sup_left, ← le_sup_right, inf_le_right, le]
  obtain le | right := le_total t' t
  · grw [← le_sup_left, ← le_sup_left, inf_le_right, le]
  obtain le | right' := le_total (t + 1) t'
  · grw [← le_sup_left, ← le_sup_right, inf_le_left, ← le, keepArc_add_one]
  -- A character `x` of the meet lifts to `(x, y) ∈ L (s + 1) t` and `(x, y') ∈ L (s' + 1) t'`.
  -- Both pairs lie in `L (s + 1) t'`, and so does their difference `(0, y - y')`. By Frobenius
  -- `(x, x + y')` lies in `L s' t`, as does `(x, y)`, and hence `(0, x + y' - y)`. So modulo `p Y`
  -- the summands of `x = (x + y' - y) + (y - y')` are kept over `[s', t)` and `[s + 1, t')`.
  have frobenius : (L (s' + 1) t').restrict (shearHom (.id _)) ≤ L s' t :=
    (restrict_mono (step_pencil_mono le_rfl right')).trans restrict_step_pencil_le
  calc T s t Y ⊓ T s' t' Y
    _ ≤ (L (s + 1) t).im ⊓ (L (s' + 1) t').im :=
      inf_le_inf keepArc_le_im_step_pencil keepArc_le_im_step_pencil
    _ ≤ (L s' t).ker ⊔ (L (s + 1) t').ker :=
      im_inf_im_le_ker_sup_ker (step_pencil_mono left' le_rfl) (step_pencil_mono le_rfl right)
        frobenius (step_pencil_mono (by grw [left]) le_rfl)
    _ ≤ (T s' t Y ⊔ p ⋆ Y) ⊔ (T (s + 1) t' Y ⊔ p ⋆ Y) :=
      sup_le_sup ker_step_pencil_le ker_step_pencil_le
    _ = _ := (sup_sup_distrib_right ..).symm

/-- **Adjacent arcs.** What is kept of `Y` over `[r, t)` lies in the span of `p Y` and what is kept
over `[r, s)` and over `[s, t)`: meet `[r, t)` with the full turn `[s - 1, s)`. -/
theorem keepArc_le_sup (s) : T r t Y ≤ T r s Y ⊔ T s t Y ⊔ p ⋆ Y := by
  have meet : T (s - 1) s Y ⊓ T r t Y ≤ T r s Y ⊔ T (s - 1 + 1) t Y ⊔ p ⋆ Y :=
    keepArc_inf_keepArc_le_sup
  simpa [keepArc_eq_self, keepArc_le] using meet

/-- **Disjoint arcs.** If `t < s'` and `t' < s + 1`, so that the closed arcs are disjoint on the
circle, what is kept of `Y` over both `[s, t)` and `[s', t')` lies in `p Y`. -/
theorem keepArc_inf_keepArc_le (left : t < s') (right : t' < s + 1) :
    T s t Y ⊓ T s' t' Y ≤ p ⋆ Y := by
  grw [keepArc_inf_keepArc_le_sup, keepArc_eq_bot left, keepArc_eq_bot right, sup_idem, bot_sup_eq]

end ModP.Indicator
