import New.ModP.Saturation.Least

/-!
# The fibre of a pencil at an Artin–Schreier point

Two numbers `m < m' < p m` do not lie in one class `μ p ^ ℤ`. This file supplies the three facts
from which `Arc.KeepArc` proves the analogue for the rounding `⌈·⌉` of `Saturation.Least`, and so
sorts characters by the class `μ` (step 5, Digits).

Let `f` be a self-absorbing family on a group `Γ`, let `E, A, B` be independent uniform variables in
`Γ`, and consider the translates `f(E + i A + j B)` over the plane `𝔽_p²`. Along each of its `p + 1`
directions they are saturated by `c(A - s B)`, or by `c(B)`, where `c = ⌈f⌉`; a term `b(B)`, which
vanishes if `p` kills `Γ`, absorbs the carries. These `p + 1` weights on `ℙ¹(𝔽_p)` are the *pencil*.
Their Harder–Narasimhan fibre `η(f)` at the fixed root `t` of `t ^ p = t + 1` (`pencilFibre`)
saturates the whole plane (`saturates_pencilFibre`). Read `η(f)` as giving a weight to each pair
`(x, y)` of characters of `Γ`.

* (1) The image of `η(f)` under `(x, y) ↦ x` is at least `p c` (`smul_leastSaturating_le_im`).
  For `b = 0` this gives `⌈c⌉ = c` (`leastSaturating_idem`).
* (2) On the pairs `(0, y)` it is at most `c ∔ p b` (`ker_pencilFibre_le`).
* (3) `η(p f) ≤ p η(f)` along `(x, y) ↦ (x, x + y)` (`pencilFibre_smul_leAlong`).

Why this construction. Take the finite case of `leastSaturating`: characters are vectors over
`𝔽̄_p`, `b = 0`, and `c` is the weight `m = p ^ j`. In `𝒪²` the pencil puts `m` on the line of
`(1, -s)` at `s` and on that of `(0, 1)` at `∞`. The subbundle spanned by `(1, -T ^ m)` has a
quotient of degree `m` and meets each of these `p + 1` lines to the order `m`. So its parabolic
degree is `(p + 1) m - m = p m`, and that of the quotient is `m`. As `t ^ m = t + j`, the fibre at
`t` gives the weight `p m` to the graph `y = -(t + j) x` and `m` to all other pairs. This shows (1)
and (2), and also (3): passing from `m` to `p m` moves the graph by `x`. At a point of `𝔽_p` the
graph would not move. At `t` Frobenius acts as `t ↦ t + 1`, so the move is the shear
`(A, B) ↦ (A + B, B)`, which makes sense on any `Γ`.

The use: the fibre turns a weight `m` into a graph. By monotonicity and (2), weights of ratio below
`p` have the same graph. If one character `x` allowed `m < m' < p m`, the graphs of `m` and `p m`
would both be that of `m'`; they differ by `x`, so `x = 0`. The first section below spells this out.
-/

open Function Set Discrete CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {Γ : Type}
  [Fintype Γ] [AddCommGroup Γ] {f f' : CenteredFamily G.M.Filtration Γ}

-- The marked points: the embedding of `ℙ¹(𝔽_p)` in `ℙ¹(𝔽̄_p)`.
local notation "ℙ" => primeFieldPoint p

/-! ### How the three facts are used

Here is the argument of `Arc.KeepArc` in a model case. The pairs of weight at least a given number
form a group. Let `b = 0` and `f ≤ f' ≤ p f`, so that `η(f) ≤ η(f') ≤ η(p f)`. Suppose that `⌈f⌉`
and `⌈f'⌉` give all characters the weights `m` and `m'`, with `m < m' < p m`. Then every character
`x` is zero.

* By (1) there are a pair `(x, y)` of weight `≥ p m` for `η(f)` and a pair `(x, y')` of weight
  `≥ p m'` for `η(f')`.
* Both have weight `≥ p m > m'` for `η(f')`, and so has their difference `(0, y - y')`. By (2),
  `y = y'`.
* So `(x, y)` has weight `≥ p m'` for `η(p f)`. By (3), `(x, x + y)` has weight `≥ m'` for `η(f)`.
* So has `(x, y)`, and hence the difference `(0, x)`. As `m' > m`, (2) gives `x = 0`.

### The pencil -/

-- The root `t` of `t ^ p = t + 1`, and the shear `(A, B) ↦ (A + B, B)` of the variables, which acts
-- on pairs of characters by `(x, y) ↦ (x, x + y)`.
local notation "t" => artinSchreierRoot p
local notation "τ" => shearHom (AddMonoidHom.id Γ)

-- Below, the notations `c`, `b` and `n` depend on `f`, although they do not show it. Here
-- `c = ⌈f⌉`, and `b` is the least family with `p f ≤ b` along multiplication by `p`: the
-- restriction of `p f`, which is `p` times that of `f` (`smul_joinAlong`).
local notation "c" => leastSaturating f
local notation "b" => (p : ℝ≥0) • restrict f (nsmulAddMonoidHom p)

-- The pencil: the weights `c(A - s B) ∔ b(B)` at `s ∈ 𝔽_p` and `c(B)` at `∞`. In the proof of
-- `Saturates.fibre_hnFiltration` they sit on the lines through the origin of `ℙ²(𝔽_p)`.
local notation "n" => translates (multiples p (-AddMonoidHom.id Γ)) c b c

variable (f) in
/-- The family `η(A, B)` on `Γ × Γ` attached to `f`. Let `c = ⌈f⌉`, and let `b` be the least family
with `p f ≤ b` along multiplication by `p`. Put the weights `c(A - s B) ∔ b(B)` at `s ∈ 𝔽_p` and
`c(B)` at `∞`, one for each direction of lines in `𝔽_p²`: on the line `j + s i = j₀` the form
`i A + j B` is `i (A - s B) + j₀ B` modulo `p B`. Then `η` is the fibre of their Harder–Narasimhan
filtration at the root `t` of `t ^ p = t + 1`, a point that Frobenius translates by `1`. The term
`b(B)` absorbs the carry: after `s = p - 1` comes `s = 0`, and `c(A - p B) ∔ b(B) = c(A) ∔ b(B)`. -/
abbrev pencilFibre : CenteredFamily G.M.Filtration (Γ × Γ) := (hnFiltration ℙ n).fibre t

local notation "η" => pencilFibre

variable [f.IsSelfAbsorbing]

/-- The restriction of `f` along `p` absorbs the carries `m B`, for integers `m` divisible by
`p`. -/
theorem leAlong_zsmul_restrict {m : ℤ} (dvd : (m : ZMod p) = 0) :
    LeAlong (m • ·) f (f.restrict (nsmulAddMonoidHom p)) := by
  obtain ⟨k, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 dvd
  exact (leAlong_joinAlong_left.zsmul k).congr (by simp [mul_comm, mul_smul])

/-- The fibre of the pencil is monotone in `f`. -/
theorem pencilFibre_mono [f'.IsSelfAbsorbing] (le : f ≤ f') : η f ≤ η f' := by
  have carry : f.restrict (nsmulAddMonoidHom p) ≤ f'.restrict (nsmulAddMonoidHom p) :=
    restrict_leAlong_iff.2 (.of_le_left le leAlong_joinAlong_left)
  -- Both `c` and `b` grow with `f`, and fibres are monotone in the weights.
  have fibres : LeAlong _ (η f) (η f') := fibre_hnFiltration_translates_leAlong (χ := 0)
    le.leastSaturating (carry.smul p) le.leastSaturating (by simp)
  exact fibres.congr (by simp)

/-- Let `f` be self-absorbing, and let `n` be its pencil, the weights on `ℙ¹(𝔽_p)` whose
Harder–Narasimhan fibre at the root `t` of `t ^ p = t + 1` is `η(f)` (`pencilFibre`). Then `η(p f)`
is `p` times the fibre for `n` at the point `t + 1`. -/
theorem pencilFibre_smul :
    η ((p : ℝ≥0) • f) = (p : ℝ≥0) • (hnFiltration ℙ n).fibre (t + 1 : 𝔽̄_[p]) := by
  -- The pencil of `p f` is `p` times that of `f`, which is its pull-back along Frobenius.
  have scaled : leastSaturating ((p : ℝ≥0) • f) = (p : ℝ≥0) • c := by
    simpa using leastSaturating_pow_smul (f := f) 1
  have frobenius : (RationalMap.pow 𝔽̄_[p] (p ^ 1)).HasFibres ℙ ℙ id fun _ => p ^ 1 :=
    RationalMap.hasFibres_pow_char (map_pow_primeFieldPoint 1)
  calc η ((p : ℝ≥0) • f)
    _ = (hnFiltration ℙ ((p : ℝ≥0) • n ·)).fibre t := by
      -- Compare the weights point by point: `c` and `b` are both multiplied by `p`.
      unfold pencilFibre
      congr! with s
      cases s <;> simp [translates, prod, smul_coneAdd, scaled, smul_joinAlong, ← comap_smul]
    _ = (p : ℝ≥0) • (hnFiltration ℙ n).fibre (t ^ p : 𝔽̄_[p]) := by
      simpa [RationalMap.pow_apply] using! fibre_hnFiltration_pullback n (.some t) frobenius
    _ = _ := by rw [artinSchreierRoot_pow]

/-- **(3) Frobenius acts by a shear.** Pull-back along Frobenius multiplies the weights by `p` and
moves `t` to `t + 1`, as the shear `(A, B) ↦ (A + B, B)` does. So `pencilFibre (p f)` lies below
`p` times `pencilFibre f` along this shear, in the order `LeAlong`. -/
theorem pencilFibre_smul_leAlong : LeAlong τ (η ((p : ℝ≥0) • f)) ((p : ℝ≥0) • η f) := by
  -- Frobenius takes `t` to `t + 1`. Translate back: the point `s` gets the weight of `s + 1`.
  let e : OnePoint (ZMod p) ≃ OnePoint (ZMod p) := (Equiv.addRight 1).optionCongr
  have nodes : ∀ s, (ℙ s).map (1 * · + 1) = ℙ (e s) :=
    OnePoint.rec rfl fun s => congrArg OnePoint.some (by simp [-ZMod.castHom_apply])
  have moved : η ((p : ℝ≥0) • f) = (p : ℝ≥0) • (hnFiltration ℙ (n <| e ·)).fibre t := by
    rw [pencilFibre_smul, fibre_hnFiltration_comp_equiv _ _ one_ne_zero 1 e nodes, one_mul]
  -- Let `κ s B = -s B`. The weight at `s + 1` is `c(A - s B - B) ∔ b(B)`, as `b` absorbs the carry
  -- `m B`. The weight `c(B)` at `∞` stays.
  let κ := multiples p (-.id Γ)
  have carry (s : ZMod p) : c ⊗[κ (s + 1)] b = c ⊗[⇑(κ s - .id Γ)] b := by
    let m : ℤ := s.val + 1 - (s + 1).val
    have absorbs : LeAlong (m • ·) c b :=
      .of_le_left leastSaturating_le ((leAlong_zsmul_restrict (by simp [m])).smul p)
    refine (absorbs.congr fun B => ?_).shear_eq
    show m • B = (s + 1).val • -B - (s.val • -B - B)
    module
  let n' := translates (κ · - .id Γ) c b c
  have weights : (n <| e ·) = n' := funext (OnePoint.rec rfl carry)
  -- The shear `τ` adds `B` back: it takes `A - s B - B` to `A - s B`. So it carries the weights
  -- `n'` below `n`, which have the same `c` and `b`, and fibres are monotone.
  have back (s B) : (κ s - .id Γ) B + B = κ s B := sub_add_cancel ..
  have fibres : LeAlong τ ((hnFiltration ℙ n').fibre t) (η f) :=
    fibre_hnFiltration_translates_leAlong (χ := .id Γ) le_self le_self le_self back
  rw [moved, weights]
  exact fibres.smul p

-- The marked points `j + t i` for `i, j ∈ 𝔽_p`, and `∞`.
local notation "𝔸" => artinSchreierPoint p

/-- **The fibre of the pencil saturates the plane.** Let `f` be self-absorbing, let `E, A, B` be
independent uniform variables and `t ^ p = t + 1`. Place the `p²` translates `f(E + i A + j B)`,
`0 ≤ i, j < p` (`multiples`), at the points `j + t i` of `ℙ¹` (`𝔸`, that is `artinSchreierPoint`),
and `η(A, B)` (`pencilFibre`) at `∞`. The Harder–Narasimhan filtration of these weights has squared
norm at least `‖η‖² + ‖p² f‖²`, which is the largest possible value (`Saturates`). -/
theorem saturates_pencilFibre :
    Saturates 𝔸 (fun v => multiples p (.fst Γ Γ) v.1 + multiples p (.snd Γ Γ) v.2) f (η f) := by
  -- It is enough to check each line of `𝔽_p²` (`Saturates.fibre_hnFiltration`): the forms
  -- `φ (i, j) = i A + j B` on the line, against the weight of its direction.
  let φ (i j : ZMod p) := multiples p (.fst Γ Γ) i + multiples p (.snd Γ Γ) j
  -- On a vertical line we translate by multiples of `B`, up to the constant `i A`.
  have vertical (i) : Saturates ℙ (φ i) f (prod 0 c) :=
    saturates_leastSaturating.mono_right (g := .snd Γ Γ) (χ := multiples p (.fst Γ Γ) i)
      le_self.prod_snd fun _ _ => add_comm ..
  -- On a line of slope `-s` we translate by multiples of `A - s B`, up to the constant `j B` and a
  -- carry `m i • B`. The weight `n s` is `c(A - s B) ∔ b(B)`.
  have sloped (s j : ZMod p) : Saturates ℙ (fun i => φ i (j - s * i)) f (n s) := by
    let m (i : ZMod p) : ℤ := (j - s * i).val - (j.val - s.val * i.val)
    have absorbed : Saturates ℙ (m · • .id Γ) f b := by
      simpa using Saturates.of_leAlong (ν := ℙ) (φ := (m · • .id Γ)) fun i =>
        leAlong_zsmul_restrict (by simp [m])
    -- So `c(D) ∔ b(B)` saturates `f` along `i D + m i • B`. Put `D = A - s B` and add `j B`.
    have both : Saturates ℙ (fun i => (multiples p (.id Γ) i).coprod (m i • .id Γ)) f (prod c b) :=
      saturates_leastSaturating.prod absorbed
    let κ := multiples p (-.id Γ) s
    have sheared : LeAlong (shearHom κ) (prod c b) (n s) := le_self.comap_right (isBalanced_shear κ)
    refine both.mono_right (χ := j.val • .snd Γ Γ) sheared fun i (A, B) => ?_
    show i.val • (A + s.val • -B) + m i • B + j.val • B = i.val • A + (j - s * i).val • B
    module
  exact .fibre_hnFiltration (OnePoint.rec vertical sloped)

/-- **(1) The image.** Let `f` be self-absorbing, let `c = ⌈f⌉` (`leastSaturating`), and let
`η(A, B)` be `pencilFibre f`. The restriction `η.im` of `η` along `A ↦ (A, 0)`, the least family on
`Γ` above `η` along this map, is at least `p c`. It plays the image of `η` under the map
`(x, y) ↦ x` of pairs of characters. -/
theorem smul_leastSaturating_le_im : (p : ℝ≥0) • c ≤ (η f).im := by
  -- As `η` saturates the plane, `r = η.im` saturates the translates `f(E + i A)` at the points
  -- `j + t i`. The cover `X ^ p - X` of `ℙ¹` takes `j + t i` to `i` and has the multiplicity `p` at
  -- `∞`. So `r / p` saturates `f` on `ℙ¹(𝔽_p)`, and `c ≤ r / p` as `c` is least.
  -- The forms `i A` are the values of `i A + j B` at `B = 0`.
  set r := (η f).im
  have plane : Saturates 𝔸 (multiples p (.id Γ) ∘ Prod.fst) f r :=
    saturates_pencilFibre.mono_right (g := .inl Γ Γ) leAlong_joinAlong_left 0
      (by simp [-ZMod.natCast_val])
  let w := (p : ℝ≥0)⁻¹ • r
  have r_eq : (p : ℝ≥0) • w = r := by simp [w, NeZero.ne p]
  -- The cover pulls the weights `f`, `w` on the line back to `1 • f`, `p • w` on the plane.
  obtain ⟨_, cover⟩ := exists_hasFibres_artinSchreierPoint (p := p)
  have line : Saturates ℙ (multiples p (.id Γ)) f w :=
    (saturates_iff_of_hasFibres cover).1 (by simpa [r_eq] using plane)
  have least : c ≤ w := line.leastSaturating_le
  rw [← r_eq]
  exact least.smul p

/-- **(2) The kernel.** The marginal of `η(A, B)` on `B`, the part of `η` on the pairs `(0, y)`,
lies below `c ∔ p b`. This is rank and nullity, as the image is at least `p c`; the background `b`
counts once for each of the `p` points of `𝔽_p`. -/
theorem ker_pencilFibre_le : (η f).ker ≤ c ∔ (p : ℝ≥0) • b := by
  have image : (Fintype.card (ZMod p) : ℝ≥0) • c ≤ (η f).im := by
    simpa using smul_leastSaturating_le_im
  simpa using ker_le_iff_le_im.2 image

/-- **Rounding twice changes nothing.** If `f` does not see the multiples of `p`, as on
`Γ = ℤ / p`, then `⌈⌈f⌉⌉ = ⌈f⌉`. This gives the saturation law in `SpectralMeasure.Laws`. -/
theorem leastSaturating_idem (killed : f.restrict (nsmulAddMonoidHom p) = 0) :
    leastSaturating c = c := by
  -- As `b = 0`, the pencil consists of the `c(A - s B)` and `c(B)`. Its fibre is at least `p c` on
  -- `A`, so `c` saturates itself along the multiples of `-1`; and `c(-B) = c(B)`.
  have negative : Saturates ℙ (multiples p (-.id Γ)) c c := .of_le_im (s := t)
    (by simpa [pencilFibre, killed] using smul_leastSaturating_le_im (f := f))
  have self : Saturates ℙ (multiples p (.id Γ)) c c := negative.mono_right (g := -.id Γ) le_self.neg
  exact eq_of_le_of_ge self.leastSaturating_le le_leastSaturating

end ModP.CenteredFamily
