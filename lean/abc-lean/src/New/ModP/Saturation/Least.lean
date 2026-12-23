import New.ModP.Saturation.Basic

/-!
# The least saturating family

This is the main file of the folder; in step 5 of the overview (Digits) it defines the rounding
`f ↦ ⌈f⌉` from which the parameter `μ` of `SpectralMeasure` is read. Families `f` on a finite
abelian group `Γ`, the family `𝓘` and the order `≤` are as in `Saturation.Basic`. Place `f(E + a D)`
at `a ∈ 𝔽_p` and `w(D)` at `∞` as parabolic weights on `ℙ¹`; `w` *saturates* `f` if the
Harder–Narasimhan filtration has the largest possible norm. Then `w` pays for the degree of a
filtration by subbundles through all `f(E + a D)` (finite case at `leastSaturating`).

Main result (`isLeast_leastSaturating`): if `f ≤ f ≤ ϱ 𝓘` for some `ϱ` (`IsSelfAbsorbing`), there is
a least self-absorbing family `⌈f⌉` that saturates `f`. It is monotone in `f`
(`LeAlong.leastSaturating`), `f ≤ ⌈f⌉ ≤ p f` (`le_leastSaturating`, `leastSaturating_le`) and
`⌈p ^ k f⌉ = p ^ k ⌈f⌉` for `k ∈ ℕ` (`leastSaturating_pow_smul`). These are the laws of rounding a
positive number up to a set `μ p ^ ℤ`.

The proof is that of Tarski's fixed point theorem. Let `y(E, D)` be the fibre at `0` for the weight
`w` at `∞`, and `Φ w` its *kernel* (`ker`, in `Family.Lattice`), the projection to what depends on
`D` only. Then `Φ` is monotone, as fibres grow with the weights, and a self-absorbing `w`
saturates `f` iff `Φ w ≤ w`. The infimum `c` of these `w` has `Φ c ≤ Φ w ≤ w` for each of them, so
`Φ c ≤ c`.
-/

open Discrete CatZeroCone ParabolicBundle
open scoped NNReal

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]} {Γ Δ : Type}
  [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] {φ : Δ →+ Γ}
  {f x : CenteredFamily G.M.Filtration Γ} {f' : CenteredFamily G.M.Filtration Δ}

/-! ### The multiples of a variable -/

variable (p φ) in
/-- The multiples `a φ` of a homomorphism for `a` in `ℤ / p`, represented in `0, …, p - 1`; these
are the translations placed at the points of `𝔽_p`. They are additive in `a` only up to multiples of
`p φ`. -/
def multiples (a : ZMod p) : Δ →+ Γ := a.val • φ

omit [Fact p.Prime] [Fintype Γ] [Fintype Δ] in
@[simp] theorem multiples_apply (a d) : multiples p φ a d = a.val • φ d := rfl

-- The marked points: the embedding of `ℙ¹(𝔽_p)` in `ℙ¹(𝔽̄_p)`.
local notation "ℙ" => OnePoint.primeFieldPoint p

variable (f x) in
/-- The case of `Saturates` that defines `⌈f⌉`. For independent uniform `Γ`-valued variables `E`,
`D` put the filtration `f(E + a D)` at each point `a` of `𝔽_p` and `x(D)` at `∞`, as parabolic
weights on `ℙ¹`. Their Harder–Narasimhan filtration has the largest possible squared norm
`‖x‖² + ‖p f‖²`. -/
abbrev SaturatesMultiples : Prop := Saturates ℙ (multiples p (.id Γ)) f x

/-- A self-absorbing family `f` is saturated by `p f`. -/
theorem saturates_smul_self [f.IsSelfAbsorbing] : SaturatesMultiples f ((p : ℝ≥0) • f) := by
  simpa using Saturates.of_leAlong (ν := ℙ) fun a => (le_self.zsmul a.val).congr (natCast_zsmul · _)

/-! ### The least fixed point -/

-- The set of the self-absorbing families that saturate `f` along the multiples of the identity; it
-- depends on `f`.
local notation "𝒮" => Set.ofPred fun w => IsSelfAbsorbing w ∧ SaturatesMultiples f w

variable (f) in
/-- The least saturating family `⌈f⌉`: for self-absorbing `f`, the least self-absorbing `w` such
that, for independent uniform variables `E, D`, the weight `w(D)` at `∞` saturates the translates
`f(E + a D)`, `a = 0, …, p - 1`, at the points of `𝔽_p`. It exists by `isLeast_leastSaturating`, and
lies between `f` and `p f`. If there is no such least `w`, the value has no meaning.

A picture, which the spectral measure justifies later: `f` is a sum of parts of real dimension, each
with a weight and a class `μ p ^ ℤ`, and `⌈f⌉` raises the weight to the next member of the class. On
a part with the class `1.5 p ^ ℤ` the weight `1` becomes `1.5`.

A finite case with the class of `1`: in `𝒪²` put the weight `t` on the line of `(1, a)` at each
`a ∈ 𝔽_p`, and `w` on the line of `(0, 1)` at `∞`. For `q = p ^ j` the line subbundle spanned by
`(1, T ^ q)` has degree `-q` and meets each of these lines to the order `q`, as
`T ^ q - a = (T - a) ^ q`. Its parabolic degree `p min t q + min w q - q` is the full `p t` if and
only if `t ≤ q ≤ w`. So among these subbundles the least `w` is `t` rounded up to a power of `p`.

Example: on `ℤ / p` the family `⌈𝓘⌉` is no multiple of `𝓘`. Its weights fill the interval `[1, p]`,
and for `1 ≤ θ ≤ p` its part of weight `≥ θ` has the real dimension `log (p / θ)`
(`exists_spectralMeasure`, for the group `ℤ / p ^ n` with `n = 1` and the unit `𝔥 = 1`). -/
def leastSaturating : CenteredFamily G.M.Filtration Γ := Classical.epsilon (IsLeast 𝒮)

variable [f.IsSelfAbsorbing]

/-- **The least saturating family.** For self-absorbing `f`, the family `⌈f⌉` is the least element
of the set `𝒮` of all self-absorbing families that saturate `f` along the multiples of the identity,
at the points of `ℙ¹(𝔽_p)`. -/
theorem isLeast_leastSaturating : IsLeast 𝒮 f.leastSaturating := by
  -- Let `c` be the infimum of these families, among which is `p f`.
  obtain ⟨c, self, below, greatest⟩ :=
    exists_isGLB (S := 𝒮) ⟨inferInstance, saturates_smul_self⟩ fun _ => And.left
  -- Put `c` at `∞`. The kernel of the fibre at `0` lies below each family, so below `c`.
  have saturates : SaturatesMultiples f c :=
    .of_ker_le (greatest fun w mem => mem.2.ker_leAlong le_self (below mem) 0)
  exact Classical.epsilon_spec ⟨c, ⟨self, saturates⟩, below⟩

/-- The least saturating family of a self-absorbing family is self-absorbing. -/
instance : f.leastSaturating.IsSelfAbsorbing := isLeast_leastSaturating.left.left

/-- `⌈f⌉` saturates `f` along the multiples of the identity. -/
theorem saturates_leastSaturating : SaturatesMultiples f f.leastSaturating :=
  isLeast_leastSaturating.left.right

/-- `⌈f⌉` lies below every self-absorbing family that saturates `f`. -/
theorem Saturates.leastSaturating_le [hx : x.IsSelfAbsorbing] (h : SaturatesMultiples f x) :
    f.leastSaturating ≤ x :=
  isLeast_leastSaturating.2 ⟨hx, h⟩

/-- `⌈f⌉ ≤ p f`, because `p f` saturates `f`. -/
theorem leastSaturating_le : f.leastSaturating ≤ (p : ℝ≥0) • f :=
  saturates_smul_self.leastSaturating_le

/-- A self-absorbing family lies below its least saturating family: `f ≤ ⌈f⌉`. -/
theorem le_leastSaturating : f ≤ f.leastSaturating := by
  -- The fibre `y(E, D)` at `0`, for the weight `⌈f⌉` at `∞`, lies above the weights `f(E + D)` and
  -- `f(E)`. So it absorbs `D` in `f`, and `f` lies below its kernel, which is at most `⌈f⌉`.
  let z := translates (multiples p (.id Γ)) f 0 f.leastSaturating
  let y := (hnFiltration ℙ z).fibre (ℙ (.some 0))
  have absorbs (a : ZMod p) : LeAlong (fun (E, D) => E + a.val • D) f y :=
    .fibre_hnFiltration_right ℙ _ (.some a) (le_self.shear_right .zero)
  have difference : LeAlong Prod.snd f y :=
    ((absorbs 1).sub (absorbs 0)).congr (by simp [ZMod.val_one])
  have le_ker : f ≤ y.ker := .map_right difference
  exact le_trans le_ker (saturates_leastSaturating.ker_leAlong le_self le_self 0)

/-- If `f ≤ f'` along a homomorphism `φ`, both self-absorbing, then `⌈f⌉ ≤ ⌈f'⌉` along `φ`. -/
theorem LeAlong.leastSaturating [f'.IsSelfAbsorbing] (le : LeAlong φ f f') :
    LeAlong φ f.leastSaturating f'.leastSaturating := by
  -- The meet `m` of the two along `φ` saturates `f`, so it is all of `⌈f⌉`.
  let m := f.leastSaturating.meetAlong f'.leastSaturating φ
  have right : LeAlong φ m f'.leastSaturating := meet_le_right
  -- Put `m` at `∞`. The kernel of the fibre at `0` lies below both terms, so below `m`.
  have saturates : SaturatesMultiples f m :=
    .of_ker_le <| leAlong_meetAlong
      (saturates_leastSaturating.ker_leAlong le_self meet_le_left 0)
      (saturates_leastSaturating.ker_leAlong le right 0)
  exact .of_le_left saturates.leastSaturating_le right

/-- The least saturating family commutes with multiplication by powers of `p`:
`⌈p ^ k f⌉ = p ^ k ⌈f⌉` for every natural number `k`. -/
theorem leastSaturating_pow_smul (k : ℕ) :
    ((p : ℝ≥0) ^ k • f).leastSaturating = (p : ℝ≥0) ^ k • f.leastSaturating := by
  rw [← Nat.cast_pow]
  set q : ℝ≥0 := ↑(p ^ k)
  set u := (q • f).leastSaturating
  have ne : q ≠ 0 := NeZero.ne _
  -- Frobenius fixes the points of `ℙ¹(𝔽_p)`, so `q w` saturates `q f` iff `w` saturates `f`.
  have frobenius {w} : SaturatesMultiples (q • f) (q • w) ↔ SaturatesMultiples f w := by
    refine saturates_iff_of_hasFibres (φ := multiples p (.id Γ)) (j := id) (ρ := .pow _ (p ^ k)) ?_
    convert RationalMap.hasFibres_pow_char (OnePoint.map_pow_primeFieldPoint (p := p) k) with v
    · exact OnePoint.map_id
    · cases v <;> simp
  -- Take `w = ⌈f⌉`, then `w = ⌈q f⌉ / q`.
  have le : u ≤ q • f.leastSaturating :=
    (frobenius.2 saturates_leastSaturating).leastSaturating_le
  have down : SaturatesMultiples f (q⁻¹ • u) :=
    frobenius.1 (by simp [u, ne, saturates_leastSaturating])
  have ge : q • f.leastSaturating ≤ u := by
    simpa [ne] using! down.leastSaturating_le.smul q
  exact eq_of_le_of_ge le ge

/-! ### Dilations

Dilation by `c` (`CenteredFamily.dilate`) is a similarity of ratio `c` that takes `𝓘` to `c 𝓘` and
commutes with Harder–Narasimhan fibres off the marked points; it need not be the multiplication by
`c`. In the picture of `leastSaturating`, dilating and then dividing by `c` takes a part with the
class `μ p ^ ℤ` to one with the class `c μ p ^ ℤ`. This rotates the circle `ℝ₊ / p ^ ℤ` of classes,
and so all classes occur evenly. -/

/-- The dilation by a ratio `c ≥ 0` (`CenteredFamily.dilate`, which need not be `c • f`) of a
self-absorbing family `f` is self-absorbing. -/
instance (c : ℝ≥0) : (f.dilate c).IsSelfAbsorbing :=
  ⟨le_self.dilate c, (exists_le (x := f)).elim fun ϱ le =>
    ⟨ϱ * c, by simpa only [dilate_smul, dilate_one, mul_smul] using! le.dilate c⟩⟩

/-- The dilate of `⌈f⌉` lies below the least family that saturates the dilate of `f`, as the inverse
dilation preserves saturation. `Arc.ArcPart` needs only this inequality, to rotate the circle of the
classes `μ p ^ ℤ`. -/
theorem dilate_leastSaturating_le {c : ℝ≥0} (ne : c ≠ 0) :
    f.leastSaturating.dilate c ≤ (f.dilate c).leastSaturating := by
  set u := (f.dilate c).leastSaturating
  have back : SaturatesMultiples f (u.dilate c⁻¹) := by
    simpa [dilate_dilate, ne] using (saturates_leastSaturating (f := f.dilate c)).dilate c⁻¹
  simpa [dilate_dilate, ne] using! back.leastSaturating_le.dilate c

end ModP.CenteredFamily
