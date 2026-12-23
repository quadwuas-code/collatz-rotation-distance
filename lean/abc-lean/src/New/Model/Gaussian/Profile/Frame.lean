import New.Model.Gaussian.Profile.Copies

/-!
# Labels and their linear coordinates

This file belongs to step 3 of the overview (Gaussian model). It only sets up coordinates, so that
ranks and log volumes of matrices with labelled rows and columns can be called convex in the labels.
A profile `x = g • ofCoeffs ξ` (`Profile.Basic`), for a local permutation `g` of the sample space
and finitely supported real coefficients `ξ`, names a centred Gaussian variable `X` of variance
`siteVariance ξ`. A *label* (`Label`) is a pair `(x, β)` with `β` real; it names `X + β`. The number
`β` is its *shift*, a log weight. A symmetry or local permutation moves only the profile,
`g • (x, β) = (g • x, β)`, while `c ≥ 0` scales both, `c • (x, β) = (c • x, c β)`. A real `c` raises
the shift, `c +ᵥ (x, β) = (x, β + c)`.

Profiles form no vector space, but those with one `g` are parametrised by the vector space of the
`ξ`, like filtrations split by one basis. The map `frame g` sends the coordinates
`(ξ, β) : (Site →₀ ℝ) × ℝ` to their label, and the *frame* of `g` is its image. A function of a
family of labels is *convex in the labels* if it is convex in the coordinates, for each choice of
one `g` for each member (`frames`). Every label lies in a frame (`exists_frame`), and a rotation
maps a frame linearly to a frame (`exists_map_rotate_frame`). Also defined: the Laplace transform
`laplace (ξ, β) = E exp (X + β)`. Read by `Rank.MatrixLayout`, `Rank.Defs` and `LogVolume.Basic`.
-/

open Discrete Discrete.PartitionProfile
open scoped NNReal

noncomputable section

namespace Gaussian

/-- A label `(x, β)`, for a row or column of a matrix: a profile `x` and a real shift `β`. It names
the Gaussian variable `X + β`, where `X` is the centred variable of `x`. Example: `(0, β)` names the
constant `β`. -/
abbrev Label : Type := PartitionProfile × ℝ

/-- Symmetries act on the profile of a label: `φ (x, β) = (φ x, β)`. -/
instance : MulAction Symmetry Label where
  smul φ p := (φ • p.1, p.2)
  one_smul p := Prod.ext (one_smul _ p.1) rfl
  mul_smul φ φ' p := Prod.ext (mul_smul φ φ' p.1) rfl

@[simp] theorem Label.smul_mk (φ : Symmetry) (x : PartitionProfile) (β : ℝ) :
    φ • (x, β) = (φ • x, β) := rfl

/-- Symmetries commute with dilations of labels. -/
instance : SMulCommClass Symmetry ℝ≥0 Label where
  smul_comm φ t p := Prod.ext (smul_comm φ t p.1) rfl

/-- A real number raises the shift of a label: `c +ᵥ (x, β) = (x, β + c)`. -/
instance : AddAction ℝ Label where
  vadd c p := (p.1, p.2 + c)
  zero_vadd p := Prod.ext rfl (add_zero _)
  add_vadd c c' p := Prod.ext rfl (show p.2 + (c + c') = p.2 + c' + c by ring)

theorem Label.vadd_def (c : ℝ) (p : Label) : c +ᵥ p = (p.1, p.2 + c) := rfl

/-- Linear coordinates for labels. For a local permutation `g`, `frame g` maps the real vector space
of pairs `(ξ, β)` to labels, by `(g • ofCoeffs ξ, β)`. It imitates the map that takes real weights
to the filtration with these jumps at the vectors of a fixed basis. Example: the coefficient `2` at
a site `m` and the coefficient `2` at a site `n` give two labels of the frame of `1`, and their
midpoint has the coefficient `1` at both sites, as `X m + X n` is the midpoint of `2 X m` and
`2 X n`.

The label determines `β` and the `ξ n` at sites with at least two symbols, once `g` is fixed. It
does not determine `g`: a permutation of the symbols at one site fixes every `ofCoeffs ξ`. Two
labels need not lie in one frame. For bits `a`, `b`, `c` at three sites take two profiles; at the
levels in `(0, 1]` one knows just `a`, the other just the majority of `a`, `b`, `c`. In one frame
these two bits would give the same partition or be independent, but they agree with probability
`3 / 4`. -/
def frame (g : LocalPerm) (a : (Site →₀ ℝ) × ℝ) : Label := (g • ofCoeffs a.1, a.2)

/-- Every label has coordinates for some local permutation `g`. -/
theorem exists_frame (p : Label) : ∃ g a, frame g a = p :=
  p.1.exists_eq.imp fun _ ⟨ξ, eq⟩ => ⟨(ξ, p.2), Prod.ext eq rfl⟩

/-- The family of labels `frame (g i) (a i)`: each index has its own local permutation,
coefficients and shift. A function `f` of families of labels is called convex in the labels if
`a ↦ f (frames g a)` is convex for each fixed `g`. -/
@[simp] def frames {ι : Type} (g : ι → LocalPerm) (a : ι → (Site →₀ ℝ) × ℝ) (i : ι) : Label :=
  frame (g i) (a i)

theorem exists_frames {ι : Type} (p : ι → Label) : ∃ g a, frames g a = p := by
  simpa only [funext_iff, Classical.skolem] using! (exists_frame <| p ·)

theorem frame_smul (g) (c : ℝ≥0) (a) : frame g (c • a) = c • frame g a := by
  simp [frame, nnreal_smul_smul_ofCoeffs]

theorem frames_smul {ι : Type} (g) (c : ℝ≥0) (a : ι → _) : frames g (c • a) = c • frames g a :=
  funext fun _ => frame_smul ..

@[simp] theorem frame_zero (g) (β : ℝ) : frame g (0, β) = (0, β) := by
  simp [frame, ofCoeffs_zero, PartitionProfile.smul_zero]

@[simp] theorem frame_origin (g) : frame g 0 = 0 := frame_zero g 0

@[simp] theorem frames_zero {ι : Type} (g : ι → _) : frames g 0 = 0 :=
  funext fun _ => frame_origin _

/-- For each `g` there is a `k` such that all rotations `x ↦ c₀ x ⊕ c₁ x` take the frame of
`g` to that of `k`, by the linear map `rotateCoeffs c` of the coefficients. -/
theorem exists_map_rotate_frame (g) : ∃ k, ∀ c a,
    Symmetry.rotation c • frame g a = frame k ((rotateCoeffs c).prodMap .id a) :=
  (exists_smul_rotate g).imp fun _ hk _ _ =>
    Prod.ext ((hk ..).symm.trans (congrArg _ (rotate_ofCoeffs ..))) rfl

/-- The Laplace transform `E exp (X + β) = exp (β + siteVariance ξ / 2)` for `a = (ξ, β)` and the
centred Gaussian variable `X` that `ξ` names. In `Rank.Defs` a column with the label
`frame g (ξ, β)` counts with the weight `exp (β + X)`, and a row with the label `frame g (η, d)`
with the weight `exp (d - Y)`. So the `1 × 1` matrix `1` has the rank
`E exp (X - Y + β + d) = laplace (ξ - η, β + d)` (`GaussianRank.rank_frame_one`). -/
def laplace (a : (Site →₀ ℝ) × ℝ) : ℝ := Real.exp (a.2 + siteVariance a.1 / 2)

@[simp] theorem laplace_zero (β : ℝ) : laplace (0, β) = Real.exp β := by
    simp [laplace, siteVariance]

open Filter Topology in
/-- The sum of the numbers `laplace (t • a j)` has at `t = 0` the right-hand slope `∑ βⱼ`, the sum
of the shifts: the variances enter only to the second order. -/
theorem tendsto_slope_sum_laplace {ι : Type} [Fintype ι] (a : ι → (Site →₀ ℝ) × ℝ) :
    Tendsto (fun t : ℝ => (∑ j, laplace (t • a j) - Fintype.card ι) / t) (𝓝[>] 0)
      (𝓝 (∑ j, (a j).2)) := by
  have deriv (j) : HasDerivAt (fun t : ℝ => laplace (t • a j)) (a j).2 0 := by
    simpa [laplace, mul_div_assoc] using ((hasDerivAt_mul_const (a j).2).fun_add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (siteVariance (a j).1 / 2))).exp
  simpa [inv_mul_eq_div, Prod.zero_eq_mk] using
    (HasDerivAt.fun_sum (u := .univ) fun j _ => deriv j).tendsto_slope_zero_right

end Gaussian
