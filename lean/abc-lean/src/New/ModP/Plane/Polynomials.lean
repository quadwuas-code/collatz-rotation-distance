import Lib.Polynomial.ProjectiveLine.JetMatrix

/-!
# Forms in three variables, along lines and at points

This folder proves, for step 5 of the overview (Digits), that the squared norm of the
Harder–Narasimhan (HN) filtration on `ℙ¹` is superadditive, up to cross terms, in the
parabolic weights. Put weighted flags on lines in `ℙ²` and count the forms whose Taylor
coefficients across each line respect its flag. An upper bound for the codimension comes from the
points where the lines cross, a lower bound from a further line; both are norms of HN filtrations.
Reading order: this file (coordinates), `Inequality` (the count), `Superadditivity` (two
arrangements of lines, and the main theorem `norm_fibre_hnFiltration_sq_superadditive`).

Let `Φ` be a form of degree `n` in three variables over a field `K`, given by its list `G` of
coefficients in a `K`-module. A *slice* of `Φ` is a binary form cut from it in one of two ways: a
Taylor coefficient across a line `ℓ`, which is a form on `ℓ`, or a homogeneous part at a point `Q`,
which is a form on the `ℙ¹` of directions at `Q`. Main result (`jet_slice_point_eq_jet_slice_line`):
for `Q` on `ℓ` the following agree.

* The `j`-th Taylor coefficient, at the direction of `ℓ`, of the part of degree `i + j` at `Q`.
* The `i`-th Taylor coefficient, at `Q`, of the `j`-th Taylor coefficient across `ℓ`.

Both are the coefficient of `u ^ i v ^ j`, in coordinates `u` along `ℓ` and `v` across it.
`Inequality` uses this to turn conditions across lines into conditions at their crossings. The proof
reads both as triple polars (`Frame.moduleJet_slice`), and polars commute; the polar of order `j`
along a vector `w` is the coefficient of `T ^ j` in `Φ((x, y, z) + T w)` (`MvPolynomial.polar`).

## Glossary of the folder

Coordinates are `[x : y : z]`. Draw the affine chart `X = x / y`, `Y = z / y`. The *origin*
`[0 : 0 : 1]` is the point at infinity of all vertical lines, and a *ray* is a whole line through
it: the ray `s ∈ K` is the vertical line `X = s`, and the ray `∞` is the line at infinity. The
*height* of a point on a ray is its coordinate `Y`; on the ray `∞` it is the slope of the lines
through the point, and the origin has the height `∞`. The *jet* of order `j` is a single Taylor
coefficient: for a polynomial `g = ∑ G i • T ^ i` of degree at most `d`, `moduleJet s G j` is the
coefficient of `(T - s) ^ j` in `g`, or `G (d - j)` for `s = ∞`. `A.onTuples G` applies a matrix
`A` to the vector `G`.

* `Line`: a ray, or the *graph* `Y = w₁ X + w₂` of a linear form.
* `Point`: the origin, or `(s, b) = [s : 1 : b]` at height `b` on the ray `s`, with
  `(∞, b) = [1 : 0 : b]`.
* `Point.through`, `Point.position`: the line through `Q` in a given direction, and the coordinate
  of `Q` on it.
* `Frame`: a line parametrized by `ℙ¹` and a vector `C`; `Frame.slice` is a polar along `C`
  restricted to the line. `Line.frame` and `Point.frame` give the two kinds of slices, `Line.jet`
  and `Point.part`. The `2 × 2` matrix `ParabolicBundle.frame s` is another thing, a basis of `K²`
  adapted to `s`.
* In `Inequality`: `Line.sections` (the forms whose jets across a line respect its flag),
  `conditionCount` (the number of conditions), `saving` (by how many an HN fibre asks less than its
  weights), `Pencil` (a point with some lines through it), `Crossings` and `Transversal` (pencils
  that list where the lines meet each other, or a further ray), `Pencil.excess` and
  `Crossings.chernNumber` (the left side of the inequality).
* In `Superadditivity`: `artinSchreierRoot` (a fixed `t` with `t ^ p = t + 1`) and
  `artinSchreierPoint` (where the line `X = t` meets the lines over `𝔽_p`).
-/

open Function Matrix ParabolicBundle Polynomial OnePoint
open MvPolynomial (bind₁ polar isHomogeneous_X_pow)

/-- The coefficients `(w₁, w₂)` of the linear form `w₁ X + w₂` with value `b` and slope `a` at `s`.
At `s = ∞` the roles are exchanged, as for the form `w₁ x + w₂ y` at `[1 : 0]`: the value is `w₁`
and the slope is `w₂`. As `a` varies, these are the graphs through the point `(s, b)`. -/
def ModP.linearFormThrough {K : Type} [Field K] (s : OnePoint K) (b a : K) : K × K :=
  s.elim (b, a) fun s => (a, b - s * a)

namespace MvPolynomial

variable {R ι : Type*} [CommRing R] {P : MvPolynomial ι R} {v w : ι → R} {j k : ℕ}

/-- **Polars commute**, as directional derivatives do. -/
theorem polar_comm : polar v j (polar w k P) = polar w k (polar v j P) := by
  -- Induct on `P`, with the product rule for a variable as a factor.
  have zero (v) (P : MvPolynomial ι R) : polar v 0 P = P := by simp [polar, coeff_zero_onLine]
  have leibniz (v k i) (P : MvPolynomial ι R) :
      polar v (k + 1) (P * X i) = polar v (k + 1) P * X i + v i • polar v k P := by
    simp [polar, onLine, mul_add]
  induction P using induction_on generalizing j k with
  | C a => cases j <;> cases k <;> simp [polar, onLine]
  | add => simp [*]
  | mul_X P i ih => cases j <;> cases k <;> simp [zero, leibniz, ih, add_right_comm]

/-- The polar of order `k` of a form of degree `k` is a constant, the value at its direction. -/
theorem IsHomogeneous.polar_eq_C (hP : P.IsHomogeneous k) : .polar v k P = C (eval v P) :=
  hP.coeff_onLine X v

end MvPolynomial

namespace ModP.Plane

/-! ### Points and lines -/

section Incidence

variable (K : Type) [Field K]

/-- The lines of the projective plane: the rays `s ∈ ℙ¹`, the lines through the origin `[0 : 0 : 1]`
(`X = s`, or the line at infinity), and the graphs `Y = w₁ X + w₂`, given by `(w₁, w₂)`. -/
abbrev Line := OnePoint K ⊕ K × K

/-- The points of the projective plane: the origin `[0 : 0 : 1]`, written `∞`, and the points
`(s, b)` at height `b` on the ray `s`, that is, `[s : 1 : b]`, or `[1 : 0 : b]` for `s = ∞`. -/
abbrev Point := OnePoint (OnePoint K × K)

variable {K} (Q : Point K) (t : OnePoint K)

/-- The line through `Q` in the direction `t ∈ ℙ¹`, a ray (`.inl`) or a graph (`.inr`). The three
cases, with `Q.position t`:

* `Q` the origin: the ray `t`, on which `Q` has the position `∞`;
* `Q = (s, b)` and `t = ∞`: the ray `s`, with the position `b`;
* `Q = (s, b)` and `t = a` finite: the graph `Y = a (X - s) + b` of slope `a`, with the position
  `s`; for `s = ∞` it is the graph `Y = b X + a`. -/
def Point.through : Line K :=
  match Q, t with
  | ∞, t => .inl t
  | .some (s, _), ∞ => .inl s
  | .some (s, b), .some a => .inr (linearFormThrough s b a)

/-- The coordinate in `ℙ¹` of `Q` on the line `Q.through t`: on a ray the height (`∞` for the
origin), on a graph the ray of `Q`. -/
def Point.position : OnePoint K := Q.elim ∞ fun Q => t.elim Q.2 fun _ => Q.1

/-- A line and a position on it belong to exactly one point and direction. -/
theorem bijective_position_through :
    Bijective fun φ : Point K × OnePoint K => (φ.1.position φ.2, φ.1.through φ.2) := by
  simp +contextual [Bijective, Injective, Surjective, OnePoint.forall, OnePoint.exists,
    Point.through, Point.position, linearFormThrough, sub_eq_iff_eq_add]

/-- Distinct directions at a point give distinct lines. -/
theorem Point.injective_through : Injective Q.through := by
  revert Q
  simp +contextual [Injective, OnePoint.forall, Point.through, linearFormThrough]

/-- Two distinct lines have at most one point in common. -/
theorem Point.eq_of_through_eq {Q Q' : Point K} {s s' t t' : OnePoint K} (ne : s ≠ t)
    (first : Q.through s = Q'.through s') (second : Q.through t = Q'.through t') : Q = Q' := by
  revert Q Q' s s' t t'
  simp +contextual [OnePoint.forall, Point.through, linearFormThrough]
  -- Two linear forms of different slopes agree at only one `s`.
  grind

/-- Any two lines have a point in common. -/
theorem Point.exists_through_eq (l l' : Line K) :
    ∃ (Q : Point K) (s s' : OnePoint K), Q.through s = l ∧ Q.through s' = l' := by
  obtain s | ⟨a, b⟩ := l <;> obtain s' | ⟨a', b'⟩ := l'
  · -- Two rays meet at the origin.
    exact ⟨∞, s, s', rfl, rfl⟩
  -- A ray and a graph, in either order, meet at the point of the graph on that ray.
  iterate 2
    cases ‹OnePoint K› <;>
      simp [OnePoint.exists, through, linearFormThrough, sub_eq_iff_eq_add]
  obtain rfl | ne := eq_or_ne a a'
  · -- Two graphs of the same slope meet on the ray `∞`.
    exact ⟨.some (∞, a), b, b', rfl, rfl⟩
  · -- Two graphs of different slopes cross at the `s` with `b + s a = b' + s a'`.
    let s := (b' - b) / (a - a')
    use .some (s, b + s * a), a, a'
    simp [through, linearFormThrough]
    grind

end Incidence

/-! ### Slices of forms -/

variable {K : Type} [Field K] {n d : ℕ} (s t : OnePoint K)

/-- The pairs `(j, i)` with `i + j ≤ n`, which index the monomials of degree `n` in three
variables. -/
abbrev Exponent (n : ℕ) := Σ j : Fin (n + 1), Fin (n - j + 1)

variable (K) in
/-- The monomial `x ^ i * y ^ (n - j - i) * z ^ j`. -/
noncomputable def Exponent.monomial (m : Exponent n) : MvPolynomial (Fin 3) K :=
  .X 0 ^ (m.2 : ℕ) * .X 1 ^ (n - m.1 - m.2) * .X 2 ^ (m.1 : ℕ)

theorem Exponent.isHomogeneous_monomial (m : Exponent n) : (m.monomial K).IsHomogeneous n := by
  obtain ⟨j, i⟩ := m
  have degree : (monomial K ⟨j, i⟩).IsHomogeneous (i + (n - j - i) + j) :=
    ((isHomogeneous_X_pow ..).mul (isHomogeneous_X_pow ..)).mul (isHomogeneous_X_pow ..)
  convert degree
  omega

variable (K) in
/-- A line of the plane, parametrized by `ℙ¹` through a linear map `K² → K³`, and a vector `C` along
which forms are expanded (`Frame.slice`). Independence is not required. -/
structure Frame where
  /-- The matrix of the linear map. -/
  line : Matrix (Fin 3) (Fin 2) K
  /-- The vector across the line. -/
  C : Fin 3 → K

variable {W : Type*} [AddCommGroup W] [Module K W] (G : Exponent n → W)

namespace Frame

variable (P : Frame K)

/-- The image of the basis of `K²` adapted to `s` (`ParabolicBundle.frame s`, with the columns
`(1, 0), (s, 1)` for finite `s`): the vector `1` is the point of the line with parameter `s`, and
the vector `0` is the direction of the line there. -/
def lineAt : Fin 2 → Fin 3 → K := (P.line * (frame s).1)ᵀ

variable (n d) in
/-- For `d ≤ n` this matrix sends the coefficients of a form `Φ` of degree `n` to those of its polar
of order `n - d` along `C`, restricted to the line. That is a binary form of degree `d`, so slices
are indexed by their degree; `coeffMatrix` lists the coefficients of the slice of each monomial. It
is the jet of order `n - d` across the line, and the homogeneous part of degree `d` at `C`. Example:
for `Φ = x z - y²`, the line `(a, b) ↦ (0, b, a)` and `C = (1, 0, 0)` the slices `d = 2, 1, 0` are
`-b²`, `a`, `0`. -/
noncomputable def slice : Matrix (Fin (d + 1)) (Exponent n) K := coeffMatrix _ fun m =>
  bind₁ P.line.toMvPolynomial (polar P.C (n - d) (m.monomial K))

/-- **The jets of a slice are triple polars.** Let `P` be a frame and `G` a form of degree
`n = i + j + k` with coefficients in `W`. Take the polars of `G` of order `k` along the vector
`P.C`, of order `j` along the direction of the line of `P`, and of order `i` along the point `s` of
that line. The result has degree zero, and is the Taylor coefficient of order `j` at `s` of the
slice of degree `d = i + j` of `G` (`Frame.slice`). -/
theorem moduleJet_slice (i j k : ℕ) (degree : i + j = d ∧ d + k = n) :
    moduleJet s ((P.slice n d).onTuples G) j = ∑ m, MvPolynomial.constantCoeff
      (polar (P.lineAt s 1) i (polar (P.lineAt s 0) j (polar P.C k (m.monomial K)))) • G m := by
  -- The slice of a monomial is the polar `Φ m` restricted to the line, a section of `O(d)`.
  obtain ⟨rfl, rfl⟩ := degree
  let Φ (m : Exponent (i + j + k)) := polar P.C k (m.monomial K)
  have degree (m) : (Φ m).IsHomogeneous (j + i) :=
    .polar (by convert m.isHomogeneous_monomial using 1; omega)
  have isSection (m) : IsSection (i + j + 1) (bind₁ P.line.toMvPolynomial (Φ m)) :=
    ⟨_, by omega, (degree m).aeval _ P.line.toMvPolynomial_isHomogeneous⟩
  -- Its expansion at `s` is that of `Φ m` along the line through `lineAt s 1` with direction
  -- `lineAt s 0`.
  have jet (m) : jetAt (frame s) j (bind₁ P.line.toMvPolynomial (Φ m)) =
      (polar (P.lineAt s 0) j (Φ m)).eval (P.lineAt s 1) := by
    rw [jetAt_frame, localExpansion, expansion_bind₁]
    exact (MvPolynomial.aeval_polar _).symm
  rw [moduleJet, ← onTuples_mul, jetRow, slice, Nat.add_sub_cancel_left,
    formRows_mul_coeffMatrix _ isSection]
  simp only [onTuples_apply, of_apply, jet, (degree _).polar.polar_eq_C, Φ,
    MvPolynomial.constantCoeff_C]

end Frame

local notation "γ" => ParabolicBundle.frame

/-- The frame for expanding forms across a given line. A point `[a : b]` of `ℙ¹` goes to the
following point of the line, so that a ray is parametrized by the height and a graph by `X`.

* The ray `s ∈ K`: `(s b, b, a)`, and `C = (1, 0, 0)`.
* The ray `∞`: `(b, 0, a)`, and `C = (0, 1, 0)`.
* The graph `Y = w₁ X + w₂`: `(a, b, w₁ a + w₂ b)`, and `C = (0, 0, 1)`, the origin.

The formula treats all rays at once through the matrix `γ s` with the columns `(1, 0), (s, 1)`, or
`(0, 1), (1, 0)` for `s = ∞`. -/
def Line.frame : Line K → Frame K :=
  Sum.elim (fun s => ⟨!![0, γ s 0 1; 0, γ s 1 1; 1, 0], ![γ s 0 0, γ s 1 0, 0]⟩)
    fun w => ⟨!![1, 0; 0, 1; w.1, w.2], ![0, 0, 1]⟩

/-- The frame for taking homogeneous parts at a point `Q`. Its vector `C` is `Q`, and its line
parametrizes the directions at `Q`, as in `Point.through`. A point `[a : b]` of `ℙ¹` goes to the
following point.

* For the origin: `(a, b, 0)`, and `C = (0, 0, 1)`.
* For `Q = (s, c)` with `s ∈ K`: `(b, 0, a)`, the direction of slope `a / b`, and `C = (s, 1, c)`.
* For `Q = (∞, c)`: `(0, b, a)`, and `C = (1, 0, c)`. -/
def Point.frame (Q : Point K) : Frame K :=
  match Q with
  | ∞ => { line := !![1, 0; 0, 1; 0, 0], C := ![0, 0, 1] }
  | .some (.some s, c) => { line := !![0, 1; 0, 0; 1, 0], C := ![s, 1, c] }
  | .some (∞, c) => { line := !![0, 0; 0, 1; 1, 0], C := ![1, 0, c] }

/-- The homogeneous part of degree `n - j` of a form at the origin `[0 : 0 : 1]` (the point `∞`) has
as its `i`-th entry the coefficient of `x ^ i * y ^ (n - j - i) * z ^ j`; `selectionMatrix` picks
out these coefficients. -/
theorem slice_origin (j : Fin (n + 1)) :
    (Point.frame ∞).slice n (n - j) = selectionMatrix K (⟨j, ·⟩) := by
  -- Substitute `(X, 1, Y)` in a monomial `m`: it becomes `X ^ i * Y ^ j'`, and the entry is the
  -- coefficient of `X ^ k * Y ^ j`.
  ext k ⟨j', i⟩
  let m := Exponent.monomial K ⟨j', i⟩
  have entry : (Point.frame ∞).slice n (n - j) k ⟨j', i⟩ =
      ((.C (X ^ i.1) * X ^ j'.1 : K[X][X]).coeff j).coeff k := calc
    -- The polar along `z`, restricted to the line `z = 0` and expanded at `y = 1`.
    _ = (expansion 1 (bind₁ !![1, 0; 0, 1; 0, 0].toMvPolynomial
          (polar ![0, 0, 1] (n - (n - j)) m))).coeff k := rfl
    _ = _ := by
        rw [expansion_bind₁, expansion, MvPolynomial.onLine, MvPolynomial.aeval_polar]
        simp [m, Exponent.monomial, Nat.sub_sub_self j.is_le]
  rw [entry, coeff_C_mul_X_pow]
  obtain rfl | ne := eq_or_ne j' j
  · simp [selectionMatrix, Fin.ext_iff, eq_comm]
  · simp [selectionMatrix, ne, Fin.val_ne_of_ne ne.symm]

/-- The frame `P` of a point `Q` and the frame `ℓ` of the line through it in the direction `t` share
three vectors: the point `Q`, the direction of the line and a direction across it. For `Q = (s, b)`
and finite `s`, `t` these are `(s, 1, b)`, `(1, 0, t)` and `(0, 0, 1)`. -/
theorem Point.frame_eq_lineAt : ∀ (Q : Point K) (t),
    let P := Q.frame
    let ℓ := (Q.through t).frame
    P.C = ℓ.lineAt (Q.position t) 1 ∧ P.lineAt t 1 = ℓ.lineAt (Q.position t) 0 ∧
      P.lineAt t 0 = ℓ.C := by
  -- Compare coordinates. `Q` is the origin or a point `(s, b)`, and `s`, `t` are finite or `∞`.
  simp [OnePoint.forall, through, position, frame, Line.frame, Frame.lineAt, val_frame, funext_iff,
    Fin.forall_fin_succ, linearFormThrough, mul_comm, -transpose_mul]

open Plane.Frame

/-- The *jet* of order `j` of the form `G` across the line `ℓ`: the slice that is its Taylor
coefficient of order `j` across `ℓ`, a form of degree `n - j` on that line. -/
noncomputable abbrev Line.jet (ℓ : Line K) (G : Exponent n → W) (j : ℕ) : Fin (n - j + 1) → W :=
  (ℓ.frame.slice n (n - j)).onTuples G

/-- The homogeneous *part* of degree `d` of the form `G` at the point `Q`, a form on the `ℙ¹` of
directions at `Q`. -/
noncomputable abbrev Point.part (Q : Point K) (G : Exponent n → W) (d : ℕ) : Fin (d + 1) → W :=
  (Q.frame.slice n d).onTuples G

/-- **One Taylor coefficient, in two orders.** Let `G` be a form of degree `n` with coefficients in
`W`, and `ℓ = Q.through t` the line through the point `Q` in the direction `t`. In coordinates `u`
along `ℓ` and `v` across it, centred at `Q`, both sides are the coefficient of `u ^ i v ^ j`. Left:
take the homogeneous part of degree `d = i + j` at `Q`, a section on the `ℙ¹` of directions, then
its `j`-th Taylor coefficient at `t`. Right: take the coefficient of `v ^ j`, a form of degree
`n - j` on `ℓ`, then its `i`-th one at `Q`, the point `Q.position t` of `ℓ`. -/
theorem jet_slice_point_eq_jet_slice_line (Q : Point K) (d i j : ℕ)
    (degree : i + j = d ∧ d ≤ n := by grind) :
    moduleJet t (Q.part G d) j = moduleJet (Q.position t) ((Q.through t).jet G j) i := by
  -- Both are polars along the point, the direction of the line and the direction across it.
  obtain ⟨point_eq, along_eq, across_eq⟩ := Q.frame_eq_lineAt t
  rw [moduleJet_slice _ _ _ i j (n - d) (by omega), moduleJet_slice _ _ _ (n - d) i j (by omega),
    ← point_eq, ← along_eq, ← across_eq]
  simp only [MvPolynomial.polar_comm (w := Q.frame.C)]

variable {G t} in
/-- If a form vanishes to the order `j` along a line through `Q`, its parts at `Q` vanish to the
order `j` at the direction of the line. -/
theorem Point.moduleJet_part_eq_zero {Q : Point K} {j k : ℕ}
    (across : ∀ j' < j, (Q.through t).jet G j' = 0) (orders : k < j ∧ k ≤ d ∧ d ≤ n) :
    moduleJet t (Q.part G d) k = 0 := by
  rw [jet_slice_point_eq_jet_slice_line t G Q d (d - k) k, across k orders.1]
  simp [moduleJet]

/-- Let the rays `t`, `t'` be the lines `x = 0` and `y = 0`, in either order: the two coordinate
axes at the origin. Take the Taylor coefficient of order `j` of the form `G` across the ray `t`, a
form on that ray, and then its jet of order `i` at the origin. The same results if `t` is exchanged
with `t'` and `i` with `j`, as both are one coefficient of `G`. -/
theorem moduleJet_jet_eq_of_axes {t t' : OnePoint K} (axes : s(t, t') = s(.some 0, ∞)) {i j : ℕ}
    (le : i + j ≤ n) :
    moduleJet (∞ : OnePoint K) (Line.jet (.inl t) G j) i =
      moduleJet (∞ : OnePoint K) (Line.jet (.inl t') G i) j := by
  -- Both are jets of the part of degree `i + j` at the origin, a polynomial whose jets at `0` are
  -- its coefficients, and at `∞` the same in reverse order.
  have reverse (a b) (sum : a + b = i + j) :
      jetRow ((0 : K) : OnePoint K) (i + j + 1) a = jetRow ∞ (i + j + 1) b := by
    ext _ k
    simp [jetRow_apply, coeff_X_pow, show a = k ↔ b = i + j - k by omega]
  refine (jet_slice_point_eq_jet_slice_line t G ∞ (i + j) i j).symm.trans
    (.trans ?_ (jet_slice_point_eq_jet_slice_line t' G ∞ (i + j) j i))
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.1 axes <;>
    simp only [moduleJet, reverse i j rfl, reverse j i (add_comm ..)]

end ModP.Plane
