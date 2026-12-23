import New.ModP.Plane.Inequality
import Lib.Polynomial.ProjectiveLine.PrimeFieldPoint

/-!
# Superadditivity of the Harder–Narasimhan norm

This is the main file of `New.ModP.Plane`, part of step 5 of the overview (Digits); the plan and the
glossary are in `Polynomials`. It applies the plane inequality (`Inequality`) to two arrangements of
lines. Let `K = 𝔽̄_p` and `W` (`M` in the code) be a rank module; in a basis adapted to two
filtrations of `W`, `x ∔ y` adds the jumps and `⟪x, y⟫` averages their products. For weights `z` at
marked points of `ℙ¹` let `T(z)` be the squared norm of the Harder–Narasimhan (HN) filtration, which
is that of each fibre.

A grid gives the main result (`norm_fibre_hnFiltration_sq_superadditive`): for `w` at one point and
`x a` or `x' a` at the others, `T(w; x) + T(w; x') + 2 ∑ ⟪x a, x' b⟫ ≤ T(w; x ∔ x') + ‖w‖²`. For one
point and no `w` this is the expansion of `‖x ∔ x'‖²`. Without `w`, equality makes the fibres off
the marked points add. So HN fibres add over independent random variables
(`New.ModP.CenteredPoint`).

All lines of `ℙ²(𝔽_p)`, each with a filtration, give the second result
(`sum_norm_hnFiltration_sq_le`): up to squared norms of weights, `T` on one further line bounds the
sum of `T` over the points. So translates over `𝔽_p²` have an HN filtration of maximal norm if those
over each line have (`New.ModP.Saturation.Basic`).
-/

open Function ParabolicBundle RankModule RealFiltration CatZeroCone ModP Plane
  Polynomial OnePoint Fintype MetricLattice
open scoped NNReal RealInnerProductSpace

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι : Type} [Fintype ι]

local notation "K" => 𝔽̄_[p]

/-! ### A grid of lines

Move the point `s` of `w` to `∞`, and let `c a ∈ K` be the other marked points. Put `x a` on the
horizontal line `Y = c a`, `x' b` on the diagonal line `Y = X + c b`, and `w` on the line at
infinity. The *excess* of a crossing is `T` of the lines through it minus their squared norms. The
Chern number is the sum of all squared norms and all excesses:

* the lines give `‖w‖² + ∑ ‖x a‖² + ∑ ‖x' b‖²`;
* the horizontal lines meet at infinity, with the excess `T(w; x) - ‖w‖² - ∑ ‖x a‖²`, and likewise
  the diagonal ones;
* the lines of `x a` and `x' b` cross with the excess `2 ⟪x a, x' b⟫`.

The total is `T(w; x) + T(w; x') + 2 ∑ ⟪x a, x' b⟫ - ‖w‖²`. The further line `X = 0` passes through
the crossings of `x a` with `x' a` and gives `T(w; x ∔ x')`. Without `w` the line at infinity is a
further line too, which gives the case of equality. -/

section AtInfinity

variable {J I : Type} [Fintype J] [Fintype I] {μ : J ⊕ I ↪ OnePoint 𝔽̄_[p]} (c : I → 𝔽̄_[p])

/-- The lines of the grid: the ray `∞` (the line at infinity), indexed by `J`, and the lines
`Y = i X + c a` of the slopes `i = 0, 1`. -/
private noncomputable abbrev gridLine : J ⊕ Fin 2 × I → Line K :=
  Sum.map (fun _ => ∞) (.map ![0, 1] c)

/-- The slopes `0` and `1` as points of `ℙ¹`. -/
private noncomputable abbrev gridSlope : Fin 2 ↪ OnePoint K := ⟨![(0 : K), (1 : K)], by simp⟩

variable (J) in
/-- The lines `Y = c a` and `Y = X + c b` cross in `(c a - c b, c a)`, with the slopes `0`, `1`. -/
private noncomputable abbrev crossingPencil (a b : I) : Pencil (gridLine (J := J) c) where
  centre := .some (↑(c a - c b), c a)
  line i := .inr (i, ![a, b] i)
  direction := gridSlope
  through_eq := by simp [Point.through, linearFormThrough]

variable {c} (nodes : ∀ v, μ v = v.elim (fun _ => ∞) (c ·))

/-- The pencil of the lines `Y = i X + c a` of slope `i` and the line at infinity (indexed by `J`),
which all pass through the point `(∞, i)`. The direction of a line at this point is its intercept
`c a`, and `∞` for the line at infinity (`Point.through`). These directions are the marked points
`μ`, since `nodes` says that `μ` is `∞` on `J` and `c a` at `a ∈ I`. -/
private noncomputable abbrev parallelPencil (i : Fin 2) : Pencil (gridLine (J := J) c) where
  centre := .some (∞, ![0, 1] i)
  line := Sum.map id (i, ·)
  direction := μ
  through_eq := by simp [Point.through, linearFormThrough, nodes]

/-- The pencils in which the lines `gridLine c` meet: the two families of parallel lines, which meet
the line at infinity in the points `(∞, i)` for the slopes `i = 0, 1`, and the crossings of two
lines of different slopes. -/
private noncomputable abbrev gridCrossings : Crossings (gridLine (J := J) c) where
  pencil := Sum.elim (parallelPencil nodes) (uncurry (crossingPencil J c))
  injective_centre := by
    -- The numbers `c a - c b` and `c a` determine `a` and `b`.
    have injective : Injective c := fun a b eq => Sum.inr.inj (μ.injective (by simp [nodes, eq]))
    simp [Injective, ← injective.eq_iff]
    grind
  meets := by simp +instances [Pairwise]

variable (w : J → M.Filtration) (x x' : I → M.Filtration)

local notation "f" y:max => LimitBundleFiltration.fibre (hnFiltration μ (Sum.elim w y)) ∞

/-- Put `w` on the ray `∞`, `x a` on the line `Y = c a` and `x' b` on the line `Y = X + c b`. -/
private abbrev gridWeight : J ⊕ Fin 2 × I → M.Filtration :=
  Sum.elim w fun l => ![x, x'] l.1 l.2

local notation "z" => gridWeight w x x'

/-- The lines of slope `i` carry the weights `w` and `x`, or `w` and `x'`, at the points `μ`. -/
private theorem hnFiltration_parallelPencil (i : Fin 2) :
    (parallelPencil nodes i).hnFiltration z = hnFiltration μ (Sum.elim w (![x, x'] i)) :=
  congrArg (hnFiltration μ) Sum.elim_comp_map

/-- Give the lines of the grid the weights `z` (`gridWeight`). The Chern number
(`Crossings.chernNumber`) adds the squared norms of the weights and the excesses (`Pencil.excess`)
of the crossings. It equals `‖f x‖² + ‖f x'‖² + 2 ∑ ⟪x a, x' b⟫ - ∑ ‖w j‖²`, where `f y` is the
fibre at `∞` of the Harder–Narasimhan filtration for `w` at `∞` and `y a` at `c a`. -/
private theorem chernNumber_gridCrossings : (gridCrossings nodes).chernNumber z =
    ‖f x‖ ^ 2 + ‖f x'‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2 := by
  -- Add the squared norms of the weights and the excesses of the two kinds of pencils.
  have lines : ∑ l, ‖z l‖ ^ 2 = ∑ j, ‖w j‖ ^ 2 + (∑ a, ‖x a‖ ^ 2 + ∑ a, ‖x' a‖ ^ 2) := by
    simp [sum_prod_type]
  have parallel (i) : (parallelPencil nodes i).excess z =
      ‖f (![x, x'] i)‖ ^ 2 - (∑ j, ‖w j‖ ^ 2 + ∑ a, ‖![x, x'] i a‖ ^ 2) := by
    rw [Pencil.excess, hnFiltration_parallelPencil, norm_fibre_hnFiltration]
    simp
  have crossing (a b) : (crossingPencil J c a b).excess z = 2 * ⟪x a, x' b⟫ := calc
    _ = ‖x a ∔ x' b‖ ^ 2 - (‖x a‖ ^ 2 + ‖x' b‖ ^ 2) := by
      simp [Pencil.excess, Pencil.hnFiltration, hnFiltration_fin_two,
        LimitBundleFiltration.norm_const]
    _ = _ := by rw [norm_coneAdd_sq, add_sub_cancel_left]
  simp [Crossings.chernNumber, lines, parallel, crossing, sum_prod_type, ← Finset.mul_sum]
  ring

include nodes in
/-- **Superadditivity of the squared norm of the Harder–Narasimhan fibre, at the point `∞`**; a
Möbius map reduces the general case to this one. Put weights `y a` at the points `c a` of `K`, and a
fixed weight `w` at `∞` unless `J` is empty. Let `f y` be the fibre at `∞` of their
Harder–Narasimhan filtration, and let `x'' a = x a ∔ x' a` be the filtration whose jumps are the
sums of those of `x a` and `x' a`. Then `B = ‖f x‖² + ‖f x'‖² + 2 ∑ ⟪x a, x' b⟫ - ‖w‖²` is at most
`‖f x''‖²`. If there is no weight at `∞`, and `‖f x''‖²` or `‖f x ∔ f x'‖²` is at most `B`, then the
fibres add: `f x'' = f x ∔ f x'`. -/
private theorem norm_fibre_hnFiltration_sq_superadditive_at_infty :
    letI bound := ‖f x‖ ^ 2 + ‖f x'‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫ - ∑ j, ‖w j‖ ^ 2
    letI x'' (a : I) := x a ∔ x' a
    bound ≤ ‖f x''‖ ^ 2 ∧ (IsEmpty J →
      ‖f x''‖ ^ 2 ≤ bound ∨ ‖f x ∔ f x'‖ ^ 2 ≤ bound → f x'' = f x ∔ f x') := by
  -- The bound is the Chern number of the grid `C`.
  let C := gridCrossings nodes
  rw [← chernNumber_gridCrossings nodes]
  -- The further line `X = 0`, the ray `0`, meets the ray `∞` in the origin and all other lines in
  -- the crossings `(0, c a)`.
  let origin (j : J) : Pencil (gridLine c) :=
    { centre := ∞, line := fun _ => .inl j, direction := .punit ∞, through_eq _ := rfl }
  let L : Transversal (gridLine c) (.some 0) :=
    { height := μ
      pencil := Sum.elim origin fun a => crossingPencil J c a a
      notMem_range := by simp
      centre_eq := by simp [origin, nodes]
      cover := by simp +instances [origin] }
  have sums : L.hnFiltration z = hnFiltration μ (Sum.elim w fun a => x a ∔ x' a) := by
    refine congrArg (hnFiltration μ) (funext ?_)
    rintro (j | a)
    · -- The one line at the origin induces its own weight `w j`.
      simp +instances [L, origin, Pencil.hnFiltration, hnFiltration_punit]
    · -- The two lines at a crossing induce the sum `x a ∔ x' a` of their weights.
      simp +instances [L, Pencil.hnFiltration, hnFiltration_fin_two]
  -- So the inequality is the plane inequality for `L`.
  refine ⟨by grw [C.chernNumber_le z L, sums, norm_fibre_hnFiltration], fun empty => ?_⟩
  -- Without `w` the ray `∞` is a further line too. It has two marked points, whose weights `f x`
  -- and `f x'` add.
  let L' : Transversal (gridLine c) ∞ :=
    { height := gridSlope
      pencil := parallelPencil nodes
      notMem_range := by simp
      centre_eq := Fin.forall_fin_two.2 ⟨rfl, rfl⟩
      cover := by simp +instances }
  have parallels : (L'.hnFiltration z).fibre ∞ = f x ∔ f x' := by
    simp +instances [L', Transversal.hnFiltration, hnFiltration_fin_two,
      hnFiltration_parallelPencil]
  -- Freeness: equality on either ray makes the fibres `g`, `g'` at the origin equal.
  let g := (L.hnFiltration z).fibre ∞
  let g' := (L'.hnFiltration z).fibre ∞
  have off : ∞ ∉ Set.range μ := by simp [nodes]
  have off' : ∞ ∉ Set.range (gridSlope (p := p)) := by simp
  have free : ‖g‖ ^ 2 ≤ C.chernNumber z ∨ ‖g'‖ ^ 2 ≤ C.chernNumber z → g = g' := by
    rintro (on_zero | on_infty)
    · exact C.fibre_hnFiltration_eq_of_norm_sq_le_chernNumber z L L' rfl off off' on_zero
    · exact (C.fibre_hnFiltration_eq_of_norm_sq_le_chernNumber z L' L
        Sym2.eq_swap off' off on_infty).symm
  simpa only [g, g', sums, parallels] using free

end AtInfinity

section Grid

variable {ν : ι ↪ OnePoint 𝔽̄_[p]} {s : OnePoint 𝔽̄_[p]} (x x' : ι → M.Filtration)

local notation "h" z:max t:max => LimitBundleFiltration.fibre (hnFiltration ν z) t

open Classical in
variable (ν s) in
/-- Sort the marked points into `s`, if it is marked, and the others. A Möbius map moves `s` to `∞`
and the others to numbers `c a`. The Harder–Narasimhan fibre at `∞` for the new marked points `ν'`,
each with its old weight, is the fibre at `s` for `ν`. This places the lines of the grid. -/
private theorem exists_fibre_hnFiltration_eq_at_infty :
    ∃ (ν' : {v // ν v = s} ⊕ {v // ν v ≠ s} ↪ OnePoint K) (c : _ → K),
      (∀ v, ν' v = v.elim (fun _ => ∞) (c ·)) ∧
      ∀ z : ι → M.Filtration,
        h z s = (hnFiltration ν' (Sum.elim (z ·) (z ·))).fibre ∞ := by
  -- Write `s = γ • ∞`, sort the marked points by `e` and move them by `γ⁻¹`.
  obtain ⟨γ, rfl⟩ : ∃ γ : GL (Fin 2) K, γ • ∞ = s := ⟨_, (exists_mem_SL2 K s).choose_spec⟩
  let e := Equiv.sumCompl (ν · = γ • ∞)
  let ν' := γ⁻¹ • e.toEmbedding.trans ν
  have infty (v) : ν' v = ∞ ↔ ν (e v) = γ • ∞ := inv_smul_eq_iff (g := γ)
  have finite (a : {v // ν v ≠ γ • ∞}) : ∃ c : K, ↑c = ν' (.inr a) :=
    ne_infty_iff_exists.1 ((infty (.inr a)).not.2 a.2)
  choose c nodes using finite
  refine ⟨ν', c, ?_, fun z => ?_⟩
  · rintro (j | a)
    · exact (infty _).2 j.2
    · exact (nodes a).symm
  · -- Neither the renumbering `e` nor the Möbius map changes the fibre: `γ • ν' v = ν (e v)`.
    rw [← fibre_hnFiltration_mobius_equiv ν z ∞ γ e (ν' := ν') (by simp [ν'])]
    congr! with (_ | _)

open Classical in
/-- **Superadditivity in the weights, and its case of equality.** Let the weights `x`, `x'`, `x''`
agree at `s`, if it is a marked point, and let `x'' a = x a ∔ x' a` at the other marked points. Let
`h x`, `h x'` and `h x''` be the fibres at `s` of their Harder–Narasimhan filtrations, and `w` the
common weight at `s`, or `0` if `s` is not marked.

Then `B = ‖h x‖² + ‖h x'‖² + 2 ∑ ⟪x a, x' b⟫ - ‖w‖²`, with the sum over all pairs `a, b` of marked
points other than `s`, is at most `‖h x''‖²`. If `s` is not marked, and `‖h x''‖²` or
`‖h x ∔ h x'‖²` is at most `B`, then `h x'' = h x ∔ h x'`. -/
theorem ParabolicBundle.norm_fibre_hnFiltration_sq_superadditive (x'' : ι → M.Filtration)
    (common : ∀ v, ν v = s → x' v = x v ∧ x'' v = x v) (sum : ∀ v, ν v ≠ s → x'' v = x v ∔ x' v) :
    letI bound := ‖h x s‖ ^ 2 + ‖h x' s‖ ^ 2 +
      2 * ∑ a with ν a ≠ s, ∑ b with ν b ≠ s, ⟪x a, x' b⟫ - ∑ j with ν j = s, ‖x j‖ ^ 2
    bound ≤ ‖h x'' s‖ ^ 2 ∧ (s ∉ Set.range ν →
      ‖h x'' s‖ ^ 2 ≤ bound ∨ ‖h x s ∔ h x' s‖ ^ 2 ≤ bound → h x'' s = h x s ∔ h x' s) := by
  -- Move `s` to `∞`. The type `J` indexes `w`, and has at most one element; `I` indexes the other
  -- marked points.
  let J := {v // ν v = s}
  let I := {v // ν v ≠ s}
  obtain ⟨μ, c, nodes, moved⟩ := exists_fibre_hnFiltration_eq_at_infty (M := M) ν s
  have at_s (j : J) : x' j = x j ∧ x'' j = x j := common j j.2
  have off_s (a : I) : x'' a = x a ∔ x' a := sum a a.2
  -- So the three fibres are those of the grid theorem, for `w = x` on `J` and `x`, `x'` on `I`.
  simp only [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ, moved, at_s, off_s]
  obtain ⟨le, equality⟩ := norm_fibre_hnFiltration_sq_superadditive_at_infty nodes
    (fun j : J => x j) (fun a : I => x a) fun a : I => x' a
  exact ⟨le, fun unmarked => equality ⟨fun j => unmarked ⟨j, j.2⟩⟩⟩

local notation "x''" => fun a => x a ∔ x' a

/-- The case of `norm_fibre_hnFiltration_sq_superadditive` without a weight at `s`. Here
`‖h x ∔ h x'‖² ≤ B` says that `⟪h x, h x'⟫ ≤ ∑ ⟪x a, x' b⟫`. -/
theorem ParabolicBundle.norm_fibre_hnFiltration_sq_superadditive_of_notMem (off : s ∉ Set.range ν) :
    letI bound := ‖h x s‖ ^ 2 + ‖h x' s‖ ^ 2 + 2 * ∑ a, ∑ b, ⟪x a, x' b⟫
    bound ≤ ‖h x'' s‖ ^ 2 ∧
      (‖h x'' s‖ ^ 2 ≤ bound ∨ ⟪h x s, h x' s⟫ ≤ ∑ a, ∑ b, ⟪x a, x' b⟫ →
        h x'' s = h x s ∔ h x' s) := by
  have ne (v) : ν v ≠ s := fun eq => off ⟨v, eq⟩
  simpa [ne, norm_coneAdd_sq] using norm_fibre_hnFiltration_sq_superadditive (ν := ν) (s := s)
    x x' x'' (by simp [ne]) fun _ _ => rfl

/-- **Additivity.** Let the weights `x a` be orthogonal to the weights `x' b`, and let their
Harder–Narasimhan fibres `h`, `h'` be orthogonal at all points. Then at each point, a marked point
or not, the fibre for the weights `x a ∔ x' a` is `h ∔ h'`. -/
theorem ParabolicBundle.fibre_hnFiltration_coneAdd_of_inner_eq_zero
    (weights : ∀ a b, ⟪x a, x' b⟫ = 0) (fibres : ∀ t, ⟪h x t, h x' t⟫ = 0) :
    h x'' s = h x s ∔ h x' s := by
  -- At a point `t` off the marked points the fibres add. This gives the norm of the left side.
  obtain ⟨t, off⟩ := (Set.finite_range ν).exists_notMem
  have additive : h x'' t = h x t ∔ h x' t :=
    (norm_fibre_hnFiltration_sq_superadditive_of_notMem x x' off).2
      (.inr (by simp [weights, fibres]))
  have pythagoras : ‖h x'' s‖ ^ 2 = ‖h x s‖ ^ 2 + ‖h x' s‖ ^ 2 := by
    simpa [← additive, norm_fibre_hnFiltration, fibres] using norm_coneAdd_sq (h x t) (h x' t)
  -- Its products with both terms are large: test the filtration for the sums with the other two.
  have test (y y' : ι → M.Filtration) :
      ‖h y s‖ ^ 2 + ∑ b, ∑ a, ⟪y a, y' b⟫ ≤ ⟪h (fun a => y a ∔ y' a) s, h y s⟫ := by
    refine .trans ?_ (inner_hnFiltration_le_inner_fibre ..)
    have gradient := isGradientOn_hnFiltration ν y
    grw [norm_fibre_hnFiltration, sum_inner_le_inner_hnFiltration ν, gradient.norm_sq_le,
      parabolicDegree_add_sum_inner_le _ _ gradient.mem, inner_comm]
  have first : ‖h x s‖ ^ 2 ≤ ⟪h x'' s, h x s⟫ := by simpa [weights] using test x x'
  have second : ‖h x' s‖ ^ 2 ≤ ⟪h x'' s, h x' s⟫ := by
    simpa [coneAdd_comm, inner_comm (x' _), weights] using test x' x
  exact eq_coneAdd_of_norm_sq_add_le_inner (by linarith [fibres s])

end Grid

/-! ### The plane over the prime field

A `Line` is `.inl s`, the vertical line `X = s` or for `s = ∞` the line at infinity, or
`.inr (a, b)`, the line `Y = a X + b`. The lines of the first kind meet in the origin, the vertical
point at infinity. `Q.through s` is the line through the point `Q` in the direction `s`.

The further line is `X = t` for a fixed root `t` of `t ^ p = t + 1`. As `t ∉ 𝔽_p`, it misses all
points over `𝔽_p` but the origin, and meets the lines `Y = a X + b` at distinct heights
`Y = b + t a`. This choice of `t` makes these heights the preimage of `𝔽_p` under `s ↦ s ^ p - s`.
Below, `σ` is the inclusion of `𝔽_p` in `K`, and the notation `ℙ` stands for the inclusion of
`ℙ¹(𝔽_p)` in `ℙ¹(K)`. -/

namespace ModP

variable (p) in
/-- The Artin–Schreier equation `t ^ p = t + 1` has a root in `𝔽̄_p`. -/
theorem exists_pow_eq_add_one : ∃ t : K, t ^ p = t + 1 :=
  (IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C' p p (-1) 1 1 dvd_rfl
    (Fact.out : p.Prime).two_le one_ne_zero).imp fun _ root => by linear_combination -root

variable (p) in
/-- A root `t` of `t ^ p = t + 1` in `𝔽̄_p`, fixed once and for all: a point that Frobenius
translates by `1`. -/
noncomputable def artinSchreierRoot : K := (exists_pow_eq_add_one p).choose

local notation "t" => artinSchreierRoot p
local notation "σ" => ZMod.castHom (dvd_refl p) K
local notation "ℙ" => primeFieldPoint p

theorem artinSchreierRoot_pow : t ^ p = t + 1 := (exists_pow_eq_add_one p).choose_spec

/-- Each line over `𝔽_p` passes through `p + 1` points, so a sum over points and directions counts
it `p + 1` times. -/
theorem sum_through (f : Line (ZMod p) → ℝ) :
    ∑ Q : Point (ZMod p), ∑ s, f (Q.through s) = (p + 1) * ∑ l, f l := by
  simpa [sum_prod_type, OnePoint.card_eq, -sum_sum_type] using
    bijective_position_through.sum_comp (f ·.2)

/-- The map `s ^ p - s` takes `b + t a` to `a`, for `w = (a, b)` over `𝔽_p`. -/
theorem pow_sub_self (w : ZMod p × ZMod p) :
    (σ w.2 + t * σ w.1) ^ p - (σ w.2 + t * σ w.1) = σ w.1 := by
  simp only [add_pow_char, mul_pow, ← map_pow, ZMod.pow_card, artinSchreierRoot_pow]
  ring

variable (p) in
/-- The `p ^ 2 + 1` points `∞` and `b + t a` (`a, b ∈ 𝔽_p`) of `ℙ¹(K)`, where `t ^ p = t + 1`. They
are the heights at which the vertical line `X = t` meets the lines of `ℙ²(𝔽_p)`: the line
`Y = a X + b` at `b + t a`, the vertical lines and the line at infinity at `∞`. They are distinct
because `t` is not in `𝔽_p`, and they form the preimage of `ℙ¹(𝔽_p)` under `s ↦ s ^ p - s`. -/
noncomputable def artinSchreierPoint : OnePoint (ZMod p × ZMod p) ↪ OnePoint K where
  toFun := OnePoint.map fun w => σ w.2 + t * σ w.1
  inj' := Option.map_injective fun w w' eq => by
    have first : w.1 = w'.1 := (σ).injective (by rw [← pow_sub_self w, ← pow_sub_self w', eq])
    exact Prod.ext first ((σ).injective (by simpa only [first, add_left_inj] using eq))

/-- **The plane inequality for all lines of `ℙ²(𝔽_p)`.** Each line `l` carries a filtration `z l` of
`W`. At a point `Q`, the `p + 1` lines through it give weights on `ℙ¹(𝔽_p)`, by direction; let `T Q`
be the squared norm of their Harder–Narasimhan (HN) filtration. Let `T'` be the squared norm of the
HN filtration induced on the further line `X = t`, where `t ^ p = t + 1`. This line meets each
`Y = a X + b` alone, at `Y = b + t a`, where the weight is that of the line (`z ∘ .inr`). It meets
the other `p + 1` lines (`z ∘ .inl`) at `Y = ∞`, where the weight is their HN fibre at `t`. Then
`∑ Q, T Q ≤ T' + p * ∑ l, ‖z l‖ ^ 2`. -/
theorem sum_norm_hnFiltration_sq_le (z : Line (ZMod p) → M.Filtration) :
    ∑ Q : Point (ZMod p), ‖hnFiltration ℙ (z ∘ Q.through)‖ ^ 2 ≤
      ‖hnFiltration (artinSchreierPoint p)
      (·.elim ((hnFiltration ℙ (z ∘ .inl)).fibre t) (z ∘ .inr))‖ ^ 2 + p * ∑ l, ‖z l‖ ^ 2 := by
  -- Apply the plane inequality to the crossings `C` of all lines and the transversal `L`, the ray
  -- `t`. The lines meet in the points over `𝔽_p`.
  let ℓ : Line (ZMod p) → Line K := Sum.map (.map σ) (.map σ σ)
  have rational : ∀ (Q : Point (ZMod p)) (s : OnePoint (ZMod p)),
      Point.through (Q.map (.map (.map σ) σ)) (s.map σ) = ℓ (Q.through s) := by
    simp [OnePoint.forall, ℓ, Point.through, linearFormThrough, -ZMod.castHom_apply]
  let P (Q : Point (ZMod p)) : Pencil ℓ :=
    { centre := Q.map (.map (.map σ) σ), line := Q.through, direction := ℙ
      through_eq := rational Q }
  let C : Crossings ℓ :=
    { pencil := P
      injective_centre := Option.map_injective ((ℙ).injective.prodMap (σ).injective)
      meets l l' _ := Point.exists_through_eq l l' }
  -- The ray `t` is not among them, as Frobenius fixes the points of `ℙ¹(𝔽_p)` and moves `t`.
  have irrational (s) (eq : ℙ s = t) : False := by
    have fixed : t ^ p = t := by simpa [eq] using map_pow_primeFieldPoint 1 s
    simp [artinSchreierRoot_pow] at fixed
  -- It meets the rays at the origin, and the graphs `Y = a X + b` one by one, in `(t, b + t a)`.
  let onGraph (w : ZMod p × ZMod p) : Pencil ℓ :=
    { centre := .some (t, σ w.2 + t * σ w.1)
      line := fun _ => .inr w
      direction := .punit (σ w.1)
      through_eq _ := by
        show .inr (σ w.1, σ w.2 + t * σ w.1 - t * σ w.1) = (.inr (σ w.1, σ w.2) : Line K)
        rw [add_sub_cancel_right] }
  let L : Transversal ℓ t :=
    { height := artinSchreierPoint p
      pencil := (·.elim (P ∞) onGraph)
      notMem_range := by simpa [ℓ] using! irrational
      centre_eq := by rintro (_ | w) <;> rfl
      cover := by
        rintro (s | w)
        · exact ⟨∞, s, rfl⟩
        · exact ⟨w, (), rfl⟩ }
  have restricted : L.hnFiltration z = hnFiltration (artinSchreierPoint p)
      (·.elim ((hnFiltration ℙ (z ∘ .inl)).fibre t) (z ∘ .inr)) := by
    refine congrArg (hnFiltration _) (funext (OnePoint.rec rfl fun w => ?_))
    -- A pencil of one line has the weight of that line as its fibre.
    simp +instances [L, onGraph, Pencil.hnFiltration, hnFiltration_punit]
  -- In the Chern number each line is added once and subtracted `p + 1` times.
  let T (Q : Point (ZMod p)) := ‖hnFiltration ℙ (z ∘ Q.through)‖ ^ 2
  calc ∑ Q, T Q
    _ = ∑ l, ‖z l‖ ^ 2 + ∑ Q, (T Q - ∑ s, ‖z (Q.through s)‖ ^ 2) + p * ∑ l, ‖z l‖ ^ 2 := by
        rw [Finset.sum_sub_distrib, sum_through (‖z ·‖ ^ 2)]
        ring
    _ = C.chernNumber z + p * ∑ l, ‖z l‖ ^ 2 := rfl
    _ ≤ _ := by grw [C.chernNumber_le z L, restricted]

/-- Let `t ^ p = t + 1`. The points `b + t a` (`a, b ∈ 𝔽_p`) with multiplicity `1` and `∞` with
multiplicity `p` are the preimages of `ℙ¹(𝔽_p)` under a rational map that takes `b + t a` to `a`,
namely `X ^ p - X` (`HasFibres`). So filtrations at these points that depend only on `a` are pulled
back from `ℙ¹(𝔽_p)`; `New.ModP.Saturation.PencilFibre` uses this. -/
theorem exists_hasFibres_artinSchreierPoint :
    ∃ φ : RationalMap K, φ.HasFibres (artinSchreierPoint p) ℙ (OnePoint.map Prod.fst)
    (·.elim p fun _ => 1) := by
  have one_lt := (Fact.out : p.Prime).one_lt
  let f : K[X] := X ^ p - X
  have natDegree_eq : f.natDegree = p := natDegree_X_pow_sub_X one_lt
  obtain ⟨φ, degree_eq, ramified, maps, -⟩ := RationalMap.exists_of_eval_ne_zero
    (N := f) (D := 1) (by simp) one_lt.pos (by simp [natDegree_eq])
  have value (c : K) : φ c = ↑(f.eval c) := (maps ..).2 (by simp)
  refine ⟨φ, { eventually_notMem := ?finite, le_multiplicity := ?le, sum_fibre v := ?sum }⟩
  case finite =>
    -- The polynomial takes each value only finitely often.
    have := f.tendstoCofinite_of_natDegree_ne_zero (by omega)
    have roots : {c | ↑(f.eval c) ∈ Set.range ℙ}.Finite :=
      Filter.TendstoCofinite.finite_preimage (f.eval ·)
        ((Set.finite_range ℙ).preimage coe_injective.injOn)
    -- Only these points and `∞` lie over `ℙ¹(𝔽_p)`.
    exact ((roots.image (↑)).insert ∞).subset (OnePoint.rec (by simp) fun c => by simp [value])
  case le =>
    rintro (_ | ⟨a, b⟩)
    · show p ≤ φ.multiplicity ∞ ∞
      exact ramified
    · show 1 ≤ φ.multiplicity ↑(σ b + t * σ a) ↑(σ a)
      rw [← RationalMap.apply_eq_iff_one_le_multiplicity, value]
      simp only [f, eval_sub, eval_pow, eval_X, pow_sub_self (a, b)]
  case sum =>
    -- Each fibre has total multiplicity `p`.
    rw [degree_eq, natDegree_eq, Finset.sum_filter, sum_eq_apply_infty_add_sum,
      Fintype.sum_prod_type]
    cases v with
    | infty => simp -- the point `∞`, with multiplicity `p`
    | coe a => simp -- the `p` simple points `b + t a`

end ModP

