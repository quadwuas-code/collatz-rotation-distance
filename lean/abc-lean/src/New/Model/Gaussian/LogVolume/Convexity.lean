import Lib.Convex.Bounded
import Lib.ValuedLattice.Basic

/-!
# Convex families in a metric lattice

This file, in step 3 (the Gaussian model), deduces inclusions between elements of a lattice from the
convexity of their dimensions. Here "lattice" means an ordered set with joins and meets. Let `L` be
a *metric lattice*: it has a strictly increasing real *dimension* `val`, which may be negative, with
`val (x ⊔ y) + val (x ⊓ y) = val x + val y`. Let `u` map a real vector space to `L`, with
`val (u a)` linear in `a` and `val (u a₀ ⊔ u a₁ ⊔ u a₂ ⊔ u a₃)` convex in `(a₀, a₁, a₂, a₃)`. If `r`
lies on the segment from `p` to `q`, then `(u b ⊔ u p) ⊓ (u b ⊔ u q) ≤ u b ⊔ u r` for every `b`
(`sup_inf_sup_le_of_convexOn`). The dual statement is `inf_le_inf_sup_inf_of_concaveOn`. The proof
finds a family through `u b ⊔ u r` with affine dimensions and convex dimensions of joins of two.
Such a family takes segments to geodesics, by the modular law; only the half of this that concerns
joins is needed and proved (`sup_inf_sup_le_of_concaveOn_of_convexOn`).

Example: `L` is the set of free modules of rank `N` in `k ^ N` over the valuation ring of a valued
field `k`, with the log volume as dimension, and `u a` is spanned by the `π ^ (-ℓⱼ(a)) eⱼ` for
linear forms `ℓⱼ`. A join has the dimension `∑ j, max i, ℓⱼ(aᵢ)`, which is convex. The theorem needs
no common basis `eⱼ`. Without one the element `u b` matters: for three lines `A`, `B`, `C` in a
plane, `(A ⊔ B) ⊓ (A ⊔ C)` is larger than `A ⊔ (B ⊓ C)`. In `LogVolume.Realization`, `u` sends the
coordinates of a label to its module, and `Model.Steps` takes for `u b` the balls `o` and `π ^ n o`
to get the same inclusions modulo `π ^ n`. They give the additivity of the Gaussian model.
-/

open Set

namespace MetricLattice

variable {L E : Type*} [Lattice L] [MetricLattice L] [AddCommGroup E] [Module ℝ E] {u : E → L}
  {p q r : E}

/-- **Segments go to geodesics**, the half for joins. Let the dimension of `u a` be concave in `a`,
and that of `u a ⊔ u a'` convex in `(a, a')`. If `r` lies on the segment from `p` to `q`, then `u p`
and `u q` are independent modulo `u r`: the meet of `u p ⊔ u r` and `u r ⊔ u q` lies in `u r`. -/
theorem sup_inf_sup_le_of_concaveOn_of_convexOn (concave : ConcaveOn ℝ univ fun a => val (u a))
    (convex : ConvexOn ℝ univ fun z : E × E => val (u z.1 ⊔ u z.2)) (mem : r ∈ segment ℝ p q) :
    (u p ⊔ u r) ⊓ (u r ⊔ u q) ≤ u r := by
  -- The two joins together have at most the dimension of `u r` plus that of `u p ⊔ u q`. By the
  -- modular law their meet is then no larger than `u r`.
  obtain ⟨θ, θ', hθ, hθ', sum, eq⟩ := mem
  have left : val (u p ⊔ u r) ≤ θ * val (u p) + θ' * val (u p ⊔ u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, p)) (mem_univ (p, q)) hθ hθ' sum
  have right : val (u r ⊔ u q) ≤ θ * val (u p ⊔ u q) + θ' * val (u q) := by
    simpa [eq, ← add_smul, sum] using convex.2 (mem_univ (p, q)) (mem_univ (q, q)) hθ hθ' sum
  have middle : θ * val (u p) + θ' * val (u q) ≤ val (u r) :=
    eq ▸ concave.2 (mem_univ p) (mem_univ q) hθ hθ' sum
  have join : val (u p ⊔ u q) ≤ val (u p ⊔ u r ⊔ (u r ⊔ u q)) := val_mono (by order)
  refine (eq_of_le_of_val_le (le_inf le_sup_right le_sup_left) ?_).ge
  linear_combination val_sup_add_val_inf (u p ⊔ u r) (u r ⊔ u q) + left + right + middle + join +
    val (u p ⊔ u q) * sum

variable {h : E →ₗ[ℝ] ℝ} (val_eq : ∀ a, val (u a) = h a)
include val_eq

/-- **Convex dimensions force inclusions.** Let `val (u a)` be linear in `a` (the hypothesis
`val_eq` above), and let the dimension of a join of four of the `u a` be a convex function of the
four points. If `r` lies on the segment from `p` to `q`, then for every `b` the meet of `u b ⊔ u p`
and `u b ⊔ u q` lies in `u b ⊔ u r`. -/
theorem sup_inf_sup_le_of_convexOn
    (convex : ConvexOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊔ u (a 1) ⊔ (u (a 2) ⊔ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : (u b ⊔ u p) ⊓ (u b ⊔ u q) ≤ u b ⊔ u r := by
  -- Put `w a = u (b - r + a) ⊔ u a`, so that `w r = u b ⊔ u r`. Its dimension is affine in `a`: a
  -- convex function that is affine on a line, here that of four equal points, is affine on all
  -- parallel lines. Four points are needed because `w a ⊔ w a'` is a join of four of the `u a`.
  let w (a : E) := u (b - r + a) ⊔ u a
  let start := ![b - r, 0, b - r, 0]
  have affine (a) : val (w a) = val (u (b - r) ⊔ u 0) + h a := by
    simpa [w, start] using
      convex.apply_add_eq_of_le_on_line (v := fun _ => a) (by simp [val_eq]) start
  have pairs : ConvexOn ℝ univ fun z : E × E => val (w z.1 ⊔ w z.2) := by
    simpa [start, Function.comp_def] using!
      (convex.translate_right start).comp_linearMap (.pi ![.fst .., .fst .., .snd .., .snd ..])
  have between : (w p ⊔ w r) ⊓ (w r ⊔ w q) ≤ w r := sup_inf_sup_le_of_concaveOn_of_convexOn
    (by simpa only [affine] using! (concaveOn_const _ convex_univ).add (h.concaveOn convex_univ))
    pairs mem
  simp only [w, sub_add_cancel] at between
  order

/-- The dual statement. Let `val (u a)` be linear in `a` (`val_eq`), and let the dimension of a meet
of four of the `u a` be a concave function of the four points. If `r` lies on the segment from `p`
to `q`, then for every `b` the join of `u b ⊓ u p` and `u b ⊓ u q` contains `u b ⊓ u r`. -/
theorem inf_le_inf_sup_inf_of_concaveOn
    (concave : ConcaveOn ℝ univ fun a : Fin 4 → E => val (u (a 0) ⊓ u (a 1) ⊓ (u (a 2) ⊓ u (a 3))))
    (b : E) (mem : r ∈ segment ℝ p q) : u b ⊓ u r ≤ u b ⊓ u p ⊔ u b ⊓ u q :=
  sup_inf_sup_le_of_convexOn (L := Lᵒᵈ) (h := -h) (congrArg Neg.neg <| val_eq ·) concave.neg b mem

end MetricLattice
