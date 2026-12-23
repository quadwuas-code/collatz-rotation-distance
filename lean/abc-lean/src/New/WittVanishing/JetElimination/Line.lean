import Lib.LinearAlgebra.Subspace.Avoidance
import Lib.WittJet.Order
import New.WittVanishing.JetElimination.Main

/-!
# A multiplicity estimate on the line

A polynomial in Witt coordinates that vanishes to high order at enough integer points of a line
vanishes on the whole line. The Witt vanishing theorem for one denominator applies this zero lemma
line by line (`OneDenominator.Negligible`): it is the hypothesis of `JetDuality.distributionsAt_le`,
which turns a zero lemma into an inclusion of filtrations. Let `K` be an infinite perfect field of
characteristic `p`, and take polynomials over `K` in the Witt coordinates `0, …, n - 1` of some Witt
vectors. In degrees and orders, which refer to Witt addition, the coordinate `j` counts
`p ^ (j + 1 - n)`, as in jet duality (`normalizedWeight`); these are the weights of `Main`, where
`n = m + 1`, divided by `p ^ m`.

Let `n, N, δ > 0` and `κ = (n N + 2) ^ (n + 2) < p`. A polynomial `Q` in one vector, of degree at
most `N δ`, that vanishes to order at least `δ` at the integers `0, …, κ` of `W(K)` is zero
(`eq_zero_of_forall_mem_vanishingOrderGE`). For `n = 1` this is a count of roots, and `κ = N` would
do. In general, if `Q ≠ 0`, jet elimination gives `h ≠ 0` in one variable of degree at most `κ` with
the `κ + 1` distinct roots `0, …, κ` mod `p`, which is absurd. For a polynomial map `Ξ` apply this
to `t ↦ P(Ξ(x₁, …, t, …))` (`eval_eq_zero_of_vanishingOrderGE_on_line`).
-/

open MvPolynomial WittJet Valuation

namespace WittVanishing

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] [PerfectField K] [Infinite K]
  {n : ℕ} (hn : 0 < n)
include hn

/-- **Multiplicity estimate on the line.** Let `N, δ > 0` and `κ = (n N + 2) ^ (n + 2) < p`. A jet
polynomial in one Witt vector of length `n`, of degree at most `N δ`, that vanishes to order at
least `δ` at each of the integers `0, …, κ` is zero; the coordinate `j` counts `p ^ (j + 1 - n)`
(`normalizedWeight`). The number `κ` is the degree that jet elimination gives
(`eliminationDegree`), and `κ < p` makes the integers distinct mod `p`. -/
theorem eq_zero_of_forall_mem_vanishingOrderGE {N δ : ℕ} (hN : 0 < N) (hδ : 0 < δ)
    (hp : eliminationDegree n N < p) {Q : JetRing K Unit n}
    (degree : Q ∈ weightLE K (normalizedWeight p 1) (N * δ : ℕ))
    (order : ∀ a ≤ eliminationDegree n N,
      Q ∈ vanishingOrderGE (fun _ ↦ (a : WittVector p K)) (normalizedWeight p 1) δ) :
    Q = 0 := by
  -- If `Q ≠ 0`, jet elimination gives a polynomial `h ≠ 0` in one variable, of degree at most `κ`,
  -- that is small wherever `Q` is. But `h` does not vanish at some `a ≤ κ`.
  classical
  by_contra hQ
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  -- In the weights `p ^ j` of jet elimination, the degree and the orders are `p ^ m` times as
  -- large.
  rw [weightLE_normalizedWeight_one, mul_assoc] at degree
  obtain ⟨h, ne_zero, degree_le, small⟩ :=
    jet_elimination hN (by positivity [NeZero.pos p]) hQ (by simpa using hp) degree
  rw [Fintype.card_unit, one_mul] at degree_le
  obtain ⟨a, a_le, ne⟩ := exists_eval_add_natCast_ne_zero ne_zero degree_le
    ((CharP.natCast_injOn_Iio K p).mono (Set.Iic_subset_Iio.2 hp)) 0
  let x (l : Unit) : WittVector p K := a l
  -- The Taylor coefficients of `Q` at `a` of weight below `δ p ^ m` vanish.
  have low_zero (I) (low : WittJet.monomialWeight p I < δ * p ^ m) :
      (translate _ x Q).coeff I = 0 := notMem_support_iff.1 fun mem ↦ low.not_ge <| by
    have le : δ ≤ (WittJet.monomialWeight p I / p ^ m : ℝ) :=
      (mem_weightGE.1 (order (a ()) (a_le ())) I mem).trans_eq (weight_normalizedWeight ..)
    exact mod_cast (le_div_iff₀ (by positivity [NeZero.pos p])).1 le
  -- So `h a` has a negative log size for the trivial valuation `v`, which is absurd as `h a ≠ 0`.
  let v : Valuation K NNReal := 1
  have value : MvPolynomial.eval (fun l ↦ (a l : K)) h ∈ v.ball K (-1) := by
    simpa [x, ← WittVector.constantCoeff_apply] using
      small K v (x := x) le_rfl zero_le_one (fun _ ↦ .const _) fun I low ↦ by simp [low_zero I low]
  have nonneg : (0 : ℝ) ≤ -1 := mem_ball_one.1 value (by simpa using ne)
  exact nonneg.not_gt neg_one_lt_zero

/-- **Vanishing on the image of a line.** Let `Ξ` be a polynomial map over `W(K)` of degree at most
`d`, let `d e, δ > 0` and `κ = (n d e + 2) ^ (n + 2) < p` (`eliminationDegree`). Count the
coordinate `j` as `p ^ (j + 1 - n)` (`normalizedWeight`). Let `P` have degree at most `e δ` and
vanish to order at least `δ` at the images under `Ξ` of the points `x` with `l`-th entry replaced
by `0, …, κ`. Then `P` vanishes at `Ξ(x)`, whatever the `l`-th entry of `x`. -/
theorem eval_eq_zero_of_vanishingOrderGE_on_line {ι κ : Type} [DecidableEq ι] {d e δ : ℕ}
    (pos : 0 < d * e) (hδ : 0 < δ) (hp : eliminationDegree n (d * e) < p)
    {Ξ : κ → MvPolynomial ι (WittVector p K)} (degree_le : ∀ c, (Ξ c).totalDegree ≤ d)
    {P : JetRing K κ n} (degree : P ∈ weightLE K (normalizedWeight p 1) (e * δ : ℕ))
    {x : ι → WittVector p K} {l : ι} (order : ∀ a ≤ eliminationDegree n (d * e),
      P ∈ vanishingOrderGE (fun c ↦ (Ξ c).eval (Function.update x l a)) (normalizedWeight p 1) δ) :
    eval K _ (fun c ↦ (Ξ c).eval x) P = 0 := by
  -- Let `y` parametrise the line. At the parameter `a` it passes through `update x l a`.
  let y := Function.update (C ∘ x) l (X ())
  have y_degree (i) : (y i).totalDegree ≤ 1 := by by_cases i = l <;> simp [y, *]
  have value (a) : (fun i ↦ (y i).eval fun _ ↦ a) = Function.update x l a :=
    funext fun i ↦ by by_cases i = l <;> simp [y, *]
  -- Pull `P` back along `Ξ`, and then along the line. The result `Q` has `d` times the degree
  -- and keeps the orders, so it is zero.
  let Q := pullback n y (pullback n Ξ P)
  have Q_degree : Q ∈ weightLE K (normalizedWeight p 1) (d * e * δ : ℕ) := by
    rw [weightLE_normalizedWeight_one] at degree ⊢
    exact weightLE_mono (le_of_eq (by ring))
      (pullback_mem_totalWeightLE y_degree (pullback_mem_totalWeightLE degree_le degree))
  have zero : Q = 0 := eq_zero_of_forall_mem_vanishingOrderGE hn pos hδ hp Q_degree fun a ha ↦
    pullback_mem_vanishingOrderGE (value a ▸ pullback_mem_vanishingOrderGE (order a ha))
  -- The parameter `x l` gives the point `x`.
  simpa [Q, value, eval_pullback, valueAt, WittVector.map_id] using
    congr(eval K _ (fun _ ↦ x l) $zero)

end WittVanishing
