import New.Vojta.TangentVectors.Jet.Taylor
import New.WittVanishing.JetElimination.Main

/-!
# Elimination in some of the variables

This file is the last tool of the folder `Jet`: it turns a zero of high order of the auxiliary
polynomial into a relation among chosen coordinates of the point. Classically, let `Q` have degree
at most `d` in each variable, `Q(y) ≠ 0`, and let `Q` vanish at `x` to order `n d + 1`, where `x`
and `y` agree outside the chosen variables and a set `T` of `n` variables. Moving `x` to `y` in a
variable of `T` lowers the order by at most `d`. So `Q` with all other variables fixed at `y` is a
nonzero polynomial that vanishes at the chosen coordinates of `x`.

Here `K` is an algebraically closed field of characteristic `p`, and `Q` is a polynomial over `K` in
the coordinates `0, …, m` of Witt vectors `X l` (`JetRing`). The `j`-th counts `p ^ j` in degrees
and orders, so `d` and `n d + 1` become `d p ^ m` and `(n d + 1) p ^ m`. Vanishing is approximate,
at a valuation trivial on `K` (`HasOrderAt`, `WittSizeLE`: see `Taylor`). After the move the order
`p ^ m` is left, and it pays for removing the coordinates `1, …, m`: the ratio of degree to order is
then free of `p`, and for `p` large against it `jet_elimination` gives a polynomial `h ≠ 0` of
bounded degree in the first coordinates `(X l)₀` that is small wherever the restriction of
`Q` has this order. Main result: `exists_aeval_mem_ball_of_eval_ne_zero`. In
`TangentVectors.Extrapolation` the set `T` holds all variables that are not chosen, so `y` is any
point with `Q(y) ≠ 0`; `Corollaries.Subspace.IntegralSlopes` also uses the result.
-/

open MvPolynomial WittJet Fintype WittVector Matrix Valuation

namespace LogTangent

variable {p : ℕ} [Fact p.Prime] {K S ι σ : Type} [Field K] [CharP K p] [IsAlgClosed K] [CommRing S]
  [Algebra K S] [Fintype ι] [Fintype σ] [Nonempty σ] {m d κ : ℕ}
  {Q : JetRing K ι (m + 1)}

local notation "φ" => WittVector.map (algebraMap K S)

/-- **Elimination in chosen variables.** A zero of high order of `Q` makes a fixed polynomial `h` in
the chosen first coordinates small. Let `y` be a point over `K` with `Q(y) ≠ 0`, let `Q` have degree
at most `d p ^ m` in each vector, and choose variables `i s`, `s ∈ σ ≠ ∅`. Let the number
`κ = eliminationDegree (|σ| (m + 1)) (|ι| d + 1)`, which does not depend on `p`, be less than `p`,
as `jet_elimination` requires. Then there is `h ≠ 0` of degree at most `κ` with the following
property for all valuations of the `K`-algebra `S` trivial on `K`, points `x` over `S`, sets `T` of
variables and `c ≥ 0`.
Suppose that `x = y` outside `T` and the chosen variables, that `log |(x l)ⱼ| ≤ c p ^ j`,
and that the Taylor coefficients of `Q` at `x` of order below `(|T| d + 1) p ^ m` are at most
`exp (-(κ + 1) c p ^ m)`. Then `log |h(a)| ≤ -c`, where `aₛ` is the first coordinate of `x (i s)`:
only the trivial bound `κ c` for `h(a)` is lost. -/
theorem exists_aeval_mem_ball_of_eval_ne_zero {y : ι → WittVector p K}
    (ne_zero : WittJet.eval K _ y Q ≠ 0) (i : σ ↪ ι)
    (hQ : ∀ α ∈ Q.support, ∀ l, multidegree p α l ≤ d * p ^ m)
    (hκ : κ = eliminationDegree (card σ * (m + 1)) (card ι * d + 1)) (hp : κ < p) :
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.totalDegree ≤ κ ∧
      ∀ (v : Valuation S NNReal) [v.IsTrivialOn K] {c : ℝ} {x} (T : Finset ι), 0 ≤ c →
        (∀ l, v.WittSizeLE K (m + 1) c (x l)) → (∀ l ∉ T, l ∉ Set.range i → x l = φ (y l)) →
        v.HasOrderAt x ((T.card * d + 1) * p ^ m) (-((κ + 1) * c) * p ^ m) Q →
        aeval (fun s ↦ (x (i s)).coeff 0) h ∈ v.ball K (-c) := by
  -- Eliminate for the restriction `f(t) = Q(y + A (t - s))` of `Q` to the chosen coordinates.
  classical
  let A := (1 : Matrix ι ι (WittVector p K)).submatrix id i
  let s := y ∘ i
  let f := frameExpansion (y - A *ᵥ s) A Q
  have value : WittJet.eval K _ s f = WittJet.eval K _ y Q := by
    simp [f, eval_frameExpansion, WittVector.map_id]
  have f_ne : f ≠ 0 := ne_zero_of_map (value.trans_ne ne_zero)
  set D := card ι * d + 1
  have Q_mem : Q ∈ totalWeightLE p K _ (D * p ^ m) :=
    weightLE_mono (by simp [D, add_mul, mul_assoc]) (mem_totalWeightLE_of_multidegree_le hQ)
  obtain ⟨h, h_ne, h_degree, h_mem⟩ :=
    jet_elimination (Nat.succ_pos _) (NeZero.pos _) f_ne (hκ ▸ hp)
      (frameExpansion_mem_totalWeightLE Q_mem)
  rw [← hκ] at h_degree h_mem
  refine ⟨h, h_ne, h_degree, fun v _ c x T hc hx agree order ↦ ?_⟩
  -- It remains to bound the Taylor coefficients of `f` of order below one at `t`, the chosen
  -- coordinates of `x`. We have `f(t + Z) = F(ξ + A Z)`, where `F` is the expansion of `Q` at `x`
  -- and `ξ` moves the other coordinates from `x` to `y`.
  let t := x ∘ i
  let ρ := (κ + 1) * c
  suffices small : v.HasOrderAt t (p ^ m) ((p ^ m : ℕ) * (D * c - ρ)) f from
    ball_mono (le_of_eq (by ring)) (h_mem S v hc (by positivity) (fun a ↦ hx (i a)) small)
  let F := translate _ x Q
  let ξ (l) := if l ∈ Set.range i then 0 else φ (y l) - x l
  have centre : x + ξ = φ ∘ (y - A *ᵥ s) + A.map φ *ᵥ t := by
    ext1 l
    obtain ⟨a, rfl⟩ | notMem := em (l ∈ Set.range i)
    · simp [ξ, A, s, t, mulVec, dotProduct, Matrix.one_apply, apply_ite φ]
    · have row_eq (a) : A l a = 0 := Matrix.one_apply_ne' (notMem ⟨a, ·⟩)
      simp [ξ, mulVec, dotProduct, row_eq, notMem, -Set.mem_range]
  have expand : translate _ t f = frameExpansion ξ (A.map φ) F := by
    simp [f, F, ← frameExpansion_one, frameExpansion_frameExpansion, WittVector.map_id, centre]
  -- Only the coordinates in `T` move. So a term of `F` that matters has a degree below one outside
  -- `T`, and its degree in `T` is at most `|T| d`.
  let ω (l) : ℕ := if l ∈ T then 1 else 0
  let ω' (l) : ℕ := if l ∈ T then 0 else 1
  have split (l) : 1 = ω' l + ω l := by grind
  have moves (l) (ne : ξ l ≠ 0) : ω' l ≤ 0 := by grind
  have F_mem : F ∈ weightLE S (coordWeight p _ ω) (T.card * d * p ^ m) := by
    simpa [ω, mul_rotate T.card] using
      translate_mem_weightLE bot_le x (mem_weightLE_smul_sum_of_multidegree_le hQ (ω := ω) bot_le)
  have outside : v.HasSmallTerms K p ω' (.Iio (p ^ m)) (-ρ * p ^ m) F :=
    order.of_mem_weightLE (.Iio _) split F_mem (by simp [add_mul, add_comm])
  have const (a : WittVector p K) : v.WittSizeLE K (m + 1) c (φ a) := .mono (.const a) hc
  have ξ_le (l) : v.WittSizeLE K (m + 1) c (ξ l) :=
    iteInduction (fun _ ↦ .zero) fun _ ↦ (const _).sub (hx l)
  -- The move by `ξ` has no weight outside `T`, and it costs the total degree times `c`.
  have moved : v.HasSmallTerms K p (1 : σ → ℕ) (.Iio (p ^ m)) (-ρ * p ^ m + (D * p ^ m : ℕ) * c)
      (frameExpansion ξ (A.map φ) F) :=
    hasSmallTerms_frameExpansion outside (.Iio _) (translate_mem_weightLE bot_le x Q_mem) hc ξ_le
      (fun _ _ ↦ const _) moves fun l _ _ ↦ le_self_add.trans (split l).ge
  rw [HasOrderAt, expand]
  exact moved.mono (le_of_eq (by push_cast; ring))

end LogTangent
