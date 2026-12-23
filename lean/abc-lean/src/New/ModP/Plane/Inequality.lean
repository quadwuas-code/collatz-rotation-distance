import New.ModP.ParabolicBundle.HNFiltration.Frobenius
import New.ModP.Plane.Polynomials

/-!
# The plane inequality

This file bounds the Harder–Narasimhan (HN) filtrations at the crossings of lines in `ℙ²(K)`,
`K = 𝔽̄_p`, by the one on a further line. In step 5 of the overview (Digits) this makes HN fibres
add over independent variables (`Superadditivity`); for the words see `Polynomials`. Let `W` (`M` in
the code) be a rank module, and let each of `N` lines `ℓ` carry a filtration `z_ℓ` of `W`. The lines
through a point `P` form a `ℙ¹`, on which the `z_ℓ` with `ℓ ∋ P` are parabolic weights with an HN
filtration `h_P`. On a further line `L` put at each crossing `Q` the fibre of `h_Q` in the direction
of `L`; let `h_L` be the HN filtration of these weights (`Transversal.hnFiltration`).

Main result (`Crossings.chernNumber_le`): the *Chern number*
`∑_ℓ ‖z_ℓ‖² + ∑_P (‖h_P‖² - ∑_{ℓ ∋ P} ‖z_ℓ‖²)` is at most `‖h_L‖²`. At equality a second further
line `L'`, meeting `L` off the `ℓ`, has the same HN fibre there (*freeness*). Both are cases of
`Crossings.chernNumber_add_relVal_sq_le`. They are stated in coordinates in which `L` is a ray
`X = t` and, for freeness, `L` and `L'` are the rays `0` and `∞` (`Transversal`); the change to such
coordinates is not formalised. In finite rank this is known (Elencwajg–Forster 1980; Yoshinaga 2012,
Thm 1.45): a bundle on `ℙ²` that is `⨁ O(aᵢ)` on a line has `c₁² - 2 c₂ ≤ ∑ aᵢ²`, with equality iff
it splits.
-/

open Function ParabolicBundle ValuedModule RankModule RealFiltration Filter Topology
  CatZeroCone Fintype MetricLattice Matrix OnePoint

namespace ModP.Plane

variable {p : ℕ} [Fact p.Prime] {M : RankModule 𝔽̄_[p]} {ι Λ : Type} [Fintype ι] [Fintype Λ]
  {n q R : ℕ}

local notation "K" => 𝔽̄_[p]

/-! ### Counting conditions

The step `a` of a filtration is its part of weight at least `a`. Let the weights have integer jumps
in `[-R, R]`. The proof estimates the codimension of the space of `W`-valued forms of large degree
`n` whose `j`-th jet across each `ℓ` lies in the step `R - j` of `z_ℓ`.

* The homogeneous parts at the crossings, up to a large degree `q`, bound it from above
  (`Crossings.eventually_relVal_le_conditionCount`).
* The first nonzero Taylor coefficient at a point of `L` bounds it from below
  (`eventually_conditionCount_add_le_relVal`).
* So the crossings save at most as many conditions as `L` does (`saving`). Twice a saving is a
  difference of squared norms plus terms in `R`, which cancel since two lines meet exactly once.
* Frobenius scaling passes from integer to real weights; this is where `𝔽̄_p` is needed.

Codimensions are `relVal a b = dim a - dim (a ∩ b)`, summed over the steps for filtrations. On `ℙ¹`,
`parabolicSections ν z r (d + 1)` consists of the sections of `O(d) ⊗ W` whose `j`-th jet at each
`ν v` lies in the step `r v - j` of `z v`; the numbers `r v` are its *levels*. -/

variable (n R) in
/-- The condition count `c_n(z)`: the sum over `j ≤ n` of `n + 1 - j` times the codimension
`1 - dim` in `W` of the step `R - j` of `z`. It is the number of conditions on a form of degree `n`
in three variables if its `j`-th jet across a line, which has `n + 1 - j` coefficients, is to lie in
that step for all `j`. For `W = K` with the integer jump `a` the form has to vanish to order `R - a`
along the line. -/
noncomputable def conditionCount (z : M.Filtration) : ℝ :=
  ∑ j ∈ .range (n + 1), (n + 1 - j : ℕ) * (1 - dim (z.step (R - j)))

/-- For integer jumps in `[-R, R]` and large `n`, the number of conditions that `z` puts on forms of
degree `n` (`conditionCount`) is determined by the mean and the squared norm of `z`: twice it is
`(2 n + 3) (R - mean z) - ‖z - R‖²`, where `‖z - R‖² = ‖z‖² + R (R - 2 mean z)`. -/
theorem eventually_two_mul_conditionCount {z : M.Filtration} (hz : z.HasIntegerJumps R) :
    ∀ᶠ n in atTop, 2 * conditionCount n R z =
      (2 * n + 3) * (R - z.mean) - (‖z‖ ^ 2 + R * (R - 2 * z.mean)) := by
  filter_upwards [eventually_ge_atTop (2 * R)] with n large
  -- The jumps lie in `[-S, R]` with `R + S = n + 1`. So sums of the codimensions `c j` give the
  -- mean and the norm, and the weight `2 (n + 1 - j)` is a combination of their weights.
  obtain ⟨S, le, eq⟩ : ∃ S ≥ R, n + 1 = R + S := ⟨n + 1 - R, by omega⟩
  have bounds : z ∈ Set.Icc (const (-S)) (const R) := ⟨(hz.mono le).isBounded.1, hz.isBounded.2⟩
  let c (j : ℕ) := 1 - dim (z.step (R - j))
  have mean_eq : ∑ j ∈ .range (n + 1), c j = R - z.mean := by
    simp [c, eq, mean, lovasz_eq_sum_of_mem_Icc hz.step_ceil bounds dim_bot, dim_top]
    ring
  have norm_eq : ∑ j ∈ .range (n + 1), (2 * (R - j) - 1) * c j = R ^ 2 - ‖z‖ ^ 2 := by
    simp only [c, mul_one_sub]
    rw [Finset.sum_sub_distrib, Finset.sum_range_two_mul_sub_sub_one, eq,
      norm_sq_eq_sum hz.step_ceil bounds]
    simp [dim_top]
    ring
  calc _ = (2 * n + 3 - 2 * R) * (R - z.mean) + (R ^ 2 - ‖z‖ ^ 2) := by
        simp only [← mean_eq, ← norm_eq, conditionCount, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j early => ?_
        simp [c, show j ≤ n + 1 by grind]
        ring
    _ = _ := by ring

variable (n R) in
/-- The *saving* of `h` on the `k` filtrations `z v`: the sum of the condition counts `c_n(z v)` for
the jump bound `R` (`conditionCount`), less the count `c_n(h)` for the bound `k R`. At a crossing
the `z v` sit on `k` lines through one point, and `h` is a fibre of their Harder–Narasimhan
filtration. On the homogeneous parts of degree at most `n` at that point, `c_n(h)` is then the
number of conditions of all lines together (`sum_codim_eq_conditionCount`), so the saving counts
the redundant ones. It is also taken for all lines, with `h` a fibre on a transversal. -/
noncomputable def saving (z : ι → M.Filtration) (h : M.Filtration) : ℝ :=
  ∑ v, conditionCount n R (z v) - conditionCount n (∑ _ : ι, R) h

/-- Let the jump bound and the mean of `h` be the sums of those of the `z v`. For large `n`, twice
the saving is the excess `‖h‖ ^ 2 - ∑ ‖z v‖ ^ 2` plus a term that depends only on `R`, the means and
the number of indices. In particular it does not depend on `n`. -/
theorem eventually_two_mul_saving {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) {h : M.Filtration} (hh : h.HasIntegerJumps (∑ _ : ι, R))
    (mean : h.mean = ∑ v, (z v).mean) : ∀ᶠ n in atTop, 2 * saving n R z h =
      ‖h‖ ^ 2 - ∑ v, ‖z v‖ ^ 2 + (card ι - 1) * ∑ v, R * (R - 2 * (z v).mean) := by
  filter_upwards [eventually_all.2 fun v => eventually_two_mul_conditionCount (hz v),
    eventually_two_mul_conditionCount hh] with n members total
  rw [saving, mul_sub, Finset.mul_sum, total, mean]
  simp [members, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

/-- Place filtrations `z v` with integer jumps in `[-R, R]` at `k` points of `ℙ¹`. Take the sections
of `O(d) ⊗ W` whose `j`-th jet at each point lies in the step `R - j` of its filtration. Their
codimensions for `d ≤ q` add up to the condition count `c_q` of any fibre of the Harder–Narasimhan
filtration of the `z v`, whose jumps lie in `[-k R, k R]`. -/
theorem sum_codim_eq_conditionCount (ν : ι ↪ OnePoint K) (s : OnePoint K) {z : ι → M.Filtration}
    (hz : ∀ v, (z v).HasIntegerJumps R) :
    ∑ d : Fin (q + 1), relVal ⊤ (parabolicSections ν z (fun _ => R) (d + 1)) =
      conditionCount q (∑ _ : ι, R) ((hnFiltration ν z).fibre s) := by
  -- The sections of `O(d) ⊗ W` have the dimensions of the steps `k R, …, k R - d` added up.
  let a (j : ℕ) := dim (((hnFiltration ν z).fibre s).step ((∑ _ : ι, R : ℕ) - j))
  have sections (e) : dim (parabolicSections ν z (fun _ => R) e) = ∑ j ∈ .range e, a j := by
    simp only [a, fibre_hnFiltration_eq_fibre_harderNarasimhanFiltration ν s hz,
      dim_parabolicSections_eq_sum hz s]
  calc _ = ∑ d ∈ .range (q + 1), ∑ j ∈ .range (d + 1), (1 - a j) := by
        simp [relVal, dim_top, sections, Finset.sum_range _ (n := q + 1)]
    _ = _ := by
        rw [Finset.sum_range_diag_flip _ fun j _ => 1 - a j]
        simp only [conditionCount, Finset.sum_const, Finset.card_range, nsmul_eq_mul, a]

/-- Let `x`, `y` have integer jumps in `[-R, R]`. Add up over `j < 2 R` the codimensions, in the
step `R - j` of `x`, of its intersection with the step `c` levels lower of `y`. This sum is at least
`relVal x y - c`. For `c = 0` it equals `relVal x y`, by `relVal_eq_sum`. -/
theorem relVal_sub_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R) (hy : y.HasIntegerJumps R)
    (c : ℕ) :
    relVal x y - c ≤ ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
  -- The sum is `relVal x (y + c)`, and raising the jumps of `y` by `c` adds `c` to the mean.
  have le : y ≤ y.shift c := fun _ => y.antitone_step (by simp)
  have meet : (x ⊓ y.shift c).HasIntegerJumps R :=
    ⟨fun a => by simp [step_inf, step_shift, hx.step_ceil, ← hy.step_ceil (a - c)],
      le_inf hx.isBounded.1 (hy.isBounded.1.trans le), inf_le_of_left_le hx.isBounded.2⟩
  have raised : relVal (y.shift c) y = c := by simp [relVal, le, val_eq_mean, mean_shift]
  have sum_eq : relVal x (y.shift c) =
      ∑ j ∈ .range (2 * R), relVal (x.step (R - j)) (y.step (R - c - j)) := by
    simpa only [step_shift, sub_right_comm] using hx.relVal_eq_sum meet
  linarith [relVal_triangle x (y.shift c) y]

/-- **The source of the quadratic remainder.** Let `x`, `y` have integer jumps in `[-R, R]`, and let
`r = relVal x y` be the total codimension of the steps of `x ⊓ y` in those of `x`. Compare `x` in
the same way with `y` shifted up by `i N`, for `i = 0, 1, …`: add up the codimensions, in the
step `R - d` of `x`, of its intersection with the step `R - i N - d` of `y`, for `d + i ≤ n`. For
large `n` the sum is at least `(r / (N + 1)) ^ 2`. -/
theorem eventually_relVal_sq_le_sum {x y : M.Filtration} (hx : x.HasIntegerJumps R)
    (hy : y.HasIntegerJumps R) (N : ℕ) : ∀ᶠ n in atTop, (relVal x y / (N + 1)) ^ 2 ≤
      ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d),
        relVal (x.step (R - d)) (y.step (R - i * N - d)) := by
  -- Put `δ = r / (N + 1)`. For each `i < δ` the terms add up to at least `r - i N ≥ r - δ N = δ`.
  let gap (d i : ℕ) := relVal (x.step (R - d)) (y.step (R - i * N - d))
  let δ := relVal x y / (N + 1)
  have column (i) (mem : i ∈ Finset.range ⌈δ⌉₊) : δ ≤ ∑ d ∈ .range (2 * R), gap d i := calc
    _ = relVal x y - δ * N := by grind
    _ ≤ relVal x y - i * N := by grw [Nat.lt_ceil.1 (Finset.mem_range.1 mem)]
    _ ≤ _ := by simpa only [Nat.cast_mul] using relVal_sub_le_sum hx hy (i * N)
  filter_upwards [eventually_ge_atTop (2 * R + ⌈δ⌉₊)] with n large
  calc _ = δ * δ := sq δ
    _ ≤ ⌈δ⌉₊ * δ :=
        mul_le_mul_of_nonneg_right (Nat.le_ceil δ) (div_nonneg (relVal_nonneg ..) (by positivity))
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range ⌈δ⌉₊, gap d i := by
        simpa [Finset.sum_comm (t := .range ⌈δ⌉₊)] using Finset.sum_le_sum column
    _ ≤ ∑ d ∈ .range (2 * R), ∑ i ∈ .range (n + 1 - d), gap d i := by
        gcongr <;> grind [relVal_nonneg]
    _ ≤ _ := by gcongr <;> grind [Finset.sum_nonneg, relVal_nonneg]

/-! ### Conditions along a line -/

variable (n R) in
/-- The forms of degree `n` with coefficients in `W` whose `j`-th jet across the line `ℓ`
(`Line.jet`) has its coefficients in the step `R - j` of `z`, for all `j`. For `R = 1` and `z = 0`
these are the forms that vanish on `ℓ`. -/
noncomputable def Line.sections (ℓ : Line K) (z : M.Filtration) : M.Sub (Exponent n) :=
  ⨅ j : Fin (n + 1), ((z.step (R - j)).pow _).comap (ℓ.frame.slice n (n - j))

/-- **The codimension for one line, given vanishing at some of its points.** Let the line `ℓ` carry
the filtration `z`, and let `ν v` be `k` distinct points of `ℓ`. Let `C` be a space of forms of
degree `n ≥ k (q + 1) + q` whose Taylor coefficients at `ν v` of the order `j` across `ℓ` and `i`
along it lie in the step `R - j` of `z`, for `i + j ≤ q`. Then the forms of `C` that lie in
`ℓ.sections n R z` have in `C` a codimension (`relVal`) of at most `c_n(z) - k c_q(z)`, where `c` is
`conditionCount`. -/
theorem Line.relVal_sections_le_conditionCount_sub (ℓ : Line K) (ν : ι ↪ OnePoint K)
    (large : card ι * (q + 1) + q ≤ n) {z : M.Filtration} {C : M.Sub (Exponent n)}
    (jets : ∀ G ∈ C, ∀ v i j, i + j ≤ q →
      moduleJet (ν v) (ℓ.jet G j) i ∈ (z.step (R - j)).toSubmodule) :
    relVal C (ℓ.sections n R z) ≤ conditionCount n R z - card ι * conditionCount q R z := by
  -- On `C` the `j`-th jet across `ℓ` lies in `A j`: its jets of order at most `q - j` at the points
  -- are in the step `S j`.
  let S (j : ℕ) := z.step (R - j)
  let A (j : ℕ) := ((S j).pow _).comap (jointJetMatrix ν (fun _ => q + 1 - j) (n - j + 1))
  have slice (j : Fin (n + 1)) : C.map (ℓ.frame.slice n (n - j)) ≤ A j :=
    Sub.map_le_iff_forall_onTuples_mem.2 fun G hG => Sub.mem_comap.2 <|
      Sub.mem_box.2 fun ⟨v, i⟩ => jets G hG v i j (by omega)
  -- These jets can be prescribed. So of the `n + 1 - j` coefficients that have to lie in `S j`,
  -- `q + 1 - j` for each point do so already.
  have codim (j : Fin (n + 1)) : relVal (A j) ((S j).pow (Fin (n - j + 1))) =
      (n + 1 - j : ℕ) * (1 - dim (S j)) - card ι * ((q + 1 - j : ℕ) * (1 - dim (S j))) := by
    have few : ∑ _ : ι, (q + 1 - j) ≤ n - j + 1 := by
      obtain late | early := lt_or_ge q j
      · simp [Nat.sub_eq_zero_of_le late]
      · grw [Nat.sub_le (q + 1)]
        simp
        omega
    rw [relVal_of_ge (Sub.map_le_iff_le_comap.1 (Sub.map_pow_le ..))]
    simp [dim_comap_jointJetMatrix ν few, dim_pow, Nat.sub_add_comm j.is_le]
    ring
  calc _ ≤ ∑ j : Fin (n + 1), relVal (A j) ((S j).pow (Fin (n - j + 1))) :=
        relVal_iInf_comap_le slice
    _ = conditionCount n R z -
        card ι * ∑ j ∈ .range (n + 1), (q + 1 - j : ℕ) * (1 - dim (S j)) := by
        simp only [codim, conditionCount, Finset.sum_range, Finset.sum_sub_distrib,
          Finset.mul_sum, S]
    _ = _ := by
        -- The terms with `j > q` are zero.
        congr 2
        exact Finset.eventually_constant_sum (fun j late => by simp [Nat.sub_eq_zero_of_le late])
          (by omega)

/-! ### Leading coefficients -/

variable {s t : OnePoint 𝔽̄_[p]}

/-- A form is zero if all its jets across the line `X = t` (the ray `t`) vanish, as then so do its
homogeneous parts at the origin. -/
theorem eq_zero_of_jet_eq_zero {G : Exponent n → M.Carrier}
    (zero : ∀ j < n + 1, Line.jet (.inl t) G j = 0) : G = 0 := by
  ext1 ⟨k, i⟩
  have part : Point.part (∞ : Point K) G (n - k) = 0 :=
    eq_zero_of_moduleJet_eq_zero t fun _ _ => Point.moduleJet_part_eq_zero zero (by omega)
  simpa [Point.part, slice_origin] using congrFun part i

/-- **Leading coefficients bound the codimension.** Order the Taylor coefficients of a form of
degree `n` at the point `s` of the line `X = t` first by the order `j` across the line, then by the
order `i` along it. For forms in `A` let the first nonzero one lie in `V d i`, where
`d = n - i - j`. Then the codimension of `A` is at least the sum of those of the `V d i`, for
`d + i ≤ n`. -/
theorem sum_sub_dim_le_relVal_of_leading_mem {A : M.Sub (Exponent n)} {V : ℕ → ℕ → M.Sub Unit}
    (leading : ∀ G ∈ A, ∀ (d i j : ℕ) (_degree : d + i + j = n)
      (_across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
      (_along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G j) i' = 0),
      moduleJet s (Line.jet (.inl t) G j) i ∈ (V d i).toSubmodule) :
    ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (V d i)) ≤ relVal ⊤ A := by
  -- The row `⟨j, i⟩` reads the coefficient of the orders `j` and `i`. Ask the rows to vanish, one
  -- at a time in lexicographic order; this leaves only zero.
  let row (c : Exponent n) := jetRow s (n - c.1 + 1) c.2 * (Line.frame (.inl t)).slice n (n - c.1)
  have reads (G : _ → M.Carrier) (c) :
      (row c).onTuples G () = moduleJet s (Line.jet (.inl t) G c.1) c.2 := by
    simp [row, onTuples_mul]
  have dim_le : relVal A ⊥ ≤ ∑ c : Exponent n, relVal (V (n - c.1 - c.2) c.2) ⊥ := by
    refine relVal_le_sum _ (fun c => toLex (c.1.1, c.2.1)) row ?_ ?_ <;>
      simp only [Sub.mem_iff_toSubmodule, reads, Sub.toSubmodule_bot, Submodule.mem_bot,
        Finset.mem_univ, forall_const, Sub.mem_bot (ι := Exponent n)]
    · -- If the earlier rows vanish, the row `⟨j, i⟩` reads a leading coefficient.
      rintro G hG ⟨⟨j, _⟩, ⟨i, _⟩⟩ earlier
      have across (j') (lt : j' < j) : Line.jet (.inl t) G j' = 0 :=
        eq_zero_of_moduleJet_eq_zero s fun i' le =>
          earlier ⟨⟨j', by omega⟩, ⟨i', le⟩⟩ (Prod.Lex.left _ _ lt)
      have along (i') (lt : i' < i) : moduleJet s (Line.jet (.inl t) G j) i' = 0 :=
        earlier ⟨⟨j, _⟩, ⟨i', by omega⟩⟩ (Prod.Lex.right _ lt)
      exact leading G hG _ i j (by grind) across along
    · -- If all rows vanish, so does the form.
      exact fun G _ zero => eq_zero_of_jet_eq_zero (t := t) fun j le =>
        eq_zero_of_moduleJet_eq_zero s fun i lt => zero ⟨⟨j, le⟩, ⟨i, lt⟩⟩
  calc _ = ∑ j ∈ .range (n + 1), ∑ i ∈ .range (n - j + 1), (1 - dim (V (n - j - i) i)) := by
        -- For each `i` substitute `d = n - j - i`.
        let flip (c : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨n - c.1 - c.2, c.2⟩
        rw [Finset.sum_sigma', Finset.sum_sigma']
        apply Finset.sum_nbij' flip flip <;> grind
    _ = dim (⊤ : M.Sub (Exponent n)) - ∑ c : Exponent n, dim (V (n - c.1 - c.2) c.2) := by
        simp [dim_top, sum_sigma, Finset.sum_range]
    _ ≤ relVal ⊤ A := sub_le_sub_left (by simpa [relVal, dim_bot] using dim_le) _

/-! ### Arrangements of lines -/

/-- A point of the plane with finitely many of the lines `ℓ l` through it, and their distinct
directions at the point. The pencils describe how the lines of an arrangement meet. -/
structure Pencil (ℓ : Λ → Line K) where
  /-- The point. -/
  centre : Point K
  /-- The index set of the members. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The members. -/
  line : ι → Λ
  /-- The directions of the members at the point, in the `ℙ¹` of lines through it. -/
  direction : ι ↪ OnePoint K
  /-- The line through the point in the direction of a member is that member. -/
  through_eq (v) : centre.through (direction v) = ℓ (line v)

attribute [instance] Pencil.fintype

variable {ℓ : Λ → Line 𝔽̄_[p]} {z : Λ → M.Filtration} (hz : ∀ l, (z l).HasIntegerJumps R)

-- The forms of degree `n` that obey the conditions of all lines.
local notation "𝓔" n:max => ⨅ l, Line.sections n R (ℓ l) (z l)

omit [Fintype Λ] in
/-- The members of a pencil are distinct, as their directions are. -/
theorem Pencil.injective_line (P : Pencil ℓ) : Injective P.line := fun v w eq =>
  P.direction.injective (P.centre.injective_through (by rw [P.through_eq, P.through_eq, eq]))

variable (z) in
/-- The Harder–Narasimhan filtration `h_P` that the weights of the members of a pencil have on its
`ℙ¹` of directions. -/
noncomputable abbrev Pencil.hnFiltration (P : Pencil ℓ) : LimitBundleFiltration M.Filtration :=
  ParabolicBundle.hnFiltration P.direction (z ∘ P.line)

-- The sections on the `ℙ¹` of lines through the centre of a pencil that are parabolic, of level
-- `R`, for the filtrations of the members, placed at their directions.
local notation "Γ[" P "]" =>
  parabolicSections (Pencil.direction P) (z ∘ Pencil.line P) fun _ => (R : ℝ)

/-- Let a form lie in `Line.sections` for all lines. Its homogeneous part of degree `d` at the
centre of a pencil, a section of `O(d) ⊗ W` on the `ℙ¹` of directions, then has its `j`-th jet at
the direction of a member in the step `R - j` of the filtration of that member. -/
theorem Pencil.part_mem_parabolicSections (P : Pencil ℓ) {G} (hG : G ∈ 𝓔 n) {d : ℕ} (le : d ≤ n) :
    P.centre.part G d ∈ Γ[P] (d + 1) := by
  refine mem_parabolicSections.2 fun v j _ => ?_
  -- This jet is a Taylor coefficient of the `j`-th jet across the member, so a linear combination
  -- of its values.
  have values : (ℓ (P.line v)).jet G j ∈ ((z (P.line v)).step (R - j)).pow _ :=
    Sub.mem_comap.1 (mem_iInf.1 (mem_iInf.1 hG _) ⟨j, by omega⟩)
  rw [jet_slice_point_eq_jet_slice_line _ G _ d (d - j) j, P.through_eq]
  exact Submodule.sum_smul_mem (t := .univ) _ _ fun k _ => Sub.mem_box.1 values k

/-- **Taylor coefficients at the centre of a pencil lie in the steps of its Harder–Narasimhan
fibres.** Take a further line through the centre, in a direction `s` that is not that of one of the
`κ` members. Let the form `G` have, for all `i`, its `i`-th jet across each line `ℓ l` in the step
`R - i` (the part of weight at least `R - i`) of the filtration `z l`, and let `G` vanish to the
order `j` along the further line. Then its Taylor coefficient at the centre, of the order `k + j`
across the further line and `a` along it, lies in the step `(R - k) κ - a` of the fibre at `s`. So
on the further line this fibre acts as a parabolic weight at the centre. -/
theorem Pencil.moduleJet_jet_mem_step (P : Pencil ℓ) (off : s ∉ Set.range P.direction) {G}
    (hG : G ∈ 𝓔 n) {a j k : ℕ} (le : a + k + j ≤ n)
    (across : ∀ j' < j, (P.centre.through s).jet G j' = 0) :
    moduleJet (P.centre.position s) ((P.centre.through s).jet G (k + j)) a ∈
      (((P.hnFiltration z).fibre s).step ((R - k) * card P.ι - a)).toSubmodule := by
  -- This is the jet of order `k + j` at `s` of the homogeneous part `g` of degree `a + k + j`, a
  -- parabolic section whose first `j` jets at `s` vanish.
  let g := P.centre.part G (a + k + j)
  have g_mem : g ∈ Γ[P] (a + k + j + 1) := P.part_mem_parabolicSections hG le
  have lower (b) (lt : b < j) : moduleJet s g b = 0 :=
    Point.moduleJet_part_eq_zero across (by omega)
  rw [← jet_slice_point_eq_jet_slice_line s G P.centre (a + k + j) a (k + j) (by omega)]
  -- Griffiths transversality in the pencil bounds this jet; at most all `κ` directions are finite.
  refine ((P.hnFiltration z).fibre s).antitone_step ?_
    (jet_mem_step_fibre_hnFiltration off rfl g_mem lower :)
  change (R - k : ℝ) * card P.ι - a ≤ ∑ _ : P.ι, (R : ℝ) - k * {v | P.direction v ≠ ∞}.ncard - a
  grw [Set.ncard_le_card]
  simp [sub_mul, mul_comm]

variable (ℓ) in
/-- Pencils with distinct centres that list where the lines `ℓ l` meet. -/
structure Crossings where
  /-- The index set of the points where the lines meet. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The pencils at these points. -/
  pencil : ι → Pencil ℓ
  injective_centre : Injective fun x => (pencil x).centre
  /-- Any two of the lines are members of one pencil. -/
  meets : Pairwise fun l l' => ∃ x v v', (pencil x).line v = l ∧ (pencil x).line v' = l'

attribute [instance] Crossings.fintype

variable (C : Crossings ℓ)

local notation "P" => C.pencil

/-- A line has as many other members in its pencils as there are other lines, since two lines meet
only once. Multiply this by `f l` and sum over the lines. -/
theorem Crossings.sum_card_sub_one_mul_sum (f : Λ → ℝ) :
    ∑ x, (card (P x).ι - 1) * ∑ v, f ((P x).line v) = (card Λ - 1) * ∑ l, f l := by
  -- Both sides are sums over pairs of distinct lines, that is, over all pairs less the diagonal.
  classical
  have pairs {ι : Type} [Fintype ι] (g : ι → ℝ) :
      (card ι - 1) * ∑ v, g v = ∑ w : ι × ι with w.1 ≠ w.2, g w.1 := by
    simp [Finset.filter_not, Finset.sum_filter, sum_prod_type, sub_mul, Finset.mul_sum]
  simp only [pairs, Finset.sum_sigma']
  -- Send two distinct members of one pencil to the pair of lines. This is a bijection.
  let lines (φ : Σ x, (P x).ι × (P x).ι) : Λ × Λ := ((P φ.1).line φ.2.1, (P φ.1).line φ.2.2)
  refine Finset.sum_bij (fun φ _ => lines φ) ?distinct ?injective ?surjective fun _ _ => rfl
  case distinct => simp [lines, (Pencil.injective_line _).eq_iff]
  case injective =>
    rintro ⟨x, v, w⟩ ne ⟨x', v', w'⟩ - eq
    obtain ⟨first, second⟩ : (P x).line v = (P x').line v' ∧ (P x).line w = (P x').line w' :=
      Prod.mk.inj eq
    -- Both centres lie on the two lines, which meet only once.
    have centre : (P x).centre = (P x').centre := Point.eq_of_through_eq
      ((P x).direction.injective.ne (by simpa using ne))
      (by rw [Pencil.through_eq, first, Pencil.through_eq])
      (by rw [Pencil.through_eq, second, Pencil.through_eq])
    obtain rfl : x = x' := C.injective_centre centre
    rw [(P x).injective_line first, (P x).injective_line second]
  case surjective =>
    rintro ⟨l, l'⟩ ne
    obtain ⟨x, v, v', rfl, rfl⟩ := C.meets (by simpa using ne)
    exact ⟨⟨x, v, v'⟩, by simpa [(P x).injective_line.eq_iff] using ne, rfl⟩

variable (q) in
include hz in
/-- **Upper bound.** Fix a degree `q`, and consider for large `n` the forms of degree `n` that obey
the conditions of all lines (`Line.sections`). Their codimension is at most the total number of
these conditions, less the number of those that follow from the others at each crossing, in the
degrees up to `q` (`saving`). The direction `∞` only picks a fibre; all give the same number. -/
theorem Crossings.eventually_relVal_le_conditionCount : ∀ᶠ n in atTop, relVal ⊤ (𝓔 n) ≤
    ∑ l, conditionCount n R (z l) -
      ∑ x, saving q R (z ∘ (P x).line) (((P x).hnFiltration z).fibre ∞) := by
  -- First impose the conditions `A` at the crossings, then those of the lines. `On l` lists the
  -- crossings on the line `l`.
  classical
  let On (l) := {φ : Σ x, (P x).ι // (P φ.1).line φ.2 = l}
  filter_upwards [eventually_all.2 fun l => eventually_ge_atTop (card (On l) * (q + 1) + q)]
    with n large
  let A := ⨅ c : C.ι × Fin (q + 1), (Γ[P c.1] (c.2 + 1)).comap ((P c.1).centre.frame.slice n c.2)
  have points : relVal ⊤ A ≤
      ∑ x, conditionCount q (∑ _ : (P x).ι, R) (((P x).hnFiltration z).fibre ∞) := calc
    _ ≤ ∑ x, ∑ d : Fin (q + 1), relVal ⊤ (Γ[P x] (d + 1)) := by
        grw [relVal_iInf_comap_le fun _ => le_top, sum_prod_type]
    _ = _ := Finset.sum_congr rfl fun x _ =>
        sum_codim_eq_conditionCount (P x).direction ∞ fun v => hz ((P x).line v)
  have lines (l) : relVal A ((ℓ l).sections n R (z l)) ≤
      conditionCount n R (z l) - card (On l) * conditionCount q R (z l) := by
    -- The crossings have distinct positions on `l`.
    let position (φ : Σ x, (P x).ι) := (P φ.1).centre.position ((P φ.1).direction φ.2)
    have injective : Injective fun φ : On l => position φ := by
      rintro ⟨⟨x, v⟩, rfl⟩ ⟨⟨x', v'⟩, same⟩ eq
      -- A line and a position on it determine the point and the direction.
      have flag : ((P x).centre, (P x).direction v) = ((P x').centre, (P x').direction v') :=
        bijective_position_through.1 (Prod.ext eq (by simp only [Pencil.through_eq, same]))
      obtain ⟨centre, direction⟩ := Prod.mk.inj flag
      obtain rfl : x = x' := C.injective_centre centre
      obtain rfl : v = v' := (P x).direction.injective direction
      rfl
    -- There a Taylor coefficient is a jet, in the direction of `l`, of a homogeneous part.
    refine (ℓ l).relVal_sections_le_conditionCount_sub ⟨_, injective⟩ (large l) ?_
    have low : q ≤ n := le_of_add_le_right (large l)
    rintro G hG ⟨⟨x, v⟩, rfl⟩ i j le
    have part : (P x).centre.part G (i + j) ∈ Γ[P x] (i + j + 1) :=
      Sub.mem_comap.1 (mem_iInf.1 hG (x, ⟨i + j, by omega⟩))
    have jet_eq : moduleJet ((P x).direction v) ((P x).centre.part G (i + j)) j =
        moduleJet (position ⟨x, v⟩) ((ℓ ((P x).line v)).jet G j) i := by
      rw [jet_slice_point_eq_jet_slice_line _ G _ (i + j) i j, Pencil.through_eq]
    exact jet_eq ▸ mem_parabolicSections.1 part v j (by omega)
  have flags : ∑ l, card (On l) * conditionCount q R (z l) =
      ∑ x, ∑ v, conditionCount q R (z ((P x).line v)) := by
    simpa [sum_sigma] using
      sum_fiberwise' (fun φ : Σ x, (P x).ι => (P φ.1).line φ.2) (conditionCount q R <| z ·)
  calc _ ≤ relVal ⊤ A + ∑ l, relVal A ((ℓ l).sections n R (z l)) := by
        grw [relVal_triangle _ A, ← Finset.inf_univ_eq_iInf, relVal_finset_inf_le_sum]
    _ ≤ _ := by
        grw [points, lines]
        simp only [saving, Function.comp_apply, Finset.sum_sub_distrib, flags]
        linarith

/-! ### A further line -/

variable (ℓ) in
/-- A further line, or *transversal*, with the pencils that list where the lines `ℓ l` meet it. The
line is the ray `X = t`. Nothing is lost by this: in suitable coordinates every line of the plane is
a ray, and two lines are the rays `0` and `∞`. For the three sides of a triangle and a general
further line, `Crossings` has three pencils with two members each, and `Transversal` three with one
member each. -/
structure Transversal (t : OnePoint K) where
  /-- The index set of the points where the lines meet the ray. -/
  {ι : Type}
  [fintype : Fintype ι]
  /-- The distinct heights of these points; the origin has the height `∞`. -/
  height : ι ↪ OnePoint K
  /-- The pencils at these points. -/
  pencil : ι → Pencil ℓ
  /-- The ray is none of the given lines. -/
  notMem_range : .inl t ∉ Set.range ℓ
  /-- The centres are the points of the ray at these heights. -/
  centre_eq (y) : (pencil y).centre = (height y).map (t, ·)
  /-- Each line is a member of one of the pencils. -/
  cover (l) : ∃ y v, (pencil y).line v = l

attribute [instance] Transversal.fintype

variable {t' : OnePoint 𝔽̄_[p]} (L : Transversal ℓ t) (L' : Transversal ℓ t')

local notation "Q" => L.pencil

-- The direction of the ray `t` at the centre of `Q y`.
local notation "τ" y:max => OnePoint.elim (L.height y) t fun _ => ∞

namespace Transversal

omit [Fintype Λ] in
/-- The centre of `Q y` is the point of the ray at the height `L.height y`. -/
theorem through_eq (y) :
    (Q y).centre.through (τ y) = .inl t ∧ (Q y).centre.position (τ y) = L.height y := by
  rw [L.centre_eq]
  exact (L.height y).rec ⟨rfl, rfl⟩ fun _ => ⟨rfl, rfl⟩

omit [Fintype Λ] in
/-- The direction of the ray at `Q y` is not that of a member. -/
theorem notMem_range_direction (y) : τ y ∉ Set.range (Q y).direction := fun ⟨v, eq⟩ =>
  L.notMem_range ⟨_, by rw [← (Q y).through_eq v, eq, (L.through_eq y).1]⟩

/-- Every line lies in exactly one of the pencils `Q y`: it meets the ray only once. -/
theorem sum_sum_line_eq {A : Type} [AddCommMonoid A] (f : Λ → A) :
    ∑ y, ∑ v, f ((Q y).line v) = ∑ l, f l := by
  rw [← sum_sigma']
  refine Bijective.sum_comp (e := fun φ : Σ y, (Q y).ι => (Q φ.1).line φ.2) ⟨?_, ?_⟩ f
  · rintro ⟨y, v⟩ ⟨y', v'⟩ (eq : (Q y).line v = (Q y').line v')
    -- Both centres lie on this line and on the ray, so they have the same height.
    have centre : (Q y).centre = (Q y').centre := Point.eq_of_through_eq
      (fun eq => L.notMem_range_direction y ⟨v, eq⟩)
      (by rw [Pencil.through_eq, eq, Pencil.through_eq])
      ((L.through_eq y).1.trans (L.through_eq y').1.symm)
    rw [L.centre_eq, L.centre_eq] at centre
    obtain rfl : y = y' :=
      L.height.injective (Option.map_injective (Prod.mk_right_injective t) centre)
    rw [(Q y).injective_line eq]
  · simpa [Surjective] using L.cover

variable (z) in
/-- The Harder–Narasimhan filtration `h_L` that the weighted lines induce on a transversal. The
weight at the centre of a pencil is the fibre, in the direction of the transversal, of the
Harder–Narasimhan filtration of that pencil. For a pencil with one member it is the weight of that
line, and for two members the sum of their weights. -/
protected noncomputable abbrev hnFiltration : LimitBundleFiltration M.Filtration :=
  hnFiltration L.height fun y => ((Q y).hnFiltration z).fibre (τ y)

end Transversal

/-! ### The lower bound

From here on `L` and `L'` are further lines, the rays `t` and `t'`, and `h z`, `h' z` are the fibres
at a common point `s` of the Harder–Narasimhan filtrations on them. Either `t = t'` and `s` is any
point off the given lines (this gives the inequality), or the rays are the axes `0`, `∞` and `s` is
the origin (this gives freeness); see `eq_or_axes`, `off`, `off'`. -/

-- The sum of the jump bounds, and the Harder–Narasimhan fibres at `s` on the two rays.
local notation "ρ" => (∑ _ : Λ, R : ℕ)
local notation "h" z:max => LimitBundleFiltration.fibre (L.hnFiltration z) s
local notation "h'" z:max => LimitBundleFiltration.fibre (L'.hnFiltration z) s

include hz in
/-- For integer weights on the lines the fibres on a ray have integer jumps. -/
theorem Transversal.hasIntegerJumps : (h z).HasIntegerJumps (ρ) := by
  rw [← L.sum_sum_line_eq]
  exact hasIntegerJumps_fibre_hnFiltration _ _ fun _ =>
    hasIntegerJumps_fibre_hnFiltration _ _ fun _ => hz _

/-- **Taylor coefficients on a transversal lie in the steps of its Harder–Narasimhan fibres.** Let
`s` be a point of the transversal `X = t` on none of the `N` lines, and let `h z` be the fibre at
`s` of `L.hnFiltration z`. Let `G` be a form of degree `n` whose `i`-th jet across each line lies in
the step `R - i` of its filtration, for all `i`, and which vanishes to the order `j` along the
transversal. Its jet `G'` of order `l = k + j` across the transversal has the degree `n - l`; write
this as `d + i`. If `G'` vanishes to the order `i` at `s`, its `i`-th Taylor coefficient there lies
in the step `(R - k) N - d` of `h z`; in the code `ρ` is `N R`. The loss `k N` is that of Griffiths
transversality in the pencils. -/
theorem Transversal.moduleJet_jet_mem_step (off : s ∉ Set.range L.height) {G} (hG : G ∈ 𝓔 n)
    {d i j k l : ℕ} (orders : k + j = l ∧ d + i + l = n)
    (across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
    (along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G l) i' = 0) :
    moduleJet s (Line.jet (.inl t) G l) i ∈ ((h z).step (ρ - k * card Λ - d)).toSubmodule := by
  obtain ⟨rfl, degree⟩ := orders
  -- Pencil by pencil, the jet is a parabolic section on the ray. The levels add up to `N R - k N`.
  let weight (y) := ((Q y).hnFiltration z).fibre (τ y)
  have parabolic : Line.jet (.inl t) G (k + j) ∈
      parabolicSections L.height weight (fun y => (R - k) * card (Q y).ι) _ := by
    refine mem_parabolicSections.2 fun y a _ => ?_
    obtain ⟨ray, height⟩ := L.through_eq y
    simpa only [ray, height] using (Q y).moduleJet_jet_mem_step (a := a) (j := j) (k := k)
      (L.notMem_range_direction y) hG (by omega) (by rwa [ray])
  have levels : ∑ y, (R - k : ℝ) * card (Q y).ι = ρ - k * card Λ := by
    simpa [mul_comm, sub_mul] using L.sum_sum_line_eq fun _ => (R - k : ℝ)
  simpa [levels] using!
    jet_mem_step_fibre_hnFiltration off (e := d) (k := 0) (by omega) parabolic along

variable (eq_or_axes : t = t' ∨ s = ∞ ∧ s(t, t') = s(.some 0, ∞)) (off : s ∉ Set.range L.height)
  (off' : s ∉ Set.range L'.height)

include eq_or_axes off off' in
/-- **The leading coefficient lies in both Harder–Narasimhan fibres.** Let `h`, `h'` be these
fibres, at a point `s` on none of the `N` lines, for two transversals `X = t`, `X = t'` that are
equal or are the coordinate axes at the origin. Let the form `G` have, for all `k`, its `k`-th jet
across each line in the step `R - k` of its filtration. Order its Taylor coefficients at `s` first
by the order across `X = t`, then by the order along it, and let the first nonzero one have the
orders `j` and `i`. It lies in the step `N R - d` of `h`, where `d = n - i - j`. It also lies in the
step `N R - i N - d` of `h'`: on the second axis it is reached by `i` derivatives across, of `N`
steps each. -/
theorem leading_jet_mem_inf {G : Exponent n → M.Carrier} (hG : G ∈ 𝓔 n) (d i j : ℕ)
    (degree : d + i + j = n) (across : ∀ j' < j, Line.jet (.inl t) G j' = 0)
    (along : ∀ i' < i, moduleJet s (Line.jet (.inl t) G j) i' = 0) :
    moduleJet s (Line.jet (.inl t) G j) i ∈
      ((h z).step (ρ - d) ⊓ (h' z).step (ρ - i * card Λ - d)).toSubmodule := by
  -- Both parts are cases of `moduleJet_jet_mem_step`. Across `t` the jet is the first nonzero one.
  refine Sub.mem_inf.2 ⟨by simpa using!
    L.moduleJet_jet_mem_step off hG (k := 0) ⟨j.zero_add, degree⟩ across along, ?_⟩
  change moduleJet s (Line.jet (.inl t) G j) i ∈ ((h' z).step (ρ - i * card Λ - d)).toSubmodule
  obtain rfl | ⟨rfl, axes⟩ := eq_or_axes
  · -- For `t' = t` the same argument gives a higher level.
    exact ((L'.hnFiltration z).fibre s).antitone_step (by grw [← i.zero_le])
      (L'.moduleJet_jet_mem_step off' hG (k := 0) (by omega) across along)
  -- For the axes this is the coefficient of order `j` of the jet of order `i` across `t'`. The
  -- lower coefficients of that jet belong to zero jets across `t`.
  rw [moduleJet_jet_eq_of_axes G axes (by omega)]
  have lower (j') (lt : j' < j) : moduleJet (∞ : OnePoint K) (Line.jet (.inl t') G i) j' = 0 := by
    rw [← moduleJet_jet_eq_of_axes G axes (by omega), across j' lt]
    simp [moduleJet]
  exact L'.moduleJet_jet_mem_step off' hG (j := 0) (by omega) nofun lower

include hz eq_or_axes off off' in
/-- **Lower bound for the codimension.** Take two transversals that are equal or are the axes `0`,
`∞`, a common point `s` on none of the `N` given lines, and the Harder–Narasimhan fibres `h`, `h'`
there. Let `r = relVal h h'` be the total codimension of the steps of `h ⊓ h'` in those of `h`. For
large `n` the forms that lie in `Line.sections` for all lines have at least the codimension
(`relVal ⊤`) `conditionCount n (N R) h + (r / (N + 1)) ^ 2`. -/
theorem eventually_conditionCount_add_le_relVal : ∀ᶠ n in atTop,
    conditionCount n (ρ) (h z) + (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ relVal ⊤ (𝓔 n) := by
  -- Leading coefficients lie in `S d ⊓ S' d i`, whose codimension is that of `S d` plus the
  -- codimension in `S d`. The first terms add up to the condition count.
  let S (d : ℕ) := (h z).step (ρ - d)
  let S' (d i : ℕ) := (h' z).step (ρ - i * card Λ - d)
  filter_upwards [eventually_relVal_sq_le_sum (L.hasIntegerJumps hz) (L'.hasIntegerJumps hz)
    (card Λ)] with n gaps
  calc _ ≤ ∑ d ∈ .range (n + 1), ∑ i ∈ .range (n + 1 - d), (1 - dim (S d ⊓ S' d i)) := by
        grw [gaps]
        simp [conditionCount, relVal, S, S', mul_sub]
    _ ≤ relVal ⊤ (𝓔 n) := sum_sub_dim_le_relVal_of_leading_mem fun _ =>
        leading_jet_mem_inf L L' eq_or_axes off off'

/-! ### The inequality and its case of equality

The standing data are these. The `N` lines `ℓ l` carry the filtrations `z l`, and `C` lists their
crossings `P x`. The further lines `L` and `L'` are the rays `t` and `t'`. The notations `h z` and
`h' z` stand for the fibres of their Harder–Narasimhan filtrations at a common point, of height `s`
and on none of the `ℓ l` (`off`, `off'`). The hypothesis `eq_or_axes` allows two cases: `L' = L`,
which gives the inequality, and two different lines, which gives freeness. -/

variable (z)

/-- The excess of a pencil: the squared norm of the Harder–Narasimhan filtration on its `ℙ¹` of
directions, less the squared norms of the weights of its members. For two members it is twice the
inner product of their weights. -/
noncomputable def Pencil.excess (A : Pencil ℓ) : ℝ :=
  ‖A.hnFiltration z‖ ^ 2 - ∑ v, ‖z (A.line v)‖ ^ 2

/-- The sum of the squared norms of the weights `z l` and of the excesses at the crossings. For
integer weights in finite rank it imitates `c₁² - 2 c₂`, divided by the rank, of the bundle on `ℙ²`
that the weights define; for `⨁ O(aᵢ)` this is the average of the `aᵢ ^ 2`.

For `W = K` and two lines with the jumps `a`, `b` it is `(a + b) ^ 2`, and the plane inequality is
an equality. For the sides of a triangle, with the jump `1` on three distinct lines of `K²`, it is
`3 / 2`, while the Harder–Narasimhan filtration on a general line has the squared norm `5 / 2`. -/
noncomputable def Crossings.chernNumber : ℝ := ∑ l, ‖z l‖ ^ 2 + ∑ x, (P x).excess z

/-- The mean of a fibre on a ray is the sum of the means of all weights. -/
theorem Transversal.mean_fibre_hnFiltration : (h z).mean = ∑ l, (z l).mean := by
  simpa only [Transversal.hnFiltration, ParabolicBundle.mean_fibre_hnFiltration] using!
    L.sum_sum_line_eq (z · |>.mean)

omit [Fintype Λ] in
variable (M s) in
/-- For large `k`, dividing all weights by `p ^ k!` divides the fibre at `s` on the ray by `p ^ k!`,
as this power of Frobenius fixes the finitely many points involved. -/
theorem Transversal.eventually_inv_smul : ∀ᶠ k : ℕ in atTop, ∀ z : Λ → M.Filtration,
    letI c := (p ^ k.factorial : NNReal)⁻¹
    h (c • z ·) = c • h z := by
  filter_upwards [eventually_fibre_hnFiltration_inv_smul L.height s,
    eventually_all.2 fun y => eventually_fibre_hnFiltration_inv_smul (Q y).direction (τ y)]
    with k along across z
  simp only [Transversal.hnFiltration, Pencil.hnFiltration, comp_def, across, along]

namespace Crossings

include eq_or_axes off off'

variable {z} in
include hz in
/-- **The plane inequality with a remainder, for integer weights.** Take two transversals that are
equal or are the axes, a common point `s` on none of the `N` lines, and the Harder–Narasimhan fibres
`h`, `h'` there. Then `‖h‖ ^ 2` exceeds the Chern number of the weighted lines (`chernNumber`) by at
least `2 (r / (N + 1)) ^ 2`, where `r = relVal h h'` is the total codimension of the steps of
`h ⊓ h'` in those of `h`. -/
theorem chernNumber_add_relVal_sq_le_of_hasIntegerJumps :
    C.chernNumber z + 2 * (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ ‖h z‖ ^ 2 := by
  -- By the two bounds, the savings at the crossings and the remainder add up to at most the saving
  -- on `L`. Twice a saving is a difference of squared norms plus multiples of the numbers
  -- `b l = R (R - 2 mean (z l))`. These cancel, since two lines meet exactly once.
  let b (l) := R * (R - 2 * (z l).mean)
  let H (x) := ((P x).hnFiltration z).fibre ∞
  have point (x) : ∀ᶠ q in atTop, 2 * saving q R (z ∘ (P x).line) (H x) =
      (P x).excess z + (card (P x).ι - 1) * ∑ v, b ((P x).line v) := by
    rw [Pencil.excess, ← norm_fibre_hnFiltration _ _ ∞]
    exact eventually_two_mul_saving (fun _ => hz _)
      (hasIntegerJumps_fibre_hnFiltration _ _ fun _ => hz _) (mean_fibre_hnFiltration ..)
  obtain ⟨q, point⟩ := (eventually_all.2 point).exists
  have points : 2 * ∑ x, saving q R (z ∘ (P x).line) (H x) =
      ∑ x, (P x).excess z + (card Λ - 1) * ∑ l, b l := by
    simp only [← C.sum_card_sub_one_mul_sum, Finset.mul_sum _ _ (2 : ℝ), point,
      Finset.sum_add_distrib]
  have lines : ∀ᶠ n in atTop, 2 * saving n R z (h z) =
      ‖h z‖ ^ 2 - ∑ l, ‖z l‖ ^ 2 + (card Λ - 1) * ∑ l, b l :=
    eventually_two_mul_saving hz (L.hasIntegerJumps hz) (L.mean_fibre_hnFiltration z)
  have counts : ∀ᶠ n in atTop, ∑ x, saving q R (z ∘ (P x).line) (H x) +
      (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ saving n R z (h z) := by
    filter_upwards [eventually_conditionCount_add_le_relVal hz L L' eq_or_axes off off',
      C.eventually_relVal_le_conditionCount q hz] with n lower upper
    rw [saving]
    linarith
  obtain ⟨n, lines, counts⟩ := (lines.and counts).exists
  rw [chernNumber]
  linarith only [counts, points, lines]

/-- **The plane inequality with a remainder.** Take two transversals that are equal or are the axes,
a common point `s` on none of the `N` lines, and the Harder–Narasimhan fibres `h`, `h'` there. Then
`‖h‖ ^ 2` exceeds the Chern number by at least `2 (r / (N + 1)) ^ 2`. Here `r = relVal h h'`, the
total codimension of the steps of `h ⊓ h'` in those of `h`, is zero iff `h ≤ h'`. -/
theorem chernNumber_add_relVal_sq_le :
    C.chernNumber z + 2 * (relVal (h z) (h' z) / (card Λ + 1)) ^ 2 ≤ ‖h z‖ ^ 2 := by
  -- Both sides are continuous, and homogeneous of degree two for `c = 1 / p ^ k!` if `k` is large.
  induction z using induction_on_hasIntegerJumps with
  | integer w R jumps =>
    exact C.chernNumber_add_relVal_sq_le_of_hasIntegerJumps jumps L L' eq_or_axes off off'
  | scale =>
    -- Multiplying the weights by `c` multiplies by `c` the fibres on the two rays (`ray`, `ray'`)
    -- and in all pencils (`points`). So both sides are multiplied by `c ^ 2`.
    filter_upwards [L.eventually_inv_smul M s, L'.eventually_inv_smul M s,
      eventually_all.2 fun x => eventually_fibre_hnFiltration_inv_smul (P x).direction s]
      with k ray ray' points w le
    set c := (p ^ k.factorial : NNReal)⁻¹
    have chern : C.chernNumber (c • w ·) = c ^ 2 * C.chernNumber w := by
      simp only [chernNumber, Pencil.excess, ← norm_fibre_hnFiltration _ _ s, comp_def, points,
        CatZeroCone.norm_smul, mul_pow, ← Finset.mul_sum, ← mul_sub, ← mul_add]
    rw [ray, ray', chern, relVal_smul, CatZeroCone.norm_smul]
    linear_combination (c : ℝ) ^ 2 * le
  | closed =>
    -- Both sides are built from Harder–Narasimhan fibres, meets, norms and means.
    unfold chernNumber Pencil.excess Transversal.hnFiltration Pencil.hnFiltration
    simp only [relVal, val_eq_mean]
    exact isClosed_le (by fun_prop) (by fun_prop)

omit eq_or_axes off off'

/-- **The plane inequality.** Let lines in `ℙ²` carry the filtrations `z l`, let `C` list their
crossings, and let `L` be a further line. The Chern number of the `z l` is at most the squared norm
of the Harder–Narasimhan filtration that they induce on `L`. -/
theorem chernNumber_le : C.chernNumber z ≤ ‖L.hnFiltration z‖ ^ 2 := by
  obtain ⟨s, off⟩ := (Set.finite_range L.height).exists_notMem
  have slack := C.chernNumber_add_relVal_sq_le z L L (.inl rfl) off off
  rw [norm_fibre_hnFiltration] at slack
  exact le_of_add_le_of_nonneg_left slack (by positivity)

/-- **Freeness, the case of equality.** Let the rays `0` and `∞`, which meet in the origin, be
further lines, and let none of the given lines pass through the origin. If the plane inequality is
an equality on one of the two rays (a fibre has the norm of the filtration), the Harder–Narasimhan
filtrations on the two rays have the same fibre at the origin, as for a bundle `⨁ O(aᵢ)`. -/
theorem fibre_hnFiltration_eq_of_norm_sq_le_chernNumber (axes : s(t, t') = s(.some 0, ∞))
    (off : ∞ ∉ Set.range L.height) (off' : ∞ ∉ Set.range L'.height)
    (tight : ‖(L.hnFiltration z).fibre ∞‖ ^ 2 ≤ C.chernNumber z) :
    (L.hnFiltration z).fibre ∞ = (L'.hnFiltration z).fibre ∞ := by
  -- One fibre lies in the other, and the means agree.
  refine eq_of_le_of_mean_le (le_of_relVal_nonpos (le_of_eq ?_))
    (by simp [Transversal.mean_fibre_hnFiltration])
  have slack := C.chernNumber_add_relVal_sq_le z L L' (.inr ⟨rfl, axes⟩) off off'
  grw [tight] at slack
  simpa [mul_nonpos_iff_pos_imp_nonpos, Nat.cast_add_one_ne_zero] using slack

end Crossings

end ModP.Plane
