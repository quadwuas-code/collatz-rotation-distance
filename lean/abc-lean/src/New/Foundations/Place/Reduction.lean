import Lib.ValuedLattice.RealFiltration.Rescale
import New.Foundations.Place.IntegralStructure
import New.Foundations.RankModule.Subquotient

/-!
# Reduction modulo powers of the uniformiser

This file reduces subspaces modulo `π ^ n`. The case `n = 1` gives the reduction of the adelic model
at a prime (step 4, `Model.Adelic.Reduction`), and the limit `n → ∞` gives the local height pairing
(`Place.Pairing`). As in `Place.IntegralStructure`, `M` holds the subspaces (over a ring `K`), `P`
the lattices (over a ring `R`), `O` maps to `K` and `R`, and `L` gives the lattices `lat S n`, like
`(S ∩ o ^ ι) + B_n` with `B_n = π ^ n o ^ ι`. Think of `O = ℤ`, `K = ℚ`, `R = o = ℤ_p`, `π = p`. For
`n ≥ 1` the lattices between `B_n` and `B_0`, with length divided by `n` as dimension, form a rank
module `o / π ^ n o` (`adicQuotient`), and `S ↦ Ŝ = lat S n` keeps dimensions (`reductionAlong`).

Main result (`mul_dist_map_eq_truncatedIndex`): reduction commutes with the image under a matrix
`t`, and so with the kernel (`Reduction.dist_app_infComap`), up to `i / n` dimensions, where `i` is
the index of `t` modulo `π ^ n` (`truncatedIndex`). Example: for `t = (p)` on `S = ℚ` one has `t S =
S`, but `t Ŝ = p ℤ / p ^ n ℤ`, and `i = 1`. A bounded index is thus negligible as `n → ∞`. The
sections on the adic filtration (`adicFiltration`) and the graded module (`graded`) prepare
`Place.Pairing` and can be skipped until then.
-/

open Filter Topology ValuedModule RankModule MetricLattice RealFiltration
open Subquotient (coe_le_coe coe_mapSup mem_hom_iff)
open scoped ENNReal NNReal RealInnerProductSpace

namespace PlaceModule

variable {O K R k : Type} [CommRing O] [CommRing K] [Algebra O K] [CommRing R] [Algebra O R]
  [CommRing k] {ι κ : Type} [Fintype ι] [Fintype κ]

/-! ### The rank module `o / π ^ n o`

The ring `R` acts on `o / π ^ n o` through `R / Ann`, where `Ann` is the annihilator
(`Subquotient.annihilator`), the ideal of the scalars that map `o` into `π ^ n o`. So each ring map
`ℓ` from a ring `k` to `R / Ann` makes it a rank module over `k`, written
`(P.ballInterval n).rankModule ℓ`; `adicQuotient` is the case `k = O`. To reduce matrices one also
needs a map `σ : O → k` such that `ℓ ∘ σ` is the given map from `O` to `R / Ann` (the hypothesis
`above`). Example, for `n = 1`: `O = ℤ`, `R = ℤ_p`, `k = R / Ann = 𝔽_p`, `ℓ` is the identity and `σ`
is reduction modulo `p`. -/

section Level

variable {P : PlaceModule R} (n : ℕ) [NeZero n]

variable (P) in
/-- The lattices between `π ^ n o ^ ι` and `o ^ ι`, in all arities, as a closed family that is
stable under `t X + Y` and `X ∩ t⁻¹ Y`. They stand for the submodules of `(o / π ^ n o) ^ ι`. -/
noncomputable def ballInterval : P.Subquotient n where
  carrier ι _ := Set.Icc (P.ball n ι) (P.ball 0 ι)
  isClosed _ _ := isClosed_Icc
  mapSup_infComap_mem t X hX Y hY := by
    -- The matrix `t` preserves the two balls.
    have image : X.mapSup t Y ≤ P.ball 0 _ :=
      Sub.mapSup_le_iff.2 ⟨mem_hom_of_le_ball hX.2 le_rfl t, hY.2⟩
    exact ⟨⟨hY.1.trans (Sub.right_le_mapSup ..), image⟩,
      ball_le_infComap t hX.1 hY.1, (Sub.infComap_le_left ..).trans hX.2⟩
  boundedOrder ι _ :=
    have : Fact (P.ball n ι ≤ P.ball 0 ι) := ⟨ball_antitone n.cast_nonneg⟩
    inferInstance
  val_top := by simp [val_ball]

variable (O P) in
/-- The rank module `o / π ^ n o` over `O`. Its subspaces are the lattices between `π ^ n o ^ ι` and
`o ^ ι`, and the dimension is the length (the log volume relative to `π ^ n o ^ ι`) divided by `n`,
so that the whole space has dimension one. -/
noncomputable def adicQuotient : RankModule O := (P.ballInterval n).rankModule (algebraMap O _)

variable {n}

variable (P) in
/-- The symmetries of `P` act on the submodules of `(o / π ^ n o) ^ ι`: they fix each
`π ^ s o ^ ι`, so they map the lattices between `π ^ n o ^ ι` and `o ^ ι` to such lattices. The
quotient is regarded as a module over `k` through `ℓ`. -/
noncomputable def quotientAction (ℓ : k →+* _) : P.symmetries →*
    ((P.ballInterval n).rankModule ℓ).Hom ((P.ballInterval n).rankModule ℓ) :=
  (P.ballInterval n).action ℓ P.symmetries.subtype fun g ι _ A mem => by
    simpa only [app_ball] using! g.1.isLax.monotone.mapsTo_Icc mem

/-! ### The filtration by the powers of `π` -/

variable (O P n ι) in
/-- The adic filtration `Ξ` of `(o / π ^ n o) ^ ι`: it gives a vector its `π`-adic depth less `n`.
Its step at an integer `k` with `-n ≤ k ≤ 0` is the ball `π ^ (n + k) o ^ ι`, the part that
`π ^ (-k)` kills. So its jumps are `-n, …, -1`, with graded pieces of dimension `|ι| / n`. The depth
`n - (-k).toNat`, a difference of natural numbers, is `n + k` moved into `[0, n]`.
The constant `n` cancels in the pairings made from `Ξ`; it is taken off so that a larger submodule
has a smaller total weight. -/
noncomputable def adicFiltration : RealFiltration ((P.adicQuotient O n).Sub ι) :=
  .ofInt (m := -n) (n := 1)
    (s := fun k => ⟨P.ball (n - (-k).toNat : ℕ) ι,
      ball_antitone (by omega), ball_antitone (by omega)⟩)
    (fun _ _ _ => coe_le_coe.1 (ball_antitone (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))
    (Subtype.ext (congrArg (P.ball · ι) (by omega)))

/-- The step at `a` of the adic filtration is the ball of depth `n + ⌈a⌉`, moved into `[0, n]`. -/
theorem coe_step_adicFiltration (a : ℝ) :
    ((P.adicFiltration O ι n).step a).1 = P.ball (n - (-⌈a⌉).toNat : ℕ) ι := rfl

/-- The mean `-(n + 1) / 2` of the jumps `j - n`, `j < n`, of the adic filtration modulo `π ^ n`. -/
noncomputable def meanAdicJump (n : ℕ) : ℝ := (n : ℝ)⁻¹ * ∑ j : Fin n, (j - n : ℝ)

/-- The adic filtration in arity `ι` is the `ι`-th power of the one in arity one, since a ball is a
product of balls. -/
theorem adicFiltration_eq_pow : P.adicFiltration O ι n =
    Filtration.pow (P.adicFiltration O Unit n) ι := by
  -- Products of submodules of `o / π ^ n o` are products of lattices, as the inclusion is lax.
  have lax : IsLax (M := (P.adicQuotient O n).toValuedModule) (algebraMap O R) (·.1) :=
    ⟨fun _ _ _ => (mem_hom_iff rfl).1⟩
  -- In each arity the step `a` is a ball of the same depth.
  refine RealFiltration.ext fun a => Subtype.ext ?_
  calc _ = Sub.box fun _ : ι => ((P.adicFiltration O Unit n).step a).1 := by
        rw [coe_step_adicFiltration, ball_eq_box, coe_step_adicFiltration]
    _ = _ := (lax.map_box _).symm

variable (n) in
/-- A scalar `c` that kills `o / π ^ e o`, so is divisible by `π ^ e`, maps the step `a` of the adic
filtration into the step `a + e`. -/
theorem map_step_adicFiltration_le {c : O} {e : ℕ}
    (mem : algebraMap O R c ∈ (P.ballInterval e).annihilator) [DecidableEq ι] (a : ℝ) :
    ((P.adicFiltration O ι n).step a).map (c • 1) ≤ (P.adicFiltration O ι n).step (a + e) := by
  -- The scalar matrix `t` is `0` modulo the annihilator, so it maps `B_0` into `B_e`.
  let t := (c • 1 : Matrix ι ι O).mapAlgebraMap R
  have divisible : t ∈ (P.ball 0 ι).hom (P.ball e ι) := by
    refine (P.ballInterval e).mem_hom_of_map_eq_zero (A := ⊤) (B := ⊥) ?_
    simp [t, Matrix.smul_one_eq_diagonal, Ideal.Quotient.eq_zero_iff_mem.2 mem]
  -- Multiply both balls by `π ^ s`.
  have maps (s : ℤ) : t ∈ (P.ball (s + 0) ι).hom (P.ball (s + e) ι) := by
    rw [← twist_ball, ← twist_ball]
    exact (P.twist s).isLax.mem_hom t divisible
  -- The step `a` is a ball `B_s`, and the step `a + e` is a ball of depth at most `s + e`.
  let s : ℕ := n - (-⌈a⌉).toNat
  have deeper : P.ball (s + e) ι ≤ ((P.adicFiltration O ι n).step (a + e)).1 := by
    rw [coe_step_adicFiltration, Int.ceil_add_natCast]
    exact ball_antitone (by omega)
  exact Sub.map_le_iff_mem_hom.2 ((mem_hom_iff rfl).2 (Sub.hom_mono le_rfl deeper (maps s)))

/-- The *total weight* `⟪1_X, Ξ⟫` (the product with the indicator of `X`) for the adic filtration
`Ξ` of a submodule `X` of `(o / π ^ n o) ^ ι` is minus the mean of the lengths (`relVal`) of `X`
modulo `π ^ (n - k)`, `k < n`. For `X = π ^ k o / π ^ n o` it is `-(n - k) (n - k + 1) / (2 n)`.
This is `-(n + 1) / 2` for `k = 0`, and for fixed `k` it exceeds that by `k + o(1)`, the index of
`π ^ k o` in `o`. -/
theorem inner_indicator_adicFiltration (X : (P.adicQuotient O n).Sub ι) :
    ⟪indicator X, P.adicFiltration O ι n⟫ =
      -((n : ℝ)⁻¹ * ∑ k ∈ .range n, relVal X.1 (P.ball (n - k : ℕ) ι)) := by
  -- The jumps are integers in `[-n, 0]`, and the step at `-k` is the ball of depth `n - k`.
  set Ξ := P.adicFiltration O ι n
  have ceil (a : ℝ) : Ξ.step ⌈a⌉ = Ξ.step a := Subtype.ext (by simp [Ξ, coe_step_adicFiltration])
  have bounds : Ξ ∈ Set.Icc (const (-n)) (const (0 : ℕ)) := ofInt_mem_Icc ..
  have step (k : ℕ) : (Ξ.step (-k)).1 = P.ball (n - k : ℕ) ι := by
    simp [Ξ, coe_step_adicFiltration, Int.ceil_neg]
  -- The total weight is minus the sum of the dimensions of `X` modulo the steps.
  have total : ⟪indicator X, Ξ⟫ = -∑ k ∈ .range n, relVal X (Ξ.step (-k)) := by
    simp [inner_indicator_eq_sum ceil bounds, relVal]
  -- Lengths are `n` times dimensions.
  have length (k : ℕ) : relVal X.1 (P.ball (n - k : ℕ) ι) = n * relVal X (Ξ.step (-k)) :=
    step k ▸ Subquotient.relVal_coe X _
  simp [total, length, ← Finset.mul_sum, NeZero.ne]

/-- A larger submodule has a smaller total weight for the adic filtration, whose jumps are
negative. -/
theorem antitone_inner_indicator_adicFiltration :
    Antitone fun X : (P.adicQuotient O n).Sub ι => ⟪indicator X, P.adicFiltration O ι n⟫ :=
  fun X Y le => by
    simp only [inner_indicator_adicFiltration]
    gcongr
    exact relVal_mono (coe_le_coe.2 le) le_rfl

end Level

/-! ### The associated graded module

This section serves the bound `pairing_le_inner_reduction` of `Place.Pairing`. The *order* `j`
counts powers of `π`. -/

section Graded

variable {P : PlaceModule R} (ℓ : k →+* R ⧸ (P.ballInterval 1).annihilator) (j : ℕ) (X : P.Sub ι)

/-- The leading terms of order `j` of a lattice `X`: the layer `(π ^ (-j) X ∩ o ^ ι) + π o ^ ι`, as
a subspace of `(o / π o) ^ ι` over a ring `k` that acts through `ℓ`. For `X = o (π, 1) + π² o²` it
is the line through `(0, 1)` if `j ≤ 1` and the plane if `j ≥ 2`. -/
noncomputable def leadingTerms : ((P.ballInterval 1).rankModule ℓ).Sub ι :=
  ⟨layer j 1 X, layer_mem_Icc ..⟩

variable (O ι) (n : ℕ+)

/-- The associated graded module: a submodule of `(o / π ^ n o) ^ ι` is sent to the direct sum of
its leading terms of the orders `j < n`, in `n` copies of `(o / π o) ^ ι`. The coordinates of the
target are the pairs `(j, i)`, written `Σ _ : Fin n, ι`, and `Rescaled` divides its dimensions by
`n`. So on both sides the dimension is the length divided by `n`, and it is preserved. Example:
`p ℤ / p³ ℤ` goes to `(0, 𝔽_p, 𝔽_p)`. -/
noncomputable def graded : MetricLatticeHom ((P.adicQuotient O n).Sub ι)
    (Rescaled (((P.ballInterval 1).rankModule ℓ).Sub (Σ _ : Fin n, ι)) n) :=
  let gr (A : (P.adicQuotient O n).Sub ι) := Sub.pi (.refl _) fun j : Fin n => leadingTerms ℓ j A.1
  have length (A) : dim (gr A) = n * dim A := by
    -- The log volumes of the layers add up to that of `A`.
    have term (j : ℕ) : val (layer j 1 A.1) =
        (1 : ℕ) * dim (leadingTerms ℓ j A.1) + val (P.ball (1 : ℕ) ι) :=
      Subquotient.val_coe (leadingTerms ℓ j A.1)
    have degree : val A.1 = n * dim A + val (P.ball n ι) := Subquotient.val_coe A
    simpa [gr, dim_pi, Finset.sum_range, Finset.sum_add_distrib, term, degree, val_ball] using
      sum_val_layer n A.2
  { toFun := gr
    monotone' _ _ le := Sub.pi_mono fun j =>
      coe_le_coe.1 ((isLax_layer j 1).monotone (coe_le_coe.2 le))
    val_map A := (div_eq_iff (by simp)).2 ((length A).trans (mul_comm ..))
    map_top' := show gr ⊤ = ⊤ from eq_of_le_of_val_le le_top (by simp [length, dim_top]) }

/-- In the graded module the adic filtration has the jump `j - n` on the summand of order `j`. -/
theorem map_graded_adicFiltration : (P.adicFiltration O ι n).map (graded O ι ℓ n) =
    rescale n (Filtration.pi (.refl _) fun j : Fin n => const (j - n)) := by
  -- Both steps at `a` are direct sums over `j`; compare the summands as lattices. On the left it is
  -- the layer `j` of a ball of some depth `m`, so the ball of depth `m - j` moved into `[0, 1]`.
  refine RealFiltration.ext fun a => congrArg (Sub.pi _) (funext fun j => Subtype.ext ?_)
  let m : ℕ := n - (-⌈a⌉).toNat
  have jump : a ≤ j - n ↔ m ≤ j := by
    rw [← Int.cast_natCast j, ← Int.cast_natCast n, ← Int.cast_sub, ← Int.ceil_le]
    omega
  calc layer j 1 (P.ball m ι) = P.ball (min (max 0 (-j.1 + m)) 1) ι := layer_ball ..
    _ = P.ball (if m ≤ j then 0 else 1) ι := congrArg (P.ball · ι) (by omega)
    _ = _ := by
      -- On the right it is `⊤` (depth `0`) if `a ≤ j - n`, and `⊥` (depth `1`) otherwise.
      simp only [step_const, jump]
      split_ifs <;> rfl

end Graded

/-! ### Reduction of subspaces -/

namespace IntegralStructure

variable {M : RankModule K} {P : PlaceModule R} (L : P.IntegralStructure O M) {σ : O →+* k}

variable (n : ℕ) [NeZero n]

section Scalars

variable {ℓ : k →+* R ⧸ (P.ballInterval n).annihilator} (above : ℓ.comp σ = algebraMap O _)

/-- The reduction modulo `π ^ n` along a map `σ` from the ring of scalars `O` to a ring `k`. It
sends a subspace `S` to its integral points modulo `π ^ n` (the lattice `lat S n`, which imitates
`(S ∩ o ^ ι) + π ^ n o ^ ι`), read as a `k`-submodule of `(o / π ^ n o) ^ ι`. The ring map `ℓ` makes
`k` act on `o / π ^ n o`, in such a way that `σ a` acts like `a` for each `a` in `O` (`above`). For
`n = 1` and a residue field `k` this is the reduction of subspaces modulo a prime. -/
noncomputable def reductionAlong : M.Reduction σ ((P.ballInterval n).rankModule ℓ) :=
  let red {ι} [Fintype ι] (S : M.Sub ι) : ((P.ballInterval n).rankModule ℓ).Sub ι :=
    ⟨L.lattice S n, (L.isRay S).mem_Icc n⟩
  { app := red
    isLax := ⟨fun t S T maps => (mem_hom_iff (A := red S) (B := red T) congr(t.map $above)).2
      ((L.isLax_lattice n).mem_hom t maps)⟩
    val_sub S T := (Subquotient.val_sub (red S) (red T)).trans <| by
      simp [red, val_lattice, ← mul_sub, NeZero.ne] }

variable {L} in
/-- If taking integral points commutes with a symmetry, so does reduction modulo `π ^ n`. -/
theorem isEquivariant_reductionAlong {φ : M.Hom M} {g : P.symmetries}
    (equivariant : L.IsEquivariant φ (P.rayAction g)) :
    (L.reductionAlong n above).IsEquivariant φ (P.quotientAction ℓ g) :=
  fun S => Subtype.ext (lattice_app equivariant S n)

variable (t : Matrix κ ι O) (S : M.Sub ι)

/-- The image `t Ŝ` of a reduction is the lattice `t (lat S n) + B_n`. -/
theorem coe_map_reductionAlong : (((L.reductionAlong n above).app S).map (t.map σ)).1 =
    (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ) := coe_mapSup congr(t.map $above)

/-- **Reduction and images.** The image `t Ŝ` of the reduction of `S` modulo `π ^ n` lacks `i / n`
dimensions of the reduction of `t S`, where `i` is the index of `t` on `S` modulo `π ^ n`
(`truncatedIndex`). As one of the two contains the other, `dist` is the difference of their
dimensions. -/
theorem mul_dist_map_eq_truncatedIndex : letI r := L.reductionAlong n above
    n * dist (r.app (S.map (t.mapAlgebraMap K))) ((r.app S).map (t.map σ)) =
      L.truncatedIndex t S n := by
  have lax := coe_le_coe.2 ((L.reductionAlong n above).map_app_le t S)
  rw [truncatedIndex, ← L.coe_map_reductionAlong n above, dist_comm]
  exact (Subquotient.dist_coe ..).symm.trans (dist_of_le lax)

end Scalars

/-- The reduction modulo `π ^ n`, `S ↦ Ŝ = lat S n` in `(o / π ^ n o) ^ ι`, a module over `O`. It
preserves dimensions. -/
noncomputable def reduction : M.Reduction (.id O) (P.adicQuotient O n) :=
  L.reductionAlong n rfl

/-- **Total weight of an image.** The total weight of `t Ŝ` for the adic filtration `Ξ` is the mean
of the jumps `j - n`, `j < n`, of `Ξ` times `dim (t S)`, plus the mean of the indices of `t` modulo
`π, …, π ^ n`. For the length of `t Ŝ` modulo `π ^ k` is `k dim (t S)` less the index. -/
theorem inner_indicator_map_reduction (t : Matrix κ ι O) (S : M.Sub ι) :
    ⟪indicator (((L.reduction n).app S).map t), P.adicFiltration O κ n⟫ =
      meanAdicJump n * dim (S.map (t.mapAlgebraMap K)) +
        (n : ℝ)⁻¹ * ∑ k ∈ .range n, L.truncatedIndex t S (n - k) := by
  -- The image is the lattice `X`, whose length modulo `π ^ k` counts the conditions `t x ≡ 0`.
  let X := (L.lattice S n).mapSup (t.mapAlgebraMap R) (P.ball n κ)
  have image : (((L.reduction n).app S).map t).1 = X :=
    L.coe_map_reductionAlong (σ := .id O) n rfl ..
  have length (j : Fin n) : relVal X (P.ball (n - j : ℕ) κ) =
      -((j - n) * dim (S.map (t.mapAlgebraMap K)) + L.truncatedIndex t S (n - j)) := by
    -- With `k = n - j ≤ n`, the sum of `X` and the ball of depth `k` is `t Ŝ + π ^ k o ^ κ`, so the
    -- length is that of `conditions_lattice`: `k dim (t S)` less the index modulo `π ^ k`.
    rw [relVal_eq_val_sup_sub, (L.isRay S).mapSup_sup_ball _ isRay_ball (Nat.sub_le ..),
      ← Sub.conditions, conditions_lattice]
    push_cast [j.2.le]
    ring
  calc
    _ = -((n : ℝ)⁻¹ * ∑ j : Fin n, relVal X (P.ball (n - j : ℕ) κ)) := by
        rw [inner_indicator_adicFiltration, image, Finset.sum_range]
    _ = _ := by
        -- Insert `length` and split the sum.
        simp only [length, Finset.sum_neg_distrib, mul_neg, neg_neg, Finset.sum_add_distrib,
          ← Finset.sum_mul, mul_add, meanAdicJump, mul_assoc, Finset.sum_range]

/-- Let `y` be a filtration by subspaces and `ŷ` its reduction modulo `π ^ n`, step by step. The
inner product of `ŷ` with the adic filtration `Ξ` is `meanAdicJump n = -(n + 1) / 2` times `y.mean`,
the sum of the jumps of `y` weighted by the dimensions of the graded pieces. Analogy:
`E (X Y) = E X * E Y` for independent random variables. -/
theorem inner_map_adicFiltration (y : RealFiltration (M.Sub ι)) :
    ⟪y.map (L.reduction n).subspaceHom, P.adicFiltration O ι n⟫ = meanAdicJump n * y.mean := by
  -- The identity matrix has no index, so the total weight of `Ŝ` is proportional to `dim S`.
  -- Integrate this over the steps `S` of `y`.
  classical
  have index (S k) : L.truncatedIndex (1 : Matrix ι ι O) S k = 0 := by
    simp [truncatedIndex, ((L.isRay S).mem_Icc k).1]
  have weight (S : M.Sub ι) : ⟪indicator ((L.reduction n).subspaceHom S),
      P.adicFiltration O ι n⟫ = meanAdicJump n * val S := by
    simpa [index] using! L.inner_indicator_map_reduction n (1 : Matrix ι ι O) S
  simp only [inner_eq_lovasz (y.map _), lovasz_map, weight, lovasz_const_mul, mean]

end IntegralStructure

end PlaceModule
