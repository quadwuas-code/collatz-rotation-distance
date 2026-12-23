import Lib.CommAlg.Etale.Trdeg
import Lib.Field.Transcendence.AlgebraicIndependent
import Lib.Field.Transcendence.Basis

/-!
# The dimension of a point

This file sets up dimension theory in terms of points with coordinates in a field extension `L / K`.
The dimension `pointDim K x` of a finite tuple `x` in `L` is the transcendence degree of `K(x)`,
that is, the dimension of the variety with generic point `x`. It is the size of a transcendence
basis chosen among the coordinates (`exists_finset_algebraicIndependent_card_eq_pointDim`), and it
is additive in towers (`pointDim_sum_elim`). By Noether normalisation, the Krull dimension of a
finitely generated domain over a field is its transcendence degree (`ringKrullDim_eq_of_trdeg_eq`).
The file also defines the algebraic hull `algebraicHull K s` of a set `s`: the field of the elements
of the ambient field that are algebraic over `K(s)`.

It is used for specialisations of points (`Lib.Field.PointSpecialization`) and for the dimension of
function fields and of varieties (`Lib.Birational.Dimension`, `Lib.Scheme.Variety`).

Reference: Weil, Foundations of Algebraic Geometry, 1946.
-/

open Cardinal IntermediateField MvPolynomial Set

variable {K L σ τ : Type*} [Field K] [Field L] [Algebra K L]

/-! ### Algebraic hulls -/

section Hull

variable {s : Set L} {y : σ → L}

namespace IntermediateField

variable (K) in
/-- The algebraic hull of `s`: the field of the elements of `L` that are algebraic over `K(s)`,
regarded as an extension of `K`. -/
noncomputable def algebraicHull (s : Set L) : IntermediateField K L :=
  (algebraicClosure (adjoin K s) L).restrictScalars K

instance : IsIntegrallyClosedIn (algebraicHull K s) L :=
  inferInstanceAs (IsIntegrallyClosedIn (algebraicClosure (adjoin K s) L) L)

theorem mem_algebraicHull {z : L} : z ∈ algebraicHull K s ↔ IsAlgebraic (adjoin K s) z :=
  mem_algebraicClosure_iff

theorem subset_algebraicHull : s ⊆ algebraicHull K s :=
  fun _ mem ↦ mem_algebraicHull.2 (isAlgebraic_adjoin_of_mem K mem)

end IntermediateField

/-- An algebraically independent family is a transcendence basis of its algebraic hull. -/
theorem AlgebraicIndependent.isTranscendenceBasis_algebraicHull (hy : AlgebraicIndependent K y) :
    IsTranscendenceBasis K fun i =>
      (⟨y i, subset_algebraicHull (mem_range_self i)⟩ : algebraicHull K (range y)) :=
  isTranscendenceBasis_of_isAlgebraic hy fun _ => mem_algebraicHull.mp

end Hull

/-! ### Transcendence degree -/

/-- If a ring `S` is integral over a subring `R`, then `S` and `R` have the same Krull dimension. -/
theorem ringKrullDim_eq_of_isIntegral (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.IsIntegral R S] [FaithfulSMul R S] : ringKrullDim S = ringKrullDim R := by
  apply le_antisymm
  · -- Incomparability: a chain of primes of `S` contracts to a chain of the same length.
    exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
      fun P Q lt => Ideal.IsIntegral.under_lt_under (I := P.asIdeal) (J := Q.asIdeal) lt
  · -- Lying over and going up: a chain of primes of `R` lifts to `S`.
    refine iSup_le fun chain => ?_
    obtain ⟨P, _, _⟩ := Ideal.nonempty_primesOver (S := S) chain.head.asIdeal
    obtain ⟨lift, length_eq, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp chain P
    exact length_eq ▸ Order.LTSeries.length_le_krullDim lift

/-- The Krull dimension of a finitely generated domain over a field is its transcendence degree. -/
theorem ringKrullDim_eq_of_trdeg_eq {B : Type*} [CommRing B] [IsDomain B] [Algebra K B]
    [Algebra.FiniteType K B] {n : ℕ} (trdeg_eq : Algebra.trdeg K B = n) : ringKrullDim B = n := by
  -- Noether normalisation: `B` is integral over a polynomial ring, and both invariants agree there.
  obtain ⟨s, φ, injective, integral⟩ := exists_integral_inj_algHom_of_fg K B
  algebraize [φ.toRingHom]
  have : FaithfulSMul (MvPolynomial (Fin s) K) B :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr injective
  obtain rfl : s = n := by
    simpa [trdeg_eq_zero, trdeg_eq] using lift_trdeg_add_eq K (MvPolynomial (Fin s) K) B
  rw [ringKrullDim_eq_of_isIntegral (MvPolynomial (Fin s) K) B]
  simp

section Basis

variable {k ι : Type*} [Field k] [Algebra k K] {u : ι → K}

/-- A field of transcendence degree `n` has a transcendence basis indexed by `Fin n`. -/
theorem FunctionField.exists_isTranscendenceBasis_of_trdeg_eq {n : ℕ} (hn : Algebra.trdeg k K = n) :
    ∃ z : Fin n → K, IsTranscendenceBasis k z :=
  (Algebra.exists_algebraicIndependent_of_le_trdeg hn.ge).imp fun _ hz ↦
    hz.isTranscendenceBasis_of_lift_trdeg_le_of_finite (by simp [hn])

/-- If `K` is algebraic over `k(X)`, then `X` contains a transcendence basis, with the same index
set as a given basis `u`. -/
theorem IsTranscendenceBasis.exists_forall_mem (hu : IsTranscendenceBasis k u) (X : Set K)
    [Algebra.IsAlgebraic (adjoin k X) K] :
    ∃ z : ι → K, IsTranscendenceBasis k z ∧ ∀ i, z i ∈ X :=
  have ⟨T, basis⟩ := hu.exists_comp_of_isAlgebraic (x := ((↑) : X → K))
    (by rwa [Subtype.range_coe, ← isAlgebraic_adjoin_iff_top])
  ⟨_, basis, fun i ↦ (T i).2⟩

/-- In characteristic zero let the subspace `W` generate a function field with a transcendence basis
`u`. Then `W` contains generators, one more than `u` has members, all but one of which form a
transcendence basis. -/
theorem IsTranscendenceBasis.exists_adjoin_range_eq_top [CharZero k]
    (hu : IsTranscendenceBasis k u) (fg : Algebra.EssFiniteType k K) {W : Submodule k K}
    (top : adjoin k (W : Set K) = ⊤) :
    ∃ w : Option ι → K, range w ⊆ W ∧ adjoin k (range w) = ⊤ ∧
      IsTranscendenceBasis k (w ∘ some) := by
  -- Take coordinates `z` in `W`, and add a primitive element `θ ∈ W` of `K` over `Ω = k(z)`.
  have : Algebra.IsAlgebraic (adjoin k (W : Set K)) K := ⟨fun _ ↦ .of_mem (top.ge trivial)⟩
  obtain ⟨z, hz, mem⟩ := hu.exists_forall_mem W
  let Ω := adjoin k (range z)
  have := hz.finiteDimensional_adjoin
  -- The finitely many embeddings `φ` of `K / Ω` have distinct restrictions `g φ` to `W`.
  let g (φ : K →ₐ[Ω] AlgebraicClosure Ω) := (φ.restrictScalars k).toLinearMap.domRestrict W
  have differ : g.Injective := fun _ _ eq ↦ AlgHom.restrictScalars_injective k
    (algHom_ext_of_adjoin_eq_top top fun a ha ↦ congr($eq ⟨a, ha⟩))
  -- So they take distinct values at some `θ ∈ W`, which is therefore primitive.
  obtain ⟨θ, separates⟩ : ∃ θ : W, (g · θ).Injective := by
    simpa only [injOn_univ] using finite_univ.exists_injOn_apply differ.injOn
  have primitive : Ω⟮θ.1⟯ = ⊤ := (Field.primitive_element_iff_algHom_eq_of_eval' Ω _
    (fun _ ↦ IsAlgClosed.splits _) _).2 separates
  refine ⟨(·.elim θ z), by simpa [range_subset_iff, Option.forall] using mem, ?_, hz⟩
  rw [Option.range_elim, ← union_singleton, ← adjoin_adjoin_left, primitive,
    IntermediateField.restrictScalars_top]

end Basis

/-! ### The dimension of a point -/

variable (K) in
/-- The dimension of the point `x` over `K`: the transcendence degree of the field `K(x)` generated
by its coordinates (zero if this is infinite). It is the dimension of the locus of `x` over `K`. -/
noncomputable def pointDim (x : σ → L) : ℕ :=
  (Algebra.trdeg K (adjoin K (range x))).toNat

/-- For a point `x` with finitely many coordinates, the transcendence degree of `K(x)`, as a
cardinal, equals the dimension of `x`. -/
theorem trdeg_adjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (adjoin K (range x)) = pointDim K x :=
  (cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 K _)).symm

open IntermediateField.algebraAdjoinAdjoin in
/-- The dimension of a finite tuple `x` is also the transcendence degree of the ring `K[x]`. -/
theorem trdeg_algebraAdjoin_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (Algebra.adjoin K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isFractionRing K _ (adjoin K (range x))).trans (trdeg_adjoin_eq_pointDim x)

/-- The dimension of a finite tuple `x` is also the transcendence degree of its algebraic hull. -/
theorem trdeg_algebraicHull_eq_pointDim [Finite σ] (x : σ → L) :
    Algebra.trdeg K (algebraicHull K (range x)) = pointDim K x :=
  (Algebra.trdeg_eq_of_isAlgebraic K _ (algebraicClosure (adjoin K (range x)) L)).trans
    (trdeg_adjoin_eq_pointDim x)

/-- The dimension of a point with algebraically independent coordinates is their number. -/
theorem AlgebraicIndependent.pointDim_eq_card [Fintype σ] {x : σ → L}
    (hx : AlgebraicIndependent K x) : pointDim K x = Fintype.card σ := by
  simpa [trdeg_algebraicHull_eq_pointDim] using
    hx.isTranscendenceBasis_algebraicHull.lift_cardinalMk_eq_trdeg.symm

/-- The tower formula over the field of algebraically independent elements. -/
theorem AlgebraicIndependent.trdeg_adjoin_add_card [Fintype σ] {x : σ → L}
    (hx : AlgebraicIndependent K x) :
    Algebra.trdeg (adjoin K (range x)) L + Fintype.card σ = Algebra.trdeg K L := by
  rw [add_comm, ← hx.pointDim_eq_card, ← trdeg_adjoin_eq_pointDim, trdeg_add_eq]

/-- A finite tuple that is algebraic over `K(x)`, for a finite tuple `x`, has at most the dimension
of `x`. -/
theorem pointDim_le_of_isAlgebraic [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (algebraic : ∀ t, IsAlgebraic (adjoin K (range x)) (y t)) : pointDim K y ≤ pointDim K x := by
  have le : adjoin K (range y) ≤ algebraicHull K (range x) :=
    adjoin_le_iff.2 (range_subset_iff.2 fun t ↦ mem_algebraicHull.2 (algebraic t))
  simpa [trdeg_adjoin_eq_pointDim, trdeg_algebraicHull_eq_pointDim] using
    trdeg_le_of_injective _ (inclusion_injective le)

/-- A finite tuple with coordinates in `K(x)`, for a finite tuple `x`, has at most the dimension of
`x`. -/
theorem pointDim_le_of_mem_adjoin [Finite σ] [Finite τ] {x : σ → L} {y : τ → L}
    (mem : ∀ t, y t ∈ adjoin K (range x)) : pointDim K y ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun t ↦ .of_mem (mem t)

/-- Let `c` and `x` be finite tuples. If every coordinate of `c` is a coordinate of `x`, the
dimension of `c` is at most that of `x`. -/
theorem pointDim_mono [Finite σ] [Finite τ] {c : σ → L} {x : τ → L} (h : range c ⊆ range x) :
    pointDim K c ≤ pointDim K x :=
  pointDim_le_of_isAlgebraic fun i ↦ isAlgebraic_adjoin_of_mem K (h (mem_range_self i))

/-- The dimension of a finite tuple `x` is at least the number of members of an algebraically
independent family of its coordinates. -/
theorem AlgebraicIndependent.card_le_pointDim [Finite σ] [Fintype τ] {x : σ → L} {e : τ → σ}
    (free : AlgebraicIndependent K (x ∘ e)) : Fintype.card τ ≤ pointDim K x :=
  free.pointDim_eq_card.ge.trans (pointDim_mono (range_comp_subset_range ..))

/-- Some `pointDim K x` coordinates of a finite tuple `x` are algebraically independent, and all
coordinates are algebraic over the field that these generate. -/
theorem exists_finset_algebraicIndependent_card_eq_pointDim [Finite σ] (x : σ → L) :
    ∃ T : Finset σ, T.card = pointDim K x ∧ AlgebraicIndependent K (fun t : T ↦ x t) ∧
      ∀ s, IsAlgebraic (adjoin K (range fun t : T ↦ x t)) (x s) := by
  obtain ⟨T, independent, algebraic⟩ := exists_algebraicIndependent_restrict K x
  lift T to Finset σ using T.toFinite
  simp only [← isAlgebraic_adjoin_iff] at algebraic
  have same : pointDim K (fun t : T ↦ x t) = pointDim K x :=
    (pointDim_mono (range_comp_subset_range _ x)).antisymm (pointDim_le_of_isAlgebraic algebraic)
  exact ⟨T, by simpa using independent.pointDim_eq_card.symm.trans same, independent, algebraic⟩

/-- In a finitely generated extension of `K`, every set `S` contains finitely many algebraically
independent elements `τ` such that all members of `S` are algebraic over `K(τ)`. -/
theorem Algebra.EssFiniteType.exists_algebraicIndependent_subset
    (fg : EssFiniteType K L) (S : Set L) :
    ∃ (p : ℕ) (τ : Fin p → L), AlgebraicIndependent K τ ∧ range τ ⊆ S ∧
      ∀ a ∈ S, IsAlgebraic (IntermediateField.adjoin K (range τ)) a := by
  -- Take a maximal independent subset `T` of `S`. It is finite; number its members.
  obtain ⟨T, free, algebraic⟩ := exists_algebraicIndependent_restrict K ((↑) : S → L)
  have : Finite T := finite_of_algebraicIndependent free
  let e := (Finite.equivFin T).symm
  refine ⟨_, _, free.comp e e.injective, by simp [range_subset_iff], fun a ha ↦ ?_⟩
  rw [e.surjective.range_comp, IntermediateField.isAlgebraic_adjoin_iff]
  exact algebraic ⟨a, ha⟩

/-- The dimension of a point is at most its number of coordinates. -/
theorem pointDim_le_fintypeCard [Fintype σ] (x : σ → L) : pointDim K x ≤ Fintype.card σ := by
  obtain ⟨T, card_eq, -⟩ := exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
  exact card_eq ▸ T.card_le_univ

/-- The dimension of a finite tuple `x` is at most `a` exactly when any `a + 1` coordinates are
algebraically dependent. -/
theorem pointDim_le_iff_forall_not_algebraicIndependent [Finite σ] {x : σ → L} {a : ℕ} :
    pointDim K x ≤ a ↔ ∀ j : Fin (a + 1) → σ, ¬ AlgebraicIndependent K (x ∘ j) := by
  refine ⟨fun dim_le j independent => ?_, fun dependent => ?_⟩
  · simpa using independent.card_le_pointDim.trans dim_le
  · by_contra! lt_dim
    obtain ⟨T, card_eq, independent, -⟩ :=
      exists_finset_algebraicIndependent_card_eq_pointDim (K := K) x
    obtain ⟨j⟩ : Nonempty (Fin (a + 1) ↪ T) :=
      Function.Embedding.nonempty_of_card_le (by simpa [card_eq] using lt_dim)
    exact dependent (fun i => j i) (independent.comp j j.injective)

/-- **Additivity of the dimension.** For finite tuples `c` and `x`, the dimension of the point
`(c, x)` over `K` is the dimension of `c` over `K` plus the dimension of `x` over `K(c)`. -/
theorem pointDim_sum_elim [Finite σ] [Finite τ] (c : σ → L) (x : τ → L) :
    pointDim K (Sum.elim c x) = pointDim K c + pointDim (adjoin K (range c)) x := by
  rw [pointDim, pointDim, pointDim, ← toNat_add (trdeg_lt_aleph0 ..) (trdeg_lt_aleph0 ..),
    trdeg_add_eq, Sum.elim_range, ← adjoin_adjoin_left]
  rfl
