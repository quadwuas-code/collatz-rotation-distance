import Lib.CommAlg.Affine.IsolatedPoint
import Lib.Field.PointSpecialization
import Lib.Polynomial.Divisibility.Relations

/-!
# Generic points and iterated hypersurface sections

This file treats the irreducible components of a system of equations. Over a field, a variety is
described by a generic point, that is, a point whose ideal is the prime ideal of the variety. By
Krull's principal ideal theorem (`krull_principal_ideal`) an equation lowers the dimension by at
most one. So a component of codimension `c` is reached by cutting with `c` of its equations, one
after the other (`exists_mem_zeroLocus_iteratedSection`). This is used in elimination theory, from
`Lib.Elimination.Variety.Perron` on.

Reference: Krull, Primidealketten in allgemeinen Ringbereichen, 1928; Matsumura, Commutative Ring
Theory, 1986.
-/

open MvPolynomial Set

/-! ### Generic points -/

universe u v

variable {k : Type u} {ι : Type v} {L : Type*} [Field k] [Field L] [Algebra k L]

open IntermediateField in
/-- A prime ideal of `k[X]` is the ideal of a point (a generic point) whose coordinates generate a
field. -/
theorem Ideal.exists_ker_aeval_eq (q : Ideal (MvPolynomial ι k)) [q.IsPrime] :
    ∃ (K : Type (max u v)) (_ : Field K) (_ : Algebra k K) (w : ι → K),
      adjoin k (range w) = ⊤ ∧ RingHom.ker (aeval w) = q := by
  -- Take the images of the variables under the map `π` to the residue field, whose kernel is `q`.
  let π := IsScalarTower.toAlgHom k (MvPolynomial ι k) q.ResidueField
  let K := adjoin k (range (π ∘ X))
  have ker_eq : RingHom.ker (aeval (π ∘ X)) = q := aeval_unique π ▸ q.ker_algebraMap_residueField
  exact ⟨K, _, _, _, adjoin_range_coord_eq_top k (π ∘ X),
    (ker_aeval_comp _ K.val K.val.injective).symm.trans ker_eq⟩

/-- Let `t` be a point with algebraically independent coordinates in an algebraically closed field
`L`. Every prime ideal `J` of `k[X]` is the ideal of a point `z` over `L` (a generic point of `J`)
that agrees with `t` in some coordinates `T` and has dimension at most their number. -/
theorem AlgebraicIndependent.exists_ker_aeval_eq [Finite ι] [IsAlgClosed L] {t : ι → L}
    (ht : AlgebraicIndependent k t) (J : Ideal (MvPolynomial ι k)) [J.IsPrime] :
    ∃ z : ι → L, RingHom.ker (aeval z) = J ∧
      ∃ T : Finset ι, EqOn z t T ∧ pointDim k z ≤ T.card := by
  -- Embed the field of a generic point `w` in `L`, so that a transcendence basis `T` among the
  -- coordinates goes to `t`.
  obtain ⟨K, _, _, w, top, rfl⟩ := J.exists_ker_aeval_eq
  have := Algebra.isAlgebraic_adjoin_of_adjoin_eq_top top
  obtain ⟨T, basis⟩ := exists_isTranscendenceBasis_restrict k w
  lift T to Finset ι using T.toFinite
  obtain ⟨φ, hφ⟩ := basis.exists_algHom_comp_eq (ht.comp ((↑) : T → ι) Subtype.val_injective)
  have dim : pointDim k w ≤ T.card := by
    grw [pointDim_le_of_isAlgebraic (basis.isAlgebraic_field.1 <| w ·), pointDim_le_fintypeCard]
    simp
  exact ⟨φ ∘ w, ker_aeval_comp w φ φ.injective, T, Subtype.forall.1 (congrFun hφ),
    (SpecializesOver.algHom_comp w φ).pointDim_le.trans dim⟩

/-- Every zero `y` of an ideal `I` is a specialization of a generic point `w` of a component of the
zero set, that is, of a point whose ideal is a minimal prime over `I`. The point `w` is found in the
algebraic closure of the field of rational functions. -/
theorem MvPolynomial.exists_ker_mem_minimalPrimes [Finite ι] {I : Ideal (MvPolynomial ι k)}
    {y : ι → L} (zero : I ≤ RingHom.ker (aeval y)) :
    ∃ w : ι → AlgebraicClosure (FractionRing (MvPolynomial ι k)),
      RingHom.ker (aeval w) ∈ I.minimalPrimes ∧ SpecializesOver k w y := by
  have := RingHom.ker_isPrime (aeval (R := k) y)
  obtain ⟨q, minimal, le : q ≤ RingHom.ker (aeval y)⟩ := Ideal.exists_minimalPrimes_le zero
  have := minimal.isPrime
  obtain ⟨w, rfl, -⟩ := (algebraicIndependent_X_algebraicClosure ι k).exists_ker_aeval_eq q
  exact ⟨w, minimal, le⟩

/-! ### Krull's theorem -/

variable [Fintype ι] {Ω : Type*} [Field Ω] [Algebra k Ω] {w : ι → Ω} {u : ι → L}
  {f : MvPolynomial ι k}

/-- **Krull's principal ideal theorem**, in its form for dimensions of affine varieties.
Intersect the variety with the generic point `w` with the
zero set of `f`, and let `u` be a generic point of a component of the intersection. Then the
transcendence degree drops by at most one from `w` to `u`. -/
theorem krull_principal_ideal
    (minimal : RingHom.ker (aeval u) ∈ (RingHom.ker (aeval w) ⊔ .span {f}).minimalPrimes) :
    pointDim k w ≤ pointDim k u + 1 := by
  -- Let the coordinates `T` of `u` be a transcendence basis, and let the values at `w` of `f` and
  -- these coordinates generate the field `E`.
  obtain ⟨T, card_eq, -, algebraic⟩ :=
    exists_finset_algebraicIndependent_card_eq_pointDim (K := k) u
  simp only [IntermediateField.isAlgebraic_adjoin_iff] at algebraic
  let φ := aeval (R := k) w
  let g (o : Option T) := o.elim f (X ·)
  let E := IntermediateField.adjoin k (range (φ ∘ g))
  let B := E.toSubalgebra.comap φ
  have mem (o) : g o ∈ B := IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩
  -- The point `u` is isolated in its fibre under the map `g`, so Zariski's main theorem applies.
  have special : RingHom.ker φ ≤ RingHom.ker (aeval u) := le_sup_left.trans minimal.le
  have equations : ↑(RingHom.ker φ) ∪ {f} ⊆ (B : Set _) :=
    union_subset (fun P (root : φ P = 0) ↦ by simp [B, root]) (singleton_subset_iff.2 (mem none))
  rw [← (RingHom.ker (aeval w)).span_eq, ← Ideal.span_union] at minimal
  have values : Algebra.adjoin k (range fun i : T ↦ u i) ≤ B.map (aeval u) :=
    Algebra.adjoin_le (forall_mem_range.2 fun i ↦ ⟨_, mem i, aeval_X ..⟩)
  -- Hence `w` is algebraic over `E`.
  have over_E (i) : IsAlgebraic E (w i) := by
    obtain ⟨r, notMem, integral : IsIntegral B r, cleared : IsIntegral B (r * X i)⟩ :=
      Ideal.exists_isIntegral_mul_of_mem_minimalPrimes (finite_range X) adjoin_range_X B minimal
        equations (χ := (aeval u).toRingHom) rfl
        (by simpa using! (algebraic · |>.tower_top_of_subalgebra_le values)) _
    have ne : φ r ≠ 0 := mt (@special r) notMem
    have product : IsIntegral E (φ r * w i) := by simpa [φ] using! cleared.map_of_comap
    exact .of_mul (by simpa) integral.map_of_comap.isAlgebraic product.isAlgebraic
  calc pointDim k w ≤ Fintype.card (Option T) :=
        (pointDim_le_of_isAlgebraic over_E).trans (pointDim_le_fintypeCard _)
    _ = pointDim k u + 1 := by simp [card_eq]

/-! ### Iterated hypersurface sections -/

variable {A : Type*} [CommRing A] in
/-- The ideal of the **iterated hypersurface section** with the equations `l`, the last equation
first. Start from the whole space. To cut the zero set of `J` with an equation `f`, remove the
components on which `f` vanishes and intersect the rest with `f = 0`. This is the zero set of
`(J : f ^ ∞) + (f)`, where `(J : f ^ ∞)` consists of all `a` such that some `a f ^ n` lies in
`J`. -/
def Ideal.iteratedSection : List A → Ideal A
  | [] => ⊥
  | f :: l => (⨆ n : ℕ, (iteratedSection l).colon {f ^ n}) ⊔ span {f}

/-- **A component lies on an iterated section by its equations.** Let `u` be the generic point of a
component of the zero set of `F` in affine `n`-space. If it has dimension at most `n - c`, it lies
on an iterated section by `c` members of `F`. -/
theorem MvPolynomial.exists_mem_zeroLocus_iteratedSection {F : Set (MvPolynomial ι k)}
    (minimal : RingHom.ker (aeval u) ∈ (Ideal.span F).minimalPrimes) {c : ℕ}
    (le : pointDim k u + c ≤ Fintype.card ι) :
    ∃ l : List F, l.length = c ∧ u ∈ zeroLocus L (.iteratedSection (l.map Subtype.val)) := by
  -- Descend from affine space through varieties that contain the component. After `c` steps the
  -- generic point `z` has dimension at least `n - c`.
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ι k))
  suffices ∃ l : List F, l.length = c ∧ ∃ z : ι → Ω, SpecializesOver k z u ∧
      Fintype.card ι ≤ pointDim k z + c ∧
        .iteratedSection (l.map Subtype.val) ≤ RingHom.ker (aeval (R := k) z) from
    this.imp fun l ⟨length, z, above, _, cut⟩ ↦ ⟨length, fun _ mem ↦ above _ (cut mem)⟩
  induction c with
  | zero =>
    have free := algebraicIndependent_X_algebraicClosure ι k
    exact ⟨[], rfl, _, free.specializesOver u, free.pointDim_eq_card.ge, bot_le⟩
  | succ c ih =>
  obtain ⟨l, rfl, z, above, dim, cut⟩ := ih (by omega)
  have prime := RingHom.ker_isPrime (aeval (R := k) z)
  -- The variety is larger than the component, so some `f ∈ F` is not zero on it. Cut with it.
  obtain ⟨f, hf, ne⟩ : ∃ f ∈ F, aeval z f ≠ 0 := by
    by_contra! solves
    have back : SpecializesOver k u z :=
      minimal.2 ⟨prime, Ideal.span_le.2 solves⟩ above
    have smaller : pointDim k z ≤ pointDim k u := back.pointDim_le
    omega
  -- Its ideal is a prime without `f`, so it remains when the components inside `f = 0` are removed.
  let J := Ideal.iteratedSection (l.map Subtype.val)
  have remains (n : ℕ) : J.colon {f ^ n} ≤ RingHom.ker (aeval z) := fun a mem ↦
    have product : a * f ^ n ∈ J := Submodule.mem_colon_singleton.1 mem
    (prime.mem_or_mem (cut product)).resolve_right (mt (prime.mem_of_pow_mem n) ne)
  -- A component through `u` of the section has codimension at most one, by Krull's theorem.
  have zero : RingHom.ker (aeval z) ⊔ .span {f} ≤ RingHom.ker (aeval u) :=
    sup_le above (minimal.le.trans' (Ideal.span_mono (by simpa)))
  obtain ⟨v, component, from_v⟩ := exists_ker_mem_minimalPrimes zero
  have drop : pointDim k z ≤ pointDim k v + 1 := krull_principal_ideal component
  exact ⟨⟨f, hf⟩ :: l, rfl, v, from_v, by omega,
    (sup_le_sup_right (iSup_le remains) _).trans component.le⟩
