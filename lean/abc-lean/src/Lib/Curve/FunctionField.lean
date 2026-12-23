import Lib.CommAlg.Etale.Trdeg
import Lib.Curve.Defs
import Lib.Field.Transcendence.Basis

/-!
# Function fields and separating elements

This file gives criteria for a field extension `K/k` to be a function field of one variable, and for
an element to be separating. An element `t` is separating if it is transcendental over `k` and
`K/k(t)` is finite and separable (`IsSeparating`); `K/k` is a function field if it has such an
element (`IsFunctionField`).

A function field is finitely generated of transcendence degree one (`IsFunctionField.trdeg_eq`), so
it is finite over `k(f)` for every transcendental `f` (`finiteDimensional_adjoin`). Such an `f` is
separating if it is tame (`IsTame`), that is, if `[K : k(f)]!` is nonzero in `k`, as always in
characteristic zero (`isSeparating_of_tame`). Conversely, over a perfect field every finitely
generated extension of transcendence degree one is a function field
(`IsFunctionField.of_trdeg_eq_one`), because it has a separating transcendence basis. The theory of
places in `Lib.Curve.Place` starts from here.
-/

open IntermediateField Module

namespace Curve

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-! ### Transcendence degree one -/

/-- An algebraic extension of `k(x)`, `x` transcendental, has transcendence degree one. -/
theorem trdeg_eq_one_of_isAlgebraic_adjoin {x : K} (hx : Transcendental k x)
    [Algebra.IsAlgebraic k⟮x⟯ K] : Algebra.trdeg k K = 1 := by
  have basis : IsTranscendenceBasis k fun _ : Unit ↦ x := by
    rwa [(algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_iff_isAlgebraic,
      Set.range_const, ← isAlgebraic_adjoin_iff_top]
  simpa using basis.lift_cardinalMk_eq_trdeg.symm

/-- In transcendence degree one, each transcendental element is a transcendence basis. -/
theorem _root_.Transcendental.isTranscendenceBasis (σ : Type*) [Unique σ] {x : K}
    (hx : Transcendental k x) (trdeg : Algebra.trdeg k K = 1) :
    IsTranscendenceBasis k fun _ : σ ↦ x :=
  (algebraicIndependent_unique_type_iff.2 hx).isTranscendenceBasis_of_lift_trdeg_le_of_finite
    (by simp [trdeg])

theorem IsSeparating.isTranscendenceBasis {t : K} (ht : IsSeparating k t) :
    IsTranscendenceBasis k fun _ : Unit ↦ t :=
  have := ht.finite
  ht.transcendental.isTranscendenceBasis Unit (trdeg_eq_one_of_isAlgebraic_adjoin ht.transcendental)

variable (k K) in
/-- A function field has transcendence degree one. -/
theorem IsFunctionField.trdeg_eq [IsFunctionField k K] : Algebra.trdeg k K = 1 :=
  have ⟨_, transcendental, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  trdeg_eq_one_of_isAlgebraic_adjoin transcendental

/-- A function field is finitely generated. -/
instance IsFunctionField.essFiniteType (k K : Type*) [Field k] [Field K] [Algebra k K]
    [IsFunctionField k K] : Algebra.EssFiniteType k K :=
  have ⟨t, _, _, _⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  .comp k k⟮t⟯ K

/-- A function field is finite over `k(f)` for every transcendental `f`. -/
theorem finiteDimensional_adjoin [IsFunctionField k K] {f : K} (hf : Transcendental k f) :
    FiniteDimensional k⟮f⟯ K :=
  have basis := hf.isTranscendenceBasis Unit (IsFunctionField.trdeg_eq k K)
  Set.range_const (ι := Unit) ▸ basis.finiteDimensional_adjoin

/-- A finitely generated field of transcendence degree one over a perfect field is a function
field. -/
theorem IsFunctionField.of_trdeg_eq_one [PerfectField k] [Algebra.EssFiniteType k K]
    (trdeg : Algebra.trdeg k K = 1) : IsFunctionField k K := by
  -- There is a separating transcendence basis, and it has one element.
  obtain ⟨s, basis, separable⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k K
  obtain ⟨t, rfl⟩ : ∃ t, s = {t} := by
    rw [← Finset.card_eq_one]
    simpa [trdeg] using basis.cardinalMk_eq_trdeg
  rw [Finset.coe_singleton] at separable
  have fg_adjoin : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k k⟮t⟯ K
  exact ⟨t,
    { transcendental := basis.1.transcendental ⟨t, Finset.mem_singleton_self t⟩
      finite := Algebra.finite_of_essFiniteType_of_isAlgebraic
      separable := separable }⟩

/-- Over a perfect field `k`, a finite extension of `k(x)` with `x` transcendental is a function
field: it has a separating element, which need not be `x`. -/
theorem IsFunctionField.of_finiteDimensional [PerfectField k] {x : K} (hx : Transcendental k x)
    [FiniteDimensional k⟮x⟯ K] : IsFunctionField k K :=
  have : Algebra.EssFiniteType k K := .comp k k⟮x⟯ K
  .of_trdeg_eq_one (trdeg_eq_one_of_isAlgebraic_adjoin hx)

/-! ### Separating elements -/

variable (k) in
/-- A function `x` is *tame* if `[K : k(x)]!` is nonzero in `k`, that is, if the characteristic is
zero or exceeds the degree of `x`. Then all ramification indices of `x` are nonzero in `k`. If `K`
is infinite over `k(x)`, as for a constant `x`, the degree reads `0` and `x` counts as tame. -/
abbrev IsTame (x : K) : Prop := NeZero ((finrank k⟮x⟯ K).factorial : k)

/-- Factorials are nonzero in characteristic zero, so every function is tame there. -/
instance [CharZero k] (n : ℕ) : NeZero (n.factorial : k) := ⟨mod_cast n.factorial_ne_zero⟩

/-- The nonzero integers up to the degree of a tame function in size are nonzero in `k`. -/
theorem IsTame.intCast_ne_zero {x : K} [IsTame k x] {e : ℤ} (ne : e ≠ 0)
    (le : |e| ≤ finrank k⟮x⟯ K) : (e : k) ≠ 0 :=
  have dvd : e ∣ (finrank k⟮x⟯ K).factorial :=
    Int.natAbs_dvd.1 (mod_cast Nat.dvd_factorial (by omega) (by grind))
  ne_zero_of_dvd_ne_zero (mod_cast NeZero.ne _) (Int.cast_dvd_cast _ _ dvd)

/-- The degree of a tame transcendental element is nonzero in `k`. -/
theorem IsTame.cast_finrank_ne_zero [IsFunctionField k K] {x : K} [IsTame k x]
    (hx : Transcendental k x) : (finrank k⟮x⟯ K : k) ≠ 0 :=
  have := finiteDimensional_adjoin hx
  ne_zero_of_dvd_ne_zero (NeZero.ne _) (Nat.cast_dvd_cast (Nat.dvd_factorial finrank_pos le_rfl))

/-- A tame transcendental element is separating. -/
theorem isSeparating_of_tame [IsFunctionField k K] {f : K} [IsTame k f]
    (hf : Transcendental k f) : IsSeparating k f := by
  -- The trace of an inseparable extension is zero, but the trace of `1` is the degree.
  have := finiteDimensional_adjoin hf
  refine ⟨hf, this, by_contra fun inseparable ↦ ?_⟩
  have trace : algebraMap k k⟮f⟯ (finrank k⟮f⟯ K) = 0 := by
    simpa [Algebra.trace_eq_zero_of_not_isSeparable inseparable] using
      (Algebra.trace_algebraMap (S := K) (1 : k⟮f⟯)).symm
  exact IsTame.cast_finrank_ne_zero hf ((map_eq_zero _).1 trace)

theorem IsSeparating.inv {t : K} (ht : IsSeparating k t) : IsSeparating k t⁻¹ where
  transcendental := IsAlgebraic.inv_iff.not.mpr ht.transcendental
  finite := adjoin_simple_inv (k := k) t ▸ ht.finite
  separable := adjoin_simple_inv (k := k) t ▸ ht.separable

/-- Each valuation ring of a function field contains a separating element. -/
theorem IsFunctionField.exists_isSeparating_mem (k : Type*) [Field k] [Algebra k K]
    [IsFunctionField k K] (V : ValuationSubring K) : ∃ t ∈ V, IsSeparating k t := by
  obtain ⟨t, ht⟩ := IsFunctionField.exists_isSeparating (k := k) (K := K)
  obtain mem | inv_mem := V.mem_or_inv_mem t
  · exact ⟨t, mem, ht⟩
  · exact ⟨t⁻¹, inv_mem, ht.inv⟩

/-- If `K = k(t)` with `t` transcendental, then `t` is a separating element. -/
theorem IsSeparating.of_adjoin_eq_top {t : K} (ht : Transcendental k t) (top : k⟮t⟯ = ⊤) :
    IsSeparating k t where
  transcendental := ht
  finite := Module.finite_of_finrank_eq_succ (finrank_eq_one_iff_eq_top.2 top)
  separable := ⟨fun x ↦ isSeparable_algebraMap (⟨x, top.ge trivial⟩ : k⟮t⟯)⟩

variable (k) in
theorem isSeparating_X : IsSeparating k (RatFunc.X : RatFunc k) :=
  .of_adjoin_eq_top RatFunc.transcendental_X RatFunc.adjoin_X

instance : IsFunctionField k (RatFunc k) := ⟨_, isSeparating_X k⟩

end Curve
