import Lib.Valuation.Ball
import Lib.Valuation.AbsoluteValue.Real
import Lib.Valuation.IntegralClosure.Domination
import Lib.CommAlg.Generators

/-!
# Discrete and real valuations suffice for valuative criteria

This file shows that conditions on finitely many elements of a field at all valuation rings may be
tested at valuations that are discrete on these elements, hence at *real valuations*, those with
values in `ℝ≥0`.

By Krull's principal ideal theorem a nonunit of a Noetherian domain lies in a prime of height at
most one. By the theorem of Krull and Akizuki (`Subalgebra.isNoetherianRing_of_krullDimLE_one`) a
valuation ring of the field of fractions with this centre is Noetherian, that is, discrete or
trivial. So finitely many conditions `v a ≤ v b` and `v a < v b` that hold at a valuation ring
containing a Noetherian ring `k` also hold at such a ring (`IsOver.exists_isNoetherianRing`), and
domination may be tested at real valuations (`IsValuativelyDominated.of_real_valuation`). This gives
the valuative criterion for the integral closure of an ideal
(`Ideal.mem_integralClosure_of_forall_valuation`), which is used to clear denominators in
`New.WittVanishing.OneDenominator.ReductionToForms`. It is the harder half of Huneke–Swanson 6.8.2,
with real valuations of an overring in place of discrete valuation rings of the field of fractions.

Reference: Huneke, Swanson, Integral Closure of Ideals, Rings, and Modules, 2006, §6.4, §6.8;
Hartshorne, Algebraic Geometry, 1977, Ex. II.4.11; Nagata, Local Rings, 1962, Thm 33.2.
-/

open Pointwise Submodule
open scoped NNReal nonZeroDivisors

section KrullAkizuki

variable {R E : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [Field E] [Algebra R E] [IsFractionRing R E]

open Order in
/-- In a Noetherian domain `R` of dimension at most one let `a ≠ 0`, and let `J 0 < ⋯ < J (n + 1)`
be ideals with `a J (n + 1) ≤ J 0`. Then `n` is less than the length `ord R a` of `R / a`. -/
theorem Ring.lt_ord_of_chain {a : R} (ha : a ∈ R⁰) {J : ℕ → Ideal R} {n : ℕ}
    (chain : ∀ i ≤ n, J i < J (i + 1)) (le : a • J (n + 1) ≤ J 0) :
    n < ord R a := by
  -- The coheight of an ideal `I` is the length of `R / I`. It drops at each step of the chain, is
  -- finite for `I ≠ 0`, and grows by `ord R a` when `I` is multiplied by `a`.
  have steps (i) (hi : i ≤ n + 1) : coheight (J i) + i ≤ coheight (J 0) := by
    induction i with
    | zero => simp
    | succ i ih =>
      grw [← ih (by omega), ← coheight_add_one_le (chain i (by omega))]
      simp [add_assoc, add_comm]
  set I := J (n + 1)
  obtain ⟨s, mem, ne⟩ := I.exists_mem_ne_zero_of_ne_bot (chain n le_rfl).ne_bot
  have finite := calc coheight I
    _ ≤ coheight (Ideal.span {s}) := coheight_anti (by simpa)
    _ < ⊤ := Module.length_quotient.symm.trans_lt (ord_lt_top (by simpa))
  have count := calc coheight I + (n + 1)
    _ ≤ coheight (J 0) := steps _ le_rfl
    _ ≤ coheight (a • I) := coheight_anti le
    _ = coheight I + ord R a := by
      simpa only [ord, Module.length_quotient] using Module.length_eq_add_of_exact _ _
        (I.mulQuot_injective ha) I.quotOfMul_surjective I.exact_mulQuot_quotOfMul
  exact ENat.natCast_add_one_le_iff.1 ((ENat.add_le_add_iff_left finite.ne).1 count)

/-- **Theorem of Krull and Akizuki, in the field of fractions.** Every ring between a Noetherian
domain of dimension at most one and its field of fractions is Noetherian. The classical theorem also
allows a finite extension of the field and bounds the dimension of the ring; this is not proved
here. -/
theorem Subalgebra.isNoetherianRing_of_krullDimLE_one (A : Subalgebra R E) :
    IsNoetherianRing A := by
  -- Otherwise there are ideals `I 0 < I 1 < ⋯`. Take `x i` in `I (i + 1)` but not in `I i`.
  -- Finitely many of the `x i` have a common denominator.
  refine isNoetherian_iff.2 <| wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨I, chain⟩ ↦ ?_⟩
  choose x mem notMem using fun i ↦ IsConcreteLE.exists_of_lt (chain i)
  have denominator (r) : ∃ s : R⁰, ∀ i ≤ r, ∃ u, algebraMap R A u = (s : R) • x i := by
    simpa [Subtype.ext_iff] using! IsLocalization.exist_integer_multiples R⁰ (.Iic r) (x · : ℕ → E)
  -- The numerator `a ≠ 0` of `x 0` lies in `I 1`. Let `R / a` have length `r`, and let `s` be a
  -- common denominator for `i ≤ r + 1`.
  obtain ⟨b, numerator⟩ := denominator 0
  obtain ⟨a, a_eq⟩ := numerator 0 le_rfl
  have a_mem : algebraMap R A a ∈ I 1 := a_eq ▸ smul_of_tower_mem _ _ (mem 0)
  have x_ne : x 0 ≠ 0 := fun zero ↦ notMem 0 (by simp [zero])
  have ha : a ∈ R⁰ := by simpa [← a_eq] using smul_ne_zero (nonZeroDivisors.coe_ne_zero b) x_ne
  obtain ⟨r, r_eq⟩ := ENat.ne_top_iff_exists.1 (Ring.ord_ne_top ha)
  obtain ⟨s, integral⟩ := denominator (r + 1)
  -- The ideals `J i = R ∩ s I (i + 1)` then form a chain that is too long.
  let J (i) : Ideal R := Ideal.under R ((s : R) • I (i + 1))
  have mem_iff {u i} : u ∈ J i ↔ ∃ z ∈ I (i + 1), (s : R) • z = algebraMap R A u := .rfl
  have strict (i) (le : i ≤ r) : J i < J (i + 1) := by
    obtain ⟨u, eq⟩ := integral (i + 1) (by omega)
    exact IsConcreteLE.lt_iff_le_and_exists.2
      ⟨Ideal.comap_mono (smul_mono_right _ (chain _).le), u, by simp [mem_iff, eq, mem, notMem]⟩
  have below : a • J (r + 1) ≤ J 0 := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨z, -, eq⟩ := mem_iff.1 hu
    exact mem_iff.2 ⟨_, Ideal.mul_mem_right z _ a_mem, by simp [← eq]⟩
  exact (Ring.lt_ord_of_chain ha strict below).ne r_eq

end KrullAkizuki

open FunctionField in
/-- Let `t` be a nonunit of a Noetherian subalgebra `R` of a field. There are a subfield `E` and a
valuation ring `W`, both containing `R`, such that `W ∩ E` is Noetherian and `t` has value less than
one. -/
theorem Subalgebra.exists_isNoetherianRing_of_not_isUnit {k K : Type*} [CommRing k] [Field K]
    [Algebra k K] (R : Subalgebra k K) [IsNoetherianRing R] {t : R} (nonunit : ¬IsUnit t) :
    ∃ (E : Subfield K) (W : ValuationSubring K), IsNoetherianRing (W.comap E.subtype) ∧
      (∀ r ∈ R, r ∈ E ∧ r ∈ W) ∧ W.valuation t < 1 := by
  -- A minimal prime over `t` is the centre of some `W`. By Krull's principal ideal theorem the
  -- local ring `A` of `R` at `W` has dimension at most one.
  obtain ⟨𝔭, h𝔭⟩ := Ideal.nonempty_minimalPrimes (Ideal.span_singleton_ne_top nonunit)
  have := h𝔭.isPrime
  obtain ⟨W, hW, rfl⟩ := exists_eq_centre 𝔭
  have t_mem : t ∈ centre R W hW := h𝔭.1.2 (Ideal.mem_span_singleton_self t)
  let A := localAt R W
  have := IsLocalization.isNoetherianRing (centre R W hW).primeCompl A inferInstance
  have : Ring.KrullDimLE 1 A := Ring.krullDimLE_iff.2 <| by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (centre R W hW) A]
    exact mod_cast Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ h𝔭
  -- Let `E` be the field of fractions of `A`.
  let E := Subfield.closure (A.toSubring : Set K)
  have A_le : A.toSubring ≤ E.toSubring := Subfield.subset_closure
  let : Algebra A E := (Subring.inclusion A_le).toAlgebra
  have : FaithfulSMul A E :=
    (faithfulSMul_iff_algebraMap_injective ..).2 (Subring.inclusion_injective A_le)
  have : IsFractionRing A E := .of_field _ _ fun z ↦ by
    obtain ⟨x, hx, y, hy, eq⟩ := Subfield.mem_closure_iff.1 z.2
    rw [Subring.closure_eq] at hx hy
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩, Subtype.ext eq.symm⟩
  -- The ring `W ∩ E` lies between `A` and its field of fractions, so Krull–Akizuki applies.
  have above : (W.comap E.subtype).IsOver A := fun a ↦ (dominates_localAt hW).subset a.2
  have noetherian : IsNoetherianRing (W.comap E.subtype) :=
    above.toSubalgebra.isNoetherianRing_of_krullDimLE_one
  exact ⟨E, W, noetherian, fun r hr ↦ ⟨A_le (le_localAt R W hr), hW hr⟩, (mem_centre hW).1 t_mem⟩

/-- **Discrete valuations suffice.** Let `O` be a valuation ring over a Noetherian ring `k` and `T`
a finite set. There are a valuation ring `W` over `k` that orders the values of `T` as `O` does, and
a subfield `E` that contains `k` and `T`, such that `W ∩ E` is Noetherian (so discrete or all of
`E`; `W` itself need not be discrete). -/
theorem ValuationSubring.IsOver.exists_isNoetherianRing {k K : Type*} [CommRing k]
    [IsNoetherianRing k] [Field K] [Algebra k K] {O : ValuationSubring K} (hO : O.IsOver k)
    {T : Set K} (finite : T.Finite) :
    ∃ (E : Subfield K) (W : ValuationSubring K), IsNoetherianRing (W.comap E.subtype) ∧
      (∀ c, algebraMap k K c ∈ E ∧ algebraMap k K c ∈ W) ∧ T ⊆ E ∧
      ∀ a ∈ T, ∀ b ∈ T, W.valuation a ≤ W.valuation b ↔ O.valuation a ≤ O.valuation b := by
  -- Let `S` consist of `0`, `1`, the members of `T` and their quotients. Let `R` be generated by
  -- those quotients of members of `S` that lie in `O`.
  let S := {0, 1} ∪ T ∪ T / T
  have finite_S : S.Finite := ((Set.toFinite _).union finite).union (finite.div finite)
  have one : 1 ∈ S := by simp [S]
  have subset : T ⊆ S := fun a ha ↦ .inl (.inr ha)
  let R := Algebra.adjoin k (S / S ∩ O)
  have : IsNoetherianRing R := isNoetherianRing_of_fg <|
    Subalgebra.fg_def.2 ⟨_, (finite_S.div finite_S).inter_of_left _, rfl⟩
  have R_le : R ≤ hO.toSubalgebra := Algebra.adjoin_le Set.inter_subset_right
  have quotient {x y} (hx : x ∈ S) (hy : y ∈ S) (le : O.valuation x ≤ O.valuation y) : x / y ∈ R :=
    Algebra.subset_adjoin ⟨Set.div_mem_div hx hy, O.div_mem_of_valuation_le le⟩
  -- The largest member `δ` of `S` of value less than one is a nonunit of `R`. Take `W ⊇ R` at which
  -- its value is still less than one.
  obtain ⟨δ, ⟨hδ, small⟩, largest⟩ :=
    Set.exists_max_image {x ∈ S | O.valuation x < 1} O.valuation (finite_S.sep _) ⟨0, by simp [S]⟩
  have δ_mem : δ ∈ R := by simpa using quotient hδ one (by simpa using small.le)
  have nonunit : ¬IsUnit (⟨δ, δ_mem⟩ : R) := fun unit ↦
    small.ne ((isUnitIn_iff_isUnit.2 unit).valuation_eq_one R_le)
  obtain ⟨E, W, noetherian, contains, lt_one⟩ := R.exists_isNoetherianRing_of_not_isUnit nonunit
  -- Then `W` keeps the inequalities `≤` on `S`, and so the inequalities `<` on `T`.
  have keeps_le {x y} (hx : x ∈ S) (hy : y ∈ S) (le : O.valuation x ≤ O.valuation y) :
      W.valuation x ≤ W.valuation y := by
    obtain rfl | ne := eq_or_ne y 0
    · simpa using le
    · exact (W.valuation_le_iff_div_mem ne).2 (contains _ (quotient hx hy le)).2
  have keeps_lt {a b} (ha : a ∈ T) (hb : b ∈ T) (lt : O.valuation a < O.valuation b) :
      W.valuation a < W.valuation b := by
    have ne : b ≠ 0 := by simpa using lt.ne_zero
    have mem : a / b ∈ S := .inr (Set.div_mem_div ha hb)
    have le : W.valuation (a / b) ≤ W.valuation δ :=
      keeps_le mem hδ (largest _ ⟨mem, by simpa [div_lt_one₀, zero_lt_iff, ne]⟩)
    simpa [div_lt_one₀, zero_lt_iff, ne] using le.trans_lt lt_one
  refine ⟨E, W, noetherian, fun c ↦ contains _ (R.algebraMap_mem c), fun a ha ↦ ?_,
    fun a ha b hb ↦ ⟨le_imp_le_of_lt_imp_lt (keeps_lt hb ha), keeps_le (subset ha) (subset hb)⟩⟩
  -- One of `a / 1` and `1 / a` lies in `R`.
  obtain le | le := le_total (O.valuation a) (O.valuation 1)
  · simpa using (contains _ (quotient (subset ha) one le)).1
  · simpa using (contains _ (quotient one (subset ha) le)).1

/-- A Noetherian valuation ring has archimedean values. -/
instance {K : Type*} [Field K] {O : ValuationSubring K} [IsNoetherianRing O] :
    MulArchimedean O.ValueGroup := by
  -- If the powers of `y` were all smaller than `x`, they would lie in the module `O x`. So one of
  -- them would be largest, although `y` has value greater than one.
  refine ⟨O.valuation_surjective.forall₂.2 fun x y large ↦ ?_⟩
  by_contra! small
  have mem (n : ℕ) : y ^ n ∈ O ∙ x :=
    mem_span_singleton.2 ((O.valuation_le_iff _ _).1 (by simpa using (small n).le))
  obtain ⟨n, largest⟩ :=
    O.valuation.exists_forall_le_of_fg (fg_span_singleton x) O.valuation_le_one mem
  exact (largest (n + 1)).not_gt (by simpa using pow_lt_pow_right₀ large n.lt_succ_self)

/-- **Real valuations suffice.** Let `k` be Noetherian and `b` a finite family. If each real
valuation that is at most one on `k` satisfies `v a ≤ v (b j)` for some `j`, then `a` is valuatively
dominated by `b`: the same is true at every valuation ring over `k`. -/
theorem IsValuativelyDominated.of_real_valuation {k K ι : Type*} [CommRing k]
    [IsNoetherianRing k] [Field K] [Algebra k K] [Finite ι] {a : K} {b : ι → K}
    (h : ∀ v : Valuation K ℝ≥0, (∀ c, v (algebraMap k K c) ≤ 1) → ∃ j, v a ≤ v (b j)) :
    IsValuativelyDominated k a b := by
  -- Replace `O` by a ring `W` that is Noetherian on `E`. There its values are archimedean, so it
  -- belongs to a real valuation. Extend this to `K`.
  intro O hO
  let T := insert a (Set.range b)
  obtain ⟨E, W, noetherian, constants, subset, same⟩ := hO.exists_isNoetherianRing T.toFinite
  obtain ⟨u, equiv⟩ := (W.comap E.subtype).valuation.exists_isEquiv_real
  obtain ⟨v, rfl⟩ := FunctionField.exists_valuation_comap_eq K u
  have le_iff {x y} (hx : x ∈ E) (hy : y ∈ E) : v x ≤ v y ↔ W.valuation x ≤ W.valuation y :=
    equiv.trans (W.isEquiv_valuation_comap _) ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨j, le⟩ := h v fun c ↦ by simpa [constants c] using le_iff (constants c).1 E.one_mem
  have ⟨ha, hb⟩ : a ∈ T ∧ b j ∈ T := by simp [T]
  exact ⟨j, by rwa [le_iff (subset ha) (subset hb), same _ ha _ hb] at le⟩

/-- **Valuative criterion for the integral closure of an ideal**, the implication from valuations to
a reduction. Let `J` be an ideal of a Noetherian subring `R` of a domain `S`. If at each real
valuation of `S` that is at most one on `R` some member of `J` is at least as large as `a`, then `a`
lies in the integral closure of `J`. -/
theorem Ideal.mem_integralClosure_of_forall_valuation {R : Type*} (S : Type*) [CommRing R]
    [IsNoetherianRing R] [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S] {J : Ideal R}
    {a : R} (bound : ∀ v : Valuation S ℝ≥0, (∀ c, v (algebraMap R S c) ≤ 1) →
      ∃ b ∈ J, v (algebraMap R S a) ≤ v (algebraMap R S b)) : a ∈ J.integralClosure := by
  -- In the field of fractions of `S` the generators `t` of `J` dominate `a`, as the largest of them
  -- bounds `J`.
  let φ := Algebra.ofId R (FractionRing S)
  obtain ⟨n, t, rfl⟩ : ∃ (n : ℕ) (t : Fin (n + 1) → R), span (Set.range t) = J := by
    obtain ⟨n, t, rfl⟩ := fg_iff_exists_fin_generating_family.1 J.fg_of_isNoetherianRing
    exact ⟨n, Fin.cons 0 t, by simp⟩
  have dominated : IsValuativelyDominated R (φ a) (φ ∘ t) := by
    refine .of_real_valuation fun v integral ↦ ?_
    obtain ⟨b, hb, le : v (φ a) ≤ v (φ b)⟩ := bound (v.comap (algebraMap S _)) integral
    obtain ⟨l, largest⟩ := Finite.exists_max fun l ↦ v (φ (t l))
    refine ⟨l, le.trans ?_⟩
    exact (v.comap φ.toRingHom).le_of_mem_span hb integral (Set.forall_mem_range.2 largest)
  -- So `J` is a reduction of `(a) + J`: first for the images in the field, then in `R`, as `φ` is
  -- injective.
  set J := span (Set.range t)
  let image := Submodule.map φ.toLinearMap
  obtain ⟨_, criterion⟩ := dominated.exists_isReduction
  obtain ⟨-, N, eq⟩ : (image J).IsReduction ((R ∙ φ a) ⊔ image J) :=
    criterion _ fun l _ ↦ ⟨_, subset_span ⟨l, rfl⟩, rfl⟩
  have reduction : J.IsReduction (span {a} ⊔ J) :=
    ⟨le_sup_right, N, map_injective_of_injective (f := φ.toLinearMap)
      (FaithfulSMul.algebraMap_injective ..) <| by
        simpa [Submodule.map_pow, Submodule.map_mul, span, Submodule.map_span] using eq⟩
  exact le_integralClosure_of_isReduction reduction (mem_sup_left (mem_span_singleton_self a))
