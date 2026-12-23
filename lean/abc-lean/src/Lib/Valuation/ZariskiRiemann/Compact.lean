import Lib.CommAlg.SubringNhds
import Lib.Valuation.Basic

/-!
# Compactness of the space of valuation rings

This file proves that the Zariski–Riemann space, the set of all valuation rings `O` of a field `K`,
is compact in the patch (or constructible) topology. This is the topology in which the conditions
`a ∈ O` and `a ∉ O` are open for each `a ∈ K`. The space is compact because an ultrafilter of
valuation rings converges to the ring of the elements that lie in almost all of them.

The usual consequence is that, if each valuation ring in a closed set contains one of the finite
sets `A i`, then finitely many `A i` suffice
(`ValuationSubring.exists_finite_subcover_of_forall_subset`). It turns statements about one
valuation ring at a time into uniform ones, for example in
`Lib.Valuation.ZariskiRiemann.UniformBounds` and `Lib.GeometricField.PlaceSum`.

Reference: Zariski 1944; Zariski, Samuel, Commutative Algebra II, 1960; for ultrafilter limits and
the constructible topology, Finocchiaro, Fontana, Loper, Trans. AMS 2013.
-/

open Filter Topology

namespace ValuationSubring

variable {K ι : Type*} [Field K] {O : ValuationSubring K}

/-- For `b ≠ 0`, the absolute value of `a` at `O` is at most that of `b` if and only if
`a / b ∈ O`. -/
theorem valuation_le_iff_div_mem (O : ValuationSubring K) {a b : K} (hb : b ≠ 0) :
    O.valuation a ≤ O.valuation b ↔ a / b ∈ O := by
  rw [← valuation_le_one_iff, map_div₀, div_le_one₀ (O.valuation.pos_iff.mpr hb)]

/-- For `y` in a valuation ring, one of `y` and `1 + y` is a unit. -/
theorem exists_valuation_add_eq_one {y : K} (hy : y ∈ O) :
    ∃ u, (u = y ∨ u = 1 + y) ∧ O.valuation u = 1 := by
  obtain lt | eq := ((O.valuation_le_one_iff y).2 hy).lt_or_eq
  · exact ⟨_, .inr rfl, O.valuation.map_one_add_of_lt lt⟩
  · exact ⟨_, .inl rfl, eq⟩

/-! ### Open conditions -/

open Classical in
/-- The patch (or constructible) topology on the valuation rings of `K`: a ring is its indicator
function, a point of the product space `{0, 1} ^ K`. It is finer than the Zariski topology. -/
noncomputable instance : TopologicalSpace (ValuationSubring K) :=
  .induced (fun O a ↦ decide (a ∈ O)) inferInstance

/-- Valuation rings converge to `O` if and only if, for each `a`, they eventually agree with `O` on
whether they contain `a`. -/
theorem le_nhds_iff {l : Filter (ValuationSubring K)} :
    l ≤ 𝓝 O ↔ ∀ a, ∀ᶠ O' in l, a ∈ O' ↔ a ∈ O := by
  simp [nhds_induced, ← tendsto_iff_comap, tendsto_pi_nhds]

/-- Whether a valuation ring contains a given element is locally constant. -/
theorem eventually_mem_iff (O : ValuationSubring K) (a : K) : ∀ᶠ O' in 𝓝 O, a ∈ O' ↔ a ∈ O :=
  le_nhds_iff.1 le_rfl a

/-- An element of a valuation ring lies in all nearby valuation rings. -/
theorem eventually_mem {a : K} (ha : a ∈ O) : ∀ᶠ O' in 𝓝 O, a ∈ O' :=
  (O.eventually_mem_iff a).mono fun _ agree ↦ agree.2 ha

/-- The valuation rings that contain all members of a family form a closed set. An example is the
set of the valuation rings over a ring of constants (`IsOver`). -/
theorem isClosed_setOf_forall_mem (x : ι → K) :
    IsClosed {O : ValuationSubring K | ∀ i, x i ∈ O} := by
  refine isClosed_iff_frequently.2 fun O near i ↦ ?_
  obtain ⟨O', mem, agree⟩ := (near.and_eventually (O.eventually_mem_iff (x i))).exists
  exact agree.1 (mem i)

/-! ### Compactness -/

/-- The space of valuation rings of a field is compact in the patch topology. -/
instance : CompactSpace (ValuationSubring K) := by
  -- An ultrafilter converges to the ring of the elements that lie in almost all of its rings.
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun U _ ↦ ?_⟩
  let limit : ValuationSubring K :=
    { carrier := {a | ∀ᶠ O : ValuationSubring K in U, a ∈ O}
      zero_mem' := .of_forall fun O ↦ O.zero_mem
      one_mem' := .of_forall fun O ↦ O.one_mem
      add_mem' ha hb := (ha.and hb).mono fun O h ↦ O.add_mem _ _ h.1 h.2
      mul_mem' ha hb := (ha.and hb).mono fun O h ↦ O.mul_mem _ _ h.1 h.2
      neg_mem' ha := ha.mono fun O ↦ O.neg_mem _
      mem_or_inv_mem' a := Ultrafilter.eventually_or.1 (.of_forall fun O ↦ O.mem_or_inv_mem a) }
  refine ⟨limit, Set.mem_univ _, le_nhds_iff.2 fun a ↦ ?_⟩
  by_cases mem : a ∈ limit
  · exact Eventually.mono mem fun _ h ↦ iff_of_true h mem
  · exact (Ultrafilter.eventually_not.2 mem).mono fun _ h ↦ iff_of_false h mem

/-- If each valuation ring in a closed set `C` contains one of the finite sets `A i`, then there is
a finite set of indices such that each valuation ring in `C` contains `A i` for one of them. -/
theorem exists_finite_subcover_of_forall_subset {C : Set (ValuationSubring K)} (closed : IsClosed C)
    {A : ι → Set K} (finite : ∀ i, (A i).Finite) (h : ∀ O ∈ C, ∃ i, A i ⊆ O) :
    ∃ s : Finset ι, ∀ O ∈ C, ∃ i ∈ s, A i ⊆ O := by
  have isOpen (i) : IsOpen {O : ValuationSubring K | A i ⊆ O} :=
    isOpen_iff_mem_nhds.2 fun _ subset ↦ (finite i).eventually_all.2 fun _ mem ↦
      eventually_mem (subset mem)
  obtain ⟨s, cover⟩ :=
    closed.isCompact.elim_finite_subcover _ isOpen fun O hO ↦ by simpa using h O hO
  exact ⟨s, fun O hO ↦ by simpa using cover hO⟩

/-- **Spreading out.** Let `R` be a subring of a subfield of `K`, and let a property hold in a
neighbourhood of every valuation ring over `R`. Then it holds at every valuation ring over `R'`, for
all subrings `R'` that contain a suitable finite subset of `R`. -/
theorem eventually_zariskiNhds_forall {F : Type*} [Field F] [Algebra F K] {R : Subring F}
    {p : ValuationSubring K → Prop}
    (h : ∀ O : ValuationSubring K, O.IsOver R → ∀ᶠ O' in 𝓝 O, p O') :
    ∀ᶠ R' : Subring F in R.zariskiNhds, ∀ O : ValuationSubring K, O.IsOver R' → p O := by
  -- The valuation rings over the finite subsets of `R` form a directed family of closed sets.
  let V (s : Finset R) := {O : ValuationSubring K | ∀ a : s, algebraMap F K a ∈ O}
  have antitone : Antitone V := fun s t le O hO a ↦ hO ⟨a, le a.2⟩
  have near : {O | p O} ∈ 𝓝ˢ (⋂ s, V s) :=
    mem_nhdsSet_iff_forall.2 fun O hO ↦ h O fun a ↦ Set.mem_iInter.1 hO {a} ⟨a, by simp⟩
  obtain ⟨s, subset : V s ⊆ {O | p O}⟩ := exists_subset_nhds_of_compactSpace antitone.directed_ge
    (fun s ↦ isClosed_setOf_forall_mem _) near
  filter_upwards [s.eventually_all.2 fun a _ ↦ Subring.eventually_mem a.2] with R' mem O hO
  exact subset fun a ↦ hO ⟨a, mem a a.2⟩

end ValuationSubring
