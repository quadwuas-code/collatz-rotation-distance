import Lib.LinearAlgebra.Determinant.Cramer

/-!
# Linear relations with small coefficients

Let `V` be a set of vectors over a field `k` and `U` a subset of `k` that contains `0`; its elements
are called small. `V` has small linear relations (`HasSmallLinearRelations n U V`) if the linear
relations among any `n` or fewer members are spanned by those with coefficients in `U`; the model is
Cramer's rule. Then, for a linear map that sends basis vectors into `V`, each vector of the kernel
that involves at most `n` of them is a combination of vectors of the kernel with small coordinates
(`HasSmallLinearRelations.mem_span_small_ker_of_map_eq_zero`), and a relation among at most `n`
members that involves a given member can be replaced by a small one that involves it
(`HasSmallLinearRelations.exists_apply_ne_zero`).

The file also defines the constants of definition of `V` (`definingConstants`): the coefficients
that express members by at most `n` independent members. A member that is a combination of at most
`n` members is one with coefficients among these constants and `0`
(`exists_sum_smul_eq_of_definingConstants_subset`). Both notions are used in the effective
elimination theory, beginning with `Lib.Elimination.Ideal.Cramer`.
-/

open Set Submodule

variable {k A M ι : Type*} [Field k] [AddCommGroup A] [Module k A] [AddCommGroup M] [Module k M]
  {n : ℕ} {U U' : Set k} {V V' : Set A} (b : Module.Basis ι k M) (Φ : M →ₗ[k] A) {x : M}

variable (n U V) in
/-- The set of vectors `V` has small linear relations: the relations among any `n` or fewer members
are spanned by those with coefficients in `U`, the set of scalars regarded as small, and `0 ∈ U`.
The model is Cramer's rule, with `V` a set of integer vectors with bounded entries and `U` the
integers up to a bound for the minors. -/
structure HasSmallLinearRelations : Prop where
  zero_mem : 0 ∈ U
  /-- The relations among at most `n` members of `V` are spanned by those over `U`. -/
  spans : ∀ m ≤ n, ∀ v : Fin m → A, (∀ i, v i ∈ V) →
    (Fintype.linearCombination k v).ker.IsSpannedBy fun c ↦ ∀ i, c i ∈ U

variable (k n V) in
/-- The constants of definition of `V`: the coefficients `c i` that express a member
`∑ i, c i • v i` of `V` by at most `n` linearly independent members `v i`. They play the role of
generators of a field of definition for the linear relations in `V`. -/
def definingConstants : Set k :=
  {a | ∃ m ≤ n, ∃ (v : Fin m → A) (c : Fin m → k), (∀ i, v i ∈ V) ∧ LinearIndependent k v ∧
    ∑ i, c i • v i ∈ V ∧ a ∈ range c}

/-- **A solvable system has a solution in constants of definition.** If a member `w` of `V` is a
combination of `n` or fewer members, then it is one with coefficients in any set `U` that contains
zero and the constants of definition of `V`. -/
theorem exists_sum_smul_eq_of_definingConstants_subset (subset : definingConstants k n V ⊆ U)
    (zero : 0 ∈ U) [Fintype ι] (card : Fintype.card ι ≤ n) {v : ι → A} (hv : ∀ i, v i ∈ V) {w : A}
    (hw : w ∈ V) (mem : w ∈ span k (range v)) :
    ∃ c : ι → k, (∀ i, c i ∈ U) ∧ ∑ i, c i • v i = w := by
  -- Some of the vectors, `v ∘ j`, are a basis of the span. Extend the coordinates `d` of `w` by
  -- zero.
  have := Module.Finite.span_of_finite k (finite_range v)
  obtain ⟨_, among, spans, free⟩ := exists_fun_fin_finrank_span_eq k (range v)
  obtain ⟨j, rfl⟩ := range_subset_range_iff_exists_comp.1 (range_subset_iff.2 among)
  obtain ⟨d, rfl⟩ := (mem_span_range_iff_exists_fun k).1 (spans.ge mem)
  have constant (a) : d a ∈ U :=
    subset ⟨_, (finrank_range_le_card v).trans card, _, d, fun a ↦ hv _, free, hw, a, rfl⟩
  have injective : j.Injective := free.injective.of_comp
  refine ⟨j.extend d 0, fun i ↦ by simp [Function.extend, dite_mem, constant, zero], .symm ?_⟩
  -- The terms outside the range of `j` are zero, and the others are those of the given sum.
  exact Fintype.sum_of_injective j injective _ _
    (fun i hi ↦ by simp [Function.extend_apply' _ _ _ hi]) (by simp [injective.extend_apply])

/-- A linear map commutes with linear combinations. -/
theorem linearCombination_comp [Fintype ι] (v : ι → M) :
    Fintype.linearCombination k (Φ ∘ v) = Φ ∘ₗ Fintype.linearCombination k v := by
  ext
  simp [Fintype.linearCombination_apply]

namespace HasSmallLinearRelations

variable (rel : HasSmallLinearRelations n U V)
include rel

/-- Having small linear relations passes to a larger set of scalars and a smaller set of vectors. -/
theorem mono (hU : U ⊆ U') (hV : V' ⊆ V) : HasSmallLinearRelations n U' V' :=
  ⟨hU rel.zero_mem, fun m hm v hv ↦
    (rel.spans m hm v (hV <| hv ·)).mono fun _ small i ↦ hU (small i)⟩

/-- If an injective linear map sends `W` into `V`, then `W` has small linear relations too. -/
theorem of_mapsTo {W : Set M} (injective : Function.Injective Φ) (maps : MapsTo Φ W V) :
    HasSmallLinearRelations n U W :=
  ⟨rel.zero_mem, fun m hm v hv ↦ by
    simpa [linearCombination_comp, LinearMap.ker_comp, Φ.ker_eq_bot.2 injective] using
      rel.spans m hm (Φ ∘ v) (maps <| hv ·)⟩

/-- The image of `V` under an injective linear map has small linear relations too. -/
theorem image {Ψ : A →ₗ[k] M} (injective : Function.Injective Ψ) :
    HasSmallLinearRelations n U (Ψ '' V) :=
  ⟨rel.zero_mem, fun m hm v hv ↦ by
    choose w mem eq using hv
    obtain rfl : Ψ ∘ w = v := funext eq
    simpa [linearCombination_comp, LinearMap.ker_comp, Ψ.ker_eq_bot.2 injective] using
      rel.spans m hm w mem⟩

/-- **Kernel vectors with few terms are combinations of small ones.** Let the set of vectors `V`
have small linear relations. Let `Φ x = 0`, and let `x` involve at most `n` vectors of the basis
`b`, all mapped into `V`. Then `x` is a linear combination of vectors of the kernel of `Φ` that have
all their coordinates in `U` and involve only basis vectors that occur in `x`. -/
theorem mem_span_small_ker_of_map_eq_zero (card : (b.repr x).support.card ≤ n)
    (small : ∀ i ∈ (b.repr x).support, Φ (b i) ∈ V) (zero : Φ x = 0) :
    x ∈ span k {y | (∀ i, b.repr y i ∈ U) ∧ (b.repr y).support ⊆ (b.repr x).support ∧ Φ y = 0} := by
  -- Number the basis vectors that occur by `e`, and let `f` form their linear combinations.
  classical
  set I := (b.repr x).support
  let e := I.equivFin.symm
  let f := Fintype.linearCombination k fun j ↦ b (e j)
  have coordinate (c i) : b.repr (f c) i = if hi : i ∈ I then c (e.symm ⟨i, hi⟩) else 0 := by
    split_ifs with hi <;> simp [f, Fintype.linearCombination_apply, ← e.symm.sum_comp,
      Finsupp.single_apply, Subtype.coe_eq_iff, hi]
  have x_eq : f (b.repr x <| e ·) = x := b.ext_elem fun i ↦ by simp +contextual [coordinate, I]
  -- The coordinates of `x` are a relation among the images, hence a combination of small ones.
  have relation : (b.repr x <| e ·) ∈ (Φ ∘ₗ f).ker := by simpa [x_eq]
  have spanned : (Φ ∘ₗ f).ker.IsSpannedBy fun c ↦ ∀ j, c j ∈ U :=
    linearCombination_comp Φ (b <| e ·) ▸ rel.spans _ card _ fun j ↦ small _ (e j).2
  refine span_mono ?_ (x_eq ▸ apply_mem_span_image_of_mem_span f (spanned relation))
  -- The coordinates of `f c` are those of `c`, and zero outside `I`.
  rintro _ ⟨c, ⟨relation, c_mem⟩, rfl⟩
  exact ⟨fun i ↦ by grind [rel.zero_mem], fun i ↦ by grind, relation⟩

variable [Fintype ι] {v : ι → A}

/-- If `V` has small linear relations, then the linear relations among at most `n` members of `V`,
with any finite index set, are spanned by those with coefficients in `U`. -/
theorem isSpannedBy_ker (card : Fintype.card ι ≤ n) (hv : ∀ i, v i ∈ V) :
    (Fintype.linearCombination k v).ker.IsSpannedBy fun c ↦ ∀ i, c i ∈ U := fun _ hx ↦ by
  refine span_mono ?_ <| rel.mem_span_small_ker_of_map_eq_zero (Pi.basisFun k ι)
    (Fintype.linearCombination k v) ((Finset.card_le_univ _).trans card)
    (fun i _ ↦ by classical simpa using hv i) hx
  exact fun _ ⟨small, _, relation⟩ ↦ ⟨relation, small⟩

/-- If at most `n` members of `V` have a linear relation whose coefficient at `i₀` is nonzero, then
they have such a relation with coefficients in `U`. -/
theorem exists_apply_ne_zero (card : Fintype.card ι ≤ n) (hv : ∀ i, v i ∈ V) {x : ι → k}
    (zero : ∑ i, x i • v i = 0) (i₀ : ι) (ne : x i₀ ≠ 0) :
    ∃ c : ι → k, c i₀ ≠ 0 ∧ (∀ i, c i ∈ U) ∧ ∑ i, c i • v i = 0 :=
  (exists_apply_ne_zero_of_mem_span (rel.isSpannedBy_ker card hv zero) (.proj i₀) ne).imp
    fun _ ⟨⟨zero, small⟩, ne⟩ ↦ ⟨ne, small, zero⟩

/-- A relation `w + ∑ i, c i • v i = 0` between a member `w` of `V` and fewer than `n` independent
members has a nonzero multiple with coefficients in `U`. -/
theorem exists_mul_mem (card : Fintype.card ι < n) (hv : ∀ i, v i ∈ V)
    (free : LinearIndependent k v) {c : ι → k} (hc : -∑ i, c i • v i ∈ V) :
    ∃ q ∈ U, q ≠ 0 ∧ ∀ i, q * c i ∈ U := by
  -- Adjoin `w` to the family at the index `none`. Some small relation `e` involves `w`.
  let u : Option ι → A := (·.elim (-∑ i, c i • v i) v)
  have relation : ∑ o, o.elim 1 c • u o = 0 := by simp [u]
  obtain ⟨e, ne : e none ≠ 0, small, zero⟩ :=
    rel.exists_apply_ne_zero (by simpa) (Option.rec hc hv) relation none one_ne_zero
  -- It is `e none` times the given relation, by independence.
  have same : ∑ i, (e none * c i) • v i = ∑ i, e (some i) • v i := by
    simpa [u, Finset.smul_sum, mul_smul, neg_add_eq_zero] using zero
  have multiple : ∀ i, e none * c i = e (some i) := Fintype.linearIndependent_iffₛ.1 free _ _ same
  exact ⟨e none, small _, ne, fun i ↦ multiple i ▸ small _⟩

end HasSmallLinearRelations
