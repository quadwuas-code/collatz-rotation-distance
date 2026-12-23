import Lib.LinearAlgebra.Denominator.Basic

/-!
# Avoiding hypersurfaces and subspaces

This file chooses points in general position, with small integer coordinates where possible. Over a
domain in which `0, …, m` are distinct, a nonzero polynomial of degree `m` cannot vanish on a whole
grid `x + {0, …, m}^κ` (`MvPolynomial.exists_eval_add_natCast_ne_zero`). So in characteristic zero
`m` nonzero linear forms are all nonzero at some point with coordinates among `0, …, m`
(`Finset.exists_nat_sum_mul_ne_zero`). Over any infinite field, finitely many distinct linear maps
take distinct values at some point (`Set.Finite.exists_injOn_apply`).

The results give generic linear projections, specialisations and regular elements of tori.
-/

open Set

/-! ### Grids -/

section Grid

open MvPolynomial

variable {R ι κ : Type*} [CommRing R] [IsDomain R] {N : ℕ}

/-- Over a domain in which `0, …, N` are distinct, a nonzero polynomial of total degree at most `N`
is nonzero at some point `x + n` with all coordinates of `n` among `0, …, N`. -/
theorem MvPolynomial.exists_eval_add_natCast_ne_zero [Finite κ] {P : MvPolynomial κ R} (ne : P ≠ 0)
    (deg : P.totalDegree ≤ N) (inj : InjOn (Nat.cast : ℕ → R) (Iic N)) (x : κ → R) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ N) ∧ eval (fun j ↦ x j + n j) P ≠ 0 := by
  classical
  contrapose! ne with vanish
  refine eq_zero_of_eval_zero_at_prod_finset P (fun j ↦ (Finset.Iic N).image fun n : ℕ ↦ x j + n)
    (fun j ↦ ?_) fun y hy ↦ ?_
  · rw [Finset.card_image_of_injOn (by simpa [InjOn] using inj), Nat.card_Iic]
    exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree P j).trans deg)
  · choose n n_le eq using fun j ↦ Finset.mem_image.1 (hy j)
    exact _root_.funext eq ▸ vanish n fun j ↦ Finset.mem_Iic.1 (n_le j)

/-- Over a domain of characteristic zero, `m` nonzero linear forms (with coefficients `w i`, for
`i ∈ I`) are all nonzero at some vector with coordinates among `0, …, m`. -/
theorem Finset.exists_nat_sum_mul_ne_zero [CharZero R] [Fintype κ] (I : Finset ι) (w : ι → κ → R)
    (ne : ∀ i ∈ I, ∃ j, w i j ≠ 0) :
    ∃ n : κ → ℕ, (∀ j, n j ≤ I.card) ∧ ∀ i ∈ I, ∑ j, n j * w i j ≠ 0 := by
  -- Avoid the zeros of the product of the forms.
  classical
  let form (i : ι) : MvPolynomial κ R := ∑ j, X j * C (w i j)
  have form_ne (i) (hi : i ∈ I) : form i ≠ 0 := fun zero ↦ by
    obtain ⟨j, hj⟩ := ne i hi
    exact hj (by simpa [form, Pi.single_apply] using congr(eval (Pi.single j 1) $zero))
  have linear (i) (_ : i ∈ I) : (form i).totalDegree ≤ 1 :=
    totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans (by simp)
  have degree_le : (∏ i ∈ I, form i).totalDegree ≤ I.card := by
    grw [totalDegree_finsetProd, Finset.sum_le_card_nsmul _ _ _ linear, smul_eq_mul, mul_one]
  simpa [form, Finset.prod_eq_zero_iff] using exists_eval_add_natCast_ne_zero
    (Finset.prod_ne_zero_iff.2 form_ne) degree_le Nat.cast_injective.injOn 0

/-- Over a domain of characteristic zero, finitely many nonzero linear forms are all nonzero at
some point. -/
theorem Module.Dual.exists_forall_apply_ne_zero {M : Type*} [AddCommGroup M] [Module R M]
    [CharZero R] [Finite ι] (f : ι → Module.Dual R M) (ne : ∀ i, ∃ x, f i x ≠ 0) :
    ∃ x, ∀ i, f i x ≠ 0 := by
  have := Fintype.ofFinite ι
  choose x hx using ne
  obtain ⟨n, -, hn⟩ :=
    Finset.univ.exists_nat_sum_mul_ne_zero (fun i j ↦ f i (x j)) fun i _ ↦ ⟨i, hx i⟩
  exact ⟨∑ j, n j • x j, by simpa using hn⟩

end Grid

/-! ### Infinite fields -/

section Infinite

variable {R M N : Type*} [Field R] [Infinite R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N]

/-- Over an infinite field, finitely many distinct linear maps `g a`, `a ∈ S`, take distinct values
at some point. -/
theorem Set.Finite.exists_injOn_apply {α : Type*} {S : Set α} (hS : S.Finite) {g : α → M →ₗ[R] N}
    (distinct : S.InjOn g) : ∃ x : M, S.InjOn (g · x) := by
  have := hS.offDiag.to_subtype
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun p : S.offDiag ↦ (g p.val.fst).eqLocus (g p.val.snd))
    fun ⟨_, ha, hb, ne⟩ top ↦ ne (distinct ha hb (LinearMap.eqLocus_eq_top.1 top))
  exact ⟨x, fun a ha b hb eq ↦ by_contra fun ne ↦ hx ⟨(a, b), ha, hb, ne⟩ eq⟩

variable (R) in
/-- Let `S` be a finite set of tuples `x` of vectors over an infinite field. There are scalars `u i`
such that `x ↦ ∑ u i • x i` is injective on `S`. -/
theorem Set.Finite.exists_injOn_sum_smul {ι : Type*} [Fintype ι] {S : Set (ι → N)} (hS : S.Finite) :
    ∃ u : ι → R, S.InjOn fun x ↦ ∑ i, u i • x i := by
  classical
  exact hS.exists_injOn_apply (g := Fintype.linearCombination R) fun x _ y _ eq ↦
    funext fun i ↦ by simpa using congr($eq (Pi.single i 1))

end Infinite

/-- A finite set in a rational vector space is mapped injectively into `ℤ` by some linear form. -/
theorem Set.Finite.exists_dual_injOn_intCast {V : Type*} [AddCommGroup V] [Module ℚ V] {S : Set V}
    (hS : S.Finite) : ∃ k : Module.Dual ℚ V, InjOn k S ∧ ∀ x ∈ S, ∃ m : ℤ, m = k x := by
  -- The points of `S`, as linear maps on the dual space, take distinct values at some form `f`.
  -- Multiply `f` by a common denominator `d` of these values.
  have := hS.to_subtype
  obtain ⟨f, injOn : InjOn f S⟩ := hS.exists_injOn_apply (Module.eval_apply_injective ℚ).injOn
  obtain ⟨d, pos, m, eq⟩ := Submodule.exists_intCast_eq_nsmul fun x : S ↦ f x
  exact ⟨d • f, (nsmul_right_injective pos.ne').comp_injOn injOn,
    fun x hx ↦ ⟨_, congrFun eq ⟨x, hx⟩⟩⟩
