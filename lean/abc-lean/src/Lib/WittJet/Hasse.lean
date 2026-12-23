import Lib.WittJet.Pullback

/-!
# Translation and Hasse derivatives for Witt addition

This file sets up Taylor expansion for Witt addition, by which the Witt vanishing theorem and its
applications measure orders of vanishing. A jet polynomial is a polynomial over a ring `K` in
variables `(l, j)`, which stand for the `j`-th coordinate of the `l`-th `p`-typical Witt vector; `j`
stays below the depth `n`. The Hasse derivative `D_I F` (`hasseDeriv`) is the coefficient of
`Y ^ I` in `F(X + Y)`, where `+` is Witt addition, and its value at `y` is the coefficient of
`Y ^ I` in `F(y + Y)` (`coeff_translate`). Carries make it differ from the usual divided derivative:
for `p = 2` we have `(X + Y)₁ = X₁ + Y₁ - X₀ Y₀`, so the derivative of `X₁` that belongs to `Y₀` is
`-X₀`.

Carries go only to higher coordinates (`eval_add_mem_of_mem_supported`). Hence the polynomials in a
lower set of variables, one that contains with `(l, j)` all `(l, i)` for `i ≤ j`, are stable under
all `D_I` (`hasseDeriv_mem_supported`) and under translation, and the `D_I` in the other variables
treat them as constants (`hasseDeriv_mul_of_mem_supported`). In characteristic `p` the `D_I` with
all exponents below `p ^ m` treat `p ^ m`-th powers as constants
(`hasseDeriv_mul_pow_char_pow_of_lt`). These facts serve to eliminate the higher coordinates
(`New.WittVanishing.JetElimination.Main`).

Reference: Jantzen, *Representations of algebraic groups*, Part I, 'Algebras of distributions';
Demazure, Gabriel, *Groupes algébriques*, 1970; cf. Hasse, Schmidt, 1937.
-/

open MvPolynomial Finsupp

noncomputable section

namespace WittJet

variable {ι : Type*} (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] (n : ℕ)

variable {p K} in
/-- The translation `F(X) ↦ F(y + X)` by a tuple `y` of Witt vectors over a `K`-algebra, where `+`
is Witt addition: the pull-back along the map `X ↦ y + X`. -/
def translate {S : Type*} [CommRing S] [Algebra K S] (y : ι → WittVector p S) :
    JetRing K ι n →ₐ[K] JetRing S ι n :=
  pullback n fun l => C (y l) + X l

variable {n} in
/-- The Hasse derivative `D_I` for Witt addition: `D_I F` is the coefficient of `Y ^ I` in the
Taylor expansion `F(X + Y)`, the translate of `F` by the generic point `X`. In depth one it is the
usual divided derivative `∂ ^ I / I!`. -/
def hasseDeriv (I : WittIndex ι n →₀ ℕ) : Module.End K (JetRing K ι n) :=
  (lcoeff (JetRing K ι n) I).restrictScalars K ∘ₗ
    (translate n (genericWittPoint p K n)).toLinearMap

variable {p K n} {S : Type*} [CommRing S] [Algebra K S] {F G : JetRing K ι n}
  {I J a : WittIndex ι n →₀ ℕ}

theorem hasseDeriv_eq_coeff_taylor (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    hasseDeriv p K I F = (translate n (genericWittPoint p K n) F).coeff I := rfl

/-! ### Translation -/

section Translate

/-- The translate of `F` by `y` is its value at `y + X`, where `X` is the tuple of Witt vectors
whose coordinates are the variables. -/
theorem translate_eq_eval (y : ι → WittVector p S) : translate n y =
    eval K n fun l => WittVector.map C (y l) + genericWittPoint p S n l := by
  simp [translate, pullback]

/-- The value at `z` of the translate of `F` by `y` is `F(y + z)`, also for `z` over a larger
algebra. -/
theorem eval_translate {S' : Type*} [CommRing S'] [Algebra K S'] [Algebra S S']
    [IsScalarTower K S S']
    (z : ι → WittVector p S') (y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) =
      eval K n (fun l => WittVector.map (algebraMap S S') (y l) + z l) F := by
  simp [translate, eval_pullback]

theorem eval_translate_eq_eval_add (z y : ι → WittVector p S) (F : JetRing K ι n) :
    eval S n z (translate n y F) = eval K n (y + z) F := by
  simp [eval_translate, WittVector.map_id, Pi.add_def]

@[simp] theorem translate_zero (F : JetRing K ι n) :
    translate n (0 : ι → WittVector p K) F = F := by
  simp [translate_eq_eval, eval_genericWittPoint, map_id]

theorem translate_translate (y y' : ι → WittVector p K) (F : JetRing K ι n) :
    translate n y (translate n y' F) = translate n (y + y') F := by
  simp [translate_eq_eval y, eval_translate, translate_eq_eval (y + y'), add_left_comm, add_assoc]

/-- The value of `D_I F` at `y` is the coefficient of `Y ^ I` in `F(y + Y)`. -/
theorem coeff_translate (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    (translate n y F).coeff I = eval K n y (hasseDeriv p K I F) := by
  -- Putting `X = y` in the Taylor expansion `F(X + Y)` gives the translate of `F` by `y`.
  have specialize :
      mapAlgHom (eval K n y) (translate n (genericWittPoint p K n) F) = translate n y F := by
    rw [translate_eq_eval, translate_eq_eval]
    refine apply_eval_of_truncate_eq _ (fun l => ?_) F
    simp only [map_add]
    congr 1 <;> ext j <;> simp [genericWittPoint]
  rw [← specialize, mapAlgHom_apply, coeff_map]
  rfl

/-- Translation commutes with the Hasse derivatives. -/
theorem translate_hasseDeriv (y : ι → WittVector p S) (I : WittIndex ι n →₀ ℕ) (F : JetRing K ι n) :
    translate n y (hasseDeriv p K I F) = hasseDeriv p S I (translate n y F) := by
  -- Both sides are the coefficient of `Y ^ I` in `F(y + X + Y)`.
  conv_lhs => rw [translate_eq_eval, ← coeff_translate, translate_eq_eval]
  conv_rhs => rw [hasseDeriv_eq_coeff_taylor, translate_eq_eval (genericWittPoint p S n),
    eval_translate]
  simp only [map_add, add_assoc]
  rfl

/-- Give the Witt vectors nonnegative weights `ω`. If `F` has weight at most `c`, then so has each
translate of `F`. -/
theorem translate_mem_weightLE {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] {ω : ι → M} {c : M} (hω : 0 ≤ ω) (y : ι → WittVector p S)
    (hF : F ∈ weightLE K (coordWeight p n ω) c) :
    translate n y F ∈ weightLE S (coordWeight p n ω) c :=
  pullback_mem_weightLE
    (fun l ↦ add_mem (weightLE_mono (hω l) (monomial_mem_weightLE 0 _)) (X_mem_weightLE l)) hF

end Translate

/-! ### Rules for the derivatives -/

section Rules

@[simp]
theorem hasseDeriv_zero (F : JetRing K ι n) : hasseDeriv p K 0 F = F := by
  -- The constant term of `F(X + Y)` is its value at `Y = 0`.
  rw [hasseDeriv_eq_coeff_taylor, ← constantCoeff_eq, ← eval_zero (p := p)]
  simp [eval_translate, eval_genericWittPoint, map_id, WittVector.map_id]

/-- **Taylor's formula**, for a point `y` over `K`: a submodule that contains the Hasse derivatives
`D_I F` for `I ≠ 0` contains `F(y + X) - F(X)`. -/
theorem translate_sub_mem {N : Submodule K (JetRing K ι n)} (y : ι → WittVector p K)
    (mem : ∀ I ≠ 0, hasseDeriv p K I F ∈ N) : translate n y F - F ∈ N := by
  -- The coefficients of `G = F(X + Y) - F(X)` are these derivatives. Put `Y = y`.
  let G := translate n (genericWittPoint p K n) F - C F
  have coeff_mem (I) : G.coeff I ∈ N := by
    obtain rfl | ne := eq_or_ne I 0
    · simp [G, ← hasseDeriv_eq_coeff_taylor]
    · simpa [G, coeff_C_of_ne_zero ne] using! mem I ne
  have taylor := calc translate n y F - F
    _ = eval _ n (WittVector.map C ∘ y) G := by
      simp [G, eval_translate_eq_eval_add, translate_eq_eval y, Pi.add_def, add_comm]
    _ = ∑ I ∈ G.support, (∏ v ∈ I.support, (y v.1).coeff v.2 ^ I v) • G.coeff I := by
      simp [eval, eval_eq, smul_eq_C_mul, mul_comm]
  exact taylor ▸ sum_mem fun I _ ↦ N.smul_mem _ (coeff_mem I)

/-- The Hasse derivative `D_I` treats `H` as a constant if `D_J H = 0` for all `0 < J ≤ I`. -/
theorem hasseDeriv_mul_of_forall_eq_zero (F : JetRing K ι n) {H : JetRing K ι n}
    (zero : ∀ J ≤ I, J ≠ 0 → hasseDeriv p K J H = 0) :
    hasseDeriv p K I (F * H) = hasseDeriv p K I F * H := by
  -- Of Leibniz's sum only the term `D_I F * D_0 H` is left.
  classical
  rw [hasseDeriv_eq_coeff_taylor, map_mul, coeff_mul, Finset.sum_eq_single_of_mem (I, 0) (by simp)]
  · simp only [← hasseDeriv_eq_coeff_taylor, hasseDeriv_zero]
  · rintro ⟨L, J⟩ mem ne
    obtain rfl : L + J = I := by simpa using mem
    exact mul_eq_zero_of_right _ (zero J le_add_self (by rintro rfl; simp at ne))

/-- In characteristic `p`, the Hasse derivative `D_I` commutes with multiplication by `p ^ m`-th
powers if it has order `I v < p ^ m` in each variable `v`. -/
theorem hasseDeriv_mul_pow_char_pow_of_lt [CharP K p] {m : ℕ} (hI : ∀ v, I v < p ^ m)
    (F H : JetRing K ι n) :
    hasseDeriv p K I (F * H ^ p ^ m) = hasseDeriv p K I F * H ^ p ^ m := by
  -- The Taylor expansion of `H ^ (p ^ m)` is a polynomial in the `p ^ m`-th powers of the `Y v`, so
  -- of its monomials only the constant one divides `Y ^ I`.
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have not_dvd : ¬p ^ m ∣ J v :=
    Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hv) ((le v).trans_lt (hI v))
  rw [hasseDeriv_eq_coeff_taylor, map_pow, ← map_iterateFrobenius_expand, coeff_map,
    coeff_expand_of_not_dvd _ not_dvd, map_zero]

end Rules

/-! ### Lower sets of variables

The variables are ordered by `(l, i) ≤ (l', j)` if `l = l'` and `i ≤ j`. In this section `S` is a
set of variables.
-/

section Support

variable {S : Set (WittIndex ι n)}

/-- **Carries go up.** Let the variables of `F` lie in a lower set `S`. Then `F(x + z)` lies in
every subalgebra that contains the coordinates `v ∈ S` of `x` and of `z`. -/
theorem eval_add_mem_of_mem_supported {T : Type*} [CommRing T] [Algebra K T] {A : Subalgebra K T}
    (hS : IsLowerSet S) (hF : F ∈ supported K S) {x z : ι → WittVector p T}
    (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) (hz : ∀ v ∈ S, (z v.1).coeff v.2 ∈ A) :
    eval K n (fun l ↦ x l + z l) F ∈ A := by
  -- It suffices to treat a variable `(l, j)`. It goes to the coordinate `j` of a Witt sum, which is
  -- a polynomial in the coordinates `i ≤ j` of the summands.
  refine Algebra.adjoin_le (S := A.comap (eval K n fun l ↦ x l + z l)) ?_ hF
  rintro _ ⟨⟨l, j⟩, hj, rfl⟩
  have mem {x : ι → WittVector p T} (hx : ∀ v ∈ S, (x v.1).coeff v.2 ∈ A) :
      x l ∈ WittVector.coeffSubring p (j + 1) A.toSubring :=
    WittVector.mem_coeffSubring.2 fun i hi ↦
      hx ⟨l, i, hi.trans_le j.2⟩ (hS (Sigma.mk_le_mk_iff.2 (Nat.le_of_lt_succ hi)) hj)
  simpa using WittVector.mem_coeffSubring.1 (add_mem (mem hx) (mem hz)) j j.val.lt_succ_self

/-- If the variables of `F` lie in a lower set `S`, then so do those of its translates. -/
theorem translate_mem_supported {T : Type*} [CommRing T] [Algebra K T] (hS : IsLowerSet S)
    (hF : F ∈ supported K S) (y : ι → WittVector p T) : translate n y F ∈ supported T S := by
  rw [translate_eq_eval]
  exact eval_add_mem_of_mem_supported (A := (supported T S).restrictScalars K) hS hF
    (fun v _ ↦ (supported T S).algebraMap_mem _)
    fun v hv ↦ Algebra.subset_adjoin ⟨v, hv, (coeff_genericWittPoint v).symm⟩

/-- If the variables of `F` lie in a set `S` that contains with `(l, j)` all `(l, i)`, `i ≤ j`, then
so do those of all its Hasse derivatives. -/
theorem hasseDeriv_mem_supported (hS : IsLowerSet S) (hF : F ∈ supported K S)
    (I : WittIndex ι n →₀ ℕ) : hasseDeriv p K I F ∈ supported K S := by
  -- The polynomials in `Y` with coefficients in `K[S]` include the coordinates `v ∈ S` of `X` and
  -- of `Y`, hence `F(X + Y)`.
  obtain ⟨G, hG⟩ :
      translate n (genericWittPoint p K n) F ∈ (mapAlgHom (supported K S).val).range := by
    rw [translate_eq_eval]
    refine eval_add_mem_of_mem_supported (T := JetRing (JetRing K ι n) ι n) hS hF
      (fun v hv => ?_) fun v _ => ?_
    · exact ⟨C ⟨X v, Algebra.subset_adjoin ⟨v, hv, rfl⟩⟩, by simp [coeff_genericWittPoint]⟩
    · exact ⟨X v, by simp [coeff_genericWittPoint]⟩
  simp [hasseDeriv_eq_coeff_taylor, ← hG, coeff_map]

/-- A Hasse derivative in the coordinates outside a lower set `S` treats the polynomials in the
variables of `S` as constants. -/
theorem hasseDeriv_mul_of_mem_supported (hS : IsLowerSet S) (hG : G ∈ supported K S)
    (hI : ∀ v ∈ S, I v = 0) (F : JetRing K ι n) :
    hasseDeriv p K I (G * F) = G * hasseDeriv p K I F := by
  -- The Taylor expansion of `G` involves only the `Y v` with `v ∈ S`, so of its monomials only the
  -- constant one divides `Y ^ I`.
  rw [mul_comm, mul_comm G]
  refine hasseDeriv_mul_of_forall_eq_zero F fun J le ne ↦ by_contra fun hJ ↦ ?_
  obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 ne
  have v_mem : v ∈ S := MvPolynomial.mem_supported.1 (translate_mem_supported hS hG _)
    (support_subset_vars_of_mem_support (MvPolynomial.mem_support_iff.2 hJ) (by simpa using hv))
  exact hv (by simpa [hI v v_mem] using le v)

end Support

end WittJet
