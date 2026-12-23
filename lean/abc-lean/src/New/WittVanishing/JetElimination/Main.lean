import Lib.Polynomial.Divisibility.Relations
import Lib.Polynomial.Multivariate.TotalDegree
import New.WittVanishing.JetElimination.Eliminant

/-!
# Jet elimination

The main theorem `jet_elimination` of this folder serves step 8 of the overview (**Witt vanishing
theorem**): it gives a zero lemma on lines (`JetElimination.Line`) and, for abc
(`Vojta.Abc.WittVanishingOnLine`) and the short tangent theorem
(`Vojta.TangentVectors.Jet.Elimination`), a relation of bounded degree. Let `K` be an infinite
perfect field of characteristic `p`, and `Q ≠ 0` a polynomial of weight at most `N θ` in the Witt
coordinates `0, …, m` of `r > 0` vectors, `N, θ > 0`; coordinate `j` has weight `p ^ j`. If
`p > κ = eliminationDegree (r (m + 1)) N`, some `h ≠ 0` of degree at most `κ` in the first
coordinates vanishes wherever `Q` has order at least `θ`; `jet_elimination` also covers approximate
vanishing at a valuation. Example: `r = m = N = 1`, `θ = p`, `Q = X₁`. In `(x + Y)₁` the
coefficient of `Y₀` is `-x₀ ^ (p - 1)`, so order `p` at `x` forces `x₀ = 0`, and `h = X₀` serves.

The higher coordinates go one at a time. An *eliminant* of ratio `C` in a set of coordinates
(`HasEliminant`) is a polynomial `R ≠ 0` in these alone, like a resultant, which has weight at most
`C η` and order at least `η > 0` wherever `Q` has high order. Let `R` be one in `S ∪ {y}`, with `y`
a highest coordinate of this set and `C < p`. If the ideal of the low derivatives of `Q` missed
`K[S] \ {0}`, so would a prime above it. At its generic point `Q` has high order, so `R` has order
at least `η`. But the coordinates in `S` are independent there, and then the order is at most the
weight over `p` (`mul_order_le_weight`); thus `X₁` has order at most one where `x₀ ≠ 0`. So the
ideal meets `K[S] \ {0}`, and `exists_eliminant` gives an eliminant in `S` of a ratio free of `p`.
At the end, derivatives and `p`-th roots lower the degree.
-/

open MvPolynomial Valuation Real
open scoped NNReal

namespace WittJet

section Descent

variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {n : ℕ}
  {F Q : JetRing K ι n} {S : Set (WittIndex ι n)} {y : WittIndex ι n}

variable (ι n) in
/-- The first coordinates `X_{l,0}`, one for each vector. The others are the higher coordinates,
which the elimination removes. -/
abbrev firstCoords : Set (WittIndex ι n) := {v | (v.2 : ℕ) = 0}

theorem isLowerSet_firstCoords : IsLowerSet (firstCoords ι n) := by
  rintro _ _ ⟨l, i, j, hij⟩ (hj : (j : ℕ) = 0)
  show (i : ℕ) = 0
  omega

/-! ### The order is at most the weight divided by `p` -/

section

variable [CharP K p] {c d : ℝ} (hF : F ∈ (weightValuation p K ι n).ball K c)
  (killed : ∀ I ≠ 0, monomialWeight p I < d → hasseDeriv p K I F = 0) (lt : c < p * d)
include hF killed lt

/-- Let `K` have characteristic `p`, and give the coordinate `X_{l,j}` the weight `p ^ j`. For real
`c < p d` let `F` have weight at most `c`, and let its Hasse derivatives `D_I F` (`hasseDeriv`)
vanish for all exponents `I ≠ 0` of weight below `d`. Then `F(p y + X) = F` for all Witt vectors
`y l` over `K`, where `+` is Witt addition (`translate`). -/
theorem translate_nsmul_eq_self_of_lt (y : ι → WittVector p K) : translate n (p • y) F = F := by
  -- The translations `τ y` turn sums into products. Each application of `τ y - 1` lowers the
  -- weight by `d`.
  let τ : AddChar (ι → WittVector p K) (Module.End K (JetRing K ι n)) :=
    { toFun y := (translate n y).toLinearMap
      map_zero_eq_one' := LinearMap.ext translate_zero
      map_add_eq_mul' _ _ := LinearMap.ext fun _ ↦ (translate_translate ..).symm }
  have commute (I) : Commute (hasseDeriv p K I) (τ y - 1) :=
    .sub_right (LinearMap.ext (by simp [τ, translate_hasseDeriv])) (.one_right _)
  have lowers (k : ℕ) : ((τ y - 1) ^ k) F ∈ (weightValuation p K ι n).ball K (c - k * d) := by
    induction k with
    | zero => simpa using hF
    | succ k ih =>
      -- By Taylor's formula `τ y G - G` is no heavier than the `D_I G`, `I ≠ 0`. For
      -- `G = (τ y - 1) ^ k F` those with `|I| < d` vanish, and the others are lighter by `d`.
      rw [pow_succ']
      refine translate_sub_mem y fun I ne ↦ ?_
      obtain low | high := lt_or_ge (monomialWeight p I : ℝ) d
      · rw [← mul_apply_eq_comp, (commute I).pow_right k]
        simp [killed I ne low]
      · exact ball_mono (by push_cast; linarith) (hasseDeriv_mem_ball_weightValuation ih I)
  have zero : ((τ y - 1) ^ p) F = 0 :=
    by_contra fun ne ↦ by linarith [nonneg_of_mem_ball (one_le_weightValuation ne) (lowers p)]
  -- So `τ (p y) - 1 = τ y ^ p - 1 = (τ y - 1) ^ p` kills `F`.
  have := charP_of_injective_algebraMap (algebraMap K (Module.End K (JetRing K ι n))).injective p
  rw [sub_pow_char_of_commute _ (Commute.one_right _), one_pow, ← τ.map_nsmul_eq_pow] at zero
  exact eq_of_sub_eq_zero zero

/-- Let `K` be infinite and perfect of characteristic `p`. For real `c < p d` let `F` have weight at
most `c` (`X_{l,j}` has the weight `p ^ j`), and let its Hasse derivatives `D_I F` vanish for all
exponents `I ≠ 0` of weight below `d`. Then `F` does not change when each `X_{l,j}` is replaced by
`X_{l,0}`. For `d = 1` there is no such `I`, so this covers all `F` of weight below `p`. -/
theorem rename_eq_self_of_lt [PerfectField K] [Infinite K] :
    rename (fun v ↦ ⟨v.1, 0, v.2.pos⟩) F = F := by
  -- A point `x` differs from `x' = (x₀, x₀, …)` by a multiple `p y` of `p`.
  refine eval_injective (p := p) (funext fun x ↦ ?_)
  let x' (l) := WittVector.mk p fun _ ↦ (x l).coeff 0
  have dvd (l) : (p : WittVector p K) ∣ x l - x' l := WittVector.natCast_dvd_sub_iff.2 rfl
  choose y hy using dvd
  calc eval K n x (rename _ F)
    _ = eval K n x' F := by simp [eval, aeval_rename, x', Function.comp_def]
    _ = eval K n x' (translate n (p • y) F) := by rw [translate_nsmul_eq_self_of_lt hF killed lt]
    _ = eval K n x F := by simp [eval_translate_eq_eval_add, Pi.add_def, ← hy]

/-- Let `K` be infinite and perfect of characteristic `p`. Let `F` have weight at most `c < p d`,
and let its Hasse derivatives at all `I ≠ 0` of weight below `d` vanish. Then `F` involves only the
first coordinates. -/
theorem mem_supported_firstCoords_of_lt [PerfectField K] [Infinite K] :
    F ∈ supported K (firstCoords ι n) := mem_supported.2 fun v hv ↦ by
  rw [← rename_eq_self_of_lt hF killed lt] at hv
  obtain ⟨v, -, rfl⟩ := mem_vars_rename _ _ hv
  rfl

end

/-- A Hasse derivative `D_I F`, `I ≠ 0`, that `F` divides is zero, as it is lighter than `F`. -/
theorem hasseDeriv_eq_zero_of_dvd {I} (hI : I ≠ 0) (dvd : F ∣ hasseDeriv p K I F) :
    hasseDeriv p K I F = 0 := by
  -- If `D_I F = F H ≠ 0`, then `H` has weight at most `-|I| < 0`.
  obtain ⟨H, eq⟩ := dvd
  by_contra ne
  obtain ⟨hF, hH⟩ := mul_ne_zero_iff.1 (eq.symm.trans_ne ne)
  have lighter := eq ▸ hasseDeriv_mem_ball_weightValuation (mem_ball_log F) I
  have negative : H ∈ (weightValuation p K ι n).ball K (-monomialWeight p I) := by
    simpa using mul_mem_ball_iff.1 lighter (one_pos.trans_le (one_le_weightValuation hF)).ne'
  simpa [(monomialWeight_pos hI).ne'] using nonneg_of_mem_ball (one_le_weightValuation hH) negative

variable {A : Type} [CommRing A] [IsDomain A] [Algebra K A] {x : ι → WittVector p A} {w η : ℝ}

open Classical in
variable (x) in
/-- The valuation that sends a polynomial to `exp (-e)`, where `e` is its order of vanishing at the
point `x` over a domain, coordinate `j` counting `p ^ j`. It is the norm on the disc of radius
`exp (-1)` about `x` for the trivial valuation, and the counterpart of `weightValuation`. -/
noncomputable abbrev orderValuation : Valuation (JetRing K ι n) ℝ≥0 := wittDiscNorm 1 x (-1)

/-- The order at `x` is at least `η` if and only if the derivatives of weight below `η` vanish. -/
theorem mem_ball_orderValuation : F ∈ (orderValuation x).ball K (-η) ↔
    ∀ I, monomialWeight p I < η → eval K n x (hasseDeriv p K I F) = 0 := by
  -- The left side says that `η ≤ |I|` whenever the Taylor coefficient `D_I F (x)` is not zero.
  have unfolded : F ∈ (orderValuation x).ball K (-η) ↔
      ∀ I, eval K n x (hasseDeriv p K I F) ≠ 0 → η ≤ monomialWeight p I := by
    simp [mem_ball_wittDiscNorm, coeff_translate, mem_ball_one]
  simp only [unfolded, ← not_lt, not_imp_not]

variable [CharP K p] [PerfectField K] [Infinite K]

/-- **The order is at most the weight over `p`.** Let `K` be infinite and perfect of characteristic
`p`, from here to the end of the section. Let `S` be a set of Witt coordinates that contains the
first ones, let `S ∪ {y}` be a lower set for one more coordinate `y`, and let `x` be a point over a
domain at which no nonzero polynomial of `K[S]` vanishes (`misses`). If a nonzero `F ∈ K[S][y]` has
weight at most `w` and order at least `η` at `x`, coordinate `j` counting `p ^ j` in both, then
`p η ≤ w`. -/
theorem mul_order_le_weight (misses : ∀ G ∈ supported K S, eval K n x G = 0 → G = 0)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) (hF : F ≠ 0)
    (hFS : F ∈ supported K (insert y S)) (weight_le : F ∈ (weightValuation p K ι n).ball K w)
    (order_ge : F ∈ (orderValuation x).ball K (-η)) : p * η ≤ w := by
  -- Otherwise `F` vanishes at `x`.
  classical
  by_contra! lt
  have pos : 0 < η := pos_of_mul_pos_right
    ((nonneg_of_mem_ball (one_le_weightValuation hF) weight_le).trans_lt lt) p.cast_nonneg
  have zero : eval K n x F = 0 := by simpa using mem_ball_orderValuation.1 order_ge 0 (by simpa)
  -- The elements of `K[S][y]` that vanish at `x` are the multiples of one prime `f`.
  let φ := rename (R := K) (Subtype.val : ↑(insert y S) → _)
  have mem_iff {G} : G ∈ supported K (insert y S) ↔ G ∈ φ.range := by rw [supported_eq_range_rename]
  obtain ⟨F, rfl⟩ : ∃ f, φ f = F := mem_iff.1 hFS
  obtain ⟨f, prime, zero_iff⟩ : ∃ f, Prime f ∧ ∀ g, eval K n x (φ g) = 0 ↔ f ∣ g := by
    have independent := algebraicIndependent_comp_subtype.2 misses
    simp only [φ, eval, aeval_rename] at zero ⊢
    exact independent.exists_prime_forall_aeval_eq_zero_iff_dvd
      (ne_zero_of_map hF <| ·.eq_zero_of_aeval_eq_zero F zero)
      (Set.subtypeInsertEquivOption hy).symm
  -- Write `F = f ^ k * g` with `g(x) ≠ 0`. As `g` has the order zero and a weight `≥ 0`, the prime
  -- has weight at most `w / k` and order at least `η / k`.
  obtain ⟨k, g, not_dvd, rfl⟩ := WfDvdMonoid.max_power_factor (ne_zero_of_map hF) prime.irreducible
  have g_ne : eval K n x (φ g) ≠ 0 := mt (zero_iff g).1 not_dvd
  have hk : k ≠ 0 := fun eq ↦ g_ne (by simpa [eq] using zero)
  rw [map_mul, map_pow] at weight_le order_ge
  have f_weight : φ f ∈ (weightValuation p K ι n).ball K (w / k) :=
    mem_ball_div_of_pow_mul_mem hk (one_le_weightValuation (ne_zero_of_map g_ne)) weight_le
  have order_zero : 1 ≤ orderValuation x (φ g) := by
    simpa [coeff_translate, one_apply_def, g_ne] using! le_supTerms 1 _ (translate n x (φ g)) 0
  have f_order : φ f ∈ (orderValuation x).ball K (-(η / k)) :=
    neg_div _ η ▸ mem_ball_div_of_pow_mul_mem hk order_zero order_ge
  -- Its derivatives of weight below this order vanish at `x`, so `f` divides them, so they are
  -- zero.
  have killed (I) (hI : I ≠ 0) (light : monomialWeight p I < η / k) :
      hasseDeriv p K I (φ f) = 0 := by
    obtain ⟨h, eq⟩ : ∃ h, φ h = hasseDeriv p K I (φ f) :=
      mem_iff.1 (hasseDeriv_mem_supported hS (mem_iff.2 ⟨f, rfl⟩) I)
    have h_zero : eval K n x (φ h) = 0 := eq ▸ mem_ball_orderValuation.1 f_order I light
    exact hasseDeriv_eq_zero_of_dvd hI (eq ▸ map_dvd φ ((zero_iff h).1 h_zero))
  -- So `f` involves only the first coordinates and lies in `K[S]`. But it vanishes at `x`.
  have mem : φ f ∈ supported K S := supported_mono first <|
    mem_supported_firstCoords_of_lt f_weight killed (by rw [← mul_div_assoc]; gcongr)
  exact hF (by simp [misses _ mem ((zero_iff f).2 dvd_rfl), hk])

/-! ### Removing the higher coordinates -/

/-- **One coordinate can be eliminated.** Let `S` contain the first coordinates `X_{l,0}`, and let
`S ∪ {y}`, `y ∉ S`, be a lower set. Let some `R ≠ 0` in `K[S][y]` vanish wherever `Q` vanishes to
order `θ`, with a ratio `C < p` of weight to order (`HasEliminant`). Then the ideal generated by
the derivatives `D_I Q` with `|I| < θ` has a nonzero member in `K[S]`, free of `y`. -/
theorem HasEliminant.exists_mem_supported_mem_span_hasseDeriv {γ θ C : ℝ}
    (h : HasEliminant (discsOfType p Q (γ, θ)) (insert y S) C) (lt : C < p)
    (first : firstCoords ι n ⊆ S) (hy : y ∉ S) (hS : IsLowerSet (insert y S)) :
    ∃ G ∈ supported K S, G ≠ 0 ∧
      G ∈ Ideal.span {D | ∃ I, monomialWeight p I < θ ∧ hasseDeriv p K I Q = D} := by
  -- Otherwise some prime `𝔮` above the ideal misses `K[S] \ {0}` as well.
  classical
  by_contra! misses
  obtain ⟨𝔮, prime, le, disjoint⟩ := Ideal.exists_le_prime_disjoint _
    ((supported K S).toSubmonoid ⊓ nonZeroDivisors _)
    (Set.disjoint_left.2 fun G mem hG ↦ misses G hG.1 (nonZeroDivisors.ne_zero hG.2) mem)
  -- At its generic point `x` the coordinates in `S` are independent, and `Q` has order `≥ θ`.
  obtain ⟨x, eval_x⟩ := exists_eval_eq (p := p) (Ideal.Quotient.mkₐ K 𝔮)
  have eq_zero_iff (G) : eval K n x G = 0 ↔ G ∈ 𝔮 := by
    rw [eval_x, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have independent (G) (hG : G ∈ supported K S) (zero : eval K n x G = 0) : G = 0 := by
    simpa [hG] using Set.disjoint_left.1 disjoint ((eq_zero_iff G).1 zero)
  have Q_mem : Q ∈ (orderValuation x).ball K (-θ) := mem_ball_orderValuation.2 fun I light ↦
    (eq_zero_iff _).2 (le (Ideal.subset_span ⟨I, light, rfl⟩))
  -- On a disc about `x` for the trivial valuation, type `(a, e)` means order at least `e`.
  let D : Disc p ι K n := { v := 1, x, σ := 0, ρ := 1, size_le _ _ _ := by simp [mem_ball_one] }
  have type_eq (a e) : D.ofType (a, e) = (orderValuation x).ball K (-e) := by simp [D, Disc.ofType]
  -- So the eliminant `R`, of weight at most `C η < p η`, has order `η` at `x`. This is too much.
  obtain ⟨η, pos, R, hRS, hR, small⟩ := h
  have R_mem : R ∈ (orderValuation x).ball K (-η) :=
    (type_eq ..).le (small.2 D ((type_eq ..).ge Q_mem))
  have order_le : p * η ≤ C * η :=
    mul_order_le_weight independent first hy hS hR hRS small.1 R_mem
  exact order_le.not_gt (mul_lt_mul_of_pos_right lt pos)

/-- Elimination of `t` coordinates, one at a time. Let `Q ≠ 0` have weight at most `γ > 0`, let the
lower set `S` contain all `X_{l,0}` and omit exactly `t` coordinates, and let `N > 0` and
`C = (N + 2) ^ (t + 2) < p`. Then for some `η > 0` some `R ≠ 0` in `K[S]` has weight at most `C η`
and vanishes to order `η` wherever `Q` vanishes to order `(t + 1) γ / N` (`HasEliminant`). Each
step costs `γ / N` of the order, and `C` is the ratio in `exists_eliminant`. -/
theorem exists_eliminant_of_isLowerSet [Finite ι] {γ N t : ℕ} (hQ : Q ∈ totalWeightLE p K n γ)
    (hQ₀ : Q ≠ 0) (hN : 0 < N) (hγ : 0 < γ) (hp : (N + 2) ^ (t + 2) < p)
    (first : firstCoords ι n ⊆ S) (hS : IsLowerSet S) (ht : Sᶜ.ncard = t) :
    HasEliminant (discsOfType p Q (γ, (t + 1) * (γ / N))) S ((N + 2) ^ (t + 2)) := by
  have self (θ) : Q ∈ smallOn (discsOfType p Q (γ, θ)) (γ, θ) :=
    ⟨mem_ball_weightValuation_natCast.2 hQ, fun _ ↦ id⟩
  induction t generalizing S with
  | zero =>
    have eq_univ : S = .univ := by simpa using (Set.ncard_eq_zero (Set.toFinite _)).1 ht
    exact exists_eliminant hN hγ hS ht (by simp [eq_univ]) hQ₀
      (Ideal.subset_span (by simpa using self _))
  | succ t ih =>
    -- Remove last a lowest coordinate `y` outside `S`.
    obtain ⟨y, lowest⟩ := Sᶜ.toFinite.exists_minimal (Set.nonempty_of_ncard_ne_zero (by omega))
    have compl_eq : (insert y S)ᶜ = Sᶜ \ {y} := by grind
    have lower : IsLowerSet (insert y S) := by
      simpa [← compl_eq] using hS.compl.erase fun _ ↦ lowest.eq_of_le
    have card_eq : (insert y S)ᶜ.ncard = t := by
      rw [compl_eq, Set.ncard_sdiff_singleton_of_mem lowest.prop, ht, t.add_sub_cancel]
    replace hp : (N + 2) ^ (t + 2) < p :=
      (Nat.pow_le_pow_right (N + 1).succ_pos (by omega)).trans_lt hp
    -- There is an eliminant in `K[S][y]`, of a ratio below `p`.
    have before :
        HasEliminant (discsOfType p Q (γ, (t + 1) * (γ / N))) (insert y S) ((N + 2) ^ (t + 2)) :=
      ih hp (first.trans (Set.subset_insert ..)) lower card_eq
    -- So the low derivatives of `Q`, which keep the order `γ / N`, generate a member of `K[S]`.
    obtain ⟨G, hGS, G_ne, mem⟩ :=
      before.exists_mem_supported_mem_span_hasseDeriv (mod_cast hp) first lowest.prop lower
    refine exists_eliminant hN hγ hS ht hGS G_ne (Ideal.span_mono ?_ mem)
    rintro _ ⟨I, light, rfl⟩
    exact hasseDeriv_mem_smallOn (self _) le_rfl (by push_cast; linarith)

end Descent

/-! ### Lowering the degree -/

section Lowering

variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] [CharP K p] [PerfectField K] [Finite ι]
  {n : ℕ} {F : JetRing K ι n}

/-- Let `q = p ^ f`. A nonzero polynomial in the first coordinates has a Hasse derivative of weight
at most `b q` that is a nonzero `q`-th power, where `b` is the number of all coordinates. -/
theorem exists_hasseDeriv_eq_pow (hF : F ≠ 0) (first : F ∈ supported K (firstCoords ι n)) (f : ℕ) :
    ∃ H ≠ 0, ∃ I,
      monomialWeight p I ≤ Nat.card (WittIndex ι n) * p ^ f ∧ hasseDeriv p K I F = H ^ p ^ f := by
  -- Divide the exponents by `q`: the term of `F` at `b` is `X ^ rem b` times the `q`-th power of a
  -- term `root b`.
  classical
  let rem (b : WittIndex ι n →₀ ℕ) := b.mapRange (· % p ^ f) (by simp)
  let root (b) := monomial (b ⌊/⌋ p ^ f) ((iterateFrobeniusEquiv K p f).symm (F.coeff b))
  have term (b) : monomial (rem b) 1 * root b ^ p ^ f = monomial b (F.coeff b) := by
    have divide : rem b + p ^ f • (b ⌊/⌋ p ^ f) = b := Finsupp.ext fun _ ↦ Nat.mod_add_div ..
    rw [monomial_pow, monomial_mul_monomial, divide, one_mul, ← iterateFrobeniusEquiv_def,
      RingEquiv.apply_symm_apply]
  -- The derivative at a heaviest remainder `I` treats `q`-th powers as constants. So it keeps only
  -- the terms with this remainder, and removes their factor `X ^ I`.
  obtain ⟨a, ha, heaviest⟩ := F.support.exists_max_image (monomialWeight p <| rem ·)
    (support_nonempty.2 hF)
  set I := rem a
  have lt (v) : I v < p ^ f := Nat.mod_lt _ (NeZero.pos _)
  let H := ∑ b ∈ F.support with rem b = I, root b
  refine ⟨H, fun zero ↦ ?ne, I, ?weight, ?deriv⟩
  case deriv =>
    rw [sum_pow_char_pow, Finset.sum_filter, congrArg (hasseDeriv p K I) F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    rw [← term, hasseDeriv_mul_pow_char_pow_of_lt lt, hasseDeriv_eq_coeff_taylor,
      coeff_taylor_monomial (heaviest b hb), boole_mul]
  case ne =>
    have terms : monomial I 1 * H ^ p ^ f =
        ∑ b ∈ F.support with rem b = I, monomial b (F.coeff b) := by
      rw [sum_pow_char_pow, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b hb ↦ (Finset.mem_filter.1 hb).2 ▸ term b
    refine mem_support_iff.1 ha ?_
    simpa [zero, NeZero.ne, coeff_sum, coeff_monomial, I] using congr(($terms.symm).coeff a)
  case weight =>
    have first_of_mem (v) (hv : v ∈ I.support) : (v.2 : ℕ) = 0 :=
      mem_supported.1 first ((mem_vars_iff_mem_support v).2 ⟨a, ha, Finsupp.support_mapRange hv⟩)
    calc monomialWeight p I
      _ ≤ I.support.card * p ^ f := Finset.sum_le_card_nsmul _ _ _ fun v hv ↦ by
        simpa [coordWeight, first_of_mem v hv] using (lt v).le
      _ ≤ Nat.card (WittIndex ι n) * p ^ f := by
        grw [← Set.ncard_le_card ↑I.support, Set.ncard_coe_finset]

/-- A bound for the ratio of weight to order gives a bound for the weight itself, after a power, a
Hasse derivative and a `p ^ f`-th root. If some `F ≠ 0` in the first coordinates has weight at
most `κ η` and vanishes to order `η > 0` on the discs of `𝒟` (`HasEliminant`), then some `H ≠ 0`
has weight at most `(b + 2) κ` and order one there, for `b` coordinates in all. Orders are meant as
bounds for norms on discs (`smallOn`). -/
theorem HasEliminant.exists_mem_smallOn_order_one {𝒟 : Set (Disc p ι K n)} {κ : ℝ}
    (h : HasEliminant 𝒟 (firstCoords ι n) κ) :
    ∃ H ≠ 0, H ∈ smallOn 𝒟 ((Nat.card (WittIndex ι n) + 2) * κ, 1) := by
  -- For `q = p ^ f > η` some `F ^ i` has an order between `(b + 1) q` and `(b + 2) q`.
  obtain ⟨η, hη, F, first, hF, small⟩ := h
  set b := Nat.card (WittIndex ι n)
  obtain ⟨f, large⟩ : ∃ f : ℕ, η < p ^ f :=
    pow_unbounded_of_one_lt _ (mod_cast (Fact.out : p.Prime).one_lt)
  let i := ⌊(b + 2) * p ^ f / η⌋₊
  have upper : i * η ≤ (b + 2) * p ^ f := (le_div_iff₀ hη).1 (Nat.floor_le (by positivity))
  have lower : (b + 2) * p ^ f < (i + 1) * η := (div_lt_iff₀ hη).1 (Nat.lt_floor_add_one _)
  -- A derivative `H ^ q` of this power keeps the order `q`.
  obtain ⟨H, ne, I, hI, deriv_eq⟩ :=
    exists_hasseDeriv_eq_pow (p := p) (pow_ne_zero i hF) (pow_mem first i) f
  have order_le : p ^ f ≤ i * η - monomialWeight p I := by
    rify at hI
    linarith
  have power : F ^ i ∈ smallOn 𝒟 (κ * (i * η), i * η) := by
    simpa [mul_left_comm] using SetLike.pow_mem_graded i small
  have hκ : 0 ≤ κ :=
    nonneg_of_mul_nonneg_left (nonneg_of_mem_ball (one_le_weightValuation hF) small.1) hη
  have deriv_mem : H ^ p ^ f ∈ smallOn 𝒟 (κ * ((b + 2) * p ^ f), p ^ f) :=
    deriv_eq ▸ hasseDeriv_mem_smallOn power (by gcongr) order_le
  exact ⟨H, ne, mem_smallOn_of_pow_mem (NeZero.ne (p ^ f))
    (by simpa [mul_comm, mul_left_comm] using deriv_mem)⟩

end Lowering

/-! ### The elimination theorem -/

variable {p : ℕ} [Fact p.Prime] {ι K : Type} [Field K] {m : ℕ} {Q : JetRing K ι (m + 1)}
  [CharP K p] [PerfectField K] [Infinite K] [Fintype ι] [Nonempty ι] {N θ : ℕ} (hN : 0 < N)
  (hθ : 0 < θ) (hQ : Q ≠ 0) (hp : eliminationDegree (Fintype.card ι * (m + 1)) N < p)
  (degree : Q ∈ totalWeightLE p K _ (N * θ))
include hN hθ hQ hp degree

local notation "κ" => eliminationDegree (Fintype.card ι * (m + 1)) N

/-- **Jet elimination on discs.** Over an infinite perfect field `K` of characteristic `p`, let
`Q ≠ 0` be a polynomial of weight at most `N θ` in the coordinates `0, …, m` of `r > 0` Witt
vectors, `N, θ > 0`, and `κ = (b N + 2) ^ (b + 2) < p`, where `b = r (m + 1)` is the number of
coordinates. Then some `H ≠ 0` of weight at most `κ`, a bound that depends neither on `p` nor on
`Q`, has type `(κ, 1)` on each disc where `Q` has type `(N θ, θ)`. So `H` vanishes where `Q` has
order at least `θ`; type `(y, η)` means log norm at most `y σ - η ρ` on a disc of radius `exp (-ρ)`
whose centre has log size at most `σ` (`smallOn`). -/
theorem exists_mem_smallOn_eliminationDegree :
    ∃ H ≠ 0, H ∈ smallOn (discsOfType p Q ((N * θ : ℕ), θ)) (κ, 1) := by
  -- Eliminate the `t < b` higher coordinates, each at the cost of the part `1 / (t + 1)` of the
  -- order: use `exists_eliminant_of_isLowerSet` with `N' = (t + 1) N` in place of `N`.
  let b := Nat.card (WittIndex ι (m + 1))
  let t := (firstCoords ι (m + 1))ᶜ.ncard
  let N' := (t + 1) * N
  have t_lt : t < b := Set.ncard_lt_card (by simp [Set.eq_univ_iff_forall])
  have order_eq : (t + 1) * ((N * θ : ℕ) / N' : ℝ) = θ := by
    push_cast [N']
    field
  -- The ratio `(N' + 2) ^ (t + 2)` of the eliminant and the factor `b + 2` of the roots fit in `κ`.
  have le_κ : (b + 2) * (N' + 2) ^ (t + 2) ≤ κ :=
    calc _ ≤ (b * N + 2) * (b * N + 2) ^ (b + 1) := by
          gcongr (?_ + 2) * (?_ * N + 2) ^ ?_ <;> nlinarith
      _ = κ := by simp [b, eliminationDegree, pow_succ' _ (_ + 1)]
  have ratio_lt : (N' + 2) ^ (t + 2) < p :=
    ((Nat.le_mul_of_pos_left _ (by omega)).trans le_κ).trans_lt hp
  have eliminant : HasEliminant (discsOfType p Q ((N * θ : ℕ), θ)) (firstCoords ι (m + 1))
      ((N' + 2) ^ (t + 2)) :=
    order_eq ▸ exists_eliminant_of_isLowerSet degree hQ (by positivity) (by positivity) ratio_lt
      le_rfl isLowerSet_firstCoords rfl
  -- Derivatives and roots turn the eliminant in the first coordinates into `H`, of type
  -- `((b + 2) (N' + 2) ^ (t + 2), 1)`.
  obtain ⟨H, ne, mem⟩ := eliminant.exists_mem_smallOn_order_one
  exact ⟨H, ne, smallOn_mono (mod_cast le_κ) le_rfl mem⟩

/-- **Jet elimination.** Let `K` be an infinite perfect field of characteristic `p`. Let `Q ≠ 0`
over `K` have weight at most `N θ` in the coordinates `0, …, m` of `r > 0` Witt vectors, `N, θ > 0`,
`b = r (m + 1)` and `κ = (b N + 2) ^ (b + 2) < p`. Then some `h ≠ 0` of degree at most `κ` has
`h(x₀) = 0` at each point `x` over `K` where `Q` has order at least `θ`; here `x₀` lists the first
coordinates `(x l)₀`. More generally, let `v` be a valuation of a `K`-algebra `S`, trivial on `K`,
let `σ, ρ ≥ 0`, and let `log v((x l)_j) ≤ σ p ^ j`. If the Taylor coefficients of `Q` at `x` of
weight below `θ` have log value at most `θ (N σ - ρ)` (`HasOrderAt`), then
`log v(h(x₀)) ≤ κ σ - ρ`. -/
theorem jet_elimination :
    ∃ h : MvPolynomial ι K, h ≠ 0 ∧ h.totalDegree ≤ κ ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (v : Valuation S ℝ≥0) [v.IsTrivialOn K]
        {x : ι → WittVector p S} {σ ρ : ℝ}, 0 ≤ σ → 0 ≤ ρ → (∀ l, v.WittSizeLE K (m + 1) σ (x l)) →
          v.HasOrderAt x θ (θ * (N * σ - ρ)) Q →
          aeval (fun l ↦ (x l).coeff 0) h ∈ v.ball K (κ * σ - ρ) := by
  -- As `κ < p`, the polynomial `H` of the version on discs involves only the first coordinates. So
  -- it comes from `h`, which has `X_l` for `X_{l,j}`.
  obtain ⟨H, ne, weight_le, small⟩ :=
    exists_mem_smallOn_eliminationDegree hN hθ hQ hp degree
  let h := rename Sigma.fst H
  have eq : rename (⟨·, 0⟩) h = H := (rename_rename ..).trans <| rename_eq_self_of_lt (d := 1)
    weight_le (fun I hI ↦ by simp [(monomialWeight_pos hI).ne']) (by simpa)
  have degree_le : h.totalDegree ≤ κ := (totalDegree_rename_le ..).trans
    (totalDegree_le_of_mem_totalWeightLE (mem_ball_weightValuation_natCast.1 weight_le))
  refine ⟨h, ne_zero_of_map (eq.trans_ne ne), degree_le, fun S _ _ v _ x σ ρ hσ hρ hx order ↦ ?_⟩
  have value_eq : aeval (fun l ↦ (x l).coeff 0) h = eval K _ x H := by
    rw [← eq]
    simp [eval, aeval_rename, Function.comp_def]
  -- On the disc of radius `exp (-ρ)` about `x` first `Q` is small, by Schwarz's lemma, then `H`.
  -- Read this at the centre, where the value is the constant term of the Taylor expansion.
  let D : Disc p ι K (m + 1) := { v, x, σ := .mk σ hσ, ρ := .mk ρ hρ, size_le := hx }
  have on_unit_disc : Q ∈ (v.wittDiscNorm x 0).ball K ((N * θ : ℕ) * σ) :=
    mem_ball_wittDiscNorm_of_mem_totalWeightLE hσ hx hσ degree
  have Q_mem : Q ∈ D.ofType ((N * θ : ℕ), θ) :=
    HasOrderAt.mem_ball (order.mono (le_of_eq (by simp [D]; ring))) hρ on_unit_disc
  have on_disc : H ∈ D.ofType (κ, 1) := small D Q_mem
  simpa [D, value_eq, coeff_translate] using mem_ball_wittDiscNorm.1 on_disc 0

end WittJet
