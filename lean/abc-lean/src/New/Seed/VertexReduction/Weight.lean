import Mathlib

/-!
# Weights modulo one

This file sets up the ring of entries of vertex models and its evaluation in `ℝ / ℤ`. Step 1 (Seed)
writes a number as a sum over graphs of powers of `-1/2`, shrinks the graphs while it drops terms
that are integers or tiny, and reaches a number near itself plus `1/2` modulo one. Extra variables
keep the accounts. A *weight* is a real Laurent polynomial (`Weight c`); its exponents
are *counters*, which add up over the sites of a graph, and *caps* in `ℕ` bound them from above.
The *reading* (`Weight.read`) adds modulo one the coefficients at exponents within the caps.
A *term* is `(-2) ^ (-q)` times a monomial with first exponent `q`. If `q + χ ≥ 2 n` at each site,
for a second exponent `χ`, the *credit*, then the cap `n V` on both ignores all graphs with more
than `V` sites. To reduce vertices is to lower `V` at a small error.

A reduction step cuts the graph into bounded pieces (*patches*) and redraws them by the patch lemma;
the head of `VertexReduction.Defs` has the idea, with numbers. Let a patch have `ℓ` *ports* (darts
that leave it) and the entry `f / (-2) ^ q`, with an integer `f`. It is written as a sum of parts
`(-2) ^ (j - q) * g / (-2) ^ p` (`VertexReduction.PatchReplacement`). Three new counters are put in
front of the old ones, so that the exponents are `q', χ', π, q, χ, …`. They get one cap, and `h` is
the price of a new vertex. The main result is the second row.

| counter      | a patch adds  | the cap drops                             |
|--------------|---------------|-------------------------------------------|
| `π`, ports   | `h ℓ`         | nothing (`DiscModel.read_patchValue_eq`)  |
| `χ'`, credit | `h ℓ - q + j` | integers (`read_cons_of_mem_twoAdic`)     |
| `q'`, halves | `q - j + p`   | tiny terms (`VertexReduction.Truncation`) |
-/

open Finset AddMonoidAlgebra
open Matrix (vecCons vecTail)

namespace PlaneNet

/-- The integer exponent vector of a Laurent monomial in `c` variables. Its entries are called
counters, as they add up when monomials are multiplied. -/
abbrev Exponent (c : ℕ) := Fin c → ℤ

/-- A weight: a real Laurent polynomial in `c` variables. Weights are the entries of tables of
vertex models; the variables count quantities over the sites of a configuration. -/
abbrev Weight (c : ℕ) := AddMonoidAlgebra ℝ (Exponent c)

variable {c m X : ℕ} {q a : ℤ} {τ : Exponent c} {cap : Fin c → ℕ}

variable (q τ) in
/-- The monomial with the exponents `τ` and the coefficient `1 / (-2) ^ q`; here `q` need not be one
of the exponents. As `q` varies, its integer multiples are the monomials with dyadic rational
coefficients. The base is `-2` since every integer, of either sign, is a sum of different powers
of `-2`. -/
noncomputable def dyadic : Weight c := single τ ((-2) ^ (-q))

/-- A term: the monomial with the exponents `τ` and the coefficient `1 / (-2) ^ q`, where `q` is the
first exponent. -/
noncomputable abbrev term (τ : Exponent (c + 1)) : Weight (c + 1) := dyadic (τ 0) τ

/-- In a product of two dyadic monomials the powers of `-1/2` and the exponents add. -/
theorem dyadic_mul {q' τ'} : dyadic q τ * dyadic q' τ' = dyadic (q + q') (τ + τ') := by
  simp [dyadic, zpow_add₀, -neg_add_rev, neg_add]

/-- A product of terms is the term with the sum of the exponents. -/
theorem prod_term {J : Type} (s : Finset J) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, term (τ j) = term (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp only [prod_cons, sum_cons, term, dyadic_mul, Pi.add_apply, *]

/-- A factor `(-2) ^ m` cancels against the denominator. -/
theorem neg_two_pow_mul_smul_dyadic : ((-2) ^ m * a) • dyadic q τ = a • dyadic (q - m) τ := by
  simp [dyadic, zpow_sub₀, div_eq_mul_inv, mul_assoc, mul_left_comm]

/-- The vectors between `-X` and `X` are those whose entries have absolute value at most `X`. -/
theorem Exponent.mem_Icc : τ ∈ Icc (-X : Exponent c) X ↔ ∀ i, |τ i| ≤ X := by
  simp [Pi.le_def, abs_le, forall_and]

instance : Nonempty (Icc (-X : Exponent c) X) := ⟨0, by simp⟩

/-- There are `(2 X + 1) ^ c` exponent vectors with entries of absolute value at most `X`. -/
theorem Exponent.card_Icc : #(Icc (-X : Exponent c) X) = (2 * X + 1) ^ c := by
  simp [Pi.card_Icc]
  congr
  omega

namespace Weight

/-! ### Reading modulo one -/

variable (cap) in
/-- The reading with the caps (upper bounds) `cap`: the sum modulo one of the coefficients of the
monomials none of whose exponents exceeds its cap. In one variable with the cap `1`,
`3 - X / 2 + X ^ 2 / 4` reads `1 / 2`. -/
noncomputable def read : Weight c →+ UnitAddCircle :=
  .mk' (·.coeff.sum fun τ x => if ∀ i, τ i ≤ cap i then (x : UnitAddCircle) else 0)
    (by simp [Finsupp.sum_add_index', ite_add_zero])

/-- The ring homomorphism that puts the first variable equal to `1`, that is, drops the first
counter. -/
noncomputable def forget : Weight (c + 1) →+* Weight c :=
  mapDomainRingHom ℝ (.mk' (· ∘ .succ) fun _ _ => rfl)

/-- A monomial reads as its coefficient if it is within the caps, and as zero otherwise. -/
@[simp] theorem read_dyadic : read cap (dyadic q τ) =
    if ∀ i, τ i ≤ cap i then (((-2) ^ (-q) : ℝ) : UnitAddCircle) else 0 := by
  simp [read, dyadic]

/-- Dropping the first counter leaves the coefficient unchanged. -/
@[simp] theorem forget_dyadic {τ : Exponent (c + 1)} :
    forget (dyadic q τ) = dyadic q (vecTail τ) :=
  mapDomain_single

/-- A power of `-2` with an exponent `a ≥ 0` is an integer, so it vanishes in `ℝ / ℤ`. -/
theorem coe_neg_two_zpow_eq_zero (ha : 0 ≤ a) : (((-2) ^ a : ℝ) : UnitAddCircle) = 0 := by
  lift a to ℕ using ha
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨(-2) ^ a, by simp⟩

/-- A cap on the first exponent of a monomial changes nothing if, within the other caps, this
exponent is within its cap. -/
theorem read_cons_dyadic {τ : Exponent (c + 1)} (kept : (∀ i, vecTail τ i ≤ cap i) → τ 0 ≤ m) :
    read (vecCons m cap) (dyadic q τ) = read cap (dyadic q (vecTail τ)) := by
  have within : (∀ i, τ i ≤ vecCons m cap i) ↔ ∀ i, vecTail τ i ≤ cap i :=
    Fin.forall_fin_succ.trans (and_iff_right_of_imp kept)
  simp only [read_dyadic, within]

/-- If `I * m ≤ V`, the caps `V` keep a product of `I` terms with the exponents `a j ≤ m` and `m`,
so it reads as its coefficient. This shows that the caps of `DiscModel.valueModOne` drop nothing
before the vertices are reduced. -/
theorem read_prod_term {I V : ℕ} {a : Fin I → ℕ} (ha : ∀ j, a j ≤ m) (hV : I * m ≤ V) :
    read ![V, V] (∏ j, term ![a j, m]) = (∏ j, ((-2) ^ a j)⁻¹ : ℝ) := by
  have halves : ∑ j, a j ≤ V := by grw [ha, Fin.sum_const, smul_eq_mul, hV]
  zify at hV
  simp [prod_term, halves, hV, prod_pow_eq_pow_sum, ← Nat.cast_sum]

/-! ### New counters

A patch with `ℓ` ports has an entry `f / (-2) ^ q` times a monomial, with an integer `f`. Let each
port bring a fixed amount to a new exponent `π` (`portTerm`), and write the entry as a fraction with
the denominator `(-2) ^ π`. When the patch is redrawn, `f` becomes a sum of integer digits times
powers `(-2) ^ j`. The numerator of such a part has `χ = π - q + j` factors `2`, which a further
exponent, the new credit, records (`twoAdic`). -/

/-- The term with the exponents `τ`, times the power `m` of a new first variable. This variable
counts the ports (darts that leave a patch) when a plane graph is divided into patches. -/
noncomputable abbrev portTerm (m : ℕ) (τ : Exponent (c + 1)) : Weight (c + 2) :=
  dyadic (τ 0) (vecCons m τ)

/-- In a product of terms with a count of ports, the counts and the exponents add. -/
theorem prod_portTerm {J : Type} (s : Finset J) (m : J → ℕ) (τ : J → Exponent (c + 1)) :
    ∏ j ∈ s, portTerm (m j) (τ j) = portTerm (∑ j ∈ s, m j) (∑ j ∈ s, τ j) := by
  induction s using Finset.cons_induction with
  | empty => simp [dyadic, one_def]
  | cons => simp [portTerm, dyadic_mul, *]

/-- Weights with the first exponents `χ, π` (`τ 0, τ 1`) whose coefficients are multiples of
`2 ^ (χ - π)`: the subring generated by the monomials `dyadic (π - χ) τ`. Read a coefficient as a
fraction with the denominator `(-2) ^ π` whose numerator has at least `χ` factors `2`; it is an
integer if `χ ≥ π`. -/
noncomputable def twoAdic : Subring (Weight (c + 2)) :=
  .closure (.range fun τ => dyadic (τ 1 - τ 0) τ)

/-- **Dropping integers.** Let the coefficients of `w` at the first exponents `χ, π` be multiples of
`2 ^ (χ - π)` (`twoAdic`). If `χ` gets the same cap `cap 0` as `π`, this drops monomials with
integer coefficients only, which vanish modulo one. So the reading (`read`) is that of `w` with the
first variable put to `1`. -/
theorem read_cons_of_mem_twoAdic {cap : Fin (c + 1) → ℕ} {w} (mem : w ∈ twoAdic) :
    read (vecCons (cap 0) cap) w = read cap (forget w) := by
  -- Both sides are additive in `w`, so check this on products of generators. These are generators.
  refine AddMonoidHom.eqOn_closure (g := (read _).comp forget.toAddMonoidHom)
    (fun x product => ?_) (Subring.mem_closure_iff.1 mem)
  obtain ⟨τ, rfl⟩ : ∃ τ : Exponent _, dyadic (τ 1 - τ 0) τ = x := by
    induction product using Submonoid.closure_induction with
    | mem _ generator => exact generator
    | one => exact ⟨0, by simp [dyadic, one_def]⟩
    | mul _ _ _ _ left right =>
      obtain ⟨⟨τ, rfl⟩, τ', rfl⟩ := left, right
      exact ⟨τ + τ', by simp [dyadic_mul, add_sub_add_comm]⟩
  change read _ (dyadic _ τ) = read _ (forget (dyadic _ τ))
  rw [forget_dyadic]
  obtain low | high := le_total (τ 0) (τ 1)
  · -- Within the cap on `π` we have `χ ≤ π ≤ cap 0`.
    exact read_cons_dyadic fun within => low.trans (within 0)
  · -- The coefficient is an integer.
    simp [coe_neg_two_zpow_eq_zero (sub_nonneg.2 high)]

end Weight

end PlaneNet
