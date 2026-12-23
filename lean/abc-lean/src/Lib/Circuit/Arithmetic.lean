import Lib.Circuit.Logic

/-!
# Addition and comparison by Boolean circuits

The tests of step 1 (Seed) count the elements of multisets, add up exponents and sort; this file
gives circuits for that. Numbers below `2 ^ t` are written by their `t` binary digits. A circuit *of
level* `s` has at most `σ s` gates of `ℓ + 8` bits each (`HasCircuitOfLevel`), where the bounds
`σ s` (`GrowthScale`) are each at least the square of the one before.

Let `t ≤ σ s`. Then the sum modulo `2 ^ t` of two such numbers `a`, `b` has a circuit whose level
exceeds `s` by a constant (`HasCircuitOfLevel.add`): compute the carries one after the other. So has
the test `a < b` (`lt`), since it holds exactly when `(2 ^ t - 1 - a) + b` overflows. Codewords are
compared as numbers (`codeOrder_lt`). All this is used in `Lib.Circuit.FirstOrder`, to compare
cardinalities, in `Lib.Circuit.Sort` and in `New.Seed.Diagonalization`.
-/

namespace Circuit

variable {γ : Type} [HasCode γ] {ℓ s t : ℕ} {σ : GrowthScale} {a : γ → Fin (2 ^ t)}

namespace HasCircuitOfLevel

/-- If a number has a circuit of level `s`, then so has each of its binary digits. -/
@[fun_prop] theorem testBit (ha : HasCircuitOfLevel ℓ σ s a) (i : ℕ) :
    HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i := by
  obtain low | high := lt_or_ge i t
  · exact ha.bit ⟨i, low⟩
  · exact (const false).congr fun x => Nat.testBit_lt_two_pow ((a x).2.trans_le (by gcongr))

/-- If a number has at most `σ s` binary digits, each with a circuit of level `s`, then it has a
circuit of level `s + 1`. -/
theorem of_testBit (h : ∀ i < t, HasCircuitOfLevel ℓ σ s fun x => (a x).1.testBit i)
    (short : t ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 1) a :=
  of_bits (fun p => h p.1 p.2) (by simpa)

/-- The carry into the digit `i ≤ σ s` of the sum of two numbers `a`, `b` has a circuit of level
`s + 4`. This carry says whether `2 ^ i ≤ a % 2 ^ i + b % 2 ^ i`. -/
theorem carry {i} (le : i ≤ σ s) : HasCircuitOfLevel ℓ σ (s + 4)
    fun ((a, b) : Fin (2 ^ t) × Fin (2 ^ t)) => BitVec.carry i (.ofFin a) (.ofFin b) false := by
  -- A carry is the majority of two digits and the carry before it.
  let next (a b : Fin (2 ^ t)) (j) := Bool.atLeastTwo (a.1.testBit j) (b.1.testBit j)
  have value (i a b) : BitVec.carry i (.ofFin a) (.ofFin b) false =
      (List.range i).reverse.foldr (next a b) false := by
    induction i <;> simp_all [next, List.range_succ, BitVec.carry_succ]
  have step (j) : HasCircuitOfLevel ℓ σ (s + 3) fun ((a, b), c) => next a b j c :=
    (table fun ((u, v), c) => Bool.atLeastTwo u v c).comp
      (((id.fst.fst.testBit j).prodMk (id.fst.snd.testBit j)).prodMk id.snd)
  simp only [value]
  exact foldr step _ _ (by rw [List.length_reverse, List.length_range]; level)

/-- **Addition.** The sum modulo `2 ^ t` of two numbers with `t ≤ σ s` binary digits has a circuit
of level `s + 9`. -/
@[fun_prop] theorem add (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 9) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 + z.2 := by
  -- Each digit of the sum is the parity of two digits and a carry.
  refine of_testBit (fun i low => ?_) (by level)
  have parity : HasCircuitOfLevel ℓ σ s fun (u, v) => u ^^ v := table _
  have digit (a b : Fin (2 ^ t)) : (a + b).1.testBit i =
      (a.1.testBit i ^^ (b.1.testBit i ^^ BitVec.carry i (.ofFin a) (.ofFin b) false)) :=
    BitVec.getLsbD_add low (.ofFin a) (.ofFin b)
  simp only [digit]
  first_order [parity, carry (ℓ := ℓ) (t := t) (low.le.trans short)]

/-- **Comparison.** A circuit of level `s + 6` compares two numbers with `t ≤ σ s` binary digits. -/
@[fun_prop] theorem lt (short : t ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 6) fun z : Fin (2 ^ t) × Fin (2 ^ t) => z.1 < z.2 := by
  -- Negating the digits of `a` gives `2 ^ t - 1 - a`. Adding this to `b` overflows if and only if
  -- `a < b`.
  have complement : HasCircuitOfLevel ℓ σ (s + 2) (Fin.rev : Fin (2 ^ t) → _) :=
    of_testBit (fun i low => ((table (!·)).comp (id.testBit i)).congr fun a => by
      simp [Nat.testBit_two_pow_sub_succ, low]) (by level)
  have lt_iff (a b : Fin (2 ^ t)) : a < b ↔ BitVec.carry t (.ofFin a.rev) (.ofFin b) false := by
    simp [BitVec.carry_width]
    omega
  simpa only [lt_iff] using
    (table (· = true)).comp ((carry short).comp ((complement.comp id.fst).prodMk id.snd))

/-- The sum, entry by entry, of two vectors of at most `σ s` numbers with `t ≤ σ s` binary digits
has a circuit of level `s + 12`. -/
@[fun_prop] theorem add_pi {J : Type} [Fintype J] (short : t ≤ σ s) (few : Fintype.card J ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 12) fun z : (J → Fin (2 ^ t)) × (J → Fin (2 ^ t)) => z.1 + z.2 := by
  simp only [Pi.add_def]
  first_order

/-- If codes have at most `σ s` bits, then a circuit of level `s + 7` compares two codewords: read
them as numbers. -/
theorem codeOrder_lt (short : size γ ≤ σ s) :
    HasCircuitOfLevel ℓ σ (s + 7) fun z : γ × γ => (codeOrder γ).lt z.1 z.2 := by
  have number {r} : HasCircuitOfLevel ℓ σ r fun x : γ =>
      Fin.ofBits (Circuit.paddedCode (size γ) x) := paddedCode.copy (·, ()) (by simp [code])
  exact (lt short).comp ((number.comp id.fst).prodMk (number.comp id.snd))

end HasCircuitOfLevel

end Circuit
