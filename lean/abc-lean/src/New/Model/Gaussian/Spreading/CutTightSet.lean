import New.Model.Gaussian.Spreading.TightSets

/-!
# Cutting a tight set

This file proves the main step of the contraction lemma of step 3 (`Spreading.Contraction`); only
that file reads it, and it can be skipped at first. The setting is `𝒩 : PointedSpread F`
(`Spreading.TightSets`): Liouville's log bounds `P`, with the coefficient `λ` of the log mass,
survive copying each leg at `p` to `p + k p`; a point `q` is chosen, and `𝒩.copies = q + k q`. A
message is a tensor with its `P` and a function with `m` values known at `q`; to tell it to a set
(`told`) is to refine the partitions there by its fibres. A set `S` has the *price* `r` if the log
size is at most `P + r log m` after any message is told to it, and is *tight* if it has the price
`V(S) - λ`, for the GHZ rate `V`.

Main result (`IsTight.hasPrice_of_not_isTight`), for homogeneous `F`: let a convex tight set `S` be
the union of `R ⊇ q + k q` and `B` (in use a small cap `B` and the rest `R`). If `R` is not tight,
then `B` has the price `V(B)`. The idea is that `B` can be told a message `a` with `n` values in the
form of a row number of a table, and a row number is a random index, which costs `V(B) log n`.

Take messages `σ` whose values are *tables* `I → M`. Tell `R` the table, and `B` a random index `i`
and all entries but the `i`-th (`withheld`). With two entries of one bit each, `R` knows `(u₀, u₁)`
and `B` knows `i` and `u_(1 - i)`. The *excess* is the log size less the `baseline`, which is what a
table of independent random entries costs at most (`size_tableLayout_le`). For fixed `M` the excess
is bounded, as `S` is tight (`excessLE_of_isTight`). For a table with one entry it says how far `R`
is from being tight.

Suppose that `a`, told to `B`, has a log size well above `P + V(B) log n`. Let `σ` be the row with
the number given by `a` of a table with `n` rows, the others random (`hide`). Sort the samples by
the row of the index.
* The row of `σ`: the excess is well above that of `σ`, as the index tells `B` the value of `a`
  (`mul_le_size_ownRow`).
* The other rows: the excess is at most `y = (V(S) - λ) log n`, the price of telling `a` to `S`
  (`size_otherRow_le`).

The first tensor is the whole less the second. So if `x + 1` bounds all excesses and `x ≥ y`, then
`x` bounds them too (`excessLE_of_hide`). Hence no excess is above `y` (`excessLE_of_costly`), and
`R` is tight.
-/

open Finset Tensor Real TopologicalSpace NumberField
open Fintype (card)

noncomputable section

namespace Gaussian.PointedSpread

open Layout Message Classical

variable {K : Type} [Field K] [NumberField K] {F : GeodesicFunctional (𝓞 K)} {𝒩 : PointedSpread F}

variable {M I : Type} {n : ℕ}

/-- Two pairs of a table `I → M` and an index are equivalent if they have the same index and the
same entries at all other indices. -/
@[simps] def eqOffIndex : Setoid ((I → M) × I) :=
  ⟨fun x y => x.2 = y.2 ∧ ∀ j ≠ x.2, x.1 j = y.1 j, by simp, by grind, by grind⟩

/-- The layout on pairs of a table and an index `i` in which `R` knows the table, and `B` knows `i`
and the entries off `i`. -/
abbrev tableLayout (R B : NonemptyCompacts Plane) : Layout ((I → M) × I) :=
  (on B fun _ => eqOffIndex).refineByFibres Prod.fst R

/-- The table with `u` in the row `α` and the rows of `w`, in their order, in the other rows. -/
def insertRow (α : Fin (n + 1)) (u : I → M) (w : Fin n × I → M) : Fin (n + 1) × I → M :=
  Function.uncurry (α.insertNth u w.curry)

section
variable {R B : NonemptyCompacts Plane} {p : Plane} {α α' : Fin (n + 1)} {u u' : I → M}
  {w w' : Fin n × I → M} {i i' : I}

/-- If an entry of the row `α` is withheld, the other rows are known on `R ∪ B`. -/
theorem partitionAt_of_insertRow (same : (tableLayout R B).partitionAt p
    (insertRow α u w, α, i) (insertRow α u' w', α, i')) :
    (tableLayout R B).partitionAt p (u, i) (u', i') ∧ (p ∈ R ⊔ B → w = w') := by
  simp [insertRow, funext_iff, Fin.forall_iff_succAbove α] at same ⊢
  tauto

/-- If `α` and the row `α` are known on `R ∪ B`, to withhold an entry of another row is to
withhold it from the table of the other rows. -/
theorem partitionAt_insertRow {γ γ'} (row : p ∈ R ⊔ B → (α, u) = (α', u'))
    (others : (tableLayout R B).partitionAt p (w, γ, i) (w', γ', i')) :
    (tableLayout R B).partitionAt p
      (insertRow α u w, α.succAbove γ, i) (insertRow α' u' w', α'.succAbove γ', i') := by
  -- On the support both tables have the same row `u` at the same place `α`.
  refine partitionAt_of_mem_imp fun hp : p ∈ B ⊔ R => ?_
  cases row hp.symm
  simpa [insertRow, funext_iff, Fin.forall_iff_succAbove α] using others

end

variable [Fintype M] [Fintype I]

/-- **A table with one entry withheld.** The samples are pairs of a table `u : I → M` and an index
`i ∈ I`, all with coefficient one; `R` knows `u`, and `B` knows `i` and the entries `u j` for
`j ≠ i` (`tableLayout`). Let `F` be homogeneous and `R ∪ B` convex. For the GHZ rate `V`, the log
size is at most that of the table on `R ∪ B` plus that of the index on `B`, less
`(V(R ∪ B) - V(R)) log #M` for the entry that is kept from `B`. -/
theorem size_tableLayout_le [F.IsHomogeneous] [DecidableEq I] [Nonempty M]
    {R B : NonemptyCompacts Plane} (convex : Convex ℝ (R ∪ B : Set Plane)) :
    (tableLayout R B).size F (1 : (I → M) × I → 𝓞 K) ≤
      exp (F.ghzRateOn (R ⊔ B) * log (card (I → M)) + F.ghzRateOn B * log (card I) -
        (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) := by
  -- By convexity `R + B ⊆ (R ∪ B) + C` for some `C ⊆ R ∩ B`, and rates add.
  obtain ⟨C, left, right, sum_le⟩ := NonemptyCompacts.exists_add_le_sup_add convex
  have rates : F.ghzRateOn B - F.ghzRateOn C ≤ F.ghzRateOn (R ⊔ B) - F.ghzRateOn R := by
    linarith [F.ghzRateOn_mono sum_le, F.ghzRateOn_add R B, F.ghzRateOn_add (R ⊔ B) C]
  cases isEmpty_or_nonempty I
  · -- There are no samples, so the weights are zero and so is the size.
    grw [Subsingleton.elim 1 ((0 : 𝓞 K) • 0), size_smul_le]
    simp [exp_nonneg]
  -- In `N` the table is known on `R` and the index `i` on `B`. Tell `B` the other entries, numbered
  -- by a fixed set `J`; the points of `C` know them.
  inhabit I
  let N := (discreteOn R (I → M)).prod (discreteOn B I)
  let J := {j : I // j ≠ default}
  let c : (I → M) × I → J → M := fun (u, i) j => u (Equiv.swap default i j.1)
  have finer (p) : (N.refineByFibres c B).partitionAt p ≤ (tableLayout R B).partitionAt p := by
    rintro ⟨u, i⟩ ⟨u', i'⟩ ⟨⟨table, index : _ → i = i'⟩, others : _ → c (u, i) = c (u', i')⟩
    refine ⟨fun hp => ⟨index hp, fun j (ne : j ≠ i) => show u j = u' j from ?_⟩, table⟩
    simpa [c, ← index hp] using congrFun (others hp) ⟨Equiv.swap default i j, by grind⟩
  calc _ ≤ (N.refineByFibres c B).size F 1 := size_le_of_partitionAt F finer
    _ ≤ N.size F 1 * exp ((F.ghzRateOn B - F.ghzRateOn C) * log (card (J → M))) :=
        size_refineByFibres_le_mul_exp_sub F (le := right) fun _ hp _ _ ⟨table, index⟩ =>
          congrArg c (Prod.ext (table (left hp)) (index (right hp)))
    _ ≤ _ := by
        grw [show N.size F 1 = _ from size_prod_discreteOn F _ 1 B, size_discreteOn, rates]
        simp [J, ← exp_add, Fintype.card_pos]
        linarith

namespace Message

variable (σ : 𝒩.Message (I → M)) (a : 𝒩.Message (Fin (n + 1)))
  (R B : NonemptyCompacts Plane)

/-- Let the values of the message `σ` be functions `I → M`, called tables. On pairs of a sample and
an independent index `i ∈ I`, refine the partitions of the copied legs on `R` by the table, and on
`B` by `i` and the entries off `i`: one entry is withheld from `B`. If `I` is a point, only the
partitions on `R` are refined (`σ.told R`). Such layouts lie between telling `R`, which is not
tight, and telling `R ∪ B`, which is. -/
abbrev withheld : Layout (σ.Ω × I) :=
  (σ.partitions.spread 𝒩.Q 𝒩.k).twistedProd σ.value (tableLayout R B)

/-- The log size that `σ.withheld R B` has at most if the entries of the table are independent and
random (`size_tableLayout_le`); what the true log size has above it is called the *excess*. It is
the log bound `P` of `σ`, plus `V(R ∪ B) - λ` times the log of the number of tables, as for a tight
set `R ∪ B`, plus `V(B) log #I` for the index, less `(V(R ∪ B) - V(R)) log #M` because one entry is
kept from `B`. Here `V = F.ghzRateOn`. For a table with one entry it is the bound that would make
`R` tight. -/
def baseline : ℝ := σ.P + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (card (I → M)) +
  F.ghzRateOn B * log (card I) - (F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)

/-- The excess of `σ`, the log size of `σ.withheld R B` less the `baseline`, is at most `x`. -/
abbrev ExcessLE (x : ℝ) : Prop := (σ.withheld R B).size F (σ.weight ·.1) ≤ exp (σ.baseline R B + x)

variable [Nonempty M]

/-- For messages `a` with `n + 1` values and `σ` with values in tables, a message with larger
tables. The tensor is the product of `a`, `σ` and an independent table `w` of `n` rows known at `q`.
The value is the table with the value of `σ` in the row that `a` names, and `w` in the other rows.
A point that does not know `a` does not know which row comes from `σ`. -/
abbrev hide : 𝒩.Message (Fin (n + 1) × I → M) :=
  ((a.prod σ).prod (bareIndex 𝒩 (Fin n × I → M))).map fun ((α, u), w) => insertRow α u w

variable {R B}

/-- If `R ∪ B` is tight (`IsTight`), the excess is at most `(V(R ∪ B) - V(R)) log #M`, for all
nonempty `I` and all `σ`. -/
theorem excessLE_of_isTight [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B)) :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M)) :=
  -- Tell `B` the whole table.
  calc
    _ ≤ ((σ.told (R ⊔ B)).prod (discreteOn B I)).size F (σ.weight ·.1) :=
        size_le_of_partitionAt F (by simp +contextual [or_imp])
    _ ≤ _ := by grw [size_prod_discreteOn, tight _ σ, ← exp_add, baseline, sub_add_cancel]

variable [F.IsHomogeneous]

/-- **The index names the value of `a`.** Put the table of `σ` into the row with the number `a` of a
larger table whose other rows are random (`hide`), and keep from `B` the entry at a random index
(`withheld`). On the samples whose index lies in the row `a` the set `B` knows `a`. With the weights
zero on the other samples, the size is at least the product of three sizes: that of `a` with the
partitions on `B` refined by its value, that of `σ.withheld R B`, and that of the unit tensor on
`R ∪ B` for the random rows. -/
theorem mul_le_size_ownRow : (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) *
    exp (F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M)))) ≤
      ((σ.hide a).withheld R B).size F fun (s, β, _) =>
        if β = a.value s.1.1 then (σ.hide a).weight s else 0 := by
  -- `Y` shows what is seen of `σ`, the index and the other rows if `a` takes a value `α`.
  -- For fixed `α` it refines the product `X`, so these samples refine a twisted product `N`.
  let X := (σ.withheld R B).prod (discreteOn (R ⊔ B) (Fin n × I → M))
  let Y := ((σ.partitions.spread 𝒩.Q 𝒩.k).comap fun (_, (ω, _), _) => ω).commonRefinement <|
    (tableLayout R B).comap fun (α, (ω, i), w) => (insertRow (n := n) α (σ.value ω) w, α, i)
  have slice (p α x y) : Y.partitionAt p (α, x) (α, y) → X.partitionAt p x y :=
    fun ⟨old, seen⟩ => (partitionAt_of_insertRow seen).imp_left (⟨old, ·⟩)
  let N := (a.told B).twistedProd a.value Y
  -- The map `f` numbers the samples with an index in the row `a`.
  let f : a.Ω × (σ.Ω × I) × (Fin n × I → M) → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (ω₀, (ω, i), w) => (((ω₀, ω), w), a.value ω₀, i)
  calc _ = (a.told B).size F a.weight * X.size F ((σ.weight ·.1) ⊠ 1) := by
        rw [← size_discreteOn, size_prod]
    _ ≤ N.size F (a.weight ⊠ ((σ.weight ·.1) ⊠ 1)) :=
        size_mul_size_le_twisted F (refineByFibres_le_ker B.nonempty.some_mem) slice ..
    _ ≤ (((σ.hide a).withheld R B).comap f).size F (a.weight ⊠ ((σ.weight ·.1) ⊠ 1)) := by
        -- The copied legs of `a` and `σ` are still there, and `B` reads `a` off the index.
        refine size_le_of_partitionAt F fun p (ω₀, (ω, _), _) (ω₀', (ω', _), _) ⟨old, seen⟩ => ?_
        have legs_a : (a.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω₀ ω₀' :=
          fun q hq => (old q hq).1.1
        have legs_σ : (σ.partitions.spread 𝒩.Q 𝒩.k).partitionAt p ω ω' :=
          fun q hq => (old q hq).1.2
        have row : p ∈ B → a.value ω₀ = a.value ω₀' := fun hp => congrArg Prod.fst (seen.1 hp).1
        exact ⟨⟨legs_a, row⟩, legs_σ, seen⟩
    _ = _ := by
        -- The samples outside the image of `f` have the weight zero.
        refine (size_eq_of_injective F (f := f) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl).symm
        case inj => exact fun (_, (_, _), _) => by simp +contextual [f]
        case onto => exact fun (((_, _), _), _, _) => by simp +contextual [f, and_assoc]
        case weight => simp [f]

variable [Nonempty I] (tight : 𝒩.IsTight (R ⊔ B))
  (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
include tight convex hR

/-- **The index lies in another row.** Let `R ∪ B` be convex and tight (`IsTight`), with
`q + k q ⊆ R`. Let `τ = σ.hide a` be the table with `n + 1` rows in which the row numbered by the
value of `a` comes from `σ`, and the others are random. In the tensor `τ.withheld R B` keep only the
terms whose index lies in one of the random rows. Then the log size is at most
`τ.baseline R B + (V(R ∪ B) - λ) log (n + 1)`. The last term is the price of telling `a` to the
tight set `R ∪ B`. -/
theorem size_otherRow_le :
    (((σ.hide a).withheld R B).size F fun (s, β, _) =>
      if β = a.value s.1.1 then 0 else (σ.hide a).weight s) ≤
      exp ((σ.hide a).baseline R B + (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  -- The map `g` numbers the samples with an index outside the row `a`.
  let g : (a.Ω × σ.Ω) × (Fin n × I → M) × Fin n × I → (σ.hide a).Ω × Fin (n + 1) × I :=
    fun (z, w, γ, i) => ((z, w), (a.value z.1).succAbove γ, i)
  -- Tell `R ∪ B` the values of `a` and `σ`. What is left is a random table, the other rows.
  set V := F.ghzRateOn
  set s := V (R ⊔ B) - 𝒩.𝒱.massCoeff
  have rows : log (card (Fin n × I)) ≤ log (card (Fin (n + 1) × I)) :=
    log_natCast_le_log_natCast (by simp [add_mul])
  calc _ = (((σ.hide a).withheld R B).comap g).size F ((a.prod σ).weight ⊠ 1) := by
        refine size_eq_of_injective F (f := g) ?inj ?onto ?weight fun _ _ _ _ _ => .rfl
        case inj => exact fun (_, _, _, _) => by simp +contextual [g]
        case onto =>
          exact fun ((_, _), _, _) => by simp +contextual [g, Fin.exists_succAbove_eq_iff]
        case weight => simp [g]
    _ ≤ ((a.prod σ).told (R ⊔ B)).size F (a.prod σ).weight * (tableLayout R B).size F 1 := by
        refine (size_le_of_partitionAt F ?_).trans_eq (size_prod ..)
        rintro p _ _ ⟨⟨old, value⟩, others⟩
        have copied := partitionAt_spread_bareIndex (others.2 <| hR ·)
        exact ⟨fun q hq => ⟨old q hq, copied q hq⟩, partitionAt_insertRow value others⟩
    _ ≤ exp (a.P + σ.P + s * log (card (Fin (n + 1) × (I → M)))) *
          exp (V (R ⊔ B) * log (card (Fin n × I → M)) + V B * log (card (Fin (n + 1) × I)) -
            (V (R ⊔ B) - V R) * log (card M)) := by
        grw [tight _ (a.prod σ), size_tableLayout_le convex, rows] <;> bound
    _ = _ := by
        simp [s, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring

-- Suppose that `a`, told to `B`, exceeds the bound `P + V(B) log (n + 1)`. Of the surplus,
-- `V(E) log 2` pays for writing a tensor as a difference of two, and `1` is gained whenever a table
-- is hidden by `a`.
variable (costly : exp (a.P + F.ghzRateOn B * log (n + 1) +
  (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)) ≤ (a.told B).size F a.weight)
include costly

/-- **Hiding raises the excess.** Let `R ∪ B` be convex and tight (`IsTight`), with `q + k q ⊆ R`,
and let `V = F.ghzRateOn`. Let the message `a`, with `n + 1` values and the log bound `P`, have a
log size of at least `P + V(B) log (n + 1) + V(E) log 2 + 1` when told to `B` (`costly`), where `E`
is the union of `R`, `B` and the support of the copied legs (`spreadSupport`). Let
`x ≥ (V(R ∪ B) - λ) log (n + 1)`. If the table with `σ` in the row that `a` names and random entries
elsewhere (`hide`) has an excess (`ExcessLE`) of at most `x + 1`, then `σ` has at most `x`. -/
theorem excessLE_of_hide {x : ℝ} (large : (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1) ≤ x)
    (all : (σ.hide a).ExcessLE R B (x + 1)) : σ.ExcessLE R B x := by
  set E := spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)
  set z := a.P + F.ghzRateOn B * log (n + 1) + (F.ghzRateOn E * log 2 + 1)
  set τ := σ.hide a
  let w := F.ghzRateOn (R ⊔ B) * log (card (Fin n × I → M))
  -- Multiply the claim by `exp w`, the size of the random rows, and by `exp z`.
  rw [ExcessLE, ← mul_le_mul_iff_left₀ (exp_pos w), ← mul_le_mul_iff_right₀ (exp_pos z)]
  calc exp z * ((σ.withheld R B).size F (σ.weight ·.1) * exp w)
    _ ≤ (a.told B).size F a.weight * ((σ.withheld R B).size F (σ.weight ·.1) * exp w) :=
        mul_le_mul_of_nonneg_right costly (by bound)
    _ ≤ (τ.withheld R B).size F fun (s, β, _) => if β = a.value s.1.1 then τ.weight s else 0 :=
        σ.mul_le_size_ownRow a
    _ ≤ exp (τ.baseline R B + (x + 1)) * exp (F.ghzRateOn E * log 2) :=
        -- The row of `σ` is all rows less the others. A difference of two tensors on `E` has at
        -- most `2 ^ V(E)` times the larger size.
        size_ite_le_of_compl F all <| (σ.size_otherRow_le a tight convex hR).trans <|
          exp_le_exp.2 (by linarith)
    _ = _ := by
        -- The baseline of `τ` is `P + V(B) log (n + 1)` plus that of `σ` plus `w`.
        simp [τ, w, z, baseline, log_mul, Nat.cast_add_one_ne_zero, ← exp_add]
        ring

/-- **One costly message bounds the excess of all tables.** Let `R ∪ B` be convex and tight
(`IsTight`), with `q + k q ⊆ R`, and let `V = F.ghzRateOn`. Let some message `a`, with `n + 1`
values and the log bound `P`, have a log size of at least `P + V(B) log (n + 1) + V(E) log 2 + 1`
when told to `B` (`costly`), where `E` is the union of `R`, `B` and the support of the copied legs
(`spreadSupport`). Then for every message `σ` with values in tables `I → M`, for any finite nonempty
`I` and `M`, the log size of `σ.withheld R B` is at most its `baseline` plus
`(V(R ∪ B) - λ) log (n + 1)`. -/
theorem excessLE_of_costly :
    σ.ExcessLE R B ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) := by
  set y := (F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)
  -- If `y + j` bounds the excesses of all tables, then so does `y + j - 1`, by hiding; and so on.
  have lower (j : ℕ) (bound : ∀ (J : Type) [Fintype J] [Nonempty J] (τ : 𝒩.Message (J → M)),
      τ.ExcessLE R B (y + j)) : σ.ExcessLE R B y := by
    induction j with
    | zero => simpa using bound I σ
    | succ j ih =>
      refine ih fun J _ _ τ => τ.excessLE_of_hide a tight convex hR costly (by simp [y]) ?_
      simpa [add_assoc] using bound _ (τ.hide a)
  -- There is such a bound, as `R ∪ B` is tight.
  obtain ⟨j, large⟩ := exists_nat_ge ((F.ghzRateOn (R ⊔ B) - F.ghzRateOn R) * log (card M) - y)
  exact lower j fun _ _ _ τ => (τ.excessLE_of_isTight tight).trans (exp_le_exp.2 (by linarith))

end Message

/-- **Cutting a tight set.** Let `F` be homogeneous, let `R ∪ B` be convex and tight (`IsTight`),
and let `R` contain the set `q + k q` of copies of the chosen point `q` (`copies`). If `R` is not
tight, then `B` has the price `V(B)`: refining the partitions on `B` by a function with `n` values
that is constant on the classes at `q` gives a log size of at most `P + V(B) log n`, although `B`
may be far from `q`. -/
theorem IsTight.hasPrice_of_not_isTight [F.IsHomogeneous] {R B : NonemptyCompacts Plane}
    (tight : 𝒩.IsTight (R ⊔ B)) (convex : Convex ℝ (R ∪ B : Set Plane)) (hR : 𝒩.copies ≤ R)
    (loose : ¬𝒩.IsTight R) : 𝒩.HasPrice B (F.ghzRateOn B) := by
  -- Suppose that a message `a` exceeds the bound by a constant. Number its values.
  refine .of_le_add (F.ghzRateOn (spreadSupport 𝒩.Q 𝒩.k ⊔ (B ⊔ R)) * log 2 + 1)
    fun A _ _ a => le_of_not_ge fun costly => loose ?_
  obtain ⟨n, values⟩ := Nat.exists_eq_add_one_of_ne_zero (Fintype.card_ne_zero (α := A))
  let a' := a.map (Fintype.equivFinOfCardEq values)
  have finer : (a.told B).size F a.weight ≤ (a'.told B).size F a.weight :=
    size_le_of_partitionAt F (by simp +contextual [a'])
  -- Then `R` is tight, as a message `c` told to `R` is a table with one entry.
  refine .of_le_add ((F.ghzRateOn (R ⊔ B) - 𝒩.𝒱.massCoeff) * log (n + 1)) fun M _ _ c => ?_
  let σ := c.map (Function.const Unit)
  calc (c.told R).size F c.weight
    _ ≤ (σ.withheld R B).size F (σ.weight ·.1) := size_le_of_isSimulatedBy F <|
        .of_equiv (Equiv.prodPUnit _).symm (fun _ => rfl) (by simp +contextual [σ])
    _ ≤ _ := σ.excessLE_of_costly a' tight convex hR (by simpa [values] using costly.trans finer)
    _ = _ := by
        simp [σ, Message.baseline]
        ring

end Gaussian.PointedSpread
