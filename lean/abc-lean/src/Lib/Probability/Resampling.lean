import Lib.Entropy.Basic

/-!
# Resampling a uniform point within its fibre

This file contains the counting behind the comparison of entropy with a squared norm in
`New.ModP.Family.Entropy`. Let `κ` be a map on a finite set `Γ`, and `E` a uniform random point of
`Γ`. A *table* `D` chooses for each `t ∈ Γ` an *entry* `D t` in the fibre of `κ` through `t`
(`Table κ`). For a uniform table `D` independent of `E`, the point `T = D E` is uniform in the fibre
of `E`.

The main result (`Table.exists_rest`) gives a table `A` such that `(E, D) ↦ (T, A)` is a bijection
of the pairs of a point and a table. So `T` and `A` are again independent and uniform. Moreover
`(κ T, A)` carries the same information as `E` with the entries of `D` other than `T`.

The last section gives the Shannon entropy `H(κ) = log |Γ| - (log |Table κ|) / |Γ|`
(`card_mul_entropy_add`), and the bound `H(E, T) ≤ 2 log |Γ| - H(κ)` (`entropy_pair_add_le`).
-/

open Function Real Finset
open Fintype (card)
open scoped BigOperators

namespace Discrete

variable {Γ α Θ : Type} {κ : Γ → α}

variable (κ) in
/-- The tables of `κ`: a table `f` gives each point `t` a point of its fibre under `κ`, called the
entry at `t`. A uniform table draws these entries uniformly and independently. For constant `κ`
every map `Γ → Γ` is a table; for injective `κ` only the identity is. -/
abbrev Table := ∀ t : Γ, {s // κ s = κ t}

instance : Nonempty (Table κ) := ⟨fun t => ⟨t, rfl⟩⟩

/-- **Looking up an entry is a change of coordinates.** Split a pair `(e, f)` of a point and a table
into the entry `f e` and the rest, which is `e` with the other entries of `f`. There is a table
`A (e, f)` such that `(f e, A (e, f))` are new coordinates on the pairs, and such that `A (e, f)`
with the common fibre of `f e` and `e` carries the same information as the rest. -/
theorem Table.exists_rest [Finite Γ] [Nonempty Γ] (κ : Γ → α) :
    ∃ A : Γ × Table κ → Table κ,
      (Bijective fun p : Γ × Table κ => ((p.2 p.1 : Γ), A p)) ∧
      ∀ {e e' : Γ} {f f' : Table κ}, (κ (f e), A (e, f)) = (κ (f' e'), A (e', f')) ↔
        e = e' ∧ ∀ t ≠ e, f t = f' t := by
  -- Choose a base point `ρ e` in each fibre. Move the entry at `ρ e` to `e`, and write `e` at
  -- `ρ e`. On a fibre `a, b, c` with the base point `a`, the point `b` and the entries `x, y, z`
  -- give the table `b, x, z`.
  classical
  let ρ (e) := invFun κ (κ e)
  have base (e) : κ (ρ e) = κ e := invFun_eq ⟨_, rfl⟩
  let A (p : Γ × Table κ) : Table κ := fun t =>
    ⟨if t = ρ p.1 then p.1 else if t = p.1 then p.2 (ρ p.1) else p.2 t, by
      split_ifs <;> simp [*, (p.2 _).2]⟩
  -- The second claim comes first, as it implies that the new coordinates determine the old ones.
  refine ⟨A, (and_iff_right_of_imp fun names => ?coordinates).2 fun {e e' f f'} => ?names⟩
  case names =>
    rw [Prod.mk.injEq, (f e).2, (f' e').2]
    constructor
    · -- The fibre gives the base point `ρ e`, at which the new table records `e`.
      rintro ⟨fibre, tables⟩
      have same (t) := congr(($tables t).1)
      obtain rfl : e = e' := by simpa [A, ρ, fibre] using same (ρ e)
      -- The old entry at `ρ e` is read off the new table at `e`, the others in their own places.
      exact ⟨rfl, fun t ne => by grind only [same t, same e]⟩
    · -- The new table involves only the entries at points other than `e`.
      rintro ⟨rfl, others⟩
      -- The entry at `ρ e` is used only if `ρ e ≠ e`.
      by_cases same : ρ e = e <;> simp +contextual [A, others, same]
  case coordinates =>
    refine Finite.injective_iff_bijective.1 fun (e, f) (e', f') eq => ?_
    obtain ⟨rfl, others⟩ := names.1 congr(Prod.map κ id $eq)
    -- The entry at `e` is the first coordinate, and `others` covers the remaining ones.
    exact Prod.ext rfl (funext fun t => by grind only)

/-! ### Entropies -/

variable [Fintype Γ]

open Classical in
variable (κ) in
/-- We have `|Γ| H(κ) + log |Table κ| = |Γ| log |Γ|`, where `H` is the Shannon entropy. -/
theorem card_mul_entropy_add :
    card Γ * univ.entropy κ + log (card (Table κ)) = card Γ * log (card Γ) := by
  -- The entropy is `log |Γ|` less the mean logarithm of the size of the fibre through a point, and
  -- the number of tables is the product of these sizes.
  have tables : card (Table κ) = ∏ t, #(univ.fibre κ t) := by simp [Fintype.card_subtype, fibre]
  have ne_zero (t) : (#(univ.fibre κ t) : ℝ) ≠ 0 :=
    mod_cast (fibre_nonempty (mem_univ _)).card_ne_zero
  rw [tables]
  simp [Finset.entropy, surprisal_eq_log_sub (X := κ), log_prod fun t _ => ne_zero t]

/-- A bound for the entropy of a pair of random points in one fibre of `κ`, of which the second is
uniform. Let `e, u : Θ → Γ` satisfy `κ ∘ e = κ ∘ u`, and let the fibres of `u` have equal size. Then
`H(e, u) + H(κ) ≤ 2 log |Γ|`. -/
theorem entropy_pair_add_le [Fintype Θ] [Nonempty Θ] {e u : Θ → Γ} (hu : IsBalanced u)
    (same : ∀ p, κ (e p) = κ (u p)) :
    univ.entropy (fun p => (e p, u p)) + univ.entropy κ ≤ 2 * log (card Γ) := by
  -- Given `e`, the point `u` lies in a known fibre of `κ`.
  have := Nonempty.map u ‹_›
  have given := calc univ.condEntropy u e
    _ ≤ 𝔼 p, log #(univ.fibre κ (e p)) := by
      simpa using condEntropy_le_expect (t := univ.fibre κ) (by simp [same]) 0
    _ = 𝔼 t, log #(univ.fibre κ t) := by simp only [fibre_congr (same _), ← hu.expect_comp]
    _ = log (card Γ) - univ.entropy κ := by
      simp [Finset.entropy, surprisal_eq_log_sub (X := κ), expect_sub_distrib]
  have le : univ.entropy e ≤ log (card Γ) := entropy_le_log_card univ_nonempty fun _ _ => mem_univ _
  grw [entropy_prod_eq, le, given]
  linarith

end Discrete
