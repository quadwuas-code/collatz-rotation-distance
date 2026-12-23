import Lib.Analysis.Normed.MarkovKakutani
import New.Model.Adelic.Defs

/-!
# Existence of the height on subspaces

This file constructs the height on subspaces, hence the degree, of the step *Adelic model* (step 4)
from Hadamard's bound. `G` is a Gaussian model over a number field `K`, with the module `W` and
lattices `L` at all primes. The height `η` imitates the logarithm of Schmidt's height of a subspace
of `K ^ n`; from it comes the degree `boxDeg`, like `-log covol` (`Degree.SlopeInequality`).

Main result (`exists_invariant_height`): if the steps obey Hadamard's bound, there is an
additive `η` on the definable subspaces that is invariant under local permutations and meets prices.
We want `η B ≤ η A + x` whenever `B` is built from `A` at the price `x` (`Builds`): adding `k`
steps as summands costs `k log 2`, cutting by integral equations costs their size less their index,
selecting coordinates is free. Hadamard's bound says that no chain from zero to zero has a negative
price, so the demands are consistent. Each definable `A` is built from zero at some price `c`, and
zero from `A` for nothing, so `0 ≤ η A ≤ c`. Hence the additive solutions form a compact convex set,
which is nonempty by a theorem of Hahn–Banach type (`IsPriceList.additiveValues_nonempty`, from the
Markov–Kakutani theorem). Means over finite groups of local permutations give an invariant one.
`Adelic.Main` takes the result as the height.
-/

open NumberField ValuedModule RankModule Matrix Discrete GaussianModel.Definable

noncomputable section

variable {K : Type} [Field K] [NumberField K] {G : GaussianModel K} {L : GlobalLattices G}
  {A : G.Definable}

namespace GlobalLattices

attribute [local simp] Sub.ext_iff Sum.exists_fun_iff_exists_elim Sub.mem_map_selectionMatrix

/-- Dropping the first summand costs nothing. -/
theorem builds_right {B : G.Definable} : L.Builds (A.directSum B) B 0 :=
  .map Sum.inr (by simpa using fun _ _ => ⟨0, zero_mem _⟩)

/-- Every definable subspace is built (`Builds`) from any other one at some price. -/
theorem exists_builds (A S : G.Definable) : ∃ c, L.Builds A S c := by
  -- Let `S` be the image under `out` of the kernel `Z` of `eqn` on a product of steps, for integral
  -- matrices. Add the steps, drop `A` and cut out `Z`. Then add a power of `W`, cut out the graph
  -- of `out`, and project. Take the index at no prime, so that a cut costs the size of its matrix.
  classical
  obtain @⟨κ, _, S, definable⟩ := S
  obtain ⟨w, rfl⟩ : ∃ w : PPFormula (𝓞 K) G.steps κ, w.eval (algebraMap ..) (↑) = S :=
    PPFormula.exists_eval_eq (by rw [G.steps_union_bot_top, Subtype.range_coe]) definable
  let whole (_ : κ) : G.steps := ⟨⊤, G.steps_union_bot_top.le (by simp)⟩
  let Z := (box w.label).infKer w.eqn
  let graph := (Z.directSum (box whole)).infKer (w.out.fromCols (-1))
  have value : w.eval (algebraMap ..) (↑) = graph.sub.map (selectionMatrix K .inr) := by
    simp [graph, Z, whole, PPFormula.eval, Sub.mem_map, fromCols_map, onTuples_fromCols,
      Matrix.map_neg, add_neg_eq_zero]
  have kernel : L.Builds A Z _ := ((Builds.box _).trans builds_right).trans (.infKer _ ∅ 0)
  have both : L.Builds Z graph _ := (Builds.box whole).trans (.infKer _ ∅ 0)
  exact ⟨_, (kernel.trans both).trans (.map Sum.inr value)⟩

/-- In the price list below, zero is the subspace of `W ^ ∅`. -/
local instance : Zero G.Definable := ⟨zero⟩

/-- In the price list below, addition is the direct sum. It obeys the usual laws only up to
relabelling of coordinates. -/
local instance : Add G.Definable := ⟨directSum⟩

/-- Assume Hadamard's bound: zero is not built from zero at a negative price. Then the prices for
building one definable subspace from another form a price list (`IsPriceList`): they add up along
chains, persist beside a summand and vanish for reordering summands and for adding zero, and each
subspace is built from each other one. -/
theorem isPriceList_builds (hadamard : ∀ x, L.Builds zero zero x → 0 ≤ x) :
    IsPriceList L.Builds where
  trans := .trans
  add_right built E := built.directSum E
  add_right_comm _ _ _ := .swap
  zero_add B := ⟨.map _ (zero_directSum_eq_map B), builds_right⟩
  exists_price := exists_builds
  bddBelow := ⟨0, hadamard⟩

/-- **Existence of an invariant height.** Assume Hadamard's bound: zero is not built from zero at a
negative price. Then some function `η` on the definable subspaces has `η B ≤ η A + x` if `B` is
built from `A` at the price `x` (`Builds`), adds over direct sums and is invariant under the local
permutations of the sample space (`LocalPerm`). -/
theorem exists_invariant_height (hadamard : ∀ x, L.Builds zero zero x → 0 ≤ x) :
    ∃ η : G.Definable → ℝ, (∀ A B x, L.Builds A B x → η B ≤ η A + x) ∧
      (∀ A B, η (A.directSum B) = η A + η B) ∧ ∀ (g : LocalPerm) A, η (g • A) = η A := by
  -- The additive functions that meet prices form a nonempty compact convex set. It contains the
  -- translates of each member `φ`, as permutations keep zero, sums and prices.
  have translate_mem (g : LocalPerm) φ (hφ : φ ∈ additiveValues L.Builds) :
      φ ∘ (g • ·) ∈ additiveValues L.Builds :=
    comp_mem_additiveValues hφ (zero := mk_congr (Reduction.app_bot _))
      (add := fun _ _ => smul_directSum ..) (keeps := fun _ _ _ built => built.smul g)
  -- Finitely many local permutations act on one finite set `I` of sites, so lie in a finite group.
  have locallyFinite (s : Finset LocalPerm) :
      ∃ H : Subgroup LocalPerm, Finite H ∧ ∀ g ∈ s, g ∈ H := by
    obtain ⟨I, mem⟩ : ∃ I, ∀ g ∈ s, g.1 ∈ localPermsOn I :=
      (s.eventually_all.2 fun g _ => g.eventually_mem_localPermsOn).exists
    exact ⟨(localPermsOn I).subgroupOf localPerms, inferInstance, mem⟩
  have list := isPriceList_builds hadamard
  obtain ⟨η, ⟨⟨-, price⟩, additive⟩, invariant⟩ :
      ∃ η ∈ additiveValues L.Builds, ∀ g : LocalPerm, η ∘ (g • ·) = η :=
    list.isCompact_additiveValues.exists_forall_comp_smul_eq convex_additiveValues
      list.additiveValues_nonempty translate_mem locallyFinite
  exact ⟨η, price, additive, fun g => congrFun (invariant g)⟩

end GlobalLattices
