import New.Model.Gaussian.Model.Basic
import New.Model.Gaussian.Model.ConditionalProjection
import Lib.CatZero.Opposite
import Lib.CatZero.FiniteSum
import New.Foundations.Filtration.Split

/-!
# First properties of a Gaussian model

This file belongs to step 3 of the overview (Gaussian model) and collects the formal properties of a
model `G` that later files read. In `G` (`Model.Basic`) a profile `x`, which names a Gaussian
variable `X`, has a decreasing filtration `F(x)` by subspaces `F(x)_b` of the module `W`, for the
events `{X ≥ b}`, and `G.steps` is the set of all `F(x)_b`. The symmetries, and among them the local
permutations of the sample space, act on the subspaces of the powers of `W` and so by isometries on
filtrations, with `g F(x) = F(g x)` (the axiom `filtration_smul`; `smul_filtration` for local
permutations). They keep the steps, and local permutations keep the definable subspaces, those built
from the steps by matrices (`isDefinableFrom_smul`). Read by `Model.Rotation`, `Model.OfLogVolume`
and `Adelic.Lattices.Defs`.
-/

open Discrete Discrete.PartitionProfile ValuedModule RealFiltration
open scoped NNReal

noncomputable section

variable {K : Type} [Field K]

namespace GaussianModel

variable (G : GaussianModel K) {ι : Type} [Fintype ι]

/-- The symmetries act on the subspaces `G.M.Sub ι` of `W^ι`, for the module `W = G.M` of the model,
by the field `G.action`. -/
instance : MulAction Symmetry (G.M.Sub ι) where
  smul g := (G.action g).app
  one_smul A := show (G.action 1).app A = A by simp
  mul_smul g h A := congr(($(map_mul G.action g h)).app A)

/-- The symmetries act on filtrations step by step. This is a push-forward (`RealFiltration.map`),
so the lemmas on that apply. The symbol `•` has two uses: `g • x` is this action, and `t • x`
multiplies the jumps by `t ≥ 0`. -/
instance : MulAction Symmetry G.M.Filtration where
  smul g x := x.map (G.action g).subspaceHom
  one_smul x := ext fun a => one_smul Symmetry (x.step a)
  mul_smul g h x := ext fun a => mul_smul g h (x.step a)

/-- The symmetries act on filtrations by isometries, since they preserve intersections. -/
instance : IsIsometricSMul Symmetry G.M.Filtration :=
  ⟨fun g => (isConeEmbedding_map _ (G.action g).app_inf).isometry⟩

instance : SMulCommClass Symmetry ℝ≥0 G.M.Filtration := ⟨fun _ => RealFiltration.map_smul _⟩

/-- A local permutation keeps the dimensions of the steps of a filtration. -/
theorem dim_step_smul (g : LocalPerm) (x : G.M.Filtration) (a : ℝ) :
    G.M.dim ((g • x).step a) = G.M.dim (x.step a) :=
  (G.action _).dim_app _

variable {G} in
/-- Equivariance of the filtrations under a local permutation `g`: `g F(x) = F(g x)`. -/
theorem smul_filtration (g : LocalPerm) (x : PartitionProfile) :
    g • G.filtration x = G.filtration (g • x) :=
  (G.filtration_smul _ x).symm

/-- The zero profile has the zero filtration, with a single jump at `0`. -/
theorem filtration_zero : G.filtration 0 = 0 := by
  simpa only [zero_smul] using G.filtration_nnreal_smul 0 0

/-! ### Definable subspaces -/

/-- The zero subspace and the whole space are steps: `F(0)_1 = 0` and `F(0)_0 = W`. -/
theorem steps_union_bot_top : G.steps ∪ {⊥, ⊤} = G.steps := by
  refine Set.union_eq_left.2 (Set.pair_subset ⟨(0, 1), ?_⟩ ⟨(0, 0), ?_⟩) <;>
    simp [filtration_zero, step_zero]

/-- A symmetry takes steps to steps: `g F(x)_b = F(g x)_b`. -/
theorem smul_mem_steps (g : Symmetry) : ∀ U ∈ G.steps, g • U ∈ G.steps :=
  Set.forall_mem_range.2 fun ⟨x, b⟩ => ⟨(g • x, b), congrArg (·.step b) (G.filtration_smul g x)⟩

variable {G} in
/-- A local permutation takes definable subspaces to definable subspaces. -/
theorem isDefinableFrom_smul {S : G.M.Sub ι} (g : LocalPerm)
    (hS : IsDefinableFrom G.steps S) : IsDefinableFrom G.steps (g • S) :=
  hS.app _ (G.smul_mem_steps _)

end GaussianModel
