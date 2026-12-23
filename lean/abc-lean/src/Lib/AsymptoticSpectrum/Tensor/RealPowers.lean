import Lib.AsymptoticSpectrum.Tensor.Scalars
import Lib.Valuation.Gauss.Norm

/-!
# Valued points and their rings of real powers

A *valued point* of a ring `O` (`ValuedPoint`) is a real valuation that is at most one: a point of
the Berkovich spectrum of `O` for the trivial norm. It stands for a finite place, but it is not
normalised, may be trivial, and may vanish on a prime ideal.

Each valued point `v` has a valued ring `v.Ω`, of the finite sums `∑ a_w Y ^ w` with `a_w ∈ O` and
real `w`, with the Gauss norm `max |a_w| exp w`. So every positive real number is the absolute value
of a unit, the *real power* `Y ^ w`. Step 2 (Geodesic functional) extends tensors of algebraic
integers to this ring, and step 3 (Gaussian model) uses the real powers to rescale the rows and
columns of a matrix by arbitrary real weights. The file is read by
`New.Model.Geodesic.ValuedPoints.BaseChange`.

Reference: Bourbaki, Commutative Algebra, 1972, VI §10; Berkovich, Spectral Theory and Analytic
Geometry over Non-Archimedean Fields, 1990.
-/

open Real AddMonoidAlgebra
open scoped NNReal

noncomputable section

namespace Tensor

variable {R O : Type} [CommRing R] [CommRing O] [Algebra R O]

variable (O) in
/-- A valued point of the ring `O`: a non-archimedean absolute value that is at most one and may
vanish on a prime ideal. For a ring of integers it may be, for example, a power of a `p`-adic
absolute value or the trivial one. -/
structure ValuedPoint where
  /-- The absolute value. -/
  val : Valuation O ℝ≥0
  le_one (a) : val a ≤ 1

namespace ValuedPoint

/-- The ring of a valued point of `O`: the group algebra of `ℝ`, whose elements are the finite sums
`∑ a_w Y ^ w` with `a_w ∈ O` and real exponents `w`. -/
def Ω (_ : ValuedPoint O) : Type := O[ℝ]
deriving CommRing

variable (v : ValuedPoint O)

/-- The absolute value of `∑ a_w Y ^ w` is the Gauss norm `max |a_w| exp w`. The seminorm is zero,
so that in a comparison of tensors over this ring all linear forms are treated alike. -/
instance : ValuedSeminormedRing v.Ω :=
  { (inferInstance : CommRing v.Ω), (0 : AddGroupSeminorm v.Ω).toSeminormedAddCommGroup with
    norm_mul_le _ _ := (mul_zero 0).ge
    abv := v.val.monoidGauss
      ⟨fun w => ⟨exp w, exp_nonneg w⟩, NNReal.eq exp_zero, fun _ _ => NNReal.eq (exp_add ..)⟩
    norm_one_le := zero_le_one }

instance : Algebra R v.Ω := inferInstanceAs (Algebra R O[ℝ])

instance : IsScalarTower R O v.Ω := inferInstanceAs (IsScalarTower R O O[ℝ])

theorem norm_eq_zero (a : v.Ω) : ‖a‖ = 0 := rfl

/-- The real powers `w ↦ Y ^ w`, a homomorphism from `(ℝ, +)` to the units of `v.Ω`. -/
def realPower : AddChar ℝ v.Ω := AddChar.toMonoidHomEquiv.symm (of O ℝ)

@[simp] theorem abv_realPower (w) : abv v.Ω (v.realPower w) = exp w :=
  (congrArg NNReal.toReal (v.val.supTerms_single _ w 1)).trans <| by
    rw [map_one, one_mul]
    rfl

/-- The Gauss norm extends the absolute value. -/
@[simp] theorem abv_algebraMap (a : R) : abv v.Ω (algebraMap R v.Ω a) = v.val (algebraMap R O a) :=
  (v.val.supTerms_single _ 0 _).trans (by simp)

end ValuedPoint

end Tensor
