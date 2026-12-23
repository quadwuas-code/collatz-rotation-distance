import Mathlib

/-!
# Clearing denominators over a field of fractions

This file relates matrices over a commutative ring `O` to matrices over a field `K` that is an
`O`-algebra. The matrix `t.mapAlgebraMap K` is `t` with its entries mapped to `K`. If `K` is
the field of fractions of `O`, every matrix over `K` comes from a matrix over `O` after
multiplication by a nonzero scalar (`Matrix.exists_mapAlgebraMap_eq_smul`). The proof takes a
common denominator of the entries.

Users include `New.Foundations.Place.IntegralStructure` and `New.Foundations.RankModule.Hom`.
-/

open Matrix

noncomputable section

variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {ι κ : Type}

/-- A matrix over `O` with its entries mapped to the `O`-algebra `K`, typically the field of
fractions. -/
abbrev Matrix.mapAlgebraMap (K : Type) [CommRing K] [Algebra O K] {ι κ : Type} (t : Matrix κ ι O) :
    Matrix κ ι K :=
  t.map (algebraMap O K)

variable [Fintype ι] [Fintype κ]

/-- For a matrix `A` over the field of fractions `K` of `O` there is a unit `c` of `K` such that
`c A` has its entries in `O`. -/
theorem Matrix.exists_mapAlgebraMap_eq_smul [IsFractionRing O K] (A : Matrix κ ι K) :
    ∃ (c : K) (t : Matrix κ ι O), IsUnit c ∧ t.mapAlgebraMap K = c • A := by
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors O)
    fun x : κ × ι => A x.1 x.2
  choose t ht using hc
  exact ⟨algebraMap O K c, of fun k i => t (k, i), IsLocalization.map_units K c,
    Matrix.ext fun k i => (ht (k, i)).trans (Algebra.smul_def _ _)⟩
