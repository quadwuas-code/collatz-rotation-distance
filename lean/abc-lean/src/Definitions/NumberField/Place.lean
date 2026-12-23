import Definitions.NumberField.Radical

/-!
# Places of a number field

One type for the infinite places and the primes of a number field `K`, with the normalised absolute
value `‖x‖_w`, for which the product formula `∏_w ‖x‖_w = 1` (`x ≠ 0`) holds without weights. At a
complex place `‖x‖_w = |σ x| ^ 2` is the square of an absolute value, not an absolute value. Local
heights (`Definitions.Variety.WeilFunction`) are functions of a place.
-/

open IsDedekindDomain

namespace NumberField

/-- A place of a number field: an infinite place or a nonzero prime of the ring of integers. -/
inductive Place (K : Type*) [Field K] [NumberField K]
  /-- A real or complex place. -/
  | infinite (v : InfinitePlace K)
  /-- A nonzero prime ideal of the ring of integers. -/
  | finite (v : HeightOneSpectrum (𝓞 K))

namespace Place

variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

variable (K) in
/-- The place of `K` below a place of an extension `L`: the restriction of an infinite place, or
the intersection of a prime with the ring of integers of `K`. -/
noncomputable def under : Place L → Place K
  | infinite v => infinite (v.comap (algebraMap K L))
  | finite v => finite (v.under (𝓞 K))

/-- The normalised absolute value `‖x‖_w`: it is `|σ x|` at a real place, `|σ x| ^ 2` at a complex
place (`σ` an embedding of the place), and `N(𝔭) ^ (-ord_𝔭 x)` at a prime `𝔭`; it is `0` for
`x = 0`. If `w` is a place of `L` above `v`, then `‖x‖_w = ‖x‖_v ^ [L_w : K_v]` for `x` in `K`. -/
noncomputable def norm : Place K → K → ℝ
  | infinite v, x => v x ^ v.mult
  | finite v, x => FinitePlace.mk v x

/-- The logarithm `log N(𝔭)` of the number of elements of the residue field of a prime `𝔭`, which is
`-log ‖π‖_𝔭` for a uniformiser `π`. It is `0` at an infinite place. -/
noncomputable def logNorm : Place K → ℝ
  | infinite _ => 0
  | finite v => v.logNorm

/-- The bound `max (‖N‖_w, ‖N‖_w⁻¹) ≥ 1` that a positive integer `N` gives at the place `w`. It is
`1` at the primes that do not divide `N`, so its logarithm is zero at almost all places, and the
same `N` gives a bound at the places of every number field. Conversely, for every function `γ` on
the places of `K` that is zero at almost all of them (an `M_K`-constant in the sense of Lang) some
`N` has `log (w.bound N) ≥ [L_w : K_v] γ v` at every place `w` above `v` of every finite extension
`L` of `K`. -/
noncomputable def bound (w : Place K) (N : ℕ+) : ℝ :=
  max (w.norm ((N : ℕ) : K)) (w.norm ((N : ℕ) : K))⁻¹

end Place

end NumberField
