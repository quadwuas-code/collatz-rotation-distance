import New.Lift.Residue.Main

/-!
# Full norm from uniform residues at a prime of degree one

This file gives the first vectors of full norm, for `Main`, which has the plan of the folder and of
the part `Lift` (step 6 of the overview). A random vector `V` of integers of a number field `F` has
*full norm* for digit weights `a` if its limit digit filtration `τ a V`, formed modulo primes
`P → ∞`, has the `L²(dμ / μ)` norm `‖a‖`. Let `ζ a V` be the digit point, in the filtration cone `A`
over `F`.

Two reductions occur: `A.reduce`, modulo primes `P → ∞`, where digits are read, and
`HeightOneSpectrum.red`, at one fixed prime; both keep norms (`norm_red`). For weights of compact
support `‖ζ a V‖ ≤ ‖τ a V‖ ≤ ‖a‖`, so it is enough to find `‖ζ a V‖` at a fixed prime. Let
`v : 𝓞 F → ℤ_[p]` be unramified of degree one; "modulo `v ^ r`" means the image in `ℤ / p ^ r`.
A *period* is an interval `(t, p t]` of `μ`, of measure `log p`. Let `a` be the weight one on the
digit `0` over a period, let `V` depend on finitely many sites (`DependsOnFinite`), and let
`Z = V mod v` be uniform.
Then `ζ a V` has the same reduction at `v` as `info A Z`, the point of squared norm the entropy
`log p = ‖a‖ ^ 2` (`IsPeriodSum.red_digitPoint_eq_red_info`; the reason, a count over `ℙ¹(𝔽_p)`, is
in the head of `Residue.Main`). Likewise a period sum of `r` periods (`IsPeriodSum`) reads
`V mod v ^ r`, and for jointly uniform residues of a vector the entropies add up
(`red_digitPoint_pi`). This gives full norm
(`hasFullNorm_and_reduce_eq_of_isPeriodSum`, for `Main` and `Zeta.HeightLowerBound.RandomVector`).
For rational integers `V` the equality of reductions holds at any prime over `p`, which `Rules`
uses.
-/

open NumberField Function Discrete CatZeroCone ModP DigitProfile Module
  IsDedekindDomain PadicInt
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {F κ : Type} [Field F] [NumberField F] [Fintype κ] {e : κ → ℕ} {a : κ → DigitProfile}

variable (A : FiltrationCone F)

section

/-! Let `R` be `ℤ` or `𝓞 F`, and `𝔮` the prime of `R` below `𝔭`. The maps `π j` onto `ℤ / p ^ j`
take the classes modulo `𝔮 ^ j`, so `𝔮` has degree one. -/

variable {R : Type} [CommRing R] [IsDedekindDomain R] [Module.Free ℤ R]
  [Module.Finite ℤ R] [Algebra R (𝓞 F)] {𝔭 : HeightOneSpectrum (𝓞 F)} {𝔮 : Ideal R}
  [𝔭.asIdeal.LiesOver 𝔮] {π : ∀ j : ℕ, R →+* ZMod (𝔭.p ^ j)}
  (ker : ∀ j : ℕ, RingHom.ker (π j) = 𝔮 ^ j)
include ker

/-- **Digits read residues, for vectors.** Let `𝔭` be a prime of `F` over `p`, and `𝔮` the prime
below it of a Dedekind domain `R`, finite and free over `ℤ`, that maps to `𝓞 F`, such as `ℤ` or
`𝓞 F`. Let `𝔮 ^ j` be the kernel of a ring map `π j : R → ℤ / p ^ j` for each `j` (in the head,
`v` modulo `p ^ j`). Let the weights `a k` on the digits of the coordinate `k` be a sum of `e k`
periods `(t, p t]` (`IsPeriodSum`).
Let `V`, with coordinates in `R`, depend on finitely many sites, and let
its residues `E k = π (e k) (V k)` be jointly uniform. Then the digit point `ζ a V` of the cone `A`
and `info A E`, whose squared norm is the entropy of `E`, have the same reduction at `𝔭`. -/
theorem red_digitPoint_pi (h : ∀ k, IsPeriodSum 𝔭.p (e k) (a k)) {V : SampleSpace → κ → R}
    (hV : DependsOnFinite V) (uniform : Uniform fun o k => π (e k) (V o k)) :
    𝔭.red (A.digitPoint a fun o k => algebraMap R (𝓞 F) (V o k)) =
      𝔭.red (info A fun o k => π (e k) (V o k)) := by
  let E (o : SampleSpace) (k : κ) := π (e k) (V o k)
  let W (o : SampleSpace) (k : κ) := algebraMap R (𝓞 F) (V o k)
  have hW : DependsOnFinite W := hV.comp (algebraMap R (𝓞 F) ∘ ·)
  have each (k) : Uniform (E · k) := uniform.apply k
  have compact : IsCompactlySupported a := isCompactlySupported_of_isPeriodSum h
  -- The point `y` of one coordinate has the reduction of `𝓘` of its residue, so it has full
  -- norm. Hence its inner product with the point `x` of the vector is at least `‖y‖ ^ 2`.
  let x := A.digitPoint a W
  have sees (k) : profileInner (fun _ : Unit => a k) (fun _ => a k) ≤
      ⟪𝔭.red x, 𝔭.red (info A (E · k))⟫ := by
    let y := A.digitPoint (fun _ : Unit => a k) fun o _ => W o k
    have reads : 𝔭.red y = 𝔭.red (info A (E · k)) :=
      (h k).red_digitPoint_eq_red_info ker (hV.comp (· k)) (each k)
    obtain ⟨full, lifts : A.reduce y = _⟩ := hasFullNorm_and_reduce_eq_of_red_eq
      (fun _ : Unit => h k) (hW.comp fun w _ => w k) (each k) (by simp) reads
    calc _ ≤ ⟪A.limitDigitFiltration a W, A.reduce y⟫ :=
          lifts ▸ full.profileInner_le_inner_of_eq_comp hW (fun _ => k) rfl rfl
      _ ≤ ⟪x, y⟫ := A.inner_limitDigitFiltration_le_inner_digitPoint y
      _ ≤ _ := by grw [𝔭.inner_le_inner_red, reads]
  -- These bounds add up: the product of `x` with the point `z` of all residues is at least
  -- `‖z‖ ^ 2 = ‖a‖ ^ 2`, and `x` is no longer than `a`.
  let z := 𝔭.red (info A E)
  have all : profileInner a a ≤ ⟪𝔭.red x, z⟫ := by
    grw [show z = _ from 𝔭.red_info_tuple uniform, ← sum_inner_le_inner_coneSum, ← sees]
    simp [profileInner]
  have norm_z : ‖z‖ ^ 2 = profileInner a a := by
    rw [𝔭.norm_red, norm_info_sq_eq_profileInner A h uniform (by simp [Nat.card_pi])]
  have short : ‖𝔭.red x‖ ≤ profileNorm a := (𝔭.norm_red x).trans_le (A.norm_digitPoint_le compact)
  exact eq_of_norm_le_of_sq_le_inner short (Real.le_sqrt_of_sq_le norm_z.le)
    (profileNorm_sq.trans_le all)

end

/-- **Criterion for full norm.** Let `v` be a prime of degree one over `p`, and let the weights
`a k` on the digits of the coordinate `k` be a sum of `e k` periods `(t, p t]` (`IsPeriodSum`). Let
`V` depend on finitely many sites, and let the residues of its coordinates modulo the `v ^ e k` be
jointly uniform. Then the limit `τ a V`, modulo large primes, of the filtrations by these digits has
the norm `‖a‖` (full norm), and it is the reduction `A.reduce` of the digit point `ζ a V`. -/
theorem hasFullNorm_and_reduce_eq_of_isPeriodSum (v : PadicIntPoint F)
    (h : ∀ k, IsPeriodSum v.p (e k) (a k)) {V : SampleSpace → κ → 𝓞 F} (hV : DependsOnFinite V)
    (uniform : Uniform fun o k => v.toZModPow (e k) (V o k)) :
    A.HasFullNorm a V ∧ A.reduce (A.digitPoint a V) = A.limitDigitFiltration a V := by
  -- Modulo `v` the digit point is the information point of the residues.
  let Q := v.ideal
  have : Q.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have reads : Q.red (A.digitPoint a V) = Q.red (info A fun o k => v.toZModPow (e k) (V o k)) :=
    A.red_digitPoint_pi v.ker_toZModPow h hV uniform
  exact hasFullNorm_and_reduce_eq_of_red_eq h hV uniform (by simp [Nat.card_pi]) reads

end FiltrationCone
