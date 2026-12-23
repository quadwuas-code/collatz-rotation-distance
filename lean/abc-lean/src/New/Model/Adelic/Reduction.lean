import Lib.Field.MonicRoots
import Lib.NumberField.Prime.Large
import New.Model.Adelic.Defs

/-!
# Reduction of an adelic model at a prime

This file reduces an adelic model `A` (`AdelicModel`) over a number field `K` modulo a prime `𝔭`
above `p`, as `S ↦ (S ∩ o ^ ι) mod 𝔭` reduces subspaces. Digits are read by filtrations modulo `p`
(step 5), and step 6 lifts them along this reduction: a *lift* of a filtration modulo a prime is a
filtration over `K` that reduces to it.

Here `W = A.M`, `F(ξ)` is the filtration of a family `ξ` of coefficients, `o` is the lattice of
integral points of `W` at `𝔭` and `ord_𝔭 π = 1`. The quotient `o / π o` is a rank module: its
subspaces are the lattices between `π o ^ ι` and `o ^ ι` (`ballInterval 1`), with the length as
dimension. All algebraic integers act on the lattices, so the algebraic closure `k` of `𝔽_p` acts on
`o / π o`. For `W = K ^ N` take `o = V ^ N` with a valuation ring `V` of `K̄` above `𝔭`, and give
`V / π ^ s V` the length `s`. The ring `V / π V` is not a field but contains `k`, and reductions of
subspaces of `W` behave as in `k ^ N`.

Main result (`AdelicModel.fibre`): for each prime `v = 𝔭`, with its residue map to `k`,
the reduced filtrations form a Gaussian model over `k`, the *special fibre*. The main axiom is
`F(ξ + η) = F(ξ) ∔ F(η)`, where `∔` adds the jumps in a basis adapted to both filtrations. The sum
is the only filtration `z` with `F(ξ)_a ∩ F(η)_b ≤ z_(a + b) ≤ F(ξ)_a + F(η)_b`, and an adelic model
has these inclusions modulo `π` (`lattice_step_mem_uIcc`). The other axioms hold as reduction keeps
dimensions and symmetries. Reduction commutes with a matrix up to its index (`dist_reductionAt_map`,
for `New.Lift.Adelic.GoodReduction`). On filtrations it acts step by step and respects the given
filtrations and the symmetries (`map_filtration`, `map_symmetry_smul`).
-/

open NumberField IsDedekindDomain ValuedModule RankModule PlaceModule IntegralStructure Discrete

variable {K : Type} [Field K] [NumberField K] (A : AdelicModel K) (v : HeightOneSpectrum (𝓞 K))

/-- The scalars for the reduction: the algebraic closure `k` of `𝔽_p` acts on `o / π o`. Let `r` be
the residue map `v.toResidue` to `k` at the prime `v = 𝔭`, and take lattices at `𝔭`, over the ring
`O'` of all algebraic integers and with base lattice `o`. Let `I ⊆ O'` be the annihilator of
`o / π o` (the lattices between `π o` and `o` are `ballInterval 1`). Then the natural map
`𝓞 K → O' / I` is `ℓ ∘ r` for a ring map `ℓ : k → O' / I`. The reason is that `I` contains `𝔭`, and
monic polynomials have roots in `O' / I`. -/
theorem LocalLattices.exists_ringHom_comp_eq_algebraMap
    (L : LocalLattices A.toGaussianModel v) :
    ∃ ℓ : _ →+* _ ⧸ (L.place.ballInterval 1).annihilator, ℓ.comp v.toResidue = algebraMap .. := by
  -- The annihilator `I` lies above the prime, so the map to the quotient extends along `r`, whose
  -- target is integral over `ℤ`.
  let I := (L.place.ballInterval 1).annihilator
  have above : RingHom.ker v.toResidue ≤ RingHom.ker ((Ideal.Quotient.mk I).comp (algebraMap ..)) :=
    fun c mem => Ideal.Quotient.eq_zero_iff_mem.2
      (L.pow_le_annihilator 1 (by simpa [← v.ker_toResidue]))
  exact RingHom.exists_extension_quotient_ringOfIntegers (.trans (ZMod v.p)) above

namespace AdelicModel

-- The reduction `S ↦ lat S 1` to `o / π o`, on which `k` acts by a chosen `ℓ`.
local notation "r" => reductionAlong (LocalLattices.toIntegralStructure (A.lattices v)) 1
  (Exists.choose_spec (LocalLattices.exists_ringHom_comp_eq_algebraMap A v _))

/-- **The special fibre** of an adelic model at a prime `v` of `K` over `p`, a Gaussian model over
the algebraic closure `k` of `𝔽_p`. Its rank module is `o / π o` at the prime `v`, and the
filtration of a profile `x` is that of `A` with each step `S` reduced to `(S ∩ o) mod π`
(`IntegralStructure.lattice S 1`). The action of `k` on `o / π o` is chosen by
`exists_ringHom_comp_eq_algebraMap`; on residues of `𝓞 K` there is no choice. -/
noncomputable def fibre : GaussianModel 𝔽̄_[v.p] where
  M := _
  action := (quotientAction _ _).comp (A.lattices v).placeAction
  filtration x := (A.filtration x).map (r).subspaceHom
  filtration_smul g x := by
    rw [A.filtration_smul,
      (r).map_action (isEquivariant_reductionAlong 1 _ ((A.lattices _).isEquivariant g))]
    rfl
  filtration_nnreal_smul c x := by rw [A.filtration_nnreal_smul, RealFiltration.map_smul]
  filtration_ofCoeffs_add ξ η := RealFiltration.eq_coneAdd_of_step_mem_uIcc fun a b =>
    Set.mem_uIcc_of_apply Subquotient.coe_le_coe (A.lattice_step_mem_uIcc _ ξ η a b)
  norm_sq_eq := by rw [RealFiltration.norm_map, A.norm_sq_eq]

/-- The reduction `S ↦ (S ∩ o ^ ι) mod π` of the subspaces of an adelic model to its special fibre
at `v`. It preserves dimensions. -/
noncomputable def reductionAt : A.M.Reduction v.toResidue (A.fibre v).M := r

/-- Reduction commutes with an integral matrix `t` up to its index. The image under `t` of the
reduction of `S` lies in the reduction of `t S`, so their distance is the difference of the
dimensions. It equals `truncatedIndex t S 1`, the length of `lat (t S) 1` modulo
`t (lat S 1) + π o ^ κ`. For `t = (a)` with `0 ≠ a ∈ 𝔭` and `S = W` both sides are `1`. -/
theorem dist_reductionAt_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 K)) (S) :
    dist ((A.reductionAt v).app (S.map (t.mapAlgebraMap K)))
      (((A.reductionAt v).app S).map (t.map v.toResidue)) =
        (A.lattices v).truncatedIndex t S 1 := by
  simpa using! (A.lattices v).mul_dist_map_eq_truncatedIndex 1 _ t S

/-- **Given filtrations reduce to given filtrations**: `red F_A(x) = F_(A.fibre v)(x)`, where `red`
reduces a filtration step by step (`Reduction.subspaceHom`). The index `x` is a partition profile
(`PartitionProfile`, not a digit profile of the part `ModP`): coefficients on finitely many sites,
moved by a permutation of the sample space that changes finitely many coordinates. Example: the
coefficient `1` at one site with two symbols is a uniform bit. -/
theorem map_filtration (x : PartitionProfile) :
    (A.filtration x).map (A.reductionAt v).subspaceHom = (A.fibre v).filtration x := rfl

/-- **Reduction of filtrations commutes with symmetries.** They are generated by the *local
permutations* (permutations of the sample space that change finitely many coordinates) and
the *rotations* `X ↦ c₀ X + c₁ X'`, where `c₀, c₁ ≥ 0`, `c₀² + c₁² = 1` and `X'` is an independent
copy of the Gaussian variable `X` (`PartitionProfile.Symmetry`). They act on subspaces of `W`, so on
filtrations step by step. -/
theorem map_symmetry_smul (g : PartitionProfile.Symmetry) (y : A.M.Filtration) :
    (g • y).map (A.reductionAt v).subspaceHom = g • y.map (A.reductionAt v).subspaceHom :=
  (A.reductionAt v).map_action (isEquivariant_reductionAlong 1 _ ((A.lattices v).isEquivariant g)) y

end AdelicModel
