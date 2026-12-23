import New.Foundations.RankModule.Dimension
import New.ModP.Family.Lattice
import New.ModP.SpectralMeasure.Vector

/-!
# The module of characters

This file realises certain families of filtrations as submodules of the powers of one module `𝒳`
over `R = ℤ / p ^ n`, so that `Orbit.Subspaces` and the later files can argue with elements and let
the Witt vectors act (step 5 of the overview). The *Gaussian model* `W` is a space over `𝔽̄_p` whose
subspaces have a real dimension; its filtrations have a sum `∔` and an inner product. A *family* `x`
on a finite abelian group `Γ` attaches a filtration `x E` of `W` to each uniform random `E ∈ Γ`; the
family `𝓘` has `‖𝓘(E)‖² = log |Γ|`. Write `x ≤_f y` if `x (E + f D) ∔ y D = x E ∔ y D` for
independent `E`, `D` (`LeAlong`), and `≤` for `f = id`; `x` is *self-absorbing* if `x ≤ x ≤ ϱ 𝓘` for
some `ϱ`. Think of such an `x` as a filtration of the dual group of `Γ`. The `SpectralMeasure` `S`
cuts `𝓘` on `R` into parts over a real parameter `μ`. For a bounded measurable `δ(μ) ≥ 0` (a
*profile*) the family `v` scales the part over `μ` by the *weight* `δ(μ)`, and `T E = ∔ᵢ v (E i)`.

Main result (`SpectralMeasure.characters`): the self-absorbing families below `T` on the `R ^ σ`
satisfy the axioms for submodules with a real dimension (`ValuedModule`), by the laws of join and
meet in `Family.Lattice`. So the embedding of the file `RankModule.Points` reads them as submodules
of `𝒳 ^ σ`, the *subspaces* (`ValuedModule.Sub`): `x ≤ y` along `d ↦ d M` says `M x ⊆ y`, and the
dimension is the *mass* `⟪x, 𝓘⟫`.
-/

open Function Discrete CatZeroCone Matrix ValuedModule MetricLattice MeasureTheory
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile} {σ τ : Type} [Fintype σ] [Fintype τ]

local notation "R" => ZMod (p ^ n)
-- The family with the weight `δ` on all digits of all coordinates.
local notation "T" => S.piFiltration n fun _ => DigitProfile.onAllDigits δ

variable (S n δ σ) in
/-- A self-absorbing family on `R ^ σ` (`x ≤ x ≤ ϱ 𝓘` for some `ϱ`) that lies below the family `T`,
which gives the same weight `δ` to all base-`p` digits of all coordinates of `E ∈ R ^ σ`. These
are the objects of `SpectralMeasure.characters`, where `T` stands for the whole of `𝒳 ^ σ`. An
example is `E ↦ v (l E)` for a surjective linear form `l`. -/
@[ext] structure FamilyBelow where
  /-- The underlying family. -/
  family : CenteredFamily W.M.Filtration (σ → R)
  /-- It lies below itself and below a multiple of `𝓘`. -/
  [isSelfAbsorbing : family.IsSelfAbsorbing]
  /-- It lies below `T`, the family with the weight `δ` on all digits of all coordinates. -/
  le : family ≤ T

attribute [instance] FamilyBelow.isSelfAbsorbing

/-! ### The valued module

An `a ∈ 𝒳 ^ σ` is called a *character*, as it gives the homomorphism `d ↦ ∑ i, d i • a i` on
`R ^ σ`, with values in `𝒳` in place of the circle. A `τ × σ` matrix `M` acts on characters by
`a ↦ M a`, from `𝒳 ^ σ` to `𝒳 ^ τ`, and on the groups by the dual map `d ↦ d M`, from `R ^ τ` to
`R ^ σ`. For example the column `(1, c)` maps `𝒳` onto the line of the `(a, c a)`; its dual map is
`d ↦ d₀ + c d₁`, so this line is the family `E ↦ v (E₀ + c E₁)`.

The dimension of `𝒳` is the mass of `v`, not `1` as in a Gaussian model. For `δ = 1`, that is
`v = 𝓘`, it is `log (p ^ n)`, and `E ↦ 𝓘(ψ E)` is the subspace of the characters that factor through
the surjective homomorphism `ψ`. But `𝒳` is not the finite dual group of `R`: the dimensions of its
subspaces can fill an interval. Mathlib's `CharacterModule` is unrelated. -/

/-- The matrices `M` that map `x` into `y`, that is, with `x ≤ y` along `d ↦ d M`. -/
def FamilyBelow.hom (x : FamilyBelow S n δ σ) (y : FamilyBelow S n δ τ) :
    Submodule R (Matrix τ σ R) := AddSubgroup.toZModSubmodule _
  { carrier := {M | LeAlong M.vecMulLinear x.family y.family}
    zero_mem' := LeAlong.zero.congr (by simp)
    add_mem' hM hN := (LeAlong.add hM hN).congr (by simp)
    neg_mem' hM := (LeAlong.neg hM).congr (by simp) }

/-- Membership in `hom`, with `d ↦ d M` as an additive map, as the laws of `LeAlong` ask. -/
theorem FamilyBelow.mem_hom_iff {x : FamilyBelow S n δ σ} {y : FamilyBelow S n δ τ}
    {M : Matrix τ σ R} : M ∈ x.hom y ↔ LeAlong M.vecMulLinear.toAddMonoidHom x.family y.family :=
  .rfl

variable (S n δ) in
/-- **The module of characters**, given by its subspaces: the valued module over `R = ℤ / p ^ n`
whose stand-ins for submodules of `𝒳 ^ ι` are the self-absorbing families on `R ^ ι` below `T`, the
family with the weight `δ` on all base-`p` digits. They behave like subgroups of the dual group of
`R ^ ι`, whence the name. A matrix `M` maps `x` into `y` iff `x ≤ y` along `d ↦ d M` (`LeAlong`);
`M x + y` is the join along this map, `x ∩ M⁻¹ y` is the meet, and the dimension `val` of `x` is its
mass `⟪x, 𝓘⟫`. The module `𝒳` itself, in whose powers these families are submodules, is the
`Carrier` of this system. -/
def SpectralMeasure.characters : ValuedModule R where
  Obj ι _ := FamilyBelow S n δ ι
  hom := FamilyBelow.hom
  mapSup x M y := ⟨x.family.joinAlong y.family M.vecMulLinear.toAddMonoidHom, by
    have top : (T).LeAlong M.vecMulLinear T := S.piFiltration_leAlong _ fun _ _ _ => le_rfl
    exact joinAlong_leAlong (.of_le_left x.le top) y.le⟩
  infComap x M y := ⟨x.family.meetAlong y.family M.vecMulLinear.toAddMonoidHom, meetAlong_le x.le⟩
  val x := ⟪x.family, 1⟫
  nonempty _ _ := ⟨⟨0, zero_le _⟩⟩
  one_mem x := LeAlong.congr le_self (by simp)
  mul_mem hN hM := (LeAlong.trans (FamilyBelow.mem_hom_iff.1 hM) hN).congr (by simp)
  mem_mapSup := joinAlong_leAlong_iff.trans
    (by simp [FamilyBelow.hom, comp_def, funext (vecMulLinear_apply _)])
  mem_infComap := FamilyBelow.mem_hom_iff.trans <| leAlong_meetAlong_iff.trans
    (by simp [FamilyBelow.hom, comp_def, funext (vecMulLinear_apply _)])
  modular x M y := (add_comm ..).trans (mass_meetAlong_add_mass_joinAlong x.family y.family _)
  eq_of_val_le h le := FamilyBelow.ext (eq_of_le_of_inner_one_le (LeAlong.congr h (by simp)) le)

/-! ### From subspaces to families

`(S.characters n δ).Sub σ` is the type of the subspaces of `𝒳 ^ σ`. It is a copy of
`FamilyBelow S n δ σ`, and `x.family` is the family of the subspace `x`. The set `x.hom y` consists
of the matrices that map `x` into `y`, and `val x` is the dimension of `x`. -/

variable {x x' : (S.characters n δ).Sub σ} {y : (S.characters n δ).Sub τ}
  {M : Matrix τ σ (ZMod (p ^ n))}

variable (x) in
/-- The self-absorbing family on `R ^ σ` that a subspace of `𝒳 ^ σ` comes from. The lemmas below
translate inclusion, dimension and images of subspaces into statements on these families. -/
def _root_.ValuedModule.Sub.family : CenteredFamily W.M.Filtration (σ → R) := FamilyBelow.family x

instance : x.family.IsSelfAbsorbing := FamilyBelow.isSelfAbsorbing x

/-- The family of a subspace lies below the family `T` with the weight `δ` on all digits. -/
theorem family_le : x.family ≤ T := FamilyBelow.le x

/-- A subspace is determined by its family. -/
theorem family_injective : Injective (Sub.family : (S.characters n δ).Sub σ → _) :=
  fun _ _ => FamilyBelow.ext

/-- Every self-absorbing family below `T` is the family of a subspace. -/
theorem exists_family_eq {u : CenteredFamily W.M.Filtration (σ → R)} [u.IsSelfAbsorbing]
    (le : u ≤ T) : ∃ x : (S.characters n δ).Sub σ, x.family = u := ⟨FamilyBelow.mk u le, rfl⟩

/-- The matrix `M` maps `x` into `y` iff the family of `x` lies below that of `y` along
`d ↦ d M`. -/
theorem mem_hom_iff_leAlong : M ∈ x.hom y ↔ LeAlong M.vecMulLinear x.family y.family :=
  .rfl

/-- Inclusion of subspaces is the order of families. -/
theorem le_iff_family_le : x ≤ x' ↔ x.family ≤ x'.family := by
  classical
  rw [← Sub.one_mem_hom_iff_le, mem_hom_iff_leAlong]
  exact ⟨(·.congr (by simp)), (·.congr (by simp))⟩

instance (ι) [Fintype ι] : BoundedOrder ((S.characters n δ).Sub ι) where
  top := FamilyBelow.mk _ le_self
  le_top _ := le_iff_family_le.2 family_le
  bot := FamilyBelow.mk 0 (zero_le _)
  bot_le _ := le_iff_family_le.2 (zero_le _)

/-- The dimension of a subspace is the mass `⟪·, 𝓘⟫` of its family. -/
theorem val_eq : val x = ⟪x.family, 1⟫ := rfl

/-- The family of the least subspace is zero. -/
theorem family_bot : (⊥ : (S.characters n δ).Sub σ).family = 0 := rfl

/-- The family of the greatest subspace is `T`, with the weight `δ` on all digits. -/
theorem family_top : (⊤ : (S.characters n δ).Sub σ).family = T := rfl

/-- If the fibres of `d ↦ d M` have equal size, that is, if it is surjective, then the family of the
image of `x` under `M` is the pull-back `E ↦ x.family (E M)`. -/
theorem family_map_eq_comap (hM : IsBalanced M.vecMulLinear.toAddMonoidHom) :
    (x.map M).family = x.family.comap _ hM :=
  restrict_eq_comap (x := x.family) hM

attribute [irreducible] Sub.family SpectralMeasure.characters

end ModP
