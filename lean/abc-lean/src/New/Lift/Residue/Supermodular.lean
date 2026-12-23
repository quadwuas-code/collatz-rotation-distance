import New.Lift.FiltrationCone.LocalPairing
import New.Lift.Residue.BoxPair

/-!
# Supermodularity at the fixed prime, and classes of sums

This file of `New.Lift.Residue` passes from fine classes of sums `X + s Y` to the residues of `X`
and `Y`: a point that pairs almost fully with the former (`Residue.OneDigit`) does so with the
latter. Let `A` be the filtration cone over a number field `F`, `𝓘(Z) = info A Z` the point of
squared norm the entropy of `Z`, and let a bar denote reduction at the fixed prime over `p`
(`red`). Fix `w` in the cone of reductions (`LimitFibre`; in use the fibre at `0` of a
reduced pencil) and put `φ Z = ⟪w, 𝓘̄(Z)⟫`. Assume `⟪w, ō⟫ ≥ -m` for the points `o` that serve
as `-𝓘(Z)` (`oppositeInfo A Z`). As `⟪w, 𝓘̄(Z)⟫ + ⟪w, ō⟫ ≤ 0`, this gives `φ ≤ m` on uniform
variables. For the classes of one random vector modulo lattices the *deficit* `m - φ` modulo
`Λ + Λ'` is at most the sum of those modulo `Λ` and `Λ'`, if the vector is uniform modulo `Λ ∩ Λ'`
(`inner_mk_add_inner_mk_le`).

Main result (`sub_inner_red_info_le`), for `R = ℤ`, a box pair `X`, `Y` of scale `q` with
`p ^ (r + 1) ∣ q`, and `D = Y mod p ^ r`: the deficit of `(X mod p ^ (r + 1), D)` is at most the sum
of the numbers `m - φ U - φ D` for the classes `U` of `X + q ^ 3 Y mod q ^ 7`, `X mod q ^ 6` and
`X + p Y mod q ^ 6`. The pair `(U, D)` is the class of `(X, Y)` modulo the lattice of the `(x, y)`
with `p ^ r ∣ y` and `x + s y ≡ 0`. The first two lattices add up to `q ^ 3 p ^ r ℤ × p ^ r ℤ`, and
all three to `p ^ (r + 1) ℤ × p ^ r ℤ` (`sup_ker_shearedClass`).
-/

open NumberField Function Discrete CatZeroCone ModP Filter Module LatticeBox
open scoped RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {R δ α β : Type} {F : Type} [Field F] [NumberField F] {A : FiltrationCone F}

/-! ### Supermodularity -/

section Common

variable (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {U : SampleSpace → α} {E : SampleSpace → β}
    {w : A.LimitFibre v} {m : ℝ}
  (cap : -m ≤ ⟪w, v.red (oppositeInfo A (pair U E))⟫) (joint : Uniform (pair U E))
include cap joint

/-- Adding `𝓘(U)` raises the inner product with `w` by little if `w` pairs almost maximally with
`𝓘̄(E)`. Let `U`, `E` be independent uniform variables, a bar the reduction `v.red` at the prime
`v`, and `⟪w, ō⟫ ≥ -m` for the point `o` that serves as `-𝓘(U, E)` (`cap`). Let `u` be centered
(`IsCentered`, like mean zero) and depend only on `E` (`DependsOnVar`, like `E`-measurability), and
`x = u ∔ 𝓘(U)`. Then `⟪w, x̄⟫ - ⟪w, ū⟫ ≤ m - ⟪w, 𝓘̄(E)⟫`. For `u = 𝓘(k)` with `k` a function of `E`
it reads `φ (k, U) + φ E ≤ φ k + m`, where `m` stands for `φ (E, U)`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.inner_coneAdd_add_le {u : A} [IsCentered u]
    (hu : DependsOnVar u E) :
    ⟪w, v.red (u ∔ info A U)⟫ + ⟪w, v.red (info A E)⟫ ≤ ⟪w, v.red u⟫ + m := by
  -- Add `𝓘̄(E)` and the reduction of the opposite `o` of `𝓘(U, E)`; this gives back `ū`.
  set o := oppositeInfo A (pair U E)
  have dropped := calc ⟪w, v.red (u ∔ info A U)⟫ + (⟪w, v.red (info A E)⟫ + ⟪w, v.red o⟫)
    _ ≤ ⟪w, v.red (u ∔ info A U) ∔ (v.red (info A E) ∔ v.red o)⟫ := by
        grw [inner_add_inner_le, inner_add_inner_le]
    _ = ⟪w, v.red u⟫ := by
        rw [← v.red_info_coneAdd joint, v.red_coneAdd_info_coneAdd joint hu]
  linarith

/-- The case `u = 0`: the point `w` pairs with `𝓘̄(U)` and `𝓘̄(E)` to at most `m` in all. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.inner_red_info_add_le :
    ⟪w, v.red (info A U)⟫ + ⟪w, v.red (info A E)⟫ ≤ m := by
  simpa using v.inner_coneAdd_add_le (u := 0) cap joint (.zero _)

end Common

open QuotientAddGroup in
/-- **Supermodularity on lattices.** Let `W` be a random element of an abelian group. For a subgroup
`Λ` let `φ Λ` be the inner product of `w` with the reduction at `v` of the point `info A (W mod Λ)`,
whose squared norm is the entropy of `W mod Λ`. The hypothesis `cap` on the negatives of such points
gives `φ ≤ m` on uniform classes. If `W` is uniform modulo `Λ ∩ Λ'`, then
`φ Λ + φ Λ' ≤ φ (Λ + Λ') + m`: the classes modulo `Λ` and `Λ'` have the common part `W mod Λ + Λ'`,
and `m` stands for the value at their join `W mod Λ ∩ Λ'`. So the deficit `m - φ` of `Λ + Λ'` is at
most the sum of those of `Λ` and `Λ'`. -/
theorem _root_.IsDedekindDomain.HeightOneSpectrum.inner_mk_add_inner_mk_le
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) {w : A.LimitFibre v} {m : ℝ}
    (cap : ∀ {γ} (Z : SampleSpace → γ), -m ≤ ⟪w, v.red (oppositeInfo A Z)⟫) [AddCommGroup α]
    {W : SampleSpace → α} {Λ Λ' : AddSubgroup α} (flat : Uniform (mk' (Λ ⊓ Λ') ∘ W)) :
    letI φ (Λ) := ⟪w, v.red (info A (mk' Λ ∘ W))⟫
    φ Λ + φ Λ' ≤ φ (Λ ⊔ Λ') + m := by
  -- The class modulo `Λ` consists of the class `k` modulo `Λ ⊔ Λ'`, a function of the class modulo
  -- `Λ'`, and a part `U` independent of the latter. Cut off `U`.
  obtain ⟨_, U, joint, eq⟩ := flat.exists_mk_eq
  set k := mk' (Λ ⊔ Λ') ∘ W
  have known : k.FactorsThrough (mk' Λ' ∘ W) := .comp_left .rfl (map Λ' _ (.id α) le_sup_right)
  have given : Independent k U := joint.swap.independent.mono known .rfl
  simp only [← info_congr eq, info_pair given]
  exact v.inner_coneAdd_add_le (cap _) joint (dependsOnVar_info.mono known)

/-! ### Pairs of boxes -/

open Ideal

variable [CommRing R] [Fintype δ] {ω : Basis δ ℤ R} {q n n' : ℕ}
  {ρ : R →+* ZMod n} {π : R →+* ZMod n'} {K K' : Ideal R} {ϖ s : R}

-- The ideal of the elements with the residue zero under `π`.
local notation "I" => RingHom.ker π

variable (π K s) in
/-- The additive map that sends `(x, y) ∈ R × R` to the class of `x + s y` modulo the ideal `K` and
the residue `π y`, for a ring map `π : R → ℤ / n'` with kernel `I`. Its kernel, written `Λ K s`
below, is the lattice of the pairs with `x + s y ∈ K` and `y ∈ I`. -/
def shearedClass : R × R →+ (R ⧸ K) × ZMod n' :=
  ((Ideal.Quotient.mk K : R →+ R ⧸ K).comp (.coprod (.id R) (.mulLeft s))).prod
    ((π : R →+ ZMod n').comp (.snd R R))

local notation "Λ" K:max s:max => AddMonoidHom.ker (shearedClass π K s)

/-- The lattice `Λ K s` of `shearedClass`. For `s = 0` it is `K × I`. -/
@[simp] theorem shearedClass_eq_zero {x y : R} :
    shearedClass π K s (x, y) = 0 ↔ x + s * y ∈ K ∧ y ∈ I := by
  simp [shearedClass, Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker, -map_add]

theorem shearedClass_surjective : Surjective (shearedClass π K s) := fun (z, d) => by
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, rfl⟩ := ZMod.ringHom_surjective π d
  exact ⟨(x - s * y, y), by simp [shearedClass]⟩

/-- **Adding a sheared lattice.** Let `I` be the kernel of `π`, and `Λ K s` the lattice of the pairs
`(x, y)` with `x + s y ∈ K` and `y ∈ I` (the kernel of `shearedClass`), so that `Λ K 0 = K × I`. If
`K ≤ K'`, the sum of `Λ K s` and `K' × I` is `(K' + s I) × I`. -/
theorem sup_ker_shearedClass (le : K ≤ K') : Λ K s ⊔ Λ K' 0 = Λ (K' ⊔ span {s} * I) 0 := by
  refine (sup_le ?_ ?_).antisymm ?_ <;> intro (x, y) hxy <;>
    obtain ⟨hx, hy⟩ := shearedClass_eq_zero.1 hxy
  · -- Write `x = (x + s y) - s y`.
    simpa [hy] using
      Submodule.sub_mem_sup (le hx) (mul_mem_mul (mem_span_singleton_self s) hy)
  · exact shearedClass_eq_zero.2 ⟨mem_sup_left hx, hy⟩
  · -- Write `x = k + s v` with `k ∈ K'` and `v ∈ I`.
    obtain ⟨k, hk, _, multiple, eq⟩ := Submodule.mem_sup.1 hx
    obtain ⟨v, hv, rfl⟩ := mem_span_singleton_mul.1 multiple
    have split : (x, y) = (s * v, -v) + (k, v + y) := by simp [add_comm _ k, eq]
    refine split ▸ AddSubgroup.add_mem_sup ?_ ?_
    all_goals simp [add_mem, hk, hv, hy]

/-- The class modulo `q ^ j` gives the same point in coordinates and in the quotient ring. -/
theorem _root_.LatticeBox.info_coordMod_pow (j : ℕ) (V : SampleSpace → R) :
    info A (coordMod ω (q ^ j) ∘ V) = info A (Ideal.Quotient.mk (span {(q : R)} ^ j) ∘ V) := by
  -- Two points have the same class, in either sense, if and only if `q ^ j` divides the difference.
  have same (x y : R) :
      coordMod ω (q ^ j) x = coordMod ω (q ^ j) y ↔ x - y ∈ span {(q : R)} ^ j := by
    rw [← sub_eq_zero, ← map_sub]
    simp [coordMod_eq_zero_iff, ← dvd_def, span_singleton_pow, mem_span_singleton, -map_sub]
  exact info_congr (Setoid.ext fun _ _ => (same ..).trans Ideal.Quotient.eq.symm)

/-- If `V` is uniform modulo `m`, its residue under a ring map to `ℤ / n`, `n ∣ m`, is uniform. -/
theorem _root_.LatticeBox.UniformMod.uniform_zmod {m} {V : SampleSpace → R} {Z : SampleSpace → β}
    (h : UniformMod m V Z) (dvd : n ∣ m) : Uniform (ρ ∘ V) :=
  (h.uniform_comp (ρ : R →+ ZMod n) (ZMod.ringHom_surjective ρ) fun x => by
    simp [(ZMod.natCast_eq_zero_iff ..).2 dvd]).1

namespace IsBoxPair

open QuotientAddGroup

variable {X Y : SampleSpace → R} (box : IsBoxPair ω q X Y)
include box

/-- The residues of the points of a pair of boxes, modulo divisors of the scale `q`, are uniform
and independent. -/
theorem uniform_pair (left : n ∣ q) (right : n' ∣ q) : Uniform (pair (ρ ∘ X) (π ∘ Y)) :=
  (box.independent.comp _ _).uniform_pair (box.uniformMod_left.uniform_zmod (left.pow (by simp)))
    (box.uniformMod_right.uniform_zmod (right.pow (by simp)))

-- The ideal of the multiples of `q ^ i`.
local notation "Q" i:max => span {(q : R)} ^ i

/-- The pair `(X, Y)` is uniform modulo the lattice of the `(x, y)` with `y ∈ I`,
`q ^ 7 ∣ x + q ^ 3 y` and `q ^ 6 ∣ x`, which holds the points `(q ^ 6 x, -q ^ 3 x)` and
`(0, q ^ 4 y)` if `q ∈ I`. -/
theorem uniform_mk_inf_far (mem : ↑q ∈ I) :
    Uniform (mk' (Λ (Q 7) (q ^ 3) ⊓ Λ (Q 6) 0) ∘ pair X Y) := by
  refine box.uniformMod_left.uniform_comp_pair box.uniformMod_right (mk'_surjective _)
    (fun x => ⟨-(q ^ 3 * x), ?_⟩) fun y => ?_
  all_goals
    simp [mul_mem_right, (I).pow_mem_of_mem mem, ← mul_assoc, ← pow_add, span_singleton_pow]

/-- Let `X`, `Y` fill boxes of sides `q ^ 6`, `q ^ 4` (`box`), let `ϖ ∈ R` be arbitrary, `q` in the
kernel `I` of `π` and `q ^ 4` in the ideal `K`. Then `(X, Y)` is uniform modulo the lattice of the
`(x, y) ∈ K × I` with `q ^ 6 ∣ x + ϖ y`; `Q 6` is the ideal of the multiples of `q ^ 6`. -/
theorem uniform_mk_inf_near (mem : ↑q ∈ I) (mem' : (q ^ 4 : R) ∈ K) :
    Uniform (mk' (Λ (Q 6) ϖ ⊓ Λ K 0) ∘ pair X Y) := by
  -- The lattice holds the points `(q ^ 6 x, 0)` and `(-ϖ q ^ 4 y, q ^ 4 y)`.
  -- Apply the criterion to the pair `(Y, X)`, with the quotient map read on swapped pairs.
  refine box.uniformMod_right.uniform_comp_pair box.uniformMod_left
    (π := (mk' _).comp (.prod (.snd R R) (.fst R R)))
    ((mk'_surjective _).comp Prod.swap_surjective) (fun y => ⟨-(q ^ 4 * (ϖ * y)), ?_⟩) fun x => ?_
  · -- The point `(-ϖ q ^ 4 y, q ^ 4 y)` has `x + ϖ y = 0`, and it lies in `K × I`.
    simp [mul_mem_right, (I).pow_mem_of_mem mem, mem', mul_left_comm ϖ]
  · -- The point `(q ^ 6 x, 0)` has `q ^ 6 x ∈ K`.
    simp [mul_mem_right, K.pow_mem_of_pow_mem mem', span_singleton_pow]

/-! Let `φ Z` be the inner product of a point `w` with the reduction of `info A Z`, the point whose
squared norm is the entropy of `Z`. The hypothesis `cap` gives `φ ≤ m` on uniform variables. -/

variable {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)} {w : A.LimitFibre v} {m : ℝ}
  (cap : ∀ {γ} (Z : SampleSpace → γ), -m ≤ ⟪w, v.red (oppositeInfo A Z)⟫)
include cap

local notation "φ" Z:max => ⟪w, IsDedekindDomain.HeightOneSpectrum.red v (info A Z)⟫

/-- **Only the residues matter.** Let `X`, `Y` fill boxes of sides `q ^ 6`, `q ^ 4` (`IsBoxPair`),
and let the residue maps `ρ`, `π` have the kernels `J`, `I`, where `J = (q ^ 3, ϖ) I` and `q ∈ I`;
for example `ϖ = p`, `I = (p ^ r)`, `J = (p ^ (r + 1))` and `q` a high power of `p`. Let `φ Z` be
the inner product of `w` with the reduction of `info A Z`. Take the classes `U` of `X + q ^ 3 Y`
modulo `q ^ 7` and of `X`, `X + ϖ Y` modulo `q ^ 6`. Then `m - φ (ρ X, π Y)` is at most the sum of
the three numbers `m - φ U - φ (π Y)`; each bounds the deficit of the pair `(U, π Y)`, as
`φ U + φ (π Y) ≤ φ (U, π Y)`. In use `φ U` and `φ (π Y)` are nearly the entropies of `ρ X` and
`π Y`, and `m` is their sum, so that these numbers are small. In the example, with `R = ℤ`, the
lattices of the last two classes alone span `J × I`, but `(X, Y)` is not uniform modulo their
intersection, as `Y` is uniform only modulo `q ^ 4`; so the first lattice is added beforehand. -/
theorem sub_inner_red_info_le (eq : span {(q ^ 3 : R), ϖ} * I = RingHom.ker ρ) (dvd : n' ∣ q) :
    letI e (i) (s : R) := m - φ (coordMod ω (q ^ i) ∘ (X + s • Y)) - φ (π ∘ Y)
    m - φ (pair (ρ ∘ X) (π ∘ Y)) ≤ e 7 (q ^ 3) + e 6 0 + e 6 ϖ := by
  -- Let `ψ L` be the value of `φ` at the class of `W = (X, Y)` modulo `L`. The class modulo `Λ K s`
  -- consists of the classes of `X + s Y` and `Y`.
  let W := pair X Y
  let ψ (L : AddSubgroup (R × R)) := φ (mk' L ∘ W)
  let M (K s) := ψ (Λ K s)
  have classes (K s) : φ (pair (Ideal.Quotient.mk K ∘ (X + s • Y)) (π ∘ Y)) = M K s := by
    change φ (kerLift (shearedClass π K s) ∘ mk' (Λ K s) ∘ W) = _
    rw [info_comp_of_injective (kerLift_injective _)]
  -- If `W` is uniform modulo a smaller lattice, these two classes are uniform and independent.
  have split {L i s} (h : Uniform (mk' L ∘ W)) (le : L ≤ Λ (Q i) s) :
      φ (coordMod ω (q ^ i) ∘ (X + s • Y)) + φ (π ∘ Y) ≤ M (Q i) s := by
    let U := Ideal.Quotient.mk (Q i) ∘ (X + s • Y)
    have flat : Uniform (pair U (π ∘ Y)) := h.comp <|
      .of_surjective_addMonoidHom (lift L _ le) (.of_comp (g := mk' L) shearedClass_surjective)
    grw [info_coordMod_pow, ← classes, v.red_info_pair flat, inner_add_inner_le]
  -- Deficits add up under sums of lattices.
  have deficit_le {K K' K'' s} (le : K ≤ K') (sum : K' ⊔ span {s} * I = K'')
      (h : Uniform (mk' (Λ K s ⊓ Λ K' 0) ∘ W)) : m - M K'' 0 ≤ m - M K s + (m - M K' 0) := by
    have supermodular := calc M K s + M K' 0
      _ ≤ ψ (Λ K s ⊔ Λ K' 0) + m := v.inner_mk_add_inner_mk_le cap h
      _ = M K'' 0 + m := by rw [sup_ker_shearedClass le, sum]
    linarith
  -- Add to `(q ^ 6) × I` the lattice for `q ^ 3`, which gives `K × I`, then that for `ϖ`.
  set J := RingHom.ker ρ
  have mem : ↑q ∈ I := by simpa [RingHom.mem_ker, ZMod.natCast_eq_zero_iff]
  let K := span {(q ^ 3 : R)} * I
  have mem_K : (q ^ 4 : R) ∈ K := pow_succ (q : R) 3 ▸ mul_mem_mul (mem_span_singleton_self _) mem
  have le : Q 6 ≤ K := by simp [span_singleton_pow, span_le, K.pow_mem_of_pow_mem mem_K]
  have sum : K ⊔ span {ϖ} * I = J := by rw [← eq, span_insert, Ideal.sup_mul]
  have far := box.uniform_mk_inf_far mem
  have near := box.uniform_mk_inf_near (ϖ := ϖ) mem mem_K
  have first : m - M K 0 ≤ m - M (Q 7) (q ^ 3) + (m - M (Q 6) 0) :=
    deficit_le (pow_le_pow_right (Nat.le_succ 6)) (sup_eq_right.2 le) far
  have second : m - M J 0 ≤ m - M (Q 6) ϖ + (m - M K 0) := deficit_le le sum near
  have residues : φ (pair (ρ ∘ X) (π ∘ Y)) = M J 0 := by
    rw [← classes, zero_smul, add_zero,
      ← info_comp_of_injective (ρ.kerLift_injective.prodMap injective_id)]
    rfl
  linarith only [residues, first, second, split far inf_le_left, split far inf_le_right,
    split near inf_le_left]

end IsBoxPair

end FiltrationCone
