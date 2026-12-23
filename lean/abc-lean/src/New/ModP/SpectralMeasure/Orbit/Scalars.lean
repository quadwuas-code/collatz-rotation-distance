import Lib.WittVector.UniversalProperty
import New.ModP.SpectralMeasure.Orbit.Diagonal

/-!
# The characters are a module over the Witt vectors

This is the main file of the folder `Orbit`, in step 5 of the overview (Digits): the Witt vectors
`W(K)`, `K` the algebraic closure of `𝔽_p`, act on the module `𝒳` of the characters of `ℤ / p ^ n`
(`characters`; plan in `Orbit.Splitting`, glossary in `Orbit.Subspaces`). So matrices over `W(K)`,
such as that of `X ↦ [t] X`, move digit filtrations (`OsculatingCurve`,
`WittVanishing.JetDuality.WittAction.DigitExtension`). In the code `𝕎` is `W(K)`, and `W` is the
Gaussian model. Write `N w t` for the orbit map at `t ∈ Kˣ` for the degrees `w : σ → ℕ`, a
Harder–Narasimhan fibre on `ℙ¹` (`orbitMap`).

Theorem (`exists_isTeichmullerAction`): if `n ≥ 1` and some `p ^ k δ` is zero or `𝔥 μ` at each `μ`,
for the profile `δ` of `𝒳` and the unit `𝔥`, then `W(K)` acts on `𝒳` and `N (pⁿ w) t` is the image
under `diag([t] ^ wᵢ)`. Proof: by saturation a line has an orbit (`Orbit.Lines`), and so the
diagonal has an orbit under `(0, pⁿ)` (`Orbit.Diagonal`). Its point at
`t` is the graph of an endomorphism `f t`, and these determine all `N (pⁿ w) t`. The symmetry
`t ↦ 1 - t` of `ℙ¹` gives `(f s + f t - 1) ^ n = 0` if `s + t = 1`, as `[s] + [t] - 1 ∈ p W(K)`
predicts. A multiplicative map `f` with this property, from an infinite perfect field to a ring with
`pⁿ = 0`, extends to a ring map on `W(K)` with `[t] ↦ f t` (`exists_ringHom_teichmuller`).
Consequences: the graph of each Witt vector is a subspace (`exists_graph`), and the linear law for
digit filtrations holds for matrices over `W(K)` (`smul_subset`).
-/

open ValuedModule Matrix Matrix.Module WittVector MeasureTheory
open scoped NNReal Pointwise

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : ℝ≥0}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile} {σ : Type} [Fintype σ]
  {x y : (S.characters n δ).Sub σ}

local notation "K" => 𝔽̄_[p]

-- `X σ` is the lattice of the subspaces of `𝒳 ^ σ`, `N w t` the orbit map, and `τ t = [t]`.
local notation "R" => ZMod (p ^ n)
local notation "X" => ValuedModule.Sub (S.characters n δ)
local notation "𝒳" => ValuedModule.Carrier (S.characters n δ)
local notation "𝕎" => WittVector p K
local notation "N" => orbitMap
local notation "π" => (p : R) ^ (n - 1)
local notation "τ" t:max => teichmuller p (t : K)

variable (S n δ) in
/-- Let the Witt vectors act on the module `𝒳` (`characters`), so that square matrices `G` over
`W(K)` act on tuples, and `G • x` is the image of a set `x` of tuples. The action is a Teichmüller
action if the orbit maps (`orbitMap`, fibres of Harder–Narasimhan filtrations) are multiplications
by Teichmüller representatives `[t]`. For example, the orbit map at `t` for the degrees `(0, p ^ n)`
takes the diagonal of `𝒳 ^ 2` to the graph of `[t]`. -/
structure IsTeichmullerAction [Module 𝕎 𝒳] : Prop where
  /-- For the degrees `p ^ n w`, the map `N_t` takes each subspace to its image under the diagonal
  matrix with the entries `[t] ^ w i`. -/
  coe_orbitMap {σ : Type} [Fintype σ] [DecidableEq σ] (w : σ → ℕ) (t : Kˣ) (x : X σ) :
    N (p ^ n • w) t x = diagonal (τ t ^ w ·) • (x : Set (σ → 𝒳))

section Existence

-- The diagonal of `𝒳 ^ 2`, and the point `γ t` at `t` of its orbit, a linear relation on `𝒳`.
local notation "Δ" => S.line δ (1 : R)
local notation "γ" t:max => N ![0, p ^ n] t Δ

/-- **Reduction to the diagonal** `Δ` of `𝒳 ^ 2`. Write `N w t` for the orbit map at `t` for the
degrees `w`, and let the relation `γ u` be the image of `Δ` under `N (0, p ^ n) u`. Let `Δ` have an
orbit under `(0, p ^ n)`, that is `γ 1 = Δ` (`HasOrbit`). Then the image of a subspace `x` under
`N (p ^ n w) t` consists of the `b` for which some `a ∈ x` has `(a i, b i) ∈ γ (t ^ w i)` for all
`i`. -/
theorem mem_orbitMap_iff_exists_related (orbit : HasOrbit Δ ![0, p ^ n]) {w : σ → ℕ} {t : Kˣ} {b} :
    b ∈ N (p ^ n • w) t x ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ γ (t ^ w i) := by
  -- For relations `Γ i` let `P Γ` be the pairs `(a, b)` with `a ∈ x` and `(a i, b i) ∈ Γ i`, and
  -- `D Γ` their second members.
  let P (Γ : σ → X (Fin 2)) : X (σ ⊕ σ) := x.comap (selectionMatrix R .inl) ⊓
    Finset.univ.inf fun i => (Γ i).comap (selectionMatrix R ![.inl i, .inr i])
  let D (Γ) := (P Γ).map (selectionMatrix R .inr)
  have mem (Γ b) : b ∈ D Γ ↔ ∃ a ∈ x, ∀ i, ![a i, b i] ∈ Γ i := by
    have row (a i) : Sum.elim a b ∘ ![.inl i, .inr i] = ![a i, b i] := by simp [funext_iff]
    simp [D, P, Sub.mem_map_selectionMatrix, Sum.exists_fun_iff_exists_elim, Sub.mem_finset_inf,
      row]
  -- Give `a` the degree `0`. The rows are translated along the orbit of `Δ`.
  have row (i) : IsTranslate ![0, p ^ n * w i] t Δ (γ (t ^ w i)) := by
    simpa [mul_comm (w i)] using orbit.isTranslate (w i)
  have pairs : IsTranslate (Sum.elim 0 (p ^ n • w)) t (P fun _ => Δ) (P fun i => γ (t ^ w i)) :=
    .inf (.comap .zero (isGraded_selectionMatrix _ fun _ => rfl))
      (.finset_inf fun i _ => (row i).comap (isGraded_selectionMatrix _ (by simp)))
  have moved : IsTranslate (p ^ n • w) t (D fun _ => Δ) (D fun i => γ (t ^ w i)) :=
    pairs.map (isGraded_selectionMatrix _ fun _ => rfl)
  have same : D (fun _ => Δ) = x := Sub.ext (by simp [mem, ← funext_iff])
  rw [← mem, ← moved.forth, same]

/-- **The orbit of the diagonal consists of graphs.** Let the diagonal have an orbit under the
degrees `(0, p ^ n)`. Then its point at `t` is the graph of `f t`, for a multiplicative map `f` from
`Kˣ` to the linear endomorphisms of `𝒳`. -/
theorem exists_monoidHom_graph (orbit : HasOrbit Δ ![0, p ^ n]) :
    ∃ f : Kˣ →* Module.End R 𝒳, ∀ t a b, ![a, b] ∈ γ t ↔ f t • a = b := by
  -- By the law of the orbit maps, the relations `γ t` compose like the elements of the group `Kˣ`.
  have unit (a b : 𝒳) : ![a, b] ∈ γ 1 ↔ a = b := by simp [orbit.forth]
  have comp (s t) (a c : 𝒳) : ![a, c] ∈ γ (s * t) ↔ ∃ b, ![a, b] ∈ γ t ∧ ![b, c] ∈ γ s := by
    have law : N (p ^ n • ![0, 1]) s (γ t) = γ (s * t) := by
      simpa [mul_comm s] using orbit.orbitMap_orbitMap 1
    rw [← law, mem_orbitMap_iff_exists_related orbit]
    simp [Fin.exists_fin_succ_pi, unit]
  -- A relation with an inverse is the graph of a map: `γ t` relates `a` to some `g t a`, which
  -- `γ t⁻¹` relates to `a`. If `γ t` relates `a` to `b`, then `γ 1` relates `g t a` to `b`.
  choose g forth back using fun t a => (comp t⁻¹ t a a).1 (by simp [unit])
  have graph (t a b) : ![a, b] ∈ γ t ↔ g t a = b := by
    refine ⟨fun mem => ?_, fun eq => by simpa only [eq] using forth t a⟩
    simpa [unit] using (comp t t⁻¹ ..).2 ⟨a, back t a, mem⟩
  -- The map is additive, as its graph is a subgroup, and so linear over `ℤ / p ^ n`.
  have add (t a b) : g t (a + b) = g t a + g t b := by
    simpa [graph] using add_mem (forth t a) (forth t b)
  let f (t) : Module.End R 𝒳 := (AddMonoidHom.mk' (g t) (add t)).toZModLinearMap _
  have one : f 1 = 1 := LinearMap.ext fun a => (graph ..).1 ((unit a a).2 rfl)
  have mul (s t) : f (s * t) = f s * f t :=
    LinearMap.ext fun a => (graph ..).1 ((comp ..).2 ⟨_, forth t a, forth s _⟩)
  exact ⟨⟨⟨f, one⟩, mul⟩, graph⟩

variable [NeZero n]

/-- **Additivity up to nilpotents.** Let the line of slope `π = p ^ (n - 1)` have an orbit under the
degrees `(0, 1)`, and let the orbit of the diagonal consist of the graphs of the
`f t`. If `s + t = 1`, then `(f s + f t - 1) ^ n = 0`. The exponent is `n` because each factor acts
as zero on what `p` kills, and so removes one of the `n` digits. -/
theorem pow_eq_zero_of_add_eq_one (base : HasOrbit (S.line δ π) ![0, 1])
    {f : Kˣ →* Module.End R 𝒳} (graph : ∀ t a b, ![a, b] ∈ γ t ↔ f t • a = b)
    (s t : Kˣ) (sum : (s + t : K) = 1) : (f s + f t - 1) ^ n = 0 := by
  -- The point at `t ^ p ^ n` of the orbit of the line of slope `π` is the graph of `π f t`.
  have point (t b) : b ∈ N ![0, 1] (t ^ p ^ n) (S.line δ π) ↔ f t • π • b 0 = b 1 := by
    rw [← (base.isTranslate _).forth, mem_orbitMap_iff_exists_related (hasOrbit_diagonal base)]
    simp [graph, Fin.exists_fin_succ_pi]
  -- Reflect it; the `p ^ n`-th powers of `s` and `t` also have the sum `1`. So `g = f s + f t - 1`
  -- kills the multiples of `π`, which by freeness are the elements that `p` kills.
  set g := f s + f t - 1
  have killed (a : 𝒳) : g • π • a = 0 := by
    have powers : ((s ^ p ^ n : Kˣ) + (t ^ p ^ n : Kˣ) : K) = 1 := by
      simp [← add_pow_char_pow, sum]
    have reflected : f s • π • a = π • a - f t • π • a := by
      simpa [point, onTuples_apply, sub_eq_add_neg] using
        Sub.mem_hom.1 (reflection_mem_hom powers) _ ((point t ![a, f t • π • a]).2 rfl)
    simp [g, sub_smul, add_smul, reflected]
  -- Then `g ^ k` kills what `p ^ k` kills.
  have power (k) (a : 𝒳) (zero : (p : R) ^ k • a = 0) : g ^ k • a = 0 := by
    induction k generalizing a with
    | zero => simpa using zero
    | succ k ih =>
      obtain ⟨b, eq⟩ := smul_eq_zero_iff_exists.1 (by rwa [pow_succ', mul_smul] at zero)
      rw [pow_succ, mul_smul, ih _ (by simpa [eq, smul_comm g] using killed b)]
  exact eq_of_smul_eq_smul fun a : 𝒳 => by simp [power n a, ZMod.natCast_pow_eq_zero_of_le]

variable (S n) in
/-- **The Witt vectors act.** Let `n ≥ 1`, and let a multiple `m = p ^ k δ` of the profile be zero
or `𝔥 μ` at each point `μ`. Then `W(K)` acts on `𝒳` in such a way that the orbit map at `t` for the
degrees `p ^ n w` is the image under the diagonal matrix of the `[t] ^ w i`. -/
theorem exists_isTeichmullerAction {k : ℕ} {m : Profile} (multiple : p ^ k • δ = m)
    (full : ∀ μ, m μ = 0 ∨ (m μ : ℝ) = 𝔥 * μ) :
    ∃ _ : Module 𝕎 𝒳, S.IsTeichmullerAction n δ := by
  -- The saturation law holds for the weight `m`, and so for `δ`, as rounding commutes with powers
  -- of `p`. So the line of slope `π` has an orbit.
  let V := S.filtration n (.onAllDigits δ)
  let q := (p : ℝ≥0) ^ k
  have scaled : S.filtration n (.onAllDigits m) = q • V := by
    rw [← multiple, ← filtration_smul, ← Nat.cast_smul_eq_nsmul ℝ≥0, Nat.cast_pow]
    rfl
  have rounded : (q • V.leastSaturating).LeAlong (AddMonoidHom.mulLeft π) (q • V) := by
    rw [← leastSaturating_pow_smul, ← scaled]
    exact S.leastSaturating_filtration_leAlong full
  have base : HasOrbit (S.line δ π) ![0, 1] :=
    hasOrbit_line (by simpa [q, NeZero.ne p] using rounded.smul q⁻¹)
  -- The multiplicative map `f` is additive up to nilpotents, so it extends to `W(K)`.
  have orbit := hasOrbit_diagonal base
  obtain ⟨f, graph⟩ := exists_monoidHom_graph orbit
  have torsion : (p : Module.End R 𝒳) ^ n = 0 := by
    simpa using congr(algebraMap R (Module.End R 𝒳) $(ZMod.natCast_pow_eq_zero_of_le p le_rfl))
  obtain ⟨φ, value⟩ := exists_ringHom_teichmuller torsion f (pow_eq_zero_of_add_eq_one base graph)
  let action := Module.compHom 𝒳 φ
  have scalar (χ : 𝕎) (a : 𝒳) : χ • a = φ χ • a := rfl
  -- Both sides consist of the tuples `f t ^ w i • a i` with `a ∈ x`.
  refine ⟨action, ⟨fun w t x => Set.ext fun b => ?_⟩⟩
  simp [mem_orbitMap_iff_exists_related orbit, graph, Set.mem_smul_set, diagonal_apply, funext_iff,
    scalar (τ t ^ _), value, -nsmul_eq_mul]

end Existence

/-! ### Matrices over the Witt vectors -/

variable [Module (WittVector p 𝔽̄_[p]) (S.characters n δ).Carrier]

/-- The Witt vector `p ^ n` acts as zero. -/
theorem pow_smul_eq_zero (a : 𝒳) : (p : 𝕎) ^ n • a = 0 := mod_cast ZModModule.char_nsmul_eq_zero _ a

namespace IsTeichmullerAction

variable [DecidableEq σ] (h : S.IsTeichmullerAction n δ)
include h

/-- Under a Teichmüller action every subspace has an orbit under the degrees `p ^ n w`. -/
theorem hasOrbit (w : σ → ℕ) : HasOrbit x (p ^ n • w) := by
  constructor <;> simp [← SetLike.coe_set_eq, h.coe_orbitMap, -nsmul_eq_mul]

/-- Let `W(K)` act on `𝒳` with the orbit maps as Teichmüller multiplications. Let the subspace `y`
of `𝒳 ^ σ` correspond to a filtration that gives each base-`p` digit of each coordinate a weight
(`piFiltration`). Then `y` is a `W(K)`-submodule. -/
theorem smul_mem {B} (hy : y.family = S.piFiltration n B) (χ : 𝕎) {b} (mem : b ∈ y) :
    χ • b ∈ y := by
  refine induction_on_teichmuller (n := n) (fun χ => ?multiple) (fun t => ?unit)
    (fun χ ψ hχ hψ => ?add) χ
  case multiple => simp [mul_smul, Pi.smul_def, pow_smul_eq_zero, ← Pi.zero_def]
  case unit =>
    -- The orbit maps fix `y`, so it is stable under the `[t]`.
    rw [← orbitMap_of_family_eq hy, ← SetLike.mem_coe, h.coe_orbitMap 1 t]
    exact ⟨b, mem, by simp⟩
  case add => simpa [add_smul] using add_mem hχ hψ

/-- **Lines with slopes in `W(K)`.** Under a Teichmüller action the graph of the multiplication by
a Witt vector `χ` is a subspace of `𝒳 ^ 2`. -/
theorem exists_graph (χ : 𝕎) : ∃ Γ : X (Fin 2), ∀ a, a ∈ Γ ↔ χ • a 0 = a 1 := by
  refine induction_on_teichmuller (n := n) (fun χ => ?multiple) (fun t => ?unit)
    (fun χ ψ ⟨Γ, memΓ⟩ ⟨Λ, memΛ⟩ => ?add) χ
  case multiple =>
    -- Multiples of `p ^ n` act as zero, and their graph is the first axis.
    exact ⟨S.line δ 0, by simp [mul_smul, pow_smul_eq_zero]⟩
  case unit =>
    -- The graph of `[t]` is a point of the orbit of the diagonal.
    refine ⟨N (p ^ n • ![0, 1]) t (S.line δ 1), fun a => ?_⟩
    rw [← SetLike.mem_coe, h.coe_orbitMap]
    simp [Set.mem_smul_set, Fin.exists_fin_succ_pi, funext_iff]
  case add =>
    -- The graph of `χ + ψ` is the image of the triples `(u, χ u, ψ u)` under `(u, v + w)`.
    let triples : X (Fin 3) :=
      Γ.comap (selectionMatrix R ![0, 1]) ⊓ Λ.comap (selectionMatrix R ![0, 2])
    refine ⟨triples.map !![1, 0, 0; 0, 1, 1], ?_⟩
    simp [triples, Sub.mem_map, memΓ, memΛ, Fin.exists_fin_succ_pi, funext_iff, onTuples_apply,
      Fin.sum_univ_three, add_smul]

/-- **The linear law over the Witt vectors.** Let `W(K)` act on `𝒳` with the orbit maps as
Teichmüller multiplications. Let the subspaces `x` and `y` belong to the filtrations that give the
base-`p` digit `l` of a coordinate the weights `A i l` and `B j l` (`piFiltration`). Suppose that
each nonzero entry `G j i` is divisible by some `p ^ k` with `A i (l + k) ≤ B j l` for all `l`. Then
`G` maps `x` into `y`.

For the single entry `p ^ k`, which shifts the digits by `k`, this is the shear law
(`filtration_leAlong_pow_mul`). For integer entries and `k = 0` it is the linear law
`piFiltration_leAlong`. -/
theorem smul_subset {A B}
    (hx : x.family = S.piFiltration n A) (hy : y.family = S.piFiltration n B) {G : Matrix σ σ 𝕎}
    (entries : ∀ j i, G j i ≠ 0 → ∃ k : ℕ, (p : 𝕎) ^ k ∣ G j i ∧ ∀ l, A i (l + k) ≤ B j l) :
    G • (x : Set (σ → 𝒳)) ⊆ y := by
  -- It suffices to treat one entry `G j i = p ^ k χ`.
  rintro _ ⟨a, ha, rfl⟩
  rw [matrix_eq_sum_single G]
  simp only [Finset.sum_smul, single_smul]
  refine sum_mem fun j _ => sum_mem fun i _ => ?_
  obtain zero | ⟨k, ⟨χ, eq⟩, le⟩ := or_iff_not_imp_left.2 (entries j i)
  · simp [zero]
  -- Multiplication by `p ^ k` moves the digits up by `k`, so this entry maps `x` into `y`.
  have shear : single j i ((p : R) ^ k) ∈ x.hom y := by
    -- The matrix takes `d` to the tuple with `p ^ k d j` at `i` and `0` elsewhere.
    rw [mem_hom_iff_leAlong, hx, hy]
    exact (S.filtration_leAlong_pow_mul fun l _ => le l).piFiltration.single_piFiltration.congr
      (by simp [← mulVec_transpose, single_mulVec_eq, ← Pi.single_smul])
  have value : Pi.single j (G j i • a i) = χ • single j i ((p : R) ^ k) • a := by
    rw_mod_cast [eq, mul_comm, mul_smul, single_smul, Pi.single_smul]
  exact value ▸ h.smul_mem hy χ (Sub.mem_hom.1 shear a ha)

end IsTeichmullerAction

end ModP.SpectralMeasure
