import New.ModP.SpectralMeasure.Orbit.Lines

/-!
# The diagonal has an orbit

This file shows that the diagonal of `𝒳 ^ 2` has an orbit; its points will be the graphs of the
Teichmüller scalars (`Orbit.Scalars`; step 5 of the overview). Here `𝒳` is the module of the
characters of `ℤ / p ^ n` below a profile `δ` (glossary in `Orbit.Subspaces`). A subspace `x` of
`𝒳 ^ σ` *has an orbit* under the degrees `w : σ → ℕ` if the orbit map `N_1`, which imitates the
action of `1 ∈ Kˣ`, fixes it. This passes to meets and to images and preimages under graded matrices
(`IsTranslate.inf`, `map`, `comap`), and orbits under `w`, `w'` give one under `w + w'`
(`HasOrbit.add`).

Theorem (`hasOrbit_diagonal`): if `n ≥ 1` and the line of slope `p ^ (n - 1)` has an orbit under
`(0, 1)` (`hasOrbit_line`), then the diagonal has one under `(0, p ^ n)`. Let `Λ d` consist of the
pairs `(a, a)` with `p ^ d a = 0`. The hypothesis gives an orbit for `Λ 1` under `(0, 1)`, and by
induction `Λ (d + 1)` has one under `(0, p ^ d)`. An orbit for `Λ d` gives orbits for kernels of
matrices (`HasOrbit.ker`), and the step multiplies the degree by `p` by adding `p + 1` gradings of
one kernel in `𝒳 ^ (p + 2)`. Picture `N_1` as `diag(λ ^ wᵢ)` for a scalar `λ`. Saturation is known
only on the lowest digit, so only `λ ≡ 1 mod p`; but then `λ ^ (p ^ d) ≡ 1 mod p ^ (d + 1)`.
-/

open Matrix ValuedModule MeasureTheory

noncomputable section

namespace ModP.SpectralMeasure

open CenteredFamily IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {W : GaussianModel 𝔽̄_[p]} {𝔥 : NNReal}
  {S : SpectralMeasure W 𝔥} {n : ℕ} {δ : Profile}

-- The ring, the lattices `X σ` of the subspaces of `𝒳 ^ σ`, the module `𝒳`, and `π = p ^ (n - 1)`.
local notation "R" => ZMod (p ^ n)
local notation "X" => ValuedModule.Sub (S.characters n δ)
local notation "𝒳" => ValuedModule.Carrier (S.characters n δ)
local notation "π" => (p : R) ^ (n - 1)

/-- The subspace `Λ d` of the pairs `(a, a)` with `p ^ d a = 0`; for `d ≥ n` it is the diagonal. -/
def torsionDiagonal (d : ℕ) : X (Fin 2) := .comap !![1, -1; p ^ d, 0] ⊥

local notation "Λ" d:max => (torsionDiagonal d : X (Fin 2))

@[simp] theorem mem_torsionDiagonal {d} {a : Fin 2 → 𝒳} :
    a ∈ Λ d ↔ a 0 = a 1 ∧ (p : R) ^ d • a 0 = 0 := by
  simp [torsionDiagonal, funext_iff, onTuples_apply, add_neg_eq_zero]

/-- **Orbits of kernels.** Let `Λ d`, the pairs `(a, a)` with `p ^ d a = 0`, have an orbit under the
degrees `(0, q)`. Give the coordinates in `T` the degree `0` and the others the degree `q`. The
kernel of a matrix `C` has an orbit if on it `p ^ d` kills the part of each equation that reads the
coordinates in `T`. Picture a scalar `λ` on the other coordinates that fixes what `p ^ d` kills. -/
theorem HasOrbit.ker {d q : ℕ} (h : HasOrbit (Λ d) ![0, q]) {σ τ : Type} [Fintype σ] [Fintype τ]
    [DecidableEq σ] {C : Matrix τ σ R} {T : Finset σ}
    (killed : ∀ a ∈ (.comap C ⊥ : X σ), ∀ r, (p : R) ^ d • ∑ k ∈ T, C r k • a k = 0) :
    HasOrbit (.comap C ⊥ : X σ) (if · ∈ T then 0 else q) := by
  -- Write each equation `r` with the terms of `T` on the left and the others on the right. The
  -- kernel is where all these pairs of sides lie in `Λ d`.
  let sides (r) : Matrix (Fin 2) σ R :=
    of ![fun k => if k ∈ T then C r k else 0, fun k => if k ∈ Tᶜ then -C r k else 0]
  have same : .comap C ⊥ = Finset.univ.inf fun r => (Λ d).comap (sides r) := Sub.ext fun a =>
    calc _ ↔ ∀ r, ∑ k, C r k • a k = 0 ∧ (p : R) ^ d • ∑ k ∈ T, C r k • a k = 0 := by
          simpa [onTuples_apply, funext_iff, forall_and] using killed a
      _ ↔ _ := by
          simp [sides, Sub.mem_finset_inf, onTuples_apply, -Finset.mem_compl,
            eq_neg_iff_add_eq_zero, Finset.sum_add_sum_compl]
  exact same ▸ .finset_inf fun r _ => h.comap (by simp +contextual [IsGraded, sides])

/-- The step of the induction in `hasOrbit_diagonal`. Let `Λ d` be the subspace of the pairs
`(a, a)` with `p ^ d a = 0`. If the orbit map at `1` for the degrees `(0, q)` fixes `Λ (d + 1)`
(`HasOrbit`), then that for the degrees `(0, p q)` fixes `Λ (d + 2)`. -/
theorem HasOrbit.torsionDiagonal_succ {d q : ℕ} (h : HasOrbit (Λ (d + 1)) ![0, q]) :
    HasOrbit (Λ (d + 2)) ![0, p * q] := by
  -- Let `y` be the subspace of the `(s; a₀, …, a_p)` in `𝒳 ^ (p + 2)` with `p ^ (d + 2) s = 0`,
  -- `(p + 1) s = ∑ aⱼ` and `p s = p aⱼ`. The rows of `C` are these equations.
  let C : Matrix (Fin 2 ⊕ Fin (p + 1)) (Option (Fin (p + 1))) R := of <| Sum.elim
    ![(·.elim (p ^ (d + 1) * p) 0), (·.elim (p + 1) (-1))]
    fun j => (·.elim p (-Pi.single j p))
  let y : X _ := .comap C ⊥
  have mem (a) : a ∈ y ↔ (p : R) ^ (d + 1) • (p : R) • a none = 0 ∧
      (p : R) • a none + a none = ∑ j, a (some j) ∧
      ∀ j, (p : R) • a none = (p : R) • a (some j) := by
    simp [y, C, funext_iff, onTuples_apply, Pi.single_apply, add_smul, mul_smul, add_neg_eq_zero,
      and_assoc]
  -- It has an orbit under the degree `0` on `s`, `aᵢ` and `q` on the other `aⱼ`: as `p ^ (d + 1)`
  -- kills `s - aᵢ` and `p s`, it kills `u s + v aᵢ` if `p ∣ u + v`, and so it is in each row `r`.
  let w (i : Fin (p + 1)) (k) := if k ∈ ({none, some i} : Finset _) then 0 else q
  have orbit (i) : HasOrbit y (w i) := h.ker fun a ha r => by
    obtain ⟨torsion, -, multiple⟩ := (mem a).1 ha
    have close : (p : R) ^ (d + 1) • a i = (p : R) ^ (d + 1) • a none := by
      simp only [pow_succ, mul_smul, multiple i]
    obtain ⟨c, hc⟩ : (p : R) ∣ C r none + C r i := by
      obtain r | j := r
      · fin_cases r <;> simp [C]
      · simp [C, Pi.single_apply, apply_ite]
    calc _ = (C r none + C r i) • (p : R) ^ (d + 1) • a none := by
          simp [smul_comm ((p : R) ^ (d + 1)), add_smul, close]
      _ = 0 := by rw [hc, mul_comm, mul_smul, smul_comm (p : R), torsion, smul_zero]
  -- The sum of these `p + 1` gradings has the degree `p q` on every `aⱼ`.
  have total : HasOrbit y (∑ i, w i) :=
    Finset.sum_induction w _ (fun _ _ => HasOrbit.add) .zero fun i _ => orbit i
  have weights (k) : (∑ i, w i) k = ![0, p * q] (k.elim 0 1) := by
    cases k <;> simp [w, Finset.sum_ite, Finset.filter_ne]
  -- Let all `aⱼ` be equal to `a`. The difference of the last two equations is `s = a`.
  have preimage : y.comap (selectionMatrix R (·.elim 0 1)) = Λ (d + 2) := Sub.ext fun a =>
    calc _ ↔ (p : R) ^ (d + 2) • a 0 = 0 ∧
          (p : R) • a 0 + a 0 = (p : R) • a 1 + a 1 ∧ (p : R) • a 0 = (p : R) • a 1 := by
          simp [mem, add_smul, ← Nat.cast_smul_eq_nsmul R, pow_succ, mul_smul]
      _ ↔ _ := by grind [mem_torsionDiagonal]
  exact preimage ▸ total.comap (isGraded_selectionMatrix _ weights)

variable [NeZero n]

-- The multiplication by `p ^ k`.
local notation "P" k:max => nsmulAddMonoidHom (p ^ k)

/-- **Freeness.** Let `n ≥ 1`. As in a free module over `ℤ / p ^ n`, the elements of `𝒳` that `p`
kills are the multiples of `π = p ^ (n - 1)`. This is the freeness law of digit filtrations
(`kernel_pow`, `restrict_filtration_onLowDigits`), read on elements. -/
theorem smul_eq_zero_iff_exists {a : 𝒳} : (p : R) • a = 0 ↔ ∃ u, π • u = a := by
  refine ⟨fun zero => ?_, fun ⟨u, eq⟩ => by
    simp [← eq, smul_smul, mul_pow_sub_one (NeZero.ne n), ZMod.natCast_pow_eq_zero_of_le]⟩
  -- On the family `V` with the weight `δ` on all digits, the kernel of `p` is the image of `π`.
  let V := S.filtration n (.onAllDigits δ)
  have free : V.kernel (P 1) = V.restrict (P (n - 1)) := by
    have digits : n - 1 + 1 = n := Nat.sub_add_cancel NeZero.one_le
    rw [S.kernel_pow fun _ _ => rfl, ← S.restrict_filtration_onLowDigits digits.le, digits,
      filtration_onLowDigits_self]
  -- Carry this to the subspaces of `𝒳 ^ 1`. The map `tuple` turns residues into tuples of
  -- length one, and it commutes with scalars.
  let kernel : X Unit := .comap ((p : R) • 1 : Matrix Unit Unit R) ⊥
  let image : X Unit := .map (π • 1 : Matrix Unit Unit R) ⊤
  let tuple := Pi.constAddMonoidHom Unit R
  let scale (c : R) := DistribSMul.toAddMonoidHom (Unit → R) c
  have along {c : R} {x y : X Unit} (maps : c • 1 ∈ x.hom y) :
      x.family.LeAlong (scale c) y.family :=
    (mem_hom_iff_leAlong.1 maps).congr (by simp [scale])
  -- The kernel lies below `V`, and below `0` along `p`; so it lies below the kernel on `V`.
  have below : kernel.family.LeAlong tuple (V.kernel (P 1)) := by
    have inside : kernel.family.LeAlong tuple V :=
      .of_le_left family_le (piFiltration_leAlong_iff.2 fun _ => le_self)
    have killed : kernel.family.LeAlong (scale p ∘ tuple) 0 :=
      (along (Sub.mem_hom_infComap ⊤ _ ⊥)).trans (by simp [family_bot, LeAlong.zero_left])
    have commute : scale p ∘ tuple = tuple ∘ P 1 := by simp [scale, tuple, funext_iff]
    exact leAlong_meetAlong inside (commute ▸ killed)
  -- The image lies above the whole along `π`, so above `V` along the entry times `π`; hence it
  -- lies above the image of `V`.
  have above : (V.restrict (P (n - 1))).LeAlong (· ()) image.family := by
    have whole : (⊤ : X Unit).family.LeAlong (scale π) image.family :=
      along (Sub.mem_hom_mapSup ⊤ _ ⊥)
    have entry : V.LeAlong (fun u => scale π u ()) image.family :=
      piFiltration_leAlong_iff.1 (by rwa [family_top] at whole) ()
    exact restrict_leAlong_iff.2 (entry.congr (by simp [scale]))
  have le : kernel ≤ image := le_iff_family_le.2 (below.trans (free ▸ above))
  have mem : (fun _ => a) ∈ kernel := by simpa [kernel, funext_iff]
  obtain ⟨u, -, eq⟩ := Sub.mem_map.1 (le mem)
  exact ⟨u (), by simpa using congrFun eq ()⟩

/-- **The diagonal has an orbit.** Let `n ≥ 1`, and let the line of slope `π = p ^ (n - 1)` in
`𝒳 ^ 2` have an orbit under the degrees `(0, 1)`. Then the diagonal, the line of slope `1`, has an
orbit under `(0, p ^ n)`: the orbit map at `t = 1` that imitates `(a, b) ↦ (a, t ^ (p ^ n) b)` fixes
it. The induction gives this for the degree `p ^ (n - 1)` already; `p ^ n` only simplifies later
exponents. -/
theorem hasOrbit_diagonal (base : HasOrbit (S.line δ π) ![0, 1]) :
    HasOrbit (S.line δ (1 : R)) ![0, p ^ n] := by
  -- By freeness `Λ 1` consists of the pairs `(π u, π u)`, a graded image of the line.
  have image : Λ 1 = (S.line δ π).map !![π, 0; 0, 1] := Sub.ext fun a =>
    calc _ ↔ ∃ u, π • u = a 0 ∧ π • u = a 1 := by
          grind [mem_torsionDiagonal, pow_one, smul_eq_zero_iff_exists]
      _ ↔ _ := by simp [Sub.mem_map, Fin.exists_fin_succ_pi, funext_iff, onTuples_apply]
  have all (d) : HasOrbit (Λ (d + 1)) ![0, p ^ d] := by
    induction d with
    | zero => exact image ▸ base.map (by simp [IsGraded])
    | succ d ih => exact pow_succ' p d ▸ ih.torsionDiagonal_succ
  have diagonal : S.line δ 1 = Λ (n + 1) := by simp [Sub.ext_iff, ZMod.natCast_pow_eq_zero_of_le]
  exact diagonal ▸ all n

end ModP.SpectralMeasure
