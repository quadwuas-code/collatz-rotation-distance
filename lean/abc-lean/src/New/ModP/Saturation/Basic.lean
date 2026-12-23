import New.ModP.Saturation.HNFamily
import New.ModP.Family.Lattice
import New.ModP.ParabolicBundle.HNFiltration.Basic
import New.ModP.Plane.Superadditivity

/-!
# Saturation of families

This folder produces the spectral parameter `μ` of step 5 of the overview (Digits). A family `f` on
a finite abelian group `Γ` attaches to each uniform `Γ`-valued random variable `E` a filtration
`f(E)` of a fixed space `W` over `𝔽̄_p`; the family `𝓘` (`1` in the code) records all of `E`. For
independent `E`, `D` the map `a ↦ E + a D` is a linear polynomial, and we ask for one filtration by
subbundles on `ℙ¹` that interpolates the flags `f(E + a D)`, `a ∈ 𝔽_p`. A weight `w(D)` at `∞` has
to pay for its degree, and `w` *saturates* `f` if it does. For self-absorbing `f` (defined below)
there is a least self-absorbing such `w`, and it lies between `f` and `p f`. Frobenius fixes the
points of `𝔽_p` and multiplies degrees by `p`, so this `w` measures a degree per dimension only up
to a power of `p`. As different parts of `W` move in subbundles of different degrees, it rounds
weights up to classes `μ p ^ ℤ` that vary over the parts. Read `HNFamily` (Harder–Narasimhan
fibres of families), `Basic`, then `Least` (main theorem `isLeast_leastSaturating`), then
`PencilFibre`.

This file defines `Saturates`, for translates `f(E + φ_a D)` at any `N` marked points: their
Harder–Narasimhan (HN) filtration, with `w(D)`, has the largest possible squared norm
`‖w‖² + ‖N f‖²`. The word does not refer to the saturation of a subsheaf. Write `f ≤_ψ w`
(`LeAlong`) if `f(E + ψ D) ∔ w(D) = f(E) ∔ w(D)`, where `∔` adds jumps, and `≤` for `≤_id`. Here
`f ≤ f` can fail; `f` is *self-absorbing* if `f ≤ f ≤ ϱ 𝓘` for some `ϱ`, as `𝓘` is. A self-absorbing
family `z(E, D)` behaves like a weighted group of pairs `(x, x')` of characters, with an *image*
(`im`) under `(x, x') ↦ x` and a *kernel* (`ker`), its marginal on `D`.

For self-absorbing `f` and `w` a fibre of the HN filtration has an image at most `N f` and a kernel
at least `w`. Equality in either bound gives saturation (`of_le_im`, `of_ker_le`). By the first a
larger `w` saturates too (`mono_right`); the second serves for meets and sums. Main results:
saturation passes up and down covers of `ℙ¹` that are totally ramified over the point of `w` and
have one multiplicity over the other marked points, with `w` and `f` scaled by the multiplicities
(`saturates_iff_of_hasFibres`). This gives the scaling by `p`. Saturation also passes from the lines
of `𝔽_p²` to the plane (`Saturates.fibre_hnFiltration`), which `PencilFibre` needs to tell the
classes `μ` apart.
-/

open Function Discrete CatZeroCone ParabolicBundle OnePoint
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace ModP.CenteredFamily

open IsSelfAbsorbing

variable {p : ℕ} [Fact p.Prime] {G : GaussianModel 𝔽̄_[p]}
  {ι Γ Γ' Δ Δ' : Type} [Fintype ι] [Fintype Γ] [Fintype Γ'] [Fintype Δ] [Fintype Δ']
  [AddCommGroup Γ] [AddCommGroup Γ'] [AddCommGroup Δ] [AddCommGroup Δ']
  {ν : OnePoint ι ↪ OnePoint 𝔽̄_[p]} {s : OnePoint 𝔽̄_[p]} {φ : ι → Δ →+ Γ} {ψ : ι → Δ' →+ Γ'}
  {f : CenteredFamily G.M.Filtration Γ} {f' : CenteredFamily G.M.Filtration Γ'}
  {u w : CenteredFamily G.M.Filtration Δ} {u' w' : CenteredFamily G.M.Filtration Δ'}

local notation "N" => (Fintype.card ι : ℝ≥0)

/-! ### Translates over a background -/

variable (φ f u w) in
/-- Parabolic weights on `ℙ¹` for homomorphisms `φ_a : Δ → Γ`, `a ∈ ι`. Each weight is a family on
`Γ × Δ`, that is, a filtration for each pair `(E, D)` of independent uniform variables. At the index
`a` it is the translate `f(E + φ_a D)` plus `u(D)`, which we call the background; at the extra index
`∞` it is `w(D)`. The background is `0` in `Saturates`; `Saturation.PencilFibre` uses it to absorb
carries. -/
def translates (v : OnePoint ι) : CenteredFamily G.M.Filtration (Γ × Δ) :=
  v.elim (.prod 0 w) (f ⊗[φ ·] u)

/-- Without background, the weight at `∞` plus `N` times that at `a` is `N f(E + φ_a D) ∔ w(D)`. -/
theorem translates_infty_coneAdd (a : ι) :
    translates φ f 0 w ∞ ∔ N • translates φ f 0 w a = N • f ⊗[φ a] w := by
  rw [coneAdd_comm]
  simp [translates, prod, comap_comap, comp_def]

-- `y[φ, f, u, w] s` is the HN fibre at `s` of these weights at the marked points `ν`.
local notation "y[" φ ", " f ", " u ", " w "]" =>
  LimitBundleFiltration.fibre (hnFiltration ν (translates φ f u w))

/-- **Fibres are monotone.** If `f ≤_π f'`, `u ≤_g u'`, `w ≤_g w'` and `φ_a ∘ g + χ = π ∘ ψ_a`, the
weights for `φ, f, u, w` lie below those for `ψ, f', u', w'` along `(e, d) ↦ (π e + χ d, g d)`, and
so do the fibres. -/
theorem fibre_hnFiltration_translates_leAlong {π : Γ' →+ Γ} {χ : Δ' →+ Γ} {g : Δ' →+ Δ}
    (left : LeAlong π f f') (middle : LeAlong g u u') (right : LeAlong g w w')
    (comm : ∀ a d, φ a (g d) + χ d = π (ψ a d)) :
    LeAlong ((π.coprod χ).prod (g.comp (.snd ..))) (y[φ, f, u, w] s) (y[ψ, f', u', w'] s) :=
  .fibre_hnFiltration ν s <| OnePoint.rec (LeAlong.zero_left.prod_left right.prod_snd) fun a =>
    (left.prod middle).comap (shearHom _) _ _ (funext (by simp [← comm, add_comm, add_assoc]))

section Kernel

variable [f.IsSelfAbsorbing] [u.IsSelfAbsorbing] [w.IsSelfAbsorbing]

/-- If `f`, `u` and `w` are self-absorbing, so is each weight. -/
instance : ∀ v, (translates φ f u w v).IsSelfAbsorbing :=
  OnePoint.rec .prod fun _ => .shear _

-- In this section `y` is the fibre at `s`.
local notation "y" => y[φ, f, u, w] s

omit [f.IsSelfAbsorbing] in
/-- For self-absorbing `u` and `w`, the kernel of a fibre is at least `w ∔ N u`, the fibre for the
weights without the translates. -/
theorem le_ker : w ∔ N • u ≤ ker y := by
  have weights : ∀ v, LeAlong Prod.snd (v.elim w fun _ => u) (translates φ f u w v) :=
    OnePoint.rec (le_self (x := w)).prod_snd fun _ => LeAlong.zero.shear_right (le_self (x := u))
  have fibre : LeAlong Prod.snd (w ∔ N • u) y := by
    simpa [fibre_hnFiltration_elim_const] using LeAlong.fibre_hnFiltration ν s weights
  exact .map_right fibre

/-- For self-absorbing `f`, `u` and `w`, the image of a fibre is at most `N f`. For along
translations of `E` the weights lie below `0` and `f`, whose fibre is `N f`. -/
theorem im_le : im y ≤ N • f := by
  have weights : ∀ v, LeAlong (·, 0) (translates φ f u w v) (v.elim 0 fun _ => f) :=
    OnePoint.rec (.prod_left .zero_left .zero) fun _ => le_self.shear_left .zero
  have fibre : LeAlong (·, 0) y (N • f) := by
    simpa [fibre_hnFiltration_elim_const] using LeAlong.fibre_hnFiltration ν s weights
  exact restrict_leAlong_iff.2 fibre

/-- **Rank and nullity.** Let `f`, `u`, `w` be self-absorbing, and let `y(E, D)` be the fibre at `s`
of the Harder–Narasimhan filtration for the weight `w(D)` and the `N` weights `f(E + φ_a D) ∔ u(D)`,
where `∔` adds jumps. The marginal of `y` on `D`, its kernel, has the least possible value `w ∔ N u`
if and only if the restriction of `y` along `E ↦ (E, 0)`, its image, has the largest possible value
`N f`. -/
theorem ker_le_iff_le_im : ker y ≤ w ∔ N • u ↔ N • f ≤ im y := by
  -- The masses `⟪·, 1⟫` of kernel and image add up to that of `y`. This is the sum of the masses
  -- of all weights, hence of the two bounds.
  have mass := calc ⟪ker y, 1⟫ + ⟪im y, 1⟫
    _ = ⟪y, 1⟫ := by simpa [kernel_inl] using mass_meetAlong_add_mass_joinAlong y 0 (.inl Γ Δ)
    _ = ⟪w ∔ N • u, 1⟫ + ⟪N • f, 1⟫ := by
      simp [inner_fibre_hnFiltration_one, sum_eq_apply_infty_add_sum, translates,
        inner_coneAdd_one, CatZeroCone.inner_smul_left, add_assoc, add_comm]
  constructor <;> intro le
  · rw [eq_of_le_of_inner_one_le im_le (by linarith [le.inner_one_le])]
  · rw [← eq_of_le_of_inner_one_le le_ker (by linarith [le.inner_one_le])]

end Kernel

/-! ### Saturation -/

/-- A Harder–Narasimhan fibre for families has the norm of the filtration for their values at any
uniform variable `E`, as fibres are computed value by value. -/
theorem norm_fibre_hnFiltration_eq {ν : ι ↪ OnePoint 𝔽̄_[p]}
    {x : ι → CenteredFamily G.M.Filtration Γ} {E} (hE : Uniform E) :
    ‖(hnFiltration ν x).fibre s‖ = ‖hnFiltration ν (x · E)‖ := by
  rw [← norm_apply _ E, fibre_hnFiltration_apply _ _ _ hE, norm_fibre_hnFiltration]

variable (ν φ f w) in
/-- `w` saturates `f` along `φ` if the Harder–Narasimhan filtration of `w(D)` at the point `ν ∞` and
of the `N` translates `f(E + φ_a D)` at the points `ν a` has squared norm at least `‖w‖² + ‖N f‖²`.

For `N > 0` this is the largest possible value. Indeed the squared norm is at most the average of
the `‖w(D) ∔ N f(E + φ_a D)‖²` (`card_mul_norm_sq_add_sum_dist_sq_le`), and the two terms are
orthogonal, as `D` and `E + φ_a D` are independent. The value is reached if all `φ_a` vanish, when
the filtration is the constant `w(D) ∔ N f(E)`. In general saturation says that the filtration
passes through `w(D) ∔ N f(E + φ_a D)` at each `ν a` (`Saturates.fibre_hnFiltration_eq`).

In `ν ∞` the symbol `∞` is an index, and the point is arbitrary.

Example: on `ℤ / p`, at the points of `ℙ¹(𝔽_p)` and with `φ_a` the multiplication by `a`, the family
`θ 𝓘` saturates `𝓘` iff `θ ≥ p`, since the weights of the least saturating family fill `[1, p]` (see
`leastSaturating`). -/
def Saturates : Prop := ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖hnFiltration ν (translates φ f 0 w)‖ ^ 2

variable (s) in
/-- Saturation may be read on the fibre at any point `s`. -/
theorem saturates_iff : Saturates ν φ f w ↔ ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖y[φ, f, 0, w] s‖ ^ 2 := by
  rw [norm_fibre_hnFiltration_eq (uniform_uniformVariable _), Saturates,
    hnFiltration_comap ν (isConeEmbedding_apply _)]

/-- Saturation may be read on the values at a pair `E, D` of independent uniform variables. -/
theorem saturates_iff_apply {E D} (hED : Uniform (pair E D)) : Saturates ν φ f w ↔
    ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖hnFiltration ν (·.elim (w D) fun a => f (E + φ a ∘ D))‖ ^ 2 := by
  -- Evaluate the fibre at `∞` at the pair `(E, D)`; the weights then take the stated values.
  rw [saturates_iff ∞, norm_fibre_hnFiltration_eq hED]
  congr! with v
  cases v <;> simp [-comap_apply, translates, prod_pair hED, shear_pair hED]

namespace Saturates

/-- Suppose `f(E + φ_a D) ∔ w(D) = f(E) ∔ w(D)` for all `a` (`LeAlong`). Then the Harder–Narasimhan
filtration of `N w(D)` and the `N` translates `f(E + φ_a D)` is the constant `N (f(E) ∔ w(D))`, so
`N w` saturates `f` along `φ`. -/
theorem of_leAlong [Nonempty ι] (le : ∀ a, LeAlong (φ a) f w) : Saturates ν φ f (N • w) := by
  -- All `N w(D) ∔ N f(E + φ_a D)` are the same family, which makes the filtration constant. The
  -- constant has the squared norm `‖N f‖² + ‖N w‖²`.
  have balanced : hnFiltration ν (translates φ f 0 (N • w)) = .const ((N • f).prod (N • w)) :=
    hnFiltration_eq_const_of_balanced ν fun a => (translates_infty_coneAdd a).trans
      (leAlong_iff_comap_shear_prod_eq.1 ((le a).smul N))
  rw [Saturates, balanced, LimitBundleFiltration.norm_const, norm_prod_sq, add_comm]

section Tests

variable [f.IsSelfAbsorbing] [w.IsSelfAbsorbing]

/-- **A large image gives saturation.** Let `f` and `w` be self-absorbing, and let `y(E, D)` be a
fibre of the Harder–Narasimhan filtration of `w(D)` and the `f(E + φ_a D)`. If its restriction along
`E ↦ (E, 0)` is at least `N f`, then `w` saturates `f`, as squared norms add over kernel and image,
and the kernel is at least `w`. -/
theorem of_le_im (le : N • f ≤ (y[φ, f, 0, w] s).im) : Saturates ν φ f w := by
  set y := y[φ, f, 0, w] s
  have parts : ‖ker y‖ ^ 2 + ‖im y‖ ^ 2 = ‖y‖ ^ 2 := by
    simpa [kernel_inl, norm_prod_sq] using norm_meetAlong_sq_add y 0 (.inl Γ Δ)
  have kernel : w ≤ ker y := by simpa using le_ker (u := 0)
  grw [saturates_iff s, norm_sq_le le, norm_sq_le kernel, parts]

/-- **A small kernel gives saturation.** Let `f` and `w` be self-absorbing. If the projection of the
fibre `y(E, D)` to the points that depend only on `D` is at most `w`, then `w` saturates `f`. -/
theorem of_ker_le (le : (y[φ, f, 0, w] s).ker ≤ w) : Saturates ν φ f w :=
  of_le_im (ker_le_iff_le_im.1 (by simpa))

end Tests

variable (h : Saturates ν φ f w)
include h

/-- **Saturation determines the fibres.** For independent uniform random variables `E, D` take the
parabolic weight `w(D)` at `ν ∞` and the weight `f(E + φ_a D)` at each of the `N` points `ν a`. If
their Harder–Narasimhan filtration has the largest possible norm (that is, `w` saturates `f` along
the homomorphisms `φ_a`), its fibre at `ν a` is `N f(E + φ_a D) ∔ w(D)`. -/
theorem fibre_hnFiltration_eq (a : ι) : y[φ, f, 0, w] (ν a) = N • f ⊗[φ a] w := by
  -- The claimed fibre is the weight at `ν ∞` plus `N` times that at `ν a`. Its two terms are
  -- orthogonal, so saturation says that it is no longer than the filtration.
  let H := hnFiltration ν (translates φ f 0 w)
  let m (a) := N • f ⊗[φ a] w
  have long (a) : ‖m a‖ ^ 2 ≤ ‖H‖ ^ 2 := by
    simpa [m, Saturates, norm_prod_sq, add_comm] using h
  have close : N * ‖H‖ ^ 2 + ∑ a : ι, dist (y[φ, f, 0, w] (ν a)) (m a) ^ 2 ≤ ∑ a, ‖m a‖ ^ 2 := by
    simpa only [m, ← translates_infty_coneAdd] using! card_mul_norm_sq_add_sum_dist_sq_le ν _
  grw [long, ← Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ a)] at close
  simpa using close

/-- If `w` saturates `f`, the dilation of `w` by `c` (`CenteredFamily.dilate`, a similarity of ratio
`c` that commutes with Harder–Narasimhan fibres off the marked points) saturates that of `f`. -/
theorem dilate (c : ℝ≥0) : Saturates ν φ (f.dilate c) (w.dilate c) := by
  -- Fibres off the marked points for centered paths are centered paths, so all three squared
  -- norms are multiplied by `c²`.
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  let z (v : OnePoint ι) (c) := v.elim (w.dilate c D) fun a => f.dilate c (E + φ a ∘ D)
  have data : ∀ v, IsCenteredPath (z v) :=
    OnePoint.rec (w.isCenteredPath_dilate D) fun _ => f.isCenteredPath_dilate _
  have scaled : ‖hnFiltration ν (z · c)‖ ^ 2 = c ^ 2 * ‖hnFiltration ν (z · 1)‖ ^ 2 := by
    -- Take the fibre at an unmarked point `s`.
    obtain ⟨s, off⟩ := (Set.finite_range ν).exists_notMem
    simpa only [norm_fibre_hnFiltration] using (IsCenteredPath.fibre off data).norm_sq_eq c
  rw [saturates_iff_apply hED] at h ⊢
  calc _ = c ^ 2 * (‖w‖ ^ 2 + ‖N • f‖ ^ 2) := by
        simp only [← dilate_smul, ← inner_self, inner_dilate, mul_add]
    _ ≤ c ^ 2 * ‖hnFiltration ν (z · 1)‖ ^ 2 := by
        simpa [z] using mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := scaled.symm

/-- Larger families saturate: if `w` saturates `f` along `φ`, and `w ≤ w'` with `f` and `w'`
self-absorbing, so does `w'`. More generally, let `w ≤_g w'` for a homomorphism `g`, and let `χ` be
any homomorphism (by default `0`). Then `w'` saturates `f` along the `φ_a ∘ g + χ`. -/
theorem mono_right [Nonempty ι] {ψ : ι → Δ' →+ Γ} {g : Δ' →+ Δ} [f.IsSelfAbsorbing]
    [w'.IsSelfAbsorbing] (le : LeAlong g w w') (χ : Δ' →+ Γ := 0)
    (comm : ∀ a d, φ a (g d) + χ d = ψ a d := by simp) : Saturates ν ψ f w' := by
  -- The fibre at `ν a` is `N f(E + φ_a D) ∔ w(D)`, so it lies above `N f`, and the fibre for `w'`
  -- lies above it. Along `E ↦ (E, 0)` the two maps compose to the identity: the image is `≥ N f`.
  obtain ⟨a⟩ := ‹Nonempty ι›
  have first : LeAlong ((AddMonoidHom.id Γ).coprod (φ a)) (N • f) (y[φ, f, 0, w] (ν a)) :=
    h.fibre_hnFiltration_eq a ▸ le_self.shear_right .zero
  have larger : LeAlong _ (y[φ, f, 0, w] (ν a)) (y[ψ, f, 0, w'] (ν a)) :=
    fibre_hnFiltration_translates_leAlong (π := .id Γ) le_self .zero_left le comm
  exact of_le_im ((first.trans (larger.trans leAlong_joinAlong_left)).congr (by simp))

/-- The converse of `of_ker_le`, also for smaller weights. Let `w` saturate `f` along `φ`, and let
`f' ≤_π f`, `w' ≤_g w` and `ψ_a ∘ g = π ∘ φ_a`. Then the kernel of the fibre at `ν a` for
`ψ, f', w'` lies below `w` along `g`. -/
theorem ker_leAlong {π : Γ →+ Γ'} {g : Δ →+ Δ'} (left : LeAlong π f' f) (right : LeAlong g w' w)
    (a : ι) (comm : ∀ a d, ψ a (g d) = π (φ a d) := by simp) :
    LeAlong g (y[ψ, f', 0, w'] (ν a)).ker w := by
  -- The fibre `N f(E + φ_a D) ∔ w(D)` has the kernel `w`, and kernels grow with the fibres.
  have kernel : (y[φ, f, 0, w] (ν a)).ker = w := by
    rw [h.fibre_hnFiltration_eq]
    exact (map_comp_comap isBalanced_snd (isBalanced_shear _)).trans (map_snd_prod ..)
  rw [← kernel]
  exact .map (fibre_hnFiltration_translates_leAlong (χ := 0) left .zero_left right (by simpa))
    _ _ _ rfl

/-- Let `f`, `w`, `w'` be self-absorbing and `N > 0`. If `w` saturates `f` along `φ` and `w'`
saturates it along `ψ`, then `w(D) ∔ w'(D')` saturates it along the `φ_a D + ψ_a D'`. -/
theorem prod [Nonempty ι] {ψ : ι → Δ' →+ Γ} [f.IsSelfAbsorbing] [w.IsSelfAbsorbing]
    [w'.IsSelfAbsorbing] (h' : Saturates ν ψ f w') :
    Saturates ν (fun a => (φ a).coprod (ψ a)) f (w.prod w') := by
  -- The kernel `k` of a fibre lies below `w` along `d ↦ (d, 0)`, and below `w'` along `d ↦ (0, d)`.
  obtain ⟨a⟩ := ‹Nonempty ι›
  let k := (y[fun a => (φ a).coprod (ψ a), f, 0, w.prod w'] (ν a)).ker
  have left : LeAlong (AddMonoidHom.inl Δ Δ') k w :=
    h.ker_leAlong le_self (le_self.prod_left .zero) a
  have right : LeAlong (AddMonoidHom.inr Δ Δ') k w' :=
    h'.ker_leAlong le_self (LeAlong.zero.prod_left le_self) a
  exact of_ker_le ((left.prod_right right).congr (by simp))

end Saturates

/-! ### Covers and the plane -/

/-- **Pull-back along a cover.** Let the points `ν'`, indexed by `κ`, be the preimages
of the points `ν` under a rational map `ρ`, with one point of multiplicity `d` over `ν ∞` and
multiplicity `m` at all other points; `ν' v` lies over `ν (j v)`. Then `d w` saturates `m f` at
`ν'`, along the maps `φ (j v)`, iff `w` saturates `f` at `ν`. It is used for Frobenius and for
`X ^ p - X`. -/
theorem saturates_iff_of_hasFibres {κ : Type} [Fintype κ] {ν' : OnePoint κ ↪ OnePoint 𝔽̄_[p]}
    {j : κ → ι} {ρ : RationalMap 𝔽̄_[p]} {d m : ℕ}
    (cover : ρ.HasFibres ν' ν (OnePoint.map j) (·.elim d fun _ => m)) :
    Saturates ν' (φ ∘ j) ((m : ℝ≥0) • f) ((d : ℝ≥0) • w) ↔ Saturates ν φ f w := by
  -- Both sides of the criterion are multiplied by `d ^ 2`. The multiplicities in each fibre add up
  -- to the degree; use this over `ν ∞`, then over the `N` other points together.
  have degree : d = ρ.degree := by
    simpa [sum_eq_apply_infty_add_sum] using cover.sum_eq (·.elim 1 0)
  have card : (Fintype.card κ * m : ℝ≥0) = d * N :=
    NNReal.eq (by simpa [sum_eq_apply_infty_add_sum, degree] using cover.sum_eq (·.elim 0 1))
  let y := y[φ, f, 0, w] (ρ ∞)
  have fibre : (hnFiltration ν' (translates (φ ∘ j) ((m : ℝ≥0) • f) 0 ((d : ℝ≥0) • w))).fibre ∞ =
      (d : ℝ≥0) • y := by
    rw [degree, ← fibre_hnFiltration_pullback _ _ cover]
    congr! with v
    cases v <;> simp [translates, prod, degree]
  calc _ ↔ ‖(d : ℝ≥0) • w‖ ^ 2 + ‖(d : ℝ≥0) • N • f‖ ^ 2 ≤ ‖(d : ℝ≥0) • y‖ ^ 2 := by
        rw [saturates_iff ∞, fibre, smul_smul, card, mul_smul]
    _ ↔ ‖w‖ ^ 2 + ‖N • f‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        simp only [CatZeroCone.norm_smul (d : ℝ≥0), mul_pow, ← mul_add]
        exact mul_le_mul_iff_right₀ (by positivity [ρ.degree_pos.trans_eq degree.symm])
    _ ↔ _ := (saturates_iff (ρ ∞)).symm

local notation "t" => artinSchreierRoot p

/-- **From lines to the plane.** Let `t ^ p = t + 1` (`artinSchreierRoot`), let `φ` be indexed by
`(i, j) ∈ 𝔽_p²`, and let `n_s` be families indexed by `s ∈ ℙ¹(𝔽_p)`. Suppose that `n_s` saturates
`f` along the restriction of `φ` to each line `j + s i = b` (`linearFormThrough`), placed at the
points `i ∈ 𝔽_p` (for `s = ∞`: the lines `i = b` and the points `j`). Then the fibre at `t` of the
Harder–Narasimhan filtration of the `n_s` saturates `f` along all of `φ`, placed at the `p²` points
`j + t i` (`artinSchreierPoint`), which are distinct as `t ∉ 𝔽_p`.

The idea is projective duality. Put the translate for `(i, j)` on the line `Y = i X + j`, and `n_s`
on the line `X = s`. The hypothesis makes the norm maximal for the lines through each point
`(s, b)`, and the plane inequality then makes it maximal on the line `X = t`. -/
theorem Saturates.fibre_hnFiltration {φ : ZMod p × ZMod p → Δ →+ Γ}
    {n : OnePoint (ZMod p) → CenteredFamily G.M.Filtration Δ}
    (h : ∀ s b, Saturates (primeFieldPoint p) (φ ∘ linearFormThrough s b) f (n s)) :
    Saturates (artinSchreierPoint p) φ f ((hnFiltration (primeFieldPoint p) n).fibre t) := by
  obtain ⟨E, D, hED⟩ := exists_uniform_pair Γ Δ
  -- Put `n` on the lines through the origin and the translates of `f` on the graphs of linear
  -- forms. Let `T Q` be the squared norm for the lines through `Q`, and `H` the filtration on
  -- `X = t`. Its weight at `∞` is a fibre for the lines through the origin, of squared norm `T ∞`.
  let z : Plane.Line (ZMod p) → _ := Sum.elim (n · D) fun v => f (E + φ v ∘ D)
  let T (Q : Plane.Point (ZMod p)) := ‖hnFiltration (primeFieldPoint p) (z ∘ Q.through)‖ ^ 2
  let H := hnFiltration (artinSchreierPoint p)
    (·.elim ((hnFiltration (primeFieldPoint p) (z ∘ .inl)).fibre t) (z ∘ .inr))
  suffices T ∞ + p ^ 4 * ‖f‖ ^ 2 ≤ ‖H‖ ^ 2 by
    rw [saturates_iff_apply hED, norm_fibre_hnFiltration_eq hED.snd,
      fibre_hnFiltration_apply _ _ _ hED.snd]
    simpa [card_eq, CatZeroCone.norm_smul, mul_pow, ← sq, ← pow_mul] using! this
  -- The lines through `(s, b)` carry `n s` and the `p` translates that it saturates.
  have long (s b) : ‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2 ≤ T (.some (s, b)) := by
    have pencil (a) : z (Plane.Point.through (.some (s, b)) a) =
        a.elim (n s D) fun a => f (E + φ (linearFormThrough s b a) ∘ D) := by
      cases a <;> rfl
    simpa [saturates_iff_apply hED, T, pencil, comp_def, CatZeroCone.norm_smul, mul_pow]
      using! h s b
  -- Add this over the `(p + 1) p` points, and compare with the plane inequality.
  have points : T ∞ + p * ∑ s, ‖n s‖ ^ 2 + (p + 1) * p * (p ^ 2 * ‖f‖ ^ 2) ≤ ∑ Q, T Q := by
    grw [sum_eq_apply_infty_add_sum T, Fintype.sum_prod_type, ← long]
    simp [card_eq, Finset.sum_add_distrib, ← Finset.mul_sum, add_assoc, mul_assoc]
  have lines : ∑ l, ‖z l‖ ^ 2 = ∑ s, ‖n s‖ ^ 2 + p ^ 2 * ‖f‖ ^ 2 := by simp [z, sq (p : ℝ)]
  have plane : ∑ Q, T Q ≤ ‖H‖ ^ 2 + p * ∑ l, ‖z l‖ ^ 2 := sum_norm_hnFiltration_sq_le z
  linear_combination points + plane + p * lines

end ModP.CenteredFamily
