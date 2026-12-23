import Lib.Probability.SampleSpace
import Lib.Probability.Balanced

/-!
# Uniform and independent variables

This file defines uniform and independent random variables by counting; entropy and the steps Digits
and Lift (5 and 6) rest on it. A variable is a function on `SampleSpace`, a product of rings
`ZMod q` indexed by *sites*. A *pattern* gives the coordinates at finitely many sites, and a
variable is *local* if it is a function of a pattern. It is `Uniform` if this function has fibres of
equal size. Two variables are `Independent` if they are functions of the two members of a uniform
pair.

A local permutation `g` permutes the patterns on finitely many sites, and moves `X` to `X ∘ g⁻¹`.
Main result (`Uniform.exists_smul_eq`): two uniform variables of one type differ by such a move. So
a variable independent of `Z` can be moved off any finite set of sites while `Z` stays fixed
(`Independent.exists_fixing_factorsThrough`).

The rules for independence come from bijections of a uniform pair. In a group, a uniform variable
independent of `Y` stays so when a function of `Y` is added (the one-time pad,
`Uniform.add_comp_and_independent`). So a uniform digit can be put on top of another
(`Uniform.add_of_uniform_mk`). Step 6 uses this, and `Uniform.exists_mk_eq`, for residues of random
integers.
-/

open Function Filter

namespace Discrete

variable {α β γ δ σ τ : Type} {I J : Finset Site}

theorem factorsThrough_pair_left (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.fst h

theorem factorsThrough_pair_right (Z : SampleSpace → α) (Z' : SampleSpace → β) :
    Z'.FactorsThrough (pair Z Z') := fun _ _ h => congrArg Prod.snd h

/-! ### Uniform variables -/

/-- A random variable is uniform if it is a balanced function of the pattern on a finite set of
sites, that is, a function whose fibres all have the same size. It then takes every value of its
type with the same probability. -/
def Uniform (E : SampleSpace → α) : Prop := ∃ I π, IsBalanced π ∧ E = π ∘ pattern I

variable {E E₁ E₂ : SampleSpace → α} {E' : SampleSpace → β}

/-- The restriction of an outcome to a finite set of sites is a uniform variable. -/
theorem uniform_pattern (I : Finset Site) : Uniform (pattern I) := ⟨I, id, isBalanced_id, rfl⟩

namespace Uniform

theorem nonempty (_ : Uniform E) : Nonempty α := ⟨E 0⟩

section

variable (h : Uniform E)
include h

/-- A balanced function of a uniform variable is uniform. -/
theorem comp {f : α → β} (hf : IsBalanced f) : Uniform (f ∘ E) :=
  have ⟨I, _, hπ, eq⟩ := h
  ⟨I, _, hf.comp hπ, congrArg (f ∘ ·) eq⟩

/-- The image of a uniform variable under an isomorphism of any kind is uniform. -/
theorem comp_equiv {F : Type} [EquivLike F α β] (e : F) : Uniform (e ∘ E) :=
  h.comp (.of_bijective (EquivLike.bijective e))

theorem dependsOnFinite : DependsOnFinite E :=
  h.elim fun I ⟨π, _, eq⟩ => eq ▸ (dependsOnFinite_pattern I).comp π

theorem surjective : Surjective E :=
  h.elim fun I ⟨_, hπ, eq⟩ => eq ▸ hπ.surjective.comp (pattern_surjective I)

theorem finite : Finite α := h.elim fun _ ⟨π, hπ, _⟩ => Finite.of_surjective π hπ.surjective

/-- A uniform variable is a balanced function of the pattern on `J` for all large finite sets of
sites `J`, because the restriction of patterns to fewer sites is balanced. -/
theorem eventually_exists_eq_comp_pattern :
    ∀ᶠ J in atTop, ∃ π, IsBalanced π ∧ E = π ∘ pattern J := by
  obtain ⟨I, π, hπ, rfl⟩ := h
  filter_upwards [eventually_ge_atTop I] with J le
  exact ⟨_, hπ.comp
    (isBalanced_restrict (α := fun n : J => Symbol n) (Set.inclusion_injective le)), rfl⟩

/-- A map that takes one uniform variable to a uniform variable is balanced. -/
theorem isBalanced_of_comp {f : α → β} (hf : Uniform (f ∘ E)) : IsBalanced f := by
  obtain ⟨I, ⟨π, hπ, rfl⟩, π', hπ', eq⟩ :=
    (h.eventually_exists_eq_comp_pattern.and hf.eventually_exists_eq_comp_pattern).exists
  obtain rfl : f ∘ π = π' := (pattern_surjective I).injective_comp_right eq
  exact hπ'.of_comp hπ

/-- A uniform variable remains uniform when it is moved by a local permutation. -/
theorem smul (g : LocalPerm) : Uniform (g • E) := by
  obtain ⟨I, hg, π, hπ, rfl⟩ :=
    (g⁻¹.eventually_mem_localPermsOn.and h.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, he⟩ := exists_pattern_apply hg
  exact ⟨I, π ∘ e, hπ.comp (.of_bijective e.bijective), funext fun ω => congrArg π (he ω)⟩

end

/-- **Uniform variables differ by a local permutation.** If `E₁` and `E₂` are uniform with values in
the same type, then `E₁ ∘ g⁻¹ = E₂` for some local permutation `g`. -/
theorem exists_smul_eq (h₁ : Uniform E₁) (h₂ : Uniform E₂) : ∃ g : LocalPerm, g • E₁ = E₂ := by
  obtain ⟨I, ⟨π₁, hπ₁, rfl⟩, π₂, hπ₂, rfl⟩ :=
    (h₁.eventually_exists_eq_comp_pattern.and h₂.eventually_exists_eq_comp_pattern).exists
  obtain ⟨e, rfl⟩ := hπ₁.exists_perm hπ₂
  obtain ⟨g, acts⟩ := exists_localPerm_pattern_eq e
  exact ⟨g⁻¹, funext fun ω => congrArg π₁ (acts ω)⟩

/-- One local permutation takes the members of a uniform pair to those of any other of its type. -/
theorem exists_smul_eq_and {D' : SampleSpace → β} (h₁ : Uniform (pair E₁ E'))
    (h₂ : Uniform (pair E₂ D')) : ∃ g : LocalPerm, g • E₁ = E₂ ∧ g • E' = D' :=
  (h₁.exists_smul_eq h₂).imp fun _ eq => ⟨congrArg (Prod.fst ∘ ·) eq, congrArg (Prod.snd ∘ ·) eq⟩

theorem fst (h : Uniform (pair E E')) : Uniform E := h.comp isBalanced_fst

theorem snd (h : Uniform (pair E E')) : Uniform E' := h.comp isBalanced_snd

theorem swap (h : Uniform (pair E E')) : Uniform (pair E' E) :=
  h.comp (.of_bijective Prod.swap_bijective)

/-- A uniform pair stays uniform if a function of its second member is added to the first. -/
theorem shear [AddGroup α] (h : Uniform (pair E E')) (κ : β → α) : Uniform (pair (E + κ ∘ E') E') :=
  h.comp (.of_bijective (bijective_shear κ))

variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h

/-- A tuple formed from distinct coordinates of a uniform tuple is uniform. -/
theorem subfamily {i : τ → σ} (hi : Injective i) : Uniform fun ω t => E ω (i t) :=
  h.comp (isBalanced_restrict hi)

theorem apply (i : σ) : Uniform (E · i) := h.comp (isBalanced_eval i)

/-- A coordinate of a uniform tuple and the tuple of all the others form a uniform pair. -/
theorem splitAt (i : σ) : Uniform (pair (E · i) fun ω (j : {j // j ≠ i}) => E ω j) := by
  classical exact h.comp_equiv (Equiv.piSplitAt i α)

end Uniform

variable (α) in
/-- For every nonempty finite type and finite set of sites `I`, there are a finite set of sites `J`
disjoint from `I` and a uniform variable with values in that type that has the same level sets as
the pattern on `J`. -/
theorem exists_uniform_ker_eq_ker_pattern [Finite α] [Nonempty α] (I : Finset Site) :
    ∃ J, Disjoint J I ∧ ∃ E : SampleSpace → α, Uniform E ∧ Setoid.ker E = .ker (pattern J) := by
  -- One site `(q, l)` with an unused `l` is enough.
  obtain ⟨l, hl⟩ := (I.image Prod.snd).exists_notMem
  let J : Finset Site := {(⟨Nat.card α, Nat.card_pos⟩, l)}
  obtain ⟨e⟩ : Nonempty (Pattern J ≃ α) := Finite.card_eq.1 (by simp [J])
  exact ⟨J, by grind [Finset.disjoint_left], _, (uniform_pattern J).comp_equiv e,
    Setoid.ext fun _ _ => e.injective.eq_iff⟩

/-- A uniform variable has the same level sets as the image, under some local permutation, of the
pattern on some finite set of sites. -/
theorem Uniform.exists_ker_eq_ker_smul (h : Uniform E) :
    ∃ (g : LocalPerm) (I : Finset Site), Setoid.ker E = Setoid.ker (g • pattern I) := by
  obtain ⟨_, _⟩ := And.intro h.finite h.nonempty
  obtain ⟨I, -, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern α ∅
  obtain ⟨g, rfl⟩ := hW.exists_smul_eq h
  exact ⟨g, I, Setoid.ext fun _ _ => Setoid.ext_iff.1 reads _ _⟩

variable {Z : SampleSpace → α} {Z' : SampleSpace → β} {Y : SampleSpace → γ} {Y' : SampleSpace → δ}

/-! ### Two independent variables -/

/-- Two random variables are independent if they are functions of the two members of a uniform pair.
Then both are local and their joint law is the product of their laws. The converse holds too, but is
not proved here: if both are functions of a pattern with `N` values, and `Z = a` and `Z' = b` hold
for `n` and `n'` of these, then after adding a site with `N` symbols both hold for `n n'` patterns,
which can be arranged as a rectangle in an `N × N` square. -/
def Independent (Z : SampleSpace → α) (Z' : SampleSpace → β) : Prop :=
  ∃ (γ δ : Type) (E : SampleSpace → γ) (E' : SampleSpace → δ) (f : γ → α) (f' : δ → β),
    Uniform (pair E E') ∧ Z = f ∘ E ∧ Z' = f' ∘ E'

theorem Uniform.independent (h : Uniform (pair E E')) : Independent E E' :=
  ⟨_, _, E, E', id, id, h, rfl, rfl⟩

/-- Two independent uniform variables form a uniform pair. -/
theorem Independent.uniform_pair (h : Independent E E') (hE : Uniform E) (hE' : Uniform E') :
    Uniform (pair E E') := by
  obtain ⟨_, _, A, A', f, f', both, rfl, rfl⟩ := h
  exact both.comp ((both.fst.isBalanced_of_comp hE).prodMap (both.snd.isBalanced_of_comp hE'))

theorem Independent.comp (h : Independent Z Z') (g : α → γ) (g' : β → δ) :
    Independent (g ∘ Z) (g' ∘ Z') := by
  obtain ⟨_, _, E, E', f, f', both, rfl, rfl⟩ := h
  exact ⟨_, _, E, E', g ∘ f, g' ∘ f', both, rfl, rfl⟩

/-- If `Z` and `Z'` are independent, `Y` is determined by `Z`, and `Y'` is determined by `Z'`, then
`Y` and `Y'` are independent. -/
theorem Independent.mono (h : Independent Z Z') (hY : Y.FactorsThrough Z)
    (hY' : Y'.FactorsThrough Z') : Independent Y Y' := by
  rw [← hY.extend_comp fun _ => Y 0, ← hY'.extend_comp fun _ => Y' 0]
  exact h.comp _ _

/-- The patterns on disjoint sets of sites are independent. -/
theorem independent_pattern (disjoint : Disjoint I J) : Independent (pattern I) (pattern J) :=
  Uniform.independent <| (uniform_pattern _).comp_equiv (Equiv.piFinsetUnion Symbol disjoint).symm

/-- A local variable is independent of the constant variable. -/
theorem DependsOnFinite.independent_unit (hZ : DependsOnFinite Z) : Independent Z fun _ => () :=
  hZ.elim fun I hI =>
    (independent_pattern (Finset.disjoint_empty_right I)).mono hI fun _ _ _ => rfl

variable (α) in
/-- For every local variable `Y` and every nonempty finite type, there is a uniform variable with
values in that type that is independent of `Y`. -/
theorem DependsOnFinite.exists_uniform_independent [Finite α] [Nonempty α]
    (hY : DependsOnFinite Y) :
    ∃ E : SampleSpace → α, Uniform E ∧ Independent E Y :=
  have ⟨I, hI⟩ := hY
  have ⟨_, fresh, E, hE, reads⟩ := exists_uniform_ker_eq_ker_pattern α I
  ⟨E, hE, (independent_pattern fresh).mono reads.ge hI⟩

variable (α) in
/-- A uniform variable has a partner in every nonempty finite type with which it is jointly
uniform. -/
theorem Uniform.exists_uniform_pair [Finite α] [Nonempty α] (h : Uniform E') :
    ∃ E : SampleSpace → α, Uniform (pair E E') :=
  have ⟨E, hE, fresh⟩ := h.dependsOnFinite.exists_uniform_independent α
  ⟨E, fresh.uniform_pair hE h⟩

namespace Independent

theorem symm : Independent Z Z' → Independent Z' Z :=
  fun ⟨_, _, _, _, _, _, both, left, right⟩ => ⟨_, _, _, _, _, _, both.swap, right, left⟩

/-- The first of two independent variables is local. -/
theorem left : Independent Z Z' → DependsOnFinite Z :=
  fun ⟨_, _, _, _, f, _, both, left, _⟩ => left ▸ both.fst.dependsOnFinite.comp f

/-- The second of two independent variables is local. -/
theorem right (h : Independent Z Z') : DependsOnFinite Z' := h.symm.left

theorem comp_left (h : Independent Z Z') (f : α → γ) : Independent (f ∘ Z) Z' := h.comp f id

theorem of_pair_left (h : Independent Z (pair Y Y')) : Independent Z Y := h.comp id Prod.fst

theorem of_pair_right (h : Independent Z (pair Y Y')) : Independent Z Y' := h.comp id Prod.snd

/-- **An independent variable can be moved to fresh sites.** If `Z'` is independent of `Z` and `I`
is a finite set of sites, then some local permutation `g` with `Z ∘ g⁻¹ = Z` moves `Z'` to a
variable `Z' ∘ g⁻¹` that depends only on finitely many sites outside `I`. -/
theorem exists_fixing_factorsThrough (h : Independent Z Z') (I : Finset Site) :
    ∃ g : LocalPerm, g • Z = Z ∧
      ∃ J, Disjoint I J ∧ (g • Z').FactorsThrough (pattern J) := by
  -- Move the uniform pair `(E, E')` of which `Z` and `Z'` are functions to `(E, W)`, where `W`
  -- depends neither on `I` nor on the sites of `E`.
  obtain ⟨_, γ, E, E', f, f', both, rfl, rfl⟩ := h
  obtain ⟨K, hK⟩ := both.fst.dependsOnFinite
  obtain ⟨_, _⟩ := And.intro both.snd.finite both.snd.nonempty
  obtain ⟨J, fresh, W, hW, reads⟩ := exists_uniform_ker_eq_ker_pattern γ (I ∪ K)
  obtain ⟨hJI, hJK⟩ : Disjoint J I ∧ Disjoint J K := Finset.disjoint_union_right.1 fresh
  have target : Uniform (pair E W) :=
    ((independent_pattern hJK.symm).mono hK reads.ge).uniform_pair both.fst hW
  obtain ⟨g, fixes, rfl⟩ := both.exists_smul_eq_and target
  exact ⟨g, congrArg (f ∘ ·) fixes, J, hJI.symm, fun _ _ agree => congrArg f' (reads.ge agree)⟩

end Independent

/-- **Independent copies.** A local variable `Z` has an independent copy `Z ∘ g⁻¹` such that the
local permutation `g` exchanges the two. -/
theorem DependsOnFinite.exists_smul_smul_eq (hZ : DependsOnFinite Z) :
    ∃ g : LocalPerm, Independent (g • Z) Z ∧ g • g • Z = Z := by
  -- Write `Z` as a function of a pattern, and exchange the pattern with a fresh uniform `E`.
  obtain ⟨I, f, rfl⟩ := hZ.exists_eq_comp_pattern
  obtain ⟨E, joint⟩ := (uniform_pattern I).exists_uniform_pair (Pattern I)
  obtain ⟨g, rfl, back⟩ := joint.swap.exists_smul_eq_and joint
  exact ⟨g, joint.independent.comp f f, congrArg (f ∘ ·) back⟩

/-! ### Independence from a uniform variable; the one-time pad -/

namespace Uniform

/-- If `Y` is independent of the uniform variable `E`, then `Y` is a function of a variable `T` such
that the pair `(E, T)` is uniform. -/
theorem exists_eq_comp_of_independent (h : Uniform E) (hY : Independent E Y) :
    ∃ (δ : Type) (T : SampleSpace → δ) (f : δ → γ), Uniform (pair E T) ∧ Y = f ∘ T := by
  obtain ⟨_, δ, _, T, _, f, both, rfl, eq⟩ := hY
  exact ⟨δ, T, f, (both.independent.comp_left _).uniform_pair h both.snd, eq⟩

/-- **The one-time pad.** If `E` is uniform in a finite group and independent of `Y`, then so is the
sum of `E` and any function of `Y`. -/
theorem add_comp_and_independent [AddGroup α] (h : Uniform E) (hY : Independent E Y) (κ : γ → α) :
    Uniform (E + κ ∘ Y) ∧ Independent (E + κ ∘ Y) Y := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have sheared : Uniform (pair (E + κ ∘ f ∘ T) T) := joint.shear (κ ∘ f)
  exact ⟨sheared.fst, sheared.independent.comp id f⟩

/-- If the uniform pair `(E, E')` is independent of `Y`, then `E` is independent of `(Y, E')`. -/
theorem independent_pair (h : Uniform (pair E E')) (hY : Independent (pair E E') Y) :
    Independent E (pair Y E') := by
  obtain ⟨_, T, f, joint, rfl⟩ := h.exists_eq_comp_of_independent hY
  have regrouped : Uniform (pair E (pair E' T)) := joint.comp_equiv (Equiv.prodAssoc ..)
  exact regrouped.independent.comp id fun p => (f p.2, p.1)

section Tuple

variable {α : σ → Type} {E : SampleSpace → ∀ i, α i} (h : Uniform E)
include h

/-- A coordinate of a uniform tuple is independent of the tuple of any finite set of other
coordinates. -/
theorem independent_of_notMem {s : Finset σ} {i : σ} (hi : i ∉ s) :
    Independent (E · i) fun ω (j : s) => E ω j :=
  (h.splitAt i).independent.comp id fun x (j : s) => x ⟨j, ne_of_mem_of_not_mem j.2 hi⟩

end Tuple

/-! ### Subgroups and quotients -/

open QuotientAddGroup

variable [AddCommGroup α]

/-- **A uniform member of a subgroup spreads a uniform class.** Let `U` be uniform in the subgroup
`H` and independent of a variable `T` whose class modulo `H` is uniform. Then `T + U` is uniform.
For the multiples of `p` in `ℤ / p²`: if the low digit of `T` is uniform and an independent uniform
high digit is added, the sum is uniform modulo `p²`. -/
theorem add_of_uniform_mk {H : AddSubgroup α} {U : SampleSpace → H} {T : SampleSpace → α}
    (h : Uniform U) (hT : Independent U T) (low : Uniform (mk' H ∘ T)) :
    Uniform (T + Subtype.val ∘ U) := by
  -- With the representatives `b.out` of the classes, a point has two digits: it is `b.out + u` with
  -- `u` in `H`. The sum has the digit `b` of `T`, and its digit `u` is `U` plus a function of `T`.
  let high (a : α) : H := ⟨-(a : α ⧸ H).out + a, QuotientAddGroup.eq.1 (out_eq' _)⟩
  have digits : Bijective fun p : H × α ⧸ H => p.2.out + p.1 :=
    bijective_iff_has_inverse.2
      ⟨fun a => (high a, a), fun p => by simp [high], fun a => by simp [high]⟩
  obtain ⟨uniform, indep⟩ := h.add_comp_and_independent hT high
  have joint : Uniform (pair (U + high ∘ T) (mk' H ∘ T)) :=
    (indep.comp id _).uniform_pair uniform low
  convert joint.comp (.of_bijective digits) using 1
  funext ω
  simp [high]
  abel

/-- **Classes modulo two subgroups.** Let `Λ`, `Λ'` be subgroups of an abelian group, and let `Z` be
uniform modulo `Λ ⊓ Λ'`. Then its class modulo `Λ` has the same level sets as the pair of its class
modulo `Λ ⊔ Λ'` and a variable `U` that is uniform jointly with the class modulo `Λ'`. For example,
if an integer is uniform modulo `12`, its class modulo `4` consists of its parity and a bit that is
independent of its class modulo `6`. -/
theorem exists_mk_eq {Λ Λ' : AddSubgroup α} (h : Uniform (mk' (Λ ⊓ Λ') ∘ Z)) :
    ∃ (τ : Type) (U : SampleSpace → τ), Uniform (pair U (mk' Λ' ∘ Z)) ∧
      Setoid.ker (pair (mk' (Λ ⊔ Λ') ∘ Z) U) = Setoid.ker (mk' Λ ∘ Z) := by
  -- The reduction `p` from `Λ` to `Λ ⊔ Λ'` is balanced; let `r` be the other coordinate.
  let p := map Λ (Λ ⊔ Λ') (.id α) le_sup_left
  obtain ⟨τ, r, bijective⟩ : ∃ (τ : Type) (r : α ⧸ Λ → τ), Bijective fun c => (p c, r c) :=
    IsBalanced.of_surjective_addMonoidHom p (.of_comp (g := mk) mk_surjective)
  have eq_iff (x y : α) : (x : α ⧸ Λ) = y ↔ (x : α ⧸ Λ ⊔ Λ') = y ∧ r x = r y :=
    bijective.1.eq_iff.symm.trans Prod.ext_iff
  -- Send a class modulo `Λ ⊓ Λ'` to its part `r` and its class modulo `Λ'`. This map is bijective.
  let ψ (c : α ⧸ Λ ⊓ Λ') := (r (map _ Λ (.id α) inf_le_left c), map _ Λ' (.id α) inf_le_right c)
  have ψ_eq (x : α) : ψ x = (r x, ↑x) := rfl
  have injective : Injective ψ := mk_surjective.forall₂.2 fun x y same => by
    rw [ψ_eq, ψ_eq, Prod.mk.injEq, QuotientAddGroup.eq] at same
    obtain ⟨same_r, mem : -x + y ∈ Λ'⟩ := same
    have left : (x : α ⧸ Λ) = y :=
      (eq_iff x y).2 ⟨QuotientAddGroup.eq.2 (AddSubgroup.mem_sup_right mem), same_r⟩
    exact QuotientAddGroup.eq.2 ⟨QuotientAddGroup.eq.1 left, mem⟩
  have onto : Surjective ψ := fun (u, y) => by
    -- Take `x` with the part `u` and `-x + y = v + v'`. Then `x + v` serves.
    obtain ⟨y, rfl⟩ := mk_surjective y
    obtain ⟨x, hx⟩ := bijective.2.comp mk_surjective (y, u)
    obtain ⟨agree : (x : α ⧸ Λ ⊔ Λ') = y, rfl⟩ := Prod.mk.inj hx
    obtain ⟨v, hv, v', hv', sum : v + v' = -x + y⟩ :=
      AddSubgroup.mem_sup.1 (QuotientAddGroup.eq.1 agree)
    have right : (↑(x + v) : α ⧸ Λ') = y :=
      QuotientAddGroup.eq.2 (by simpa [add_assoc, ← sum] using hv')
    exact ⟨↑(x + v), by rw [ψ_eq, mk_add_of_mem x hv, right]⟩
  refine ⟨τ, r ∘ mk' Λ ∘ Z, h.comp (.of_bijective ⟨injective, onto⟩), Setoid.ext fun _ _ => ?_⟩
  exact Prod.ext_iff.trans (eq_iff ..).symm

end Uniform

end Discrete
