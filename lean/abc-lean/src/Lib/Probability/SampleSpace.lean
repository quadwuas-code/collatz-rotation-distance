import Mathlib

/-!
# The sample space and its local permutations

This folder is discrete probability by counting, for the steps Gaussian model, Digits and Lift (3, 5
and 6), which attach filtrations to random variables. This file gives one sample space that always
has room for further independent variables. Read next `Balanced` and `Independent`, which has the
main theorem: two uniform variables of one type differ by a local permutation. `Resampling`,
`Shear`, `LatticeBox` and `SmallCarry` treat special variables; `Uniform` and `Quantile` stand
apart.

`SampleSpace` is the product of the rings `ZMod q`, each `q ≥ 1` occurring countably often. An index
`(q, l)` is a *site*, a coordinate is a *symbol*, and the symbols on a finite set of sites form a
*pattern*; the sites `(2, 0)` and `(3, 0)` carry six patterns, which count as equally likely. A
variable *depends on finitely many coordinates* (`DependsOnFinite`) if it is a function of a
pattern, that is, a cylinder function. A *local permutation* (`LocalPerm`) permutes the patterns on
a finite set of sites and changes no other symbol. These are the measure-preserving changes of
variable that move a variable to fresh sites, and the filtrations are equivariant for them. Those on
a given finite set of sites form a finite group (`localPermsOn`), over which step 4 averages.
-/

open Function Filter

namespace Discrete

/-- A site is an index `(q, l)` of the product `SampleSpace`. It carries a residue modulo `q`, and
the number `l` distinguishes infinitely many independent copies. -/
abbrev Site : Type := ℕ+ × ℕ

/-- The symbols at the site `(q, l)`, that is, the values of the coordinate there: the residues
modulo `q`. -/
abbrev Symbol (n : Site) : Type := ZMod n.1

/-- The sample space: an outcome is a choice of a symbol at every site. -/
abbrev SampleSpace : Type := ∀ n : Site, Symbol n

/-- A pattern on a finite set of sites is a choice of a symbol at each of them. -/
abbrev Pattern (I : Finset Site) : Type := ∀ n : I, Symbol n

/-- The pattern of an outcome on `I`: its restriction to these sites. -/
def pattern (I : Finset Site) (ω : SampleSpace) : Pattern I := fun n => ω n

variable {α β : Type*}

/-- A random variable *depends on finitely many coordinates*, or is a cylinder function, if
the pattern on some finite set of sites determines its value. -/
def DependsOnFinite (X : SampleSpace → α) : Prop := ∃ I, X.FactorsThrough (pattern I)

/-- Two random variables regarded as one, with values in the product. -/
abbrev pair {Ω : Type*} (X : Ω → α) (Y : Ω → β) : Ω → α × β := fun ω => (X ω, Y ω)

variable {X X' : SampleSpace → α} {Y : SampleSpace → β} {I J : Finset Site}

/-! ### Patterns -/

theorem pattern_updateFinset (ω : SampleSpace) (w : Pattern I) :
    pattern I (updateFinset ω I w) = w :=
  restrict_updateFinset ω w

theorem pattern_surjective (I : Finset Site) : Surjective (pattern I) :=
  fun w => ⟨updateFinset 0 I w, pattern_updateFinset 0 w⟩

/-- A variable that depends only on the sites in `I` depends only on those in any larger set. -/
theorem _root_.Function.FactorsThrough.pattern_mono (hX : X.FactorsThrough (pattern I))
    (le : I ⊆ J) : X.FactorsThrough (pattern J) :=
  fun _ _ agree => hX (funext fun n => congrFun agree ⟨n, le n.2⟩)

/-- The outcome with a given pattern on `I` and the symbol zero at all other sites. -/
def ofPattern (I : Finset Site) : Pattern I → SampleSpace := updateFinset (0 : SampleSpace) I

/-- A variable `X` that depends only on the sites in `I` is the function `X ∘ ofPattern I` of the
pattern on `I`. -/
theorem comp_ofPattern_comp_pattern (hX : X.FactorsThrough (pattern I)) :
    (X ∘ ofPattern I) ∘ pattern I = X :=
  funext fun _ => hX (pattern_updateFinset ..)

/-! ### Variables that depend on finitely many coordinates -/

/-- A cylinder function depends only on the sites in `I`, for all large finite sets `I`. -/
theorem DependsOnFinite.eventually_factorsThrough (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, X.FactorsThrough (pattern I) :=
  hX.elim fun I hI => (eventually_ge_atTop I).mono fun _ => hI.pattern_mono

/-- A cylinder function is a function of a pattern. -/
protected theorem DependsOnFinite.exists_eq_comp_pattern (hX : DependsOnFinite X) :
    ∃ I f, X = f ∘ pattern I :=
  hX.imp fun _ h => ⟨_, (comp_ofPattern_comp_pattern h).symm⟩

/-- A cylinder function `X` is the function `X ∘ ofPattern I` of the pattern on `I` for all large
`I`. -/
theorem DependsOnFinite.eventually_comp_pattern (hX : DependsOnFinite X) :
    ∀ᶠ I in atTop, (X ∘ ofPattern I) ∘ pattern I = X :=
  hX.eventually_factorsThrough.mono fun _ => comp_ofPattern_comp_pattern

theorem dependsOnFinite_pattern (I : Finset Site) : DependsOnFinite (pattern I) := ⟨I, .rfl⟩

theorem dependsOnFinite_apply (n : Site) : DependsOnFinite (· n) :=
  ⟨{n}, fun _ _ agree => congrFun agree ⟨n, by simp⟩⟩

theorem DependsOnFinite.const (a : α) : DependsOnFinite fun _ => a := ⟨∅, fun _ _ _ => rfl⟩

/-- If `X` depends on finitely many coordinates, then so does every function of `X`. -/
theorem DependsOnFinite.of_factorsThrough (hX : DependsOnFinite X) (h : Y.FactorsThrough X) :
    DependsOnFinite Y := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun _ _ agree => h (hI agree)⟩

theorem DependsOnFinite.comp (hX : DependsOnFinite X) (f : α → β) : DependsOnFinite (f ∘ X) :=
  hX.of_factorsThrough fun _ _ => congrArg f

/-- Two cylinder functions are functions of the same pattern. -/
theorem DependsOnFinite.exists_eq_comp_pattern_and (hX : DependsOnFinite X)
    (hY : DependsOnFinite Y) :
    ∃ I f g, X = f ∘ pattern I ∧ Y = g ∘ pattern I :=
  have ⟨I, left, right⟩ := (hX.eventually_comp_pattern.and hY.eventually_comp_pattern).exists
  ⟨I, _, _, left.symm, right.symm⟩

theorem DependsOnFinite.prodMk (hX : DependsOnFinite X) (hY : DependsOnFinite Y) :
    DependsOnFinite (pair X Y) := by
  obtain ⟨I, f, g, rfl, rfl⟩ := hX.exists_eq_comp_pattern_and hY
  exact (dependsOnFinite_pattern I).comp (pair f g)

theorem DependsOnFinite.add [Add α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X + X') :=
  (hX.prodMk hX').comp fun p => p.1 + p.2

theorem DependsOnFinite.sub [Sub α] (hX : DependsOnFinite X) (hX' : DependsOnFinite X') :
    DependsOnFinite (X - X') :=
  (hX.prodMk hX').comp fun p => p.1 - p.2

theorem DependsOnFinite.finite_range (hX : DependsOnFinite X) : (Set.range X).Finite := by
  obtain ⟨I, f, rfl⟩ := hX.exists_eq_comp_pattern
  exact (Set.finite_range f).subset (Set.range_comp_subset_range _ f)

/-! ### The group of local permutations -/

/-- A permutation `e` of the patterns on `I` acts on outcomes: apply `e` to the pattern on `I` and
keep the other symbols. An outcome is the pair of these two parts, and `e` acts on the first. -/
def extendPerm (I : Finset Site) : Equiv.Perm (Pattern I) →* Equiv.Perm SampleSpace :=
  (Equiv.piEquivPiSubtypeProd (· ∈ I) Symbol).symm.permCongrHom.toMonoidHom.comp <|
    .mk' (·.prodCongr 1) fun _ _ => rfl

theorem extendPerm_apply (e ω) : extendPerm I e ω = updateFinset ω I (e (pattern I ω)) := rfl

theorem pattern_extendPerm (e ω) : pattern I (extendPerm I e ω) = e (pattern I ω) :=
  pattern_updateFinset ..

/-- The permutations of the sample space that permute the patterns on `I` and leave the other
symbols unchanged: a copy of the symmetric group of these patterns. An example is the exchange of
the symbols at two sites `(q, l)` and `(q, l')` of `I`. -/
def localPermsOn (I : Finset Site) : Subgroup (Equiv.Perm SampleSpace) := (extendPerm I).range

/-- A local permutation on `I` keeps the symbols off `I`. -/
theorem apply_eq_of_mem_localPermsOn {g} (hg : g ∈ localPermsOn I) (ω) : ∀ n ∉ I, g ω n = ω n := by
  obtain ⟨e, rfl⟩ := hg
  simp +contextual [extendPerm_apply, updateFinset]

/-- A local permutation on `I` permutes the patterns on `I`. -/
theorem exists_pattern_apply {g} (hg : g ∈ localPermsOn I) :
    ∃ e : Equiv.Perm (Pattern I), ∀ ω, pattern I (g ω) = e (pattern I ω) := by
  obtain ⟨e, rfl⟩ := hg
  exact ⟨e, pattern_extendPerm e⟩

/-- The group of local permutations: those that lie in `localPermsOn I` for all large finite sets
`I` of sites. Adding the symbol at `(2, 0)` to those at all other sites `(2, l)` is not an example:
it changes infinitely many symbols. -/
def localPerms : Subgroup (Equiv.Perm SampleSpace) where
  carrier := {g | ∀ᶠ I in atTop, g ∈ localPermsOn I}
  one_mem' := .of_forall fun _ => one_mem _
  mul_mem' hg hk := hg.mp (hk.mono fun _ hk hg => mul_mem hg hk)
  inv_mem' hg := hg.mono fun _ => inv_mem

/-- A permutation is local if it leaves the symbols outside a finite set `I` of sites unchanged, and
each new symbol on `I` depends on only finitely many of the old symbols. -/
theorem mem_localPerms {g : Equiv.Perm SampleSpace} (outside : ∀ ω, ∀ n ∉ I, g ω n = ω n)
    (inside : ∀ n ∈ I, DependsOnFinite (g · n)) : g ∈ localPerms := by
  -- For large `J` the new pattern on `J` is a function `e` of the old one. It is onto, as `g` is.
  filter_upwards [eventually_ge_atTop I,
    (eventually_all_finset I).2 (inside · · |>.eventually_factorsThrough)] with J le known
  obtain ⟨e, he⟩ : ∃ e, pattern J ∘ g = e ∘ pattern J :=
    (factorsThrough_iff _).1 fun ω ω' agree => funext fun n => by
      by_cases hn : n.1 ∈ I
      · exact known n hn agree
      · simpa [pattern, outside _ n hn] using congrFun agree n
  have onto : Surjective (e ∘ pattern J) := he ▸ (pattern_surjective J).comp g.surjective
  have bijective : Bijective e := onto.of_comp.bijective_of_finite
  -- So `e` is a permutation, and its extension agrees with `g` at the sites in `J` and off `J`.
  refine ⟨.ofBijective e bijective, Equiv.ext fun ω => funext fun n => ?_⟩
  have moved : e (pattern J ω) = pattern J (g ω) := (congrFun he ω).symm
  by_cases hn : n ∈ J
  · simp [extendPerm_apply, moved, updateFinset, pattern, hn]
  · simp [extendPerm_apply, updateFinset, hn, outside ω n (mt (le ·) hn)]

/-- The group of local permutations, as a type. -/
abbrev LocalPerm : Type := localPerms

/-- A local permutation lies in `localPermsOn I` for all large finite sets `I` of sites. -/
theorem LocalPerm.eventually_mem_localPermsOn (g : LocalPerm) :
    ∀ᶠ I in atTop, g.1 ∈ localPermsOn I := g.2

/-- Every permutation of the patterns on `I` is the effect of a local permutation. -/
theorem exists_localPerm_pattern_eq (e : Equiv.Perm (Pattern I)) :
    ∃ g : LocalPerm, ∀ ω, pattern I (g.1 ω) = e (pattern I ω) :=
  have mem : extendPerm I e ∈ localPerms := mem_localPerms (apply_eq_of_mem_localPermsOn ⟨e, rfl⟩)
    fun n hn => ⟨I, fun _ _ agree => by simp [extendPerm_apply, updateFinset, hn, agree]⟩
  ⟨⟨_, mem⟩, pattern_extendPerm e⟩

/-- There are finitely many local permutations on `I`. -/
instance (I : Finset Site) : Finite ((localPermsOn I).subgroupOf localPerms) :=
  (Set.finite_range (extendPerm I)).preimage Subtype.val_injective.injOn

/-! ### The action on variables -/

variable {g : LocalPerm}

/-- Local permutations act on random variables: `g • X` is `X ∘ g⁻¹`. -/
instance : MulAction LocalPerm (SampleSpace → α) := arrowAction

/-- A local permutation that fixes `X` fixes every function of `X`. -/
theorem smul_eq_self_of_factorsThrough (h : Y.FactorsThrough X) (hg : g • X = X) : g • Y = Y :=
  funext fun ω => h (congrFun hg ω)

/-- The local permutations on `I` fix every variable that depends only on a finite set of sites
disjoint from `I`. -/
theorem smul_eq_self_of_disjoint (hX : X.FactorsThrough (pattern J)) (hIJ : Disjoint I J)
    (hg : g.1 ∈ localPermsOn I) : g • X = X :=
  funext fun ω => hX <| funext fun n =>
    apply_eq_of_mem_localPermsOn (inv_mem hg) ω n (Finset.disjoint_right.1 hIJ n.2)

/-- If `X` depends only on the sites in `I`, then so does its image under a local permutation on
`I`. -/
theorem factorsThrough_smul (hg : g.1 ∈ localPermsOn I) (hX : X.FactorsThrough (pattern I)) :
    (g • X).FactorsThrough (pattern I) := by
  obtain ⟨e, he⟩ := exists_pattern_apply (inv_mem hg)
  intro ω ω' agree
  have same : pattern I (g.1⁻¹ ω) = pattern I (g.1⁻¹ ω') := by rw [he, he, agree]
  exact hX same

theorem DependsOnFinite.smul (hX : DependsOnFinite X) (g : LocalPerm) :
    DependsOnFinite (g • X) := by
  obtain ⟨I, hI, hg⟩ := (hX.eventually_factorsThrough.and g.eventually_mem_localPermsOn).exists
  exact ⟨I, factorsThrough_smul hg hI⟩

end Discrete
