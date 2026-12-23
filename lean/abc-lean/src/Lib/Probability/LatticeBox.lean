import Lib.Entropy.Basic

/-!
# Uniform random points of a box in a lattice

The random integers of steps 6 to 8 (Lift, Castelnuovo–Severi, Witt vanishing theorem) are lattice
points that are uniform on a box or modulo an integer; this file gives the rules for them. `Λ` is a
free abelian group of rank `d`, there one of vectors of algebraic integers. It has a basis `ω`,
indexed by `δ`; outcomes in `SampleSpace` are called `o`. The *box* of side `q` consists of the
points with all coordinates in `[0, q)`. It holds one representative (`boxRep`) of each class modulo
`q` (`coordMod`), so `V = boxRep (V mod q) + q • D`; the point `D` is the *quotient* (`boxDiv`).

`V` is *uniform modulo `m` given `Z`* (`UniformMod`) if its class in `Λ / mΛ` is uniform and
independent of `Z`. It *fills* the box with the margin `B` (`FillsBox`) if it is uniform modulo `q`
and within `B` of the box. Main result (`FillsBox.sqrt_entropy_sub_boxRep_le`): then `q • D` has
Shannon entropy at most `4 d √(B / q)`, if `B ≤ q`. In rank one, `V` lies in `[-B, q + B)`, so `D`
is `0` or `± 1`, and `0` unless the remainder is within `B` of an end. This bounds the carry when
an independent short vector is added to a uniform point of the box (`FillsBox.add`). The filtration
of a variable has the norm `√entropy` (step 5, Digits), so such a carry moves filtrations little.
-/

open Function Discrete Module Filter

noncomputable section

namespace LatticeBox

variable {Λ δ α β : Type} [AddCommGroup Λ] [Fintype δ] (ω : Basis δ ℤ Λ)

/-- The homomorphism that sends a lattice point to the residues modulo `q` of its coordinates. It
identifies `Λ / qΛ` with `δ → ZMod q`. -/
def coordMod (q : ℕ) : Λ →+ δ → ZMod q :=
  ((Int.castAddHom _).compLeft δ).comp ω.equivFun.toAddMonoidHom

/-- The representative of a class modulo `q > 0` in the box of side `q`: the point whose coordinates
lie in `[0, q)` and have the residues `y`. For `q = 0` a class is a single point, and this is its
representative. -/
def boxRep {q : ℕ} (y : δ → ZMod q) : Λ := ω.equivFun.symm fun i => (y i).cast

/-- The coordinatewise quotient of `x` by `q`: each coordinate is divided by `q` and rounded down.
It is `0` for `q = 0`, so that division with remainder holds for all `q`. -/
def boxDiv (q : ℕ) (x : Λ) : Λ := ω.equivFun.symm fun i => ω.repr x i / q

/-- The class modulo `m` of the random point `V` of `Λ` is uniformly distributed and independent of
the random variable `Z`. In short, `V` is uniform modulo `m` given `Z`. This is asked of the image
of `V` in every quotient group of `Λ / mΛ`, so no basis is needed. An example is a uniform point of
the box of side `m` that is independent of `Z`. Without `Z` no independence is asked. -/
structure UniformMod (m : ℕ) (V : SampleSpace → Λ) (Z : SampleSpace → β := by exact fun _ => ()) :
    Prop where
  /-- `V` is local: it depends on only finitely many coordinates of the sample space. -/
  dependsOnFinite : DependsOnFinite V
  /-- The image of `V` under an additive surjection that kills the multiples of `m` is uniform and
  independent of `Z`. -/
  uniform_comp {G : Type} [AddCommGroup G] (π : Λ →+ G) (onto : Surjective π)
    (kills : ∀ x, π (m • x) = 0) : Uniform (π ∘ V) ∧ Independent (π ∘ V) Z

/-! ### Division with remainder -/

section Arithmetic

variable (q : ℕ) (x y : Λ)

@[simp] theorem repr_boxRep (y : δ → ZMod q) (i : δ) : ω.repr (boxRep ω y) i = (y i).cast :=
  ω.coord_equivFun_symm i _

@[simp] theorem repr_boxDiv (i : δ) : ω.repr (boxDiv ω q x) i = ω.repr x i / q :=
  ω.coord_equivFun_symm i _

/-- Division with remainder: `x` is the representative of its class plus `q` times its quotient. -/
theorem boxRep_add_smul_boxDiv : boxRep ω (coordMod ω q x) + q • boxDiv ω q x = x :=
  ω.ext_elem fun i => by simp [coordMod, ZMod.coe_intCast, Int.emod_add_mul_ediv]

theorem boxRep_add_smul_boxDiv_comp (V : α → Λ) :
    boxRep ω ∘ coordMod ω q ∘ V + q • (boxDiv ω q ∘ V) = V :=
  funext fun o => boxRep_add_smul_boxDiv ω q (V o)

@[simp] theorem coordMod_boxRep (y : δ → ZMod q) : coordMod ω q (boxRep ω y) = y :=
  funext fun i => by simp [coordMod]

theorem coordMod_surjective : Surjective (coordMod ω q) :=
  RightInverse.surjective (coordMod_boxRep ω q)

theorem boxRep_injective : Injective (boxRep ω (q := q)) :=
  LeftInverse.injective (coordMod_boxRep ω q)

theorem coordMod_smul_self : coordMod ω q (q • x) = 0 := funext fun i => by simp [coordMod]

theorem coordMod_add_smul : coordMod ω q (x + q • y) = coordMod ω q x := by
  rw [map_add, coordMod_smul_self, add_zero]

variable {q}

theorem repr_boxRep_mem [NeZero q] (y : δ → ZMod q) (i : δ) :
    ω.repr (boxRep ω y) i ∈ Set.Ico (0 : ℤ) q := by
  simpa [← ZMod.natCast_val] using (y i).val_lt

/-- **Digits.** A point `x` of the box of side `q q'` is the representative of its class modulo `q`
plus `q` times a point of the box of side `q'`. These two digits run through all pairs once. -/
theorem exists_bijective_boxRep_eq {n q' : ℕ} [NeZero q] [NeZero q'] (eq : n = q * q') :
    ∃ high : (δ → ZMod n) → δ → ZMod q', Bijective (fun y => (coordMod ω q (boxRep ω y), high y)) ∧
      ∀ y, boxRep ω (coordMod ω q (boxRep ω y)) + q • boxRep ω (high y) = boxRep ω y := by
  -- Divide the representative by `q`. The quotient lies in the box of side `q'`, so it is the
  -- representative of its class.
  subst eq
  let high (y : δ → ZMod (q * q')) := coordMod ω q' (boxDiv ω q (boxRep ω y))
  have quotient (y) : boxRep ω (high y) = boxDiv ω q (boxRep ω y) := ω.ext_elem fun i => by
    have lt : (y i).val / q < q' := Nat.div_lt_of_lt_mul (y i).val_lt
    simpa [high, coordMod, ZMod.coe_intCast] using congrArg Int.ofNat (Nat.mod_eq_of_lt lt)
  have digits (y) : boxRep ω (coordMod ω q (boxRep ω y)) + q • boxRep ω (high y) = boxRep ω y := by
    rw [quotient, boxRep_add_smul_boxDiv]
  -- So the two digits determine the point, and there are as many pairs of digits as points.
  refine ⟨high, Injective.bijective_of_nat_card_le (fun y y' eq => boxRep_injective ω _ ?_)
    (by simp [Nat.card_fun, mul_pow]), digits⟩
  rw [← digits, (Prod.mk.inj eq).1, (Prod.mk.inj eq).2, digits]

variable {ω x} in
/-- A point has the class zero modulo `q` if and only if it is a multiple of `q`. -/
theorem coordMod_eq_zero_iff : coordMod ω q x = 0 ↔ ∃ y, x = q • y :=
  ⟨fun zero => ⟨_, by simpa [zero, boxRep] using (boxRep_add_smul_boxDiv ω q x).symm⟩,
    fun ⟨_, eq⟩ => eq ▸ coordMod_smul_self ..⟩

end Arithmetic

/-! ### Variables that are uniform modulo `m` -/

variable {ω} {m q q' : ℕ} {U V T : SampleSpace → Λ} {Z : SampleSpace → β} {Z' : SampleSpace → α}

namespace UniformMod

variable {Λ' G : Type} [AddCommGroup Λ'] [AddCommGroup G]

section

variable (h : UniformMod m V Z)
include h

/-- The coordinates of `V` modulo `m` are uniform. -/
theorem uniform : Uniform (coordMod ω m ∘ V) :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).1

/-- The coordinates of `V` modulo `m` are independent of `Z`. -/
theorem independent : Independent (coordMod ω m ∘ V) Z :=
  (h.uniform_comp _ (coordMod_surjective ω m) (coordMod_smul_self ω m)).2

/-- The variable `Z` depends on finitely many sites, as it is independent of the image of `V` in the
zero group. -/
theorem dependsOnFinite_right : DependsOnFinite Z :=
  (h.uniform_comp (G := Unit) 0 (surjective_to_subsingleton _) fun _ => rfl).2.right

theorem of_independent (indep : Independent V Z') : UniformMod m V Z' :=
  ⟨h.dependsOnFinite, fun π onto kills => ⟨(h.uniform_comp π onto kills).1, indep.comp_left π⟩⟩

/-- A variable that is uniform modulo `m` has an independent copy, exchanged with it by a local
permutation; each is uniform modulo `m` given the other. -/
theorem exists_copy : ∃ σ : LocalPerm, Independent (σ • V) V ∧ σ • σ • V = V ∧
    UniformMod m (σ • V) V ∧ UniformMod m V (σ • V) :=
  let ⟨σ, fresh, twice⟩ := h.dependsOnFinite.exists_smul_smul_eq
  have copy : UniformMod m (σ • V) V := ⟨fresh.left, fun π onto kills =>
    ⟨(h.uniform_comp π onto kills).1.smul σ, fresh.comp_left π⟩⟩
  ⟨σ, fresh, twice, copy, h.of_independent fresh.symm⟩

/-- A variable that is uniform modulo `m` given `Z` is uniform modulo `m`. -/
theorem unconditional : UniformMod m V := h.of_independent h.dependsOnFinite.independent_unit

/-- **Pairs modulo a lattice.** Let `V` be uniform modulo `m`, and let `U` be uniform modulo `q`
given `V`. The image of `(V, U)` under an additive surjection `π` is uniform if the kernel of `π`
holds all `(0, q y)`, and a point `(m x, y)` for each `x`. -/
theorem uniform_comp_pair {U : SampleSpace → Λ'} (hU : UniformMod q U V) {π : Λ × Λ' →+ G}
    (onto : Surjective π) (left : ∀ x, ∃ y, (m • x, y) ∈ π.ker) (right : ∀ y, (0, q • y) ∈ π.ker) :
    Uniform (π ∘ pair V U) := by
  -- Write `π (V, U) = f V + g U`. The second term is uniform, given `V`, in the image of `g`. The
  -- first term is uniform modulo this image.
  obtain ⟨f, g, rfl⟩ : ∃ f g, π = .coprod f g := ⟨_, _, π.coprod_unique.symm⟩
  let φ := QuotientAddGroup.mk' g.range
  have same (x y) : φ (f x) = φ (f.coprod g (x, y)) := by simp [φ]
  obtain ⟨second, indep⟩ : Uniform (g.rangeRestrict ∘ U) ∧ Independent (g.rangeRestrict ∘ U) V :=
    hU.uniform_comp _ g.rangeRestrict_surjective fun y => Subtype.ext (by simpa using right y)
  have covers : Surjective (φ.comp f) :=
    ((QuotientAddGroup.mk'_surjective _).comp onto).forall.2 fun x => ⟨x.1, same ..⟩
  have kills (x) : φ (f (m • x)) = 0 := by
    obtain ⟨y, mem⟩ := left x
    rw [same _ y, AddMonoidHom.mem_ker.1 mem, map_zero]
  have first : Uniform (φ ∘ f ∘ V) := (h.uniform_comp _ covers kills).1
  exact second.add_of_uniform_mk (indep.comp id f) first

/-- A variable that is uniform modulo `m` given `Z` is so modulo each divisor of `m`. -/
theorem mono (hq : q ∣ m) : UniformMod q V Z := by
  obtain ⟨k, rfl⟩ := hq
  exact ⟨h.dependsOnFinite, fun π onto kills =>
    h.uniform_comp π onto fun x => by simp [mul_smul, kills]⟩

omit h in
/-- A variable that is uniform modulo `q ^ n` is uniform modulo each lower power of `q`. -/
theorem pow_mono {k n : ℕ} (h : UniformMod (q ^ n) V Z) (le : k ≤ n) : UniformMod (q ^ k) V Z :=
  h.mono (pow_dvd_pow q le)

/-- If `V` is uniform modulo `m` given `Z`, then so is its image under a surjective additive map of
lattices. -/
theorem map (f : Λ →+ Λ') (onto : Surjective f) : UniformMod m (f ∘ V) Z :=
  ⟨h.dependsOnFinite.comp f, fun π covers kills =>
    h.uniform_comp (π.comp f) (covers.comp onto) fun x => by simpa using kills (f x)⟩

/-- If `V` is uniform modulo `m` given `Z`, then so is `V + T` for every function `T` of `Z`. -/
theorem add (hT : T.FactorsThrough Z) : UniformMod m (V + T) Z := by
  obtain ⟨t, rfl⟩ := (factorsThrough_iff T).1 hT
  refine ⟨h.dependsOnFinite.add (h.dependsOnFinite_right.comp t), fun π onto kills => ?_⟩
  obtain ⟨uniform, indep⟩ := h.uniform_comp π onto kills
  simpa only [map_comp_add] using! uniform.add_comp_and_independent indep (π ∘ t)

/-- If `V` is uniform modulo `m` given `Z`, then so is `V + m T`, which has the same class. -/
theorem add_smul_self (hT : DependsOnFinite T) : UniformMod m (V + m • T) Z :=
  ⟨h.dependsOnFinite.add (hT.comp (m • ·)), fun π onto kills => by
    simpa [comp_def, kills, -map_nsmul] using h.uniform_comp π onto kills⟩

/-- If `V` is uniform modulo `m` given `Z`, then so is `V - T` for every function `T` of `Z`. -/
theorem sub (hT : T.FactorsThrough Z) : UniformMod m (V - T) Z := by
  simpa only [sub_eq_add_neg] using! h.add (hT.comp_left Neg.neg)

/-- If `V` is uniform modulo `m` given `Z`, then so is `T - V` for every function `T` of `Z`. -/
theorem sub_left (hT : T.FactorsThrough Z) : UniformMod m (T - V) Z := by
  simpa only [sub_eq_neg_add] using! (h.map negAddMonoidHom neg_surjective).add hT

/-- Let `V` be uniform modulo `m` and a function of `Z'`, and let `U` be uniform modulo `m` given
`Z'`. Then the pair `(V, U)` is uniform modulo `m` in the product lattice. -/
theorem prodMk {U : SampleSpace → Λ'} (hU : UniformMod m U Z') (hV : V.FactorsThrough Z') :
    UniformMod m (pair V U) := by
  -- A map that kills the multiples of `m` kills the points `(m x, 0)` and `(0, m y)`.
  have given : UniformMod m U V :=
    ⟨hU.dependsOnFinite,
      fun π onto kills => (hU.uniform_comp π onto kills).imp_right (·.mono .rfl hV)⟩
  refine ⟨h.dependsOnFinite.prodMk hU.dependsOnFinite, fun π onto kills => ?_⟩
  have uniform : Uniform (π ∘ pair V U) := h.uniform_comp_pair given onto
    (fun x => ⟨0, by simpa using kills (x, 0)⟩) fun y => by simpa using kills (0, y)
  exact ⟨uniform, uniform.dependsOnFinite.independent_unit⟩

end

/-- If `(V, U)` is uniform modulo `m` given `Z`, then so is the shear `(V + u U, U)` by an element
`u` of `Λ`. Here `Λ` acts on itself by additive maps, as a ring does. -/
theorem pair_add_smul [DistribSMul Λ Λ] (h : UniformMod m (pair V U) Z) (u : Λ) :
    UniformMod m (pair (V + u • U) U) Z :=
  h.map (.mk' (fun x => (x.1 + u • x.2, x.2)) fun x y => by simp [add_add_add_comm])
    fun x => ⟨(x.1 - u • x.2, x.2), by simp⟩

/-- If the pair `(V, U)` is uniform modulo `m` (given some `Z`), then the pair of the classes is
uniform. -/
theorem uniform_pair (h : UniformMod m (pair V U) Z) :
    Uniform (pair (coordMod ω m ∘ V) (coordMod ω m ∘ U)) :=
  have onto := coordMod_surjective ω m
  (h.uniform_comp ((coordMod ω m).prodMap (coordMod ω m)) (onto.prodMap onto) fun _ =>
    Prod.ext (coordMod_smul_self ..) (coordMod_smul_self ..)).1

variable {U : SampleSpace → Λ'} (h : UniformMod m (pair V U) Z)
include h

/-- If `(V, U)` is uniform modulo `m` given `Z`, then so is `V`. -/
theorem fst : UniformMod m V Z := h.map (.fst Λ Λ') Prod.fst_surjective

/-- If `(V, U)` is uniform modulo `m` given `Z`, then so is `U`. -/
theorem snd : UniformMod m U Z := h.map (.snd Λ Λ') Prod.snd_surjective

/-- If `(V, U)` is uniform modulo `m` given `Z`, then so is `(U, V)`. -/
theorem swap : UniformMod m (pair U V) Z :=
  h.map (.mk' Prod.swap fun _ _ => rfl) Prod.swap_surjective

end UniformMod

/-! ### Uniform points of a box -/

variable (ω) in
/-- If a uniform class is independent of `Z`, its representative is uniform modulo `q` given `Z`. -/
theorem uniformMod_boxRep {E : SampleSpace → δ → ZMod q} (hE : Uniform E)
    (indep : Independent E Z) : UniformMod q (boxRep ω ∘ E) Z := by
  -- A map `π` that kills the multiples of `q` is a function `φ` of the class.
  refine ⟨hE.dependsOnFinite.comp _, fun π onto kills => ⟨?_, indep.comp_left (π ∘ boxRep ω)⟩⟩
  have ker : (coordMod ω q).ker ≤ π.ker := fun _ zero =>
    have ⟨y, eq⟩ := coordMod_eq_zero_iff.1 zero
    eq ▸ kills y
  obtain ⟨φ, rfl⟩ : ∃ φ : _ →+ _, φ.comp (coordMod ω q) = π :=
    ⟨(coordMod ω q).liftOfSurjective (coordMod_surjective ω q) ⟨π, ker⟩, by simp⟩
  simpa [comp_def] using
    hE.comp (.of_surjective_addMonoidHom φ (.of_comp (g := coordMod ω q) onto))

variable (m) in
/-- For `m ≠ 0` a lattice with a finite basis `ω` has a random point that is uniform modulo `m` and
independent of a given local variable. -/
theorem _root_.Discrete.DependsOnFinite.exists_uniformMod [NeZero m] (hZ : DependsOnFinite Z)
    (ω : Basis δ ℤ Λ) :
    ∃ U : SampleSpace → Λ, UniformMod m U Z ∧ Independent U Z :=
  have ⟨_, hE, fresh⟩ := hZ.exists_uniform_independent (δ → ZMod m)
  ⟨_, uniformMod_boxRep ω hE fresh, fresh.comp_left _⟩

/-! ### Bounds for the coordinates -/

section Norm

variable (ω) in
/-- Every value of the function `V` has all its coordinates at most `B` in absolute value. -/
def CoordLE (V : α → Λ) (B : ℕ) : Prop := ∀ o i, |ω.repr (V o) i| ≤ B

variable {D : α → Λ} {B B' : ℕ}

omit [Fintype δ] in
theorem CoordLE.mono (h : CoordLE ω D B) (le : B ≤ B') : CoordLE ω D B' :=
  fun o i => by grw [h o i, le]

omit [Fintype δ] in
theorem CoordLE.nsmul (h : CoordLE ω D B) (q : ℕ) : CoordLE ω (q • D) (q * B) :=
  fun o i => by simpa [abs_mul] using mul_le_mul_of_nonneg_left (h o i) q.cast_nonneg

variable (ω)

/-- A function with finitely many values has bounded coordinates. -/
theorem exists_coordLE (finite : (Set.range D).Finite) : ∃ B, CoordLE ω D B := by
  obtain ⟨B, le⟩ := (finite.image2 (fun x i => (ω.repr x i).natAbs) Set.finite_univ).bddAbove
  exact ⟨B, fun o i => by simpa [← Int.ofNat_le] using le ⟨_, ⟨o, rfl⟩, i, trivial, rfl⟩⟩

/-- An additive map `f` multiplies a bound for the coordinates by at most a constant. -/
theorem exists_coordLE_comp (f : Λ →+ Λ) :
    ∃ C, ∀ {D : α → Λ} {B}, CoordLE ω D B → CoordLE ω (f ∘ D) (C * B) := by
  -- Let `C` bound the coordinates of the images of the basis vectors.
  obtain ⟨C, bounded⟩ := exists_coordLE ω (Set.finite_range (f <| ω ·))
  refine ⟨Fintype.card δ * C, fun {D B} h o i => ?_⟩
  calc |ω.repr (f (D o)) i| = |∑ j, ω.repr (D o) j * ω.repr (f (ω j)) i| := by
        conv_lhs => rw [← ω.sum_repr (D o)]
        simp [-Basis.sum_repr]
    _ ≤ ∑ _ : δ, (B * C : ℤ) := by grw [Finset.abs_sum_le_sum_abs, (abs_mul ..).le, bounded _, h o]
    _ = _ := by simp [mul_assoc, mul_comm (B : ℤ)]

/-- The points of the box of side `q` have coordinates at most `q`. -/
theorem coordLE_boxRep [NeZero q] : CoordLE ω (boxRep ω (q := q)) q :=
  fun y i => by grind [repr_boxRep_mem ω y i]

/-- The random lattice point `V` fills the box of side `q` with the margin `B`: it is uniform modulo
`q` and leaves the box by at most `B`. Example: a uniform point of the box (`fillsBox_boxRep`), plus
an independent vector with coordinates at most `B` (`FillsBox.add`). -/
structure FillsBox (q B : ℕ) (V : SampleSpace → Λ) : Prop extends UniformMod q V where
  /-- The coordinates of `V` are in `[-B, q + B)`. -/
  near : ∀ o i, ω.repr (V o) i ∈ Set.Ico (-B : ℤ) (q + B)

/-- The representative of a uniform class fills the box, without a margin. -/
theorem fillsBox_boxRep [NeZero q] {E : SampleSpace → δ → ZMod q} (hE : Uniform E) :
    FillsBox ω q 0 (boxRep ω ∘ E) where
  toUniformMod := uniformMod_boxRep ω hE hE.dependsOnFinite.independent_unit
  near o := by simpa using repr_boxRep_mem ω (E o)

variable {ω}

section

omit [Fintype δ]

/-- An independent short summand only widens the margin. -/
theorem FillsBox.add (h : FillsBox ω q B V) (indep : Independent V T) (short : CoordLE ω T B') :
    FillsBox ω q (B' + B) (V + T) where
  toUniformMod := ((h.of_independent indep).add .rfl).unconditional
  near o i := by simpa using by grind [h.near o i, short o i]

theorem FillsBox.mono (h : FillsBox ω q B V) (le : B ≤ B') : FillsBox ω q B' V :=
  { h with near o i := by grind [h.near o i] }

theorem FillsBox.coordLE (h : FillsBox ω q B V) : CoordLE ω V (q + B) :=
  fun o i => by grind [h.near o i]

end

open Finset in
open scoped BigOperators in
/-- Let `s` be a function on a finite set with values in `[-B, q + B)`, where `B ≤ q`, that takes
each class modulo `q` equally often. Then its quotient by `q` has mean absolute value at most
`2 B / q`. -/
theorem expect_abs_ediv_le [NeZero q] [Fintype α] [Nonempty α] {s : α → ℤ}
    (balanced : IsBalanced fun w => (s w : ZMod q)) (near : ∀ w, s w ∈ Set.Ico (-B : ℤ) (q + B))
    (le : B ≤ q) : 𝔼 w, |((s w / q : ℤ) : ℝ)| ≤ 2 * B / q := by
  -- The quotient is `0` or `± 1`, and `0` unless the class of `s` is that of a number in `[-B, B)`.
  let edge : Finset (ZMod q) := (Ico (-B : ℤ) B).image Int.cast
  have values (w) : |s w / q| ≤ if (s w : ZMod q) ∈ edge then 1 else 0 := by
    have pos : (0 : ℤ) < q := mod_cast NeZero.pos _
    have lower : s w ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge := mem_image_of_mem _
    have upper : s w - q ∈ Ico (-B : ℤ) B → (s w : ZMod q) ∈ edge :=
      fun mem => mem_image.2 ⟨_, mem, by simp⟩
    rw [abs_le, Int.le_ediv_iff_mul_le pos, Int.ediv_le_iff_le_mul pos]
    grind [near w]
  calc _ ≤ univ.prob (· ∈ edge) := by
        rw [← balanced.prob_comp, prob_eq_expect]
        exact expect_le_expect fun w _ => mod_cast values w
    _ = #edge / q := by simp [prob]
    _ ≤ 2 * B / q := by
        grw [card_image_le, show #(Ico (-B : ℤ) B) = 2 * B by grind [Int.card_Ico], Nat.cast_mul]
        rfl

open Real in
open scoped BigOperators in
/-- **A variable that fills a box rarely leaves it.** Let `V` fill the box of side `q` with a margin
`B ≤ q / K ^ 4`, where `K ≥ 1`. Then the square root of the entropy of the difference between `V`
and the representative of its class is at most `2 √d / K`, where `d` is the rank of the lattice. The
fourth power comes from two square roots: a coordinate of the difference is nonzero with probability
at most `2 / K ^ 4`, and so has entropy at most `4 / K ^ 2`. -/
theorem FillsBox.sqrt_entropy_sub_boxRep_le [NeZero q] (h : FillsBox ω q B V) {K : ℝ} (hK : 1 ≤ K)
    (le : K ^ 4 * B ≤ q) :
    √(entropy (V - boxRep ω ∘ coordMod ω q ∘ V)) ≤ 2 * √(Fintype.card δ) / K := by
  -- Write `V` as a function of a pattern. The difference is `q` times the quotient by `q`, whose
  -- coordinates `c` are small on average.
  obtain ⟨I, v, rfl⟩ := h.dependsOnFinite.exists_eq_comp_pattern
  let c (w i) : ℤ := ω.repr (v w) i / q
  have B_le : B ≤ q := mod_cast (le_mul_of_one_le_left B.cast_nonneg (one_le_pow₀ hK)).trans le
  have rare (i) : 𝔼 w, |(c w i : ℝ)| ≤ 2 / K ^ 4 := by
    have balanced : IsBalanced fun w => (ω.repr (v w) i : ZMod q) :=
      (uniform_pattern I).isBalanced_of_comp (h.uniform.apply i)
    grw [expect_abs_ediv_le balanced ((pattern_surjective I).forall.2 (h.near · i)) B_le]
    rw [div_le_div_iff₀ (mod_cast NeZero.pos q) (by positivity)]
    linarith
  -- By Gibbs' inequality each coordinate has entropy at most `2 / K ^ 2 + K ^ 2 (2 / K ^ 4)`.
  refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
  calc _ = entropy ((q • boxDiv ω q ∘ v) ∘ pattern I) :=
        congrArg _ (sub_eq_of_eq_add' (boxRep_add_smul_boxDiv_comp ..).symm)
    _ = Finset.univ.entropy (q • boxDiv ω q ∘ v) := (uniform_pattern I).entropy_comp _
    _ ≤ Finset.univ.entropy c :=
        Finset.entropy_le_of_factorsThrough fun _ _ => congrArg (q • ω.equivFun.symm ·)
    _ ≤ Fintype.card δ * (log (1 + 2 / K ^ 2) + K ^ 2 * (2 / K ^ 4)) :=
        entropy_le_of_expect_abs_le (by positivity) rare
    _ ≤ _ := by
        grw [log_le_sub_one_of_pos (by positivity), div_pow, mul_pow, sq_sqrt (by positivity)]
        exact le_of_eq (by field)

end Norm

end LatticeBox
