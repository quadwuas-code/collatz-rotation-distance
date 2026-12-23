import Lib.AsymptoticSpectrum.Tensor.Classes
import New.Seed.Uncrossing.Grid

/-!
# Networks of parties and chords

This file defines the input of the patch lemma of step 1 (Seed), which redraws such an input as a
sum of counts on small plane graphs (`PatchLemma`). Take a multigraph that need not be planar. Its
vertices `v : V` are called *parties* and its edges *chords*. Each chord carries a bit, and each
party has a test that reads its input `x v` and the bits on its chords. A *network* (`IsNetwork`) is
the tensor whose entry `T x` counts the ways to put bits on the chords that pass all tests. For
example, let two parties be joined by `n` chords, and let each accept if the bits spell its input;
then `T` is the identity matrix on strings of `n` bits.

The reason for this class: networks are the tensors that 0–1 matrices at the parties make of
`wires m`, the product of one 2×2 identity matrix along each chord (`mem_images_wires_iff`), and
the duality for functionals (`New.Seed.Tensor`) speaks of just these images. Main results: a part of
a network among a few parties may be exchanged for another (`IsNetwork.exists_exchange`), which is
how a crossing is removed; and a network on `P` parties with at most `n` chords at each, read as a
function of `q ≥ 1` data of at least `n` bits, is a planar count on a grid
(`IsSmallNetwork.isPlanarCount`). `NonCrossing`, `ThinCycles`, `PatchLemma` and
`VertexReduction.PatchNetwork` use the file.
-/

open Finset Classical Tensor TensorClass
open Fintype (card)

namespace PlaneNet

open Circuit (IsCheckedOnPairs)

variable {K V V' D E X X' S : Type} [CommRing K] {w : ℕ} {m m' : Multiset (Sym2 V)}

/-! ### Multigraphs -/

/-- The image of a multigraph, given as a multiset of unordered pairs, under a map `f` of the
parties: `f` is applied to both ends of every chord. -/
abbrev mapEnds (f : V → V') : Multiset (Sym2 V) →+ Multiset (Sym2 V') :=
  Multiset.mapAddMonoidHom (.map f)

variable [DecidableEq V] {ends : E → Sym2 V}

/-- The ends of a chord of `m`. Parallel chords are different elements of the type `m`. -/
def endsOf (m : Multiset (Sym2 V)) (e : m) : Sym2 V := e

theorem sum_endsOf (m : Multiset (Sym2 V)) : ∑ e, {endsOf m e} = m :=
  (congrArg Multiset.sum (m.map_univ ({·}))).trans m.sum_map_singleton

/-- The chords of `m` number those of its image under a map of the parties. -/
theorem sum_map_endsOf (f : V → V') (m : Multiset (Sym2 V)) :
    ∑ e, {(endsOf m e).map f} = mapEnds f m := by
  simpa using congr(mapEnds f $(sum_endsOf m))

/-- The number of chords of a multigraph that end at `v`; a loop counts once. -/
def degree (v : V) : Multiset (Sym2 V) →+ ℕ := Multiset.countPAddMonoidHom (v ∈ ·)

@[simp] theorem degree_singleton (v : V) (e) : degree v {e} = if v ∈ e then 1 else 0 := by
  simp [degree, ← Multiset.cons_zero, Multiset.countP_cons]

/-- What the party `v` sees of bits `z` on the chords `e`, which have the ends `ends e`: the bits on
its own chords are kept and the others are put to `false`. -/
def bitsAt (ends : E → Sym2 V) (v : V) (z : E → Bool) (e : E) : Bool := v ∈ ends e && z e

/-- The views `see v z` of the parties `v` *code* their bits: two choices `z` of bits on the chords
look the same to a party if and only if they agree on its chords. The bits themselves (`bitsAt`) are
an example, and numbers below `2 ^ w` serve at a party with `w` chords (`exists_state`). -/
abbrev CodesBits (ends : E → Sym2 V) (see : V → (E → Bool) → S) : Prop :=
  ∀ v z z', see v z = see v z' ↔ ∀ e, v ∈ ends e → z e = z' e

theorem codesBits_bitsAt : CodesBits ends (bitsAt ends) := by
  simp only [CodesBits, funext_iff, bitsAt]
  grind

omit [DecidableEq V] in
/-- The codes at all parties tell the bits, as each chord is seen by its first end. -/
theorem CodesBits.injective {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    Function.Injective fun z v => see v z :=
  fun _ _ eq => funext fun e => (codes ..).1 (congrFun eq _) e (Sym2.out_fst_mem _)

omit [DecidableEq V] in
/-- **Gluing.** Codes of the bits at the parties are checked on pairs: give each party a view; if
the views of any two parties come from one choice of bits, then all views come from one choice. -/
theorem CodesBits.isCheckedOnPairs {see : V → (E → Bool) → S} (codes : CodesBits ends see) :
    IsCheckedOnPairs see := by
  -- The view at `v` is that of some bits `z v`. Take each bit from the first end of its chord; the
  -- other end sees the same bit.
  intro view pairs
  choose z (own : ∀ v, view v = see v (z v)) _ using fun v => pairs v v
  simp only [own, codes] at pairs ⊢
  refine ⟨fun e => z (ends e).out.1 e, fun v e mem => ?_⟩
  obtain ⟨y, first, other⟩ := pairs (ends e).out.1 v
  exact (other e mem).trans (first e (Sym2.out_fst_mem _)).symm

/-- The bits at a party of degree at most `w` can be coded by a *state* in any set with `2 ^ w` or
more elements: two choices of bits give the same state if and only if they agree on its chords. -/
theorem exists_state [Fintype S] (hS : 2 ^ w ≤ card S) {v : V} (few : degree v m ≤ w) :
    ∃ state : (m → Bool) → S, ∀ z z', state z = state z' ↔ ∀ e, v ∈ endsOf m e → z e = z' e := by
  -- There are at most `2 ^ w` choices of bits on the chords at `v`.
  obtain ⟨code⟩ : Nonempty (({e // v ∈ endsOf m e} → Bool) ↪ S) :=
    Function.Embedding.nonempty_of_card_le <| by
      grw [← hS, ← few, ← congrArg (degree v) (sum_endsOf m)]
      simp [Fintype.card_subtype]
  exact ⟨fun z => code (z ·), by simp [funext_iff]⟩

/-! ### Networks -/

variable [Fintype V] [Fintype E] {Z : Type} [Fintype Z] {see : V → Z → S} {T : (V → X) → ℤ}

/-- The number of samples `z` such that each party `v` accepts its input `x v` together with
`see v z`, its view of the sample. In a network the samples are the choices of bits on the chords,
and a party sees the bits on its own chords (`bitsAt`) or a code of them. -/
noncomputable def acceptedCount (see : V → Z → S) (test : V → X → S → Prop) (x : V → X) : ℤ :=
  #{z | ∀ v, test v (x v) (see v z)}

variable (m T) in
/-- The tensor `T`, with one index in `X` for each party, is a network on the multigraph `m`: for
some tests at the parties, `T x` is the number of ways to put bits on the chords that all of them
accept. For example, `n` chords between two parties can test that two strings of `n` bits are
equal. -/
def IsNetwork : Prop := ∃ test, acceptedCount (bitsAt (endsOf m)) test = T

/-- An entry of a network is at most the number of all ways to put bits on the chords. -/
theorem IsNetwork.abs_le (h : IsNetwork m T) (x) : |T x| ≤ 2 ^ m.card := by
  obtain ⟨test, rfl⟩ := h
  simpa [acceptedCount] using mod_cast (card_le_univ _).trans_eq (by simp)

/-- Each party may apply a function to its input first. -/
theorem IsNetwork.comp (h : IsNetwork m T) (f : V → X' → X) :
    IsNetwork m fun x => T fun v => f v (x v) := by
  obtain ⟨test, rfl⟩ := h
  exact ⟨fun v a => test v (f v a), rfl⟩

/-- Tests of the inputs alone form a network on any multigraph. -/
theorem isNetwork_ite (p : V → X → Prop) :
    IsNetwork m fun x => if ∀ v, p v (x v) then 1 else 0 := by
  -- Each party also checks that its bits are `false`, so at most one choice of bits passes.
  refine ⟨fun v a y => p v a ∧ y = bitsAt (endsOf m) v ⊥, funext fun x => ?_⟩
  have only_false (z) : (∀ v, bitsAt (endsOf m) v z = bitsAt (endsOf m) v ⊥) ↔ z = ⊥ :=
    funext_iff.symm.trans codesBits_bitsAt.injective.eq_iff
  -- The choice `⊥` passes if all inputs do, and none passes otherwise.
  split_ifs with accepted <;> simp [acceptedCount, forall_and, only_false, filter_eq', accepted]

/-! ### Networks as images of wires

In `Lib.AsymptoticSpectrum.Tensor` a tensor is given by a finite set of *samples* with weights and,
for each party, a partition of the samples (`Partitions`), which says what the party *knows* of a
sample. The parts at `v` are the values of the index at `v`, and an entry is the total weight of an
intersection of parts. For a *wire* from `u` to `v` the samples are the two bits, of weight `1`; the
parts at `u` and `v` are `{false}` and `{true}`, and the other parties have one part. The entry at
`{b}`, `{b'}` is `1` if `b = b'` and `0` otherwise: the 2×2 identity matrix. `classOf κ μ` is the
tensor with the partitions `κ` and the weights `μ` in the monoid `TensorClass`, where the Kronecker
product is written as a sum. -/

/-- The partitions given by what each party sees of a sample: at `v`, two samples `s, t` lie in the
same part if `view v s = view v t`. -/
abbrev knowing {Y : V → Type} (view : ∀ v, S → Y v) : Partitions V S := fun v => .ker (view v)

variable (K) in
/-- The tensor of a multigraph: the Kronecker product, written as a sum, of one 2×2 identity matrix
(`wire`) for each chord, with its two indices at the ends. -/
noncomputable def wires : Multiset (Sym2 V) →+ TensorClass K V :=
  Multiset.sumAddMonoidHom.comp
    (Multiset.mapAddMonoidHom (Sym2.lift ⟨(wire K · ·), wire_comm⟩))

omit [DecidableEq V] [Fintype V] in
@[simp] theorem wires_singleton (u v : V) : wires K {s(u, v)} = wire K u v := by simp [wires]

omit [DecidableEq V] in
/-- Let `ends` number the chords of `m`, and let `see v z` tell exactly the bits that the choice
`z` puts on the chords at `v` (`CodesBits`). Then the product of one 2×2 identity matrix along each
chord (`wires`) is the tensor (`classOf`) whose index at `v` is a value of `see v` (`knowing`) and
whose entry counts, with the weight `1` each, the `z` that give these values at all parties. -/
theorem CodesBits.wires_eq [DecidableEq E] {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : wires K m = classOf (knowing see) 1 := by
  -- The ends of a chord know its bit, and the other parties know nothing of it.
  let bit (e : Sym2 V) : Partitions V Bool := .push ⊥ ((↑) : {v // v ∈ e} → V)
  have chord : ∀ e, wires K {e} = classOf (bit e) 1 := Sym2.ind fun u v =>
    (wires_singleton u v).trans (classOf_congr (.refl _) (by simp) (by simp [bit]))
  have knows (e v b b') : bit e v b b' ↔ (v ∈ e → b = b') := Partitions.push_val_apply
  -- So in the product a party knows the bits on its chords.
  have all : knowing see = .pi fun e => bit (ends e) :=
    Partitions.ext (by simp only [Setoid.ker_def, codes, Partitions.pi_apply, knows, implies_true])
  calc wires K m = ∑ e, classOf (bit (ends e)) 1 := by simp [← hm, chord]
    _ = classOf (knowing see) 1 := by simp [← classOf_pi, all, Pi.one_def]

/-- **Passing a bit round a ring.** Join the party `c i` to `c (i + 1)` by a chord, for `i` modulo
`n + 1`, so the last to the first. Take the unit tensor `e₀ ⊗ ⋯ ⊗ e₀ + e₁ ⊗ ⋯ ⊗ e₁` (`ghz Bool`)
with its index `i` at the party `c i` (`push c`). It is simulated (`≤`) by the tensor of the chords:
whatever arises from it by merging parties and 0–1 matrices at them also arises from `wires`. -/
theorem push_ghz_le_wires {n : ℕ} (c : Fin (n + 1) → V) :
    push c (ghz Bool) ≤ wires K (∑ i, {s(c i, c (i + 1))}) := by
  -- Keep the samples with the same bit on all chords. The party `c i` sees it on the chord `i`.
  rw [codesBits_bitsAt.wires_eq rfl]
  refine IsSimulatedBy.of_injective (h := fun b _ => b) Function.const_injective (by simp)
    (fun z _ near => ?onto) fun _ b _ b' _ same => ?known
  case known =>
    exact Partitions.push_apply.2 fun i eq => (codesBits_bitsAt ..).1 same i (by simp [eq])
  -- The party `c (i + 1)` checks that the chords `i` and `i + 1` have the same bit.
  have next (i : Fin n) : z i.castSucc = z i.succ := by
    obtain ⟨_, ⟨b, -, rfl⟩, seen⟩ := near (c i.succ)
    calc z i.castSucc = b := (codesBits_bitsAt ..).1 seen _ (by simp)
      _ = z i.succ := ((codesBits_bitsAt ..).1 seen _ (by simp)).symm
  exact ⟨z 0, funext (Fin.induction rfl fun i same => same.trans (next i))⟩

omit [DecidableEq V] in
/-- **Images are counts.** Take the tensor with samples `z` of weight `1` in a commutative ring `K`,
of which the party `v` knows `see v z`. An array `R` with indices `a` arises from it by a 0–1 matrix
`P v` at each party, with the row `row v a`, if and only if `R a` is the number of samples that pass
some tests, mapped to `K`. Both say that `R a = ∑ z, ∏ v, P v (row v a) (see v z)`. -/
theorem mem_images_iff_exists_test {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (classOf (knowing see) 1).images (knowing row) ↔
      ∃ test, (fun a => ↑(acceptedCount see test (row · a))) = R := by
  -- An image counts the samples in a box (`IsBox`, one 0–1 matrix for each party) of pairs (index,
  -- sample), and the boxes are the sets cut out by tests.
  have boxes (B) : ((knowing row).prod (knowing see)).IsBox B ↔
      ∃ test : V → X → S → Prop, {p | ∀ v, test v (row v p.1) (see v p.2)} = B := by
    constructor
    · exact fun box => ⟨fun v a s => ∃ p ∈ B, a = row v p.1 ∧ s = see v p.2,
        Set.Subset.antisymm box fun p mem _ => ⟨p, mem, rfl, rfl⟩⟩
    · rintro ⟨test, rfl⟩ p near v
      obtain ⟨p', accepted, input, view⟩ := near v
      convert accepted v using 1
  have count (test : V → X → S → Prop) :
      fibreSum {p : A × Z | ∀ v, test v (row v p.1) (see v p.2)} (1 : Z → K) =
        fun a => ↑(acceptedCount see test (row · a)) := by
    simp [funext_iff, acceptedCount]
  simp [images_classOf, Tensor.images, boxes, count]

/-- **Networks are images of wires.** The images of the tensor of `m` over a commutative ring are
the networks on `m`, mapped to that ring. They are indexed by a set `A`, and `row v a` is the input
of the party `v` for the index `a`. -/
theorem mem_images_wires_iff {A : Type} {row : V → A → X} {R : A → K} :
    R ∈ (wires K m).images (knowing row) ↔
      ∃ T, IsNetwork m T ∧ (fun a => ↑(T (row · a))) = R := by
  simp [codesBits_bitsAt.wires_eq (sum_endsOf m), mem_images_iff_exists_test, IsNetwork]

/-- Over the integers the networks are the images indexed by the families of inputs. -/
theorem isNetwork_iff_mem_images :
    IsNetwork m T ↔ T ∈ (wires ℤ m).images (knowing Function.eval) := by
  simp [mem_images_wires_iff]

/-- **Networks as counts.** Only the tensor of `m` matters: the chords may be numbered in any way,
and the parties may see codes in place of bits. -/
theorem isNetwork_iff {see : V → (E → Bool) → S} (codes : CodesBits ends see)
    (hm : ∑ e, {ends e} = m) : IsNetwork m T ↔ ∃ test, acceptedCount see test = T := by
  simp [isNetwork_iff_mem_images, codes.wires_eq hm, mem_images_iff_exists_test]

/-- **Counts below wires are networks.** Let the tensor with the samples `z`, of weight `1`, of
which the party `v` knows `see v z`, lie below the tensor of `m`. Then the number of samples that
pass a test at each party is a network on `m`. -/
theorem isNetwork_acceptedCount (le : classOf (knowing see) 1 ≤ wires ℤ m) (test) :
    IsNetwork m (acceptedCount see test : (V → X) → ℤ) := by
  -- The order compares images after any merging of parties; here none are merged.
  let τ : Partitions V (V → X) := knowing Function.eval
  have subset : (classOf (knowing see) 1).images τ ⊆ (wires ℤ m).images τ := by simpa using le id τ
  exact isNetwork_iff_mem_images.2 (subset (mem_images_iff_exists_test.2 ⟨test, rfl⟩))

/-! ### Exchanging a part of a network -/

/-- **Bits as inputs.** Let `see v z` code the bits at the party `v` of the choice `z` of bits on
`m'`. The networks on `m + m'` are the sums, over `z`, of the networks on `m` in which each party
reads its code besides its input. -/
theorem isNetwork_add_iff {see : V → _ → S} (codes : CodesBits (endsOf m') see) :
    IsNetwork (m + m') T ↔ ∃ U, IsNetwork m U ∧
      (fun x => ∑ z, U fun v => (x v, see v z)) = T := by
  -- The images of a Kronecker product are the sums over `z` of the images of the first factor on
  -- pairs `(x, z)` (`images_add`). Of such a pair the party `v` knows `x v` and `see v z`.
  have pairs : (knowing Function.eval).prod (knowing see) =
      knowing fun v (p : (V → X) × _) => (p.1 v, see v p.2) :=
    Partitions.ext (by simp [Setoid.ker_def])
  rw [isNetwork_iff_mem_images, map_add, codes.wires_eq (sum_endsOf m'), images_add, pairs]
  simp [mem_images_wires_iff]

variable [Fintype V'] [DecidableEq V'] {c : V' → V} {m₀ : Multiset (Sym2 V')}

/-- **Parties without chords** only test their inputs. Place the parties `i` of a multigraph `m₀`
at different parties `c i` of `V`. The networks on the result are the products of a test at each of
the other parties and a network on `m₀`. -/
theorem isNetwork_mapEnds_iff (hc : c.Injective) : IsNetwork (mapEnds c m₀) T ↔
    ∃ (outer : V → X → Prop) (U : _), IsNetwork m₀ U ∧
      (fun x => if ∀ v ∉ Set.range c, outer v (x v) then U (x ∘ c) else 0) = T := by
  -- The party `c i` sees the bits of `i`, and the other parties see none.
  let ends (e) := (endsOf m₀ e).map c
  have inside (i z) : bitsAt ends (c i) z = bitsAt (endsOf m₀) i z := by
    simp [funext_iff, bitsAt, ends, hc.eq_iff]
  have outside (v) (hv : v ∉ Set.range c) (z) : bitsAt ends v z = ⊥ := by
    simp_all [funext_iff, bitsAt, ends]
  have factor (test : V → X → _ → Prop) : acceptedCount (bitsAt ends) test = fun x =>
      if ∀ v ∉ Set.range c, test v (x v) ⊥ then
        acceptedCount (bitsAt (endsOf m₀)) (test ∘ c) (x ∘ c) else 0 := by
    ext x
    split_ifs with accepted
    · exact congrArg Nat.cast (congrArg card (filter_congr fun z _ => by grind))
    · simpa [acceptedCount] using by grind
  rw [isNetwork_iff (ends := ends) codesBits_bitsAt (sum_map_endsOf c m₀)]
  constructor
  · rintro ⟨test, rfl⟩
    exact ⟨(test · · ⊥), _, ⟨_, rfl⟩, (factor test).symm⟩
  · rintro ⟨outer, _, ⟨inner, rfl⟩, rfl⟩
    refine ⟨Function.extend c inner fun v a _ => outer v a, ?_⟩
    simp +contextual [factor, Function.extend_comp hc, Function.extend_apply']

/-- **Exchanging a part.** A part `m₀` of a multigraph can be cut out, and any other part `m₁` on
the same parties plugged in. In `PatchLemma` these parties are the four corners of a square, `m₀`
lies on the two crossing diagonals and `m₁` on the sides.

Let `T` be a network on a multigraph that consists of `m₀`, placed at different parties `c i`, and
of a rest `m` with degrees at most `w`. Then `T = Φ U` for an additive map `Φ` and a network `U` on
`m₀` in which each party reads an input and a number below `2 ^ w`. Moreover `Φ` takes each network
on any `m₁` to a network on the multigraph with `m₁` in place of `m₀`. So a linear identity between
networks on the parties `i` passes to the whole. In the proof the party `i` reads the input of `c i`
and a code of the bits at `c i` on `m`, and `Φ Y x` is the sum, over the bits `z` on `m` that the
parties other than the `c i` accept, of `Y` at the pairs given by `x` and `z`. -/
theorem IsNetwork.exists_exchange (few : ∀ v, degree v m ≤ w) (hc : c.Injective)
    (h : IsNetwork (mapEnds c m₀ + m) T) :
    ∃ (Φ : ((V' → X × Fin (2 ^ w)) → ℤ) →+ (V → X) → ℤ) (U : _), IsNetwork m₀ U ∧ T = Φ U ∧
      ∀ m₁ Y, IsNetwork m₁ Y → IsNetwork (mapEnds c m₁ + m) (Φ Y) := by
  -- Move the states for the bits `z` on `m` into the input, and split off the tests of the other
  -- parties. Both steps can be undone for another network `Y`.
  choose state (coded : CodesBits (endsOf m) state) using
    fun v => exists_state (Fintype.card_fin _).ge (few v)
  obtain ⟨_, placed, rfl⟩ := (isNetwork_add_iff coded).1 h
  obtain ⟨outer, U, network, rfl⟩ := (isNetwork_mapEnds_iff hc).1 placed
  let Φ (Y : (V' → X × Fin (2 ^ w)) → ℤ) (x : V → X) := ∑ z,
    if ∀ v ∉ Set.range c, outer v (x v, state v z) then Y fun i => (x (c i), state (c i) z) else 0
  have additive (Y Y') : Φ (Y + Y') = Φ Y + Φ Y' := by
    simp [Φ, funext_iff, ite_add_zero, sum_add_distrib]
  exact ⟨.mk' Φ additive, U, network, rfl, fun m₁ Y other => (isNetwork_add_iff coded).2
    ⟨_, (isNetwork_mapEnds_iff hc).2 ⟨outer, Y, other, rfl⟩, rfl⟩⟩

/-! ### Networks with legs -/

/-- The inputs of the parties `0, …, P - 1` that `q` data `x` give: the party `v` gets `x v` if
`v < q`, and `none` otherwise. These are the data on the legs (open edges) of the planar
contractions with which the network is compared. -/
abbrev legInputs (P : ℕ) {q : ℕ} (x : Fin q → D) (v : Fin P) : Option D := (List.ofFn x)[v.1]?

/-- `F` is a network of bounded size, read as a function of `q` data: there are `P` parties, where
`1 ≤ q ≤ P`, and at most `n` chords end at each. The first `q` parties read one datum each and the
others read none (`legInputs`). This is the input of the patch lemma, where `P` is fixed, `n`
is large and data have at least `n` bits, so that one datum holds the bits at a party. -/
def IsSmallNetwork (P n q : ℕ) (F : (Fin q → D) → ℤ) : Prop :=
  q ∈ Set.Ioc 0 P ∧ ∃ m, (∀ v, degree v m ≤ n) ∧ ∃ T, IsNetwork m T ∧ F = T ∘ legInputs P

/-- **Networks on a grid.** Take a network (`IsSmallNetwork`) on a multigraph with `P` vertices
(parties) and at most `n` edges (chords) at each, as a function of `q ≥ 1` data from a set with at
least `2 ^ n` elements. It is a planar count (`IsPlanarCount`) with `(2 P + 1) ^ 2` vertices: there
is one variable for each datum and one for the bits at each party, at most `2 P` in all. -/
theorem IsSmallNetwork.isPlanarCount [Fintype D] {P n q : ℕ}
    {F : (Fin q → D) → ℤ} (h : IsSmallNetwork P n q F) (hD : 2 ^ n ≤ card D) :
    IsPlanarCount ((2 * P + 1) ^ 2) q F := by
  -- The hidden variables are the parties, which hold codes `var v z` of their bits.
  obtain ⟨⟨hq, q_le⟩, m, few, _, network, rfl⟩ := h
  choose var (codes : CodesBits (endsOf m) var) using fun v => exists_state hD (few v)
  obtain ⟨test, rfl⟩ := (isNetwork_iff codes (sum_endsOf m)).1 network
  -- The test of the party `v` reads its bits and its leg, if it has one.
  let test' (i : Fin q) (v : Fin P) (a d : D) :=
    if leg : v < q then i = ⟨v, leg⟩ → test v a d else test v none d
  have passes (x z v) : test v (legInputs P x v) (var v z) ↔ ∀ i, test' i v (x i) (var v z) := by
    have := Fin.pos_iff_nonempty.1 hq
    by_cases leg : v < q <;> simp [test', leg]
  simp only [acceptedCount, Function.comp_def, passes, forall_comm (α := Fin P)]
  convert (isPlanarCount_of_pairs hq codes.injective codes.isCheckedOnPairs test').mono ?_
  grw [Fintype.card_fin, q_le, two_mul]

end PlaneNet

