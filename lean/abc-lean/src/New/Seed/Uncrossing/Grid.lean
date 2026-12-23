import New.Seed.Uncrossing.PlanarContraction
import Lib.Circuit.Compile

/-!
# Grids

In step 1 (Seed) this file is the crude way to draw a count in the plane, before its vertices are
reduced: a count that is checked on pairs of variables is a sum on a plane graph of quadratic size.
Fix a finite set `D` of data. A *planar count* (`IsPlanarCount n q`) is a contraction of tensors
with entries `0` and `1` on a plane graph with `q` *legs* (open edges) and at most `n` vertices of
degree at most four.

Main result (`isPlanarCount_of_pairs`): let `w` hidden variables determine a state, such that values
are those of a state if any two of them are (`IsCheckedOnPairs` in `Lib.Circuit.Code`). Take `q ≥ 1`
inputs and a test for each input and each variable. Then the number of states that pass is a planar
count with `(q + w + 1) ^ 2` vertices. Idea: each datum runs along a *strand* (a path that carries
it), a new strand meets all earlier ones (`IsPlanarCountOn.insert_strand`), and the vertex where two
meet tests the pair (`IsPlanarCountOn.forall_pairs`). A hidden strand ends in one more vertex
instead of a leg, and `(q + w) ^ 2 + w ≤ (q + w + 1) ^ 2`. This is the known removal of crossings by
crossover gadgets (compare Lichtenstein, Planar formulae and their uses, 1982); with data as edge
values a crossover is a single vertex. The result serves networks (`Network`) and, by Tseitin's
encoding, circuits (`isPlanarCount_of_hasCircuitOfLevel`, used in `Diagonalization.NodeSurface`).
-/

open Finset Classical
open Fintype (card)

namespace PlaneNet

open Circuit

variable {D : Type} [Fintype D] {n q : ℕ} {F : List D → ℤ}

/-- `IsPlanarCount n q F`: the function `F` of `q` data in `D` is a planar contraction
(`IsPlanarContraction`) with at most `n` vertices and entries `0` and `1`. So it counts the
ways to put data on the inner edges that pass a test at each vertex. An example is the number of
proper edge colourings of a connected plane graph of degree at most four with given colours on the
legs. -/
abbrev IsPlanarCount := IsPlanarContraction (D := D) {0, 1}

/-- Summing a planar count over its last `p` data costs `p` more vertices: each of these legs
ends in a vertex of degree one that accepts every datum. -/
theorem IsPlanarCount.sum_append {p : ℕ} (h : IsPlanarCount n (q + p) (F ∘ .ofFn)) :
    IsPlanarCount (n + p) q ((fun x => ∑ s : Fin p → D, F (x ++ .ofFn s)) ∘ .ofFn) := by
  induction p generalizing q with
  | zero => simpa using h
  | succ p ih =>
    -- Sum over the last `p` data, and end one more leg in a vertex that accepts every datum.
    rw [show q + (p + 1) = q + 1 + p by omega] at h
    refine (ih h).step (j' := 0) (k := 0) (T := fun _ _ => 1) (by omega) (by simp) ?_
    simp +contextual [← (Fin.consEquiv fun _ => D).sum_comp, Fintype.sum_prod_type]

/-! ### Grids -/

variable {ι : Type} {X L Z us : List ι} {Φ : (ι → D) → ℤ} {u v : ι}

variable (n us Φ) in
/-- A planar count whose legs have names: the legs carry, in their order, the values `η u` of the
variables `u` in the list `us`, and the count, with at most `n` vertices, is `Φ η`. For example, one
vertex on the legs `[u, v]` tests whether `η u = η v`. -/
def IsPlanarCountOn : Prop :=
  ∃ F : List D → ℤ, IsPlanarCount n us.length (F ∘ .ofFn) ∧ ∀ η, Φ η = F (us.map η)

namespace IsPlanarCountOn

/-- A new vertex can test two variables `u`, `v` on neighbouring legs. Either the strand of `u` (a
path that carries its value) starts on that of `v`, or the two strands cross. With the legs on top:
```
  u   v       u   v
   \ /         \ /
    o           X
    |          / \
    v         v   u
```
So if the legs `L` below are `[v]` or `[v, u]`, one more vertex turns them into `[u, v]` and puts
the count to zero unless `p` holds for the values of `u` and `v`. -/
theorem test_pair (h : IsPlanarCountOn n (X ++ L ++ Z) Φ) (hL : L = [v] ∨ L = [v, u])
    (p : D → D → Prop) :
    IsPlanarCountOn (n + 1) (X ++ [u, v] ++ Z) fun η => if p (η u) (η v) then Φ η else 0 := by
  -- Join a vertex with the table `T` to the legs `L`: it tests the data `m` on the new legs and
  -- passes them on in reverse order. The new count is `G`.
  obtain ⟨F, count, value⟩ := h
  let T (m l : List D) : ℤ := if l = m.reverse.take L.length ∧ m.Pairwise p then 1 else 0
  let i := X.length
  let G (s : List D) := ∑ l : Fin L.length → D,
    T ((s.drop i).take 2) (.ofFn l) * F (s.take i ++ .ofFn l ++ (s.drop i).drop 2)
  have cut {x m z : List D} (hx : x.length = i) (hm : m.length = 2) :
      G (x ++ m ++ z) = ∑ l : Fin L.length → D, T m (.ofFn l) * F (x ++ .ofFn l ++ z) := by
    simp [G, ← hx, ← hm, -List.drop_drop]
  refine ⟨G, ?_, fun η => ?_⟩
  · -- By `cut`, this is the sum of `IsPlanarContraction.step`. The vertex has degree at most four.
    rw [List.length_append, List.length_append] at count ⊢
    exact count.step (T := T) (by grind) (fun _ _ => by unfold T; split_ifs <;> simp)
      fun _ _ _ hx hm _ => cut hx hm
  · -- The data on the new legs in reverse order begin with the values on `L`; only these pass.
    have passes (l : Fin L.length → D) : T [η u, η v] (.ofFn l) =
        if l = η ∘ L.get ∧ p (η u) (η v) then 1 else 0 := by
      obtain rfl | rfl := hL <;> simp [T, funext_iff, Fin.forall_fin_succ]
    have old : .ofFn (η ∘ L.get) = L.map η := by rw [← List.map_ofFn, List.ofFn_get]
    rw [List.map_append, List.map_append, cut (by simp [i]) rfl]
    simp [passes, ite_and, old, value]

/-- A strand for a further variable `u` starts on the last of the strands `Z` and runs to the left
across the others. It tests `r v` where it meets `v`. For `X = [a]` and `Z = [b, c]`:
```
     a    u    b    c
     │    └────X────o
     │         │    │
  [         Φ         ]
```
-/
theorem insert_strand (h : IsPlanarCountOn n (X ++ Z) Φ) (ne : Z ≠ []) (u : ι)
    (r : ι → D → D → Prop) : IsPlanarCountOn (n + Z.length) (X ++ u :: Z)
      fun η => if ∀ v ∈ Z, r v (η u) (η v) then Φ η else 0 := by
  induction Z, ne using List.recNeNil generalizing X with
  | singleton v =>
    -- The new strand starts on the last one.
    simpa using test_pair (u := u) (Z := []) (by simpa using h) (.inl rfl) (r v)
  | cons v Z _ ih =>
    -- It has come as far as the right of `v`, and crosses it.
    have near := ih (X := X ++ [v]) (by simpa)
    rw [show X ++ [v] ++ u :: Z = X ++ [v, u] ++ Z by simp] at near
    simpa [← ite_and] using! near.test_pair (.inr rfl) (r v)

/-- **A grid.** Take `m ≥ 1` variables and a constraint `r u v` on the values of each pair of them.
The indicator that all constraints hold is a planar count with at most `m ^ 2` vertices: there is a
strand for each variable, and any two of them meet once. -/
theorem forall_pairs (ne : us ≠ []) (r : ι → ι → D → D → Prop) : IsPlanarCountOn (us.length ^ 2) us
    fun η => if ∀ u ∈ us, ∀ v ∈ us, r u v (η u) (η v) then 1 else 0 := by
  induction us, ne using List.recNeNil with
  | singleton u =>
    -- One vertex tests a single variable.
    exact ⟨fun s => if ∀ a ∈ s, r u u a a then 1 else 0, .single (by simp) (by grind), by simp⟩
  | cons u us ne grid =>
    -- The strand of `u` meets the others, with the tests in which `u` takes part. Each meeting
    -- also tests `u` with itself, and there is at least one (`ne`).
    obtain ⟨F, count, value⟩ :=
      insert_strand (X := []) grid ne u fun v a b => r u u a a ∧ r u v a b ∧ r v u b a
    exact ⟨F, count.mono (by simp; lia), by grind [List.head_mem ne]⟩

end IsPlanarCountOn

/-- **Counts checked on pairs are planar.** Take `q ≥ 1` inputs `x i` and hidden variables indexed
by `W`, all with values in `D`. Each hidden variable `w` is a function `var w` of a state. Together
they tell the states apart, and values belong to a state if any two of them do (`IsCheckedOnPairs`).
Then the number of states that pass a test for each input and each hidden variable is a planar count
(`IsPlanarCount`) with `(q + card W + 1) ^ 2` vertices: at most `(q + card W) ^ 2` test the pairs,
and one more for each hidden variable sums over its value. -/
theorem isPlanarCount_of_pairs {W Y : Type} [Fintype W] [Fintype Y] (hq : 0 < q) {var : W → Y → D}
    (injective : Function.Injective fun y w => var w y) (glue : IsCheckedOnPairs var)
    (test : Fin q → W → D → D → Prop) :
    IsPlanarCount ((q + card W + 1) ^ 2) q fun x => #{y | ∀ i w, test i w (x i) (var w y)} := by
  -- These states correspond to the values `s` of the hidden variables that pass the tests and of
  -- which any two occur together in a state.
  let r : Fin q ⊕ W → Fin q ⊕ W → D → D → Prop
    | .inl i, .inr w => test i w
    | .inr v, .inr w => fun a b => ∃ y, a = var v y ∧ b = var w y
    | _, .inl _ => ⊤
  have solutions (x : Fin q → D) : #{y | ∀ i w, test i w (x i) (var w y)} =
      #{s : W → D | ∀ u v, r u v (u.elim x s) (v.elim x s)} := by
    refine card_bij (fun y _ w => var w y) ?solves (fun _ _ _ _ eq => injective eq) ?onto <;>
      simp only [mem_filter_univ]
    case solves => simpa +contextual [r] using fun y _ _ _ => ⟨y, rfl, rfl⟩
    case onto =>
      intro s solves
      obtain ⟨y, values⟩ := glue s fun v w => solves (.inr v) (.inr w)
      obtain rfl : s = (var · y) := funext values
      exact ⟨y, fun i w => solves (.inl i) (.inr w), rfl⟩
  -- Give each variable a strand, the inputs first, and sum over the data on the last strands.
  let number := (Fintype.equivFin W).symm
  let us : List (Fin q ⊕ W) := .ofFn .inl ++ .ofFn (.inr ∘ number)
  obtain ⟨F, grid, tests⟩ := IsPlanarCountOn.forall_pairs (us := us) (by simp [us, hq.ne']) r
  rw [show us.length = q + card W by simp [us]] at grid
  convert grid.sum_append.mono (k := (q + card W + 1) ^ 2) (by lia) using 2 with x
  rw [solutions, natCast_card_filter]
  refine Fintype.sum_bijective _ number.bijective.comp_right _ _ fun s => ?_
  -- For each value `s` of the hidden variables, the grid tests the constraints on all pairs.
  have all (u) : u ∈ us := by cases u <;> simp [us, ← number.eq_symm_apply]
  have values : us.map (Sum.elim x s) = .ofFn x ++ .ofFn (s ∘ number) := by
    simp [us, Function.comp_def]
  simpa [values, all] using tests (Sum.elim x s)

/-- **Tseitin's encoding.** Let a circuit with at most `σ s` gates, each reading `ℓ + 8` bits
(`HasCircuitOfLevel`), find from a witness `ω` the `q ≥ 1` bits `shown ω` and decide a property
`p ω`. Then the number of `ω` with `p ω` that show given bits is a planar count (`IsPlanarCount`)
with at most `(q + w + 1) ^ 2` vertices. Here `w = size Ω + (q + 1) + σ s` bounds the number of
hidden variables: the `size Ω` bits of `ω`, the `q` shown bits, the verdict `p ω` and the gates.
Data are strings of `ℓ + 8` bits, so that one holds what a gate reads, and a bit `b` is written as
the constant string `fun _ => b`. -/
theorem isPlanarCount_of_hasCircuitOfLevel {Ω : Type} [HasCode Ω] {ℓ s : ℕ}
    {σ : GrowthScale} {shown : Ω → Bits q} {p : Ω → Prop} (hq : 0 < q)
    (h : HasCircuitOfLevel ℓ σ s fun ω => (shown ω, p ω)) :
    IsPlanarCount ((q + (size Ω + (q + 1) + σ s) + 1) ^ 2) q fun x : Fin q → Bits (ℓ + 8) =>
      #{ω | (fun i _ => shown ω i) = x ∧ p ω} := by
  -- The hidden variables are the bits of the witness and of the output, and the gates whose bits
  -- are computed.
  obtain ⟨G, few, finds⟩ := h
  let A := BitIndex (Ω × Bits q × Prop) ⊕ {w ∈ G | ∀ i, Computes G fun ω => w ω i}
  let var : A → Ω → Bits (ℓ + 8)
    | .inl b => fun ω _ => code (ω, shown ω, p ω) b
    | .inr w => w
  have count : card A ≤ size Ω + (q + 1) + σ s := by
    grw [Fintype.card_sum, Fintype.card_coe, card_filter_le, few]
    simp
  let bit (b) : A := .inl (.inl b)
  -- The leg `i` must agree with the shown bit `i`, and the verdict must be true.
  let output (b) : A := .inl (.inr b)
  let test (i w) (a d : Bits (ℓ + 8)) :=
    (w = output (.inl (i, ())) → d = a) ∧ (w = output (.inr ()) → d 0)
  have passes (x ω) : (fun i _ => shown ω i) = x ∧ p ω ↔ ∀ i w, test i w (x i) (var w ω) := by
    have := Fin.pos_iff_nonempty.1 hq
    simp only [test, forall_and, forall_eq, forall_const]
    exact and_congr funext_iff decide_eq_true_iff.symm
  simp only [passes]
  convert (isPlanarCount_of_pairs hq ?injective ?glue test).mono (by grw [count])
  case injective =>
    -- The bits of the witness are among the variables.
    exact fun ω ω' eq => code_injective (funext fun b => congr($eq (bit b) 0))
  case glue =>
    refine isCheckedOnPairs_of_computes (G := G) ?computed ?inputs ?gates
    case computed =>
      rintro ((b | b) | ⟨w, hw⟩) j
      · exact .input b
      · exact finds b
      · exact (mem_filter.1 hw).2 j
    case inputs => exact fun b => ⟨bit b, 0, fun _ => rfl⟩
    case gates => exact fun w mem reads => ⟨.inr ⟨w, mem_filter.2 ⟨mem, reads⟩⟩, rfl⟩

end PlaneNet
