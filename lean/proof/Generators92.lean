import Core92
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin

namespace End92

open Finset

variable {a s n : ℕ} (P : Paths a s n)

/-- Dyadic exponents needed by the endpoint and block terms, together with a. -/
def generators : Finset ℕ :=
  insert a ((univ.image fun z : Fin n × Bool => 2*(32*P.b) - P.u z.1 z.2) ∪
    (univ.image fun z : Fin n × Fin n × Bool =>
      32*P.b - P.u z.1 z.2.2 + P.u z.2.1 z.2.2))

theorem gen_a : a ∈ generators P :=
  mem_insert_self _ _

theorem gen_endpoint (i : Fin n) (r : Bool) :
    2*(32*P.b) - P.u i r ∈ generators P := by
  exact mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨(i,r), mem_univ _, rfl⟩))

theorem gen_block (i j : Fin n) (r : Bool) :
    32*P.b - P.u i r + P.u j r ∈ generators P := by
  exact mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨(i,j,r), mem_univ _, rfl⟩))

theorem gen_B : 32*P.b ∈ generators P := by
  let i : Fin n := ⟨0, P.nn⟩
  simpa only [Nat.sub_add_cancel (P.umax i false)] using gen_block P i i false

end End92
