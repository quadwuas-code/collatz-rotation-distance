import Geo92
import V08Coeff

/-! Formal free rows before passing to the quotient. Each occurrence uses a
separate block label. A single endpoint is retained on each of the two paths. -/
noncomputable section
open Finset

namespace End92
variable {a s n c R : ℕ} (P : Paths a s n) (F : Shifts a s c R (generators P))
variable (i : Fin n) (r : Bool) (m : F.I)

def rowZ : Free n F.S :=
  dyCoeff F (2*(32*P.b) - P.u i r) m •
    ax92 F.S (.inl r, F.translate (2*(32*P.b) - P.u i r) m)

def rowTerm (j : Fin n) : Free n F.S :=
  -(dyCoeff F (32*P.b - P.u i r + P.u j r) m) •
    ax92 F.S (.inr j, F.translate (32*P.b - P.u i r + P.u j r) m)

def rowT : Free n F.S :=
  rowZ P F i r m + ∑ j, rowTerm P F i r m j

def rowW : Free n F.S :=
  rowZ P F i r m + ∑ j ∈ univ.filter (i ≤ ·), rowTerm P F i r m j

theorem rowTerm_shared :
    rowTerm P F i r m i =
      -(dyCoeff F (32*P.b) m) • ax92 F.S (.inr i, F.translate (32*P.b) m) := by
  unfold rowTerm
  rw [Nat.sub_add_cancel (P.umax i r)]

theorem rowShift_injective : Function.Injective (F.translate (32*P.b)) :=
  F.translate_injective (gen_B P)

end End92
