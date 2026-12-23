import V08Defs
noncomputable section
namespace End92
abbrev HighIdx (n : ℕ) (S I : Finset ℕ) := Axis n S ⊕ (Fin n × Bool × ↥I)
variable {a s n c R : ℕ} (P : Paths a s n) (F : Shifts a s c R (generators P))

def highRow : HighIdx n F.S F.I → Free n F.S
  | .inl z => ax92 F.S z
  | .inr (i,r,m) => rowT P F i r m

def highWeight : HighIdx n F.S F.I → ℕ
  | .inl z => wtLabel P z.1
  | .inr _ => 32*a
end End92
