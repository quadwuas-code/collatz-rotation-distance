import V02Blocks
import Core92

/-! Assemble the weighted block data from chronological cuts. -/

namespace End92.Cuts

variable {a b n s : ℕ}

def paths (c : Cuts a b n) (ha : 0 < a) (hb : b ≤ 2*a)
    (hn : 0 < n) (hns : n ≤ 32*s) (hstart : ∀ r, c.x r 0 = c.x r (32*a))
    (U : Finset ℕ) (hc : U.card + 2 ≤ 2*s)
    (hp : ∀ i r, ∃ k x : ℕ, k ≤ 31 ∧ (x = 0 ∨ x ∈ U) ∧ c.u i r = k*b + x) :
    Paths a s n where
  b := b
  bn := hb
  nn := hn
  ns := hns
  Z r := c.x r (32*a)
  L := c.L
  v := c.v
  E := c.E
  C := c.C
  u := c.u
  X i r := c.x r (c.pos i.val)
  zpos r := c.posX r _
  zmax := c.endpoint_le ha hb
  Lpos := c.L_pos
  vtop i := (c.v_add i).trans_le (Nat.sub_le _ _)
  vgap := c.v_gap
  total := c.length_sum
  Cpos i := Affine.offset_pos _ _ _ (c.L_pos i)
  Cmax i := Affine.offset_bound _ (c.posE false) (c.pos i.val) (c.L i)
  excess := c.E_sum hb
  umax := c.u_le
  xpos i r := c.posX r (c.pos i.val)
  distinct i := c.distinct (c.pos i.val)
  prefixSet := U
  prefix_card := hc
  pref := hp
  full r := c.identity_full r (hstart r)
  tail := c.identity_tail

end End92.Cuts

