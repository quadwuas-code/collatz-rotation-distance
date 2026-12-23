import Growth92
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Basic
open Finset
namespace End92
structure Paths (a s n : ℕ) where
  b : ℕ
  bn : b ≤ 2*a
  nn : 0 < n
  ns : n ≤ 32*s
  Z : Bool → ℕ
  L : Fin n → ℕ
  v : Fin n → ℕ
  E : Fin n → ℕ
  C : Fin n → ℕ
  u : Fin n → Bool → ℕ
  X : Fin n → Bool → ℕ
  zpos : ∀ r, 0 < Z r
  zmax : ∀ r, Z r ≤ 2^(5*a)
  Lpos : ∀ i, 0 < L i
  vtop : ∀ i, v i + L i ≤ 32*a
  vgap : ∀ i j, j < i → v i + L i ≤ v j
  total : ∑ i, L i = 32*a
  Cpos : ∀ i, 0 < C i
  Cmax : ∀ i, C i ≤ 3^(L i) * 2^(E i)
  excess : ∑ i, E i ≤ 32*a
  umax : ∀ i r, u i r ≤ 32*b
  xpos : ∀ i r, 0 < X i r
  distinct : ∀ i, X i false ≠ X i true
  prefixSet : Finset ℕ
  prefix_card : prefixSet.card + 2 ≤ 2*s
  pref : ∀ i r, ∃ k x : ℕ, k ≤ 31 ∧ (x = 0 ∨ x ∈ prefixSet) ∧ u i r = k*b + x
  full : ∀ r, 2^(32*b) * Z r = (∑ j, 2^(u j r) * (3^(v j)*C j)) + 3^(32*a)*Z r
  tail : ∀ i r, 2^(32*b) * Z r =
    (∑ j ∈ univ.filter (i ≤ ·), 2^(u j r) * (3^(v j)*C j)) +
      2^(u i r) * 3^(v i + L i) * X i r
end End92
