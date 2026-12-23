import Mathlib.Data.Nat.Log
namespace End92
def bits (n : ℕ) := Nat.log 2 n + 1
def g (s : ℕ) := 2 * s
def p (s : ℕ) := 4096 * g s
def W (s : ℕ) := (2 : ℕ) ^ (38 * g s)
def D (s : ℕ) := (32 * s + 2) * W s
def t (s : ℕ) := 4 * 32 * p s + 3 * 32 + 5
def omegaBase (d : ℕ) := (2 : ℕ) ^ (20 * (d+1)^2)
def radius (d c : ℕ) := omegaBase d ^ (d+3) * c
def Cstar (s : ℕ) := omegaBase (D s) ^ ((D s+3)*(W s ^ 2 + 1))
def threshold (d r t : ℕ) := (2 : ℕ) ^ ((16 * (d+r+1)) ^ (3*d+37) * t ^ 4 * bits (2*t) ^ 3)
def Tstar (s : ℕ) := threshold (D s) (2*D s) (t s)
def bound (s : ℕ) := 64 * Cstar s * Tstar s
def tower (s : ℕ) := (2 : ℕ) ^ ((2 : ℕ) ^ ((2 : ℕ) ^ (92*s)))
def heightBudget (d h : ℕ) := 10 * (d+1)^2 * (h + bits d + 1)
def heightStage (d c j : ℕ) := omegaBase d ^ j * (3 * (c+1))
end End92
