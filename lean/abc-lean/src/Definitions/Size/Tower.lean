import Mathlib

/-!
# Towers of twos

Some explicit constants are iterated exponentials. `Growth.tower k x` is a tower of `k` twos with
`x` on top. Faster growth is measured by Mathlib's Ackermann function `ack`.
-/

namespace Growth

/-- The tower `2 ^ 2 ^ ⋯ ^ 2 ^ x` with `k` twos: `tower 0 x = x` and
`tower (k + 1) x = 2 ^ tower k x`. For example, `tower 2 x = 2 ^ 2 ^ x`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => 2 ^ tower k x

end Growth
