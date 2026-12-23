import Count92
import V04Width

namespace End92

/-- Under the contradiction hypothesis, the actual repeated paths supply
both spread and density, with no additional shift-set assumptions. -/
theorem Paths.exists_shifts {a s n : ℕ} (P : Paths a s n)
    (hs : 1 ≤ s) (ha : bound s < a) :
    ∃ c, 1 ≤ c ∧ radius (D s) c ≤ Cstar s ∧
      Nonempty (Shifts a s c (radius (D s) c) (generators P)) :=
  cluster_width92 hs ha (P.layer_data hs)

end End92
