import V05Geo

/-! Final contradiction in the coefficient and dot-product conventions of the
rational specialization of the effective Subspace Theorem. -/

open Module Submodule DyadicAudit
namespace End92

theorem reject_normal92 {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq ι]
    {h h' : ℕ} {ev : (ι → ℚ) →ₗ[ℚ] ℚ}
    (hs : span ℚ (relations h ev) = span ℚ (relations h' ev))
    (axis : β → ι) (b : Basis β ℚ ((ι → ℚ) ⧸ span ℚ (relations h ev)))
    (hb : ∀ i, b i = (span ℚ (relations h ev)).mkQ (Pi.single (axis i) 1))
    {x : β → ℚ} (hx : ∀ i, quotEv92 ev h (b i) = x i)
    (normal : ∃ z : β → ℤ, z ≠ 0 ∧ (∀ j, (z j).natAbs ≤ 2^h') ∧
      (fun i => (z i : ℚ)) ⬝ᵥ x = 0) : False := by
  obtain ⟨z, hn, hz, he⟩ := normal
  have hi : LinearIndependent ℚ (fun i => (span ℚ (relations h ev)).mkQ
      (Pi.single (axis i) 1)) := by
    have heq : (fun i => (span ℚ (relations h ev)).mkQ (Pi.single (axis i) 1)) =
        ⇑b := funext (fun i => (hb i).symm)
    rw [heq]
    exact b.linearIndependent
  have hz' : ∀ i, |z i| ≤ 2^h' := by
    intro i
    have lim : ((z i).natAbs : ℤ) ≤ (2 : ℤ)^h' := by exact_mod_cast hz i
    simpa only [Int.natCast_natAbs] using lim
  have hv (i : β) : ev (Pi.single (axis i) 1) = x i := by
    rw [← hx i, hb, quotEv92_mkQ]
  apply hn
  apply funext
  exact retained_axes_rigid92 hs axis hi z hz'
    (by simpa only [hv, dotProduct] using he)

end End92
