import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_39
import FirstOrderMethodsOptimization_Beck_2017.Chap06.Theorem_6_42
import ReasLib.Analysis.Convex.EuclideanSubdifferential
import ReasLib.Analysis.Optimization.Proximal
import ReasLib.MergeRecovery.PrivateAccess

universe u

section

open InnerProductSpace (toDualMap)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section FirmlyNonexpansive

variable (f : E → EReal)

-- Proof sketch: apply the subgradient inequality defining `gᵤ ∈ ∂f(u)` to the point `v` and the
-- one defining `gᵥ ∈ ∂f(v)` to the point `u`. Adding the two inequalities gives
-- `(gᵤ - gᵥ) (u - v) ≥ 0`.
/- Helper for Theorem 6.42: canonical monotonicity of the Chapter 3 owner
`strongDualSubdifferential` once the two function values are finite from below. -/
theorem source0_strongDualSubdifferential_mono
    (u v : E) {gᵤ gᵥ : StrongDual ℝ E}
    (hu : gᵤ ∈ strongDualSubdifferential f u)
    (hv : gᵥ ∈ strongDualSubdifferential f v)
    (hfu_bot : f u ≠ ⊥) (hfv_bot : f v ≠ ⊥) :
    0 ≤ (gᵤ - gᵥ) (u - v) := by
  -- Route correction: without excluding `⊥`, the project's Chapter 3 subgradient predicate is too
  -- weak for monotonicity, since `f u = ⊥` makes every linear functional a subgradient at `u`.
  rw [mem_strongDualSubdifferential, mem_subdifferential,
    is_subgradient_at_iff_forall_mem_effective_domain] at hu hv
  rcases hu with ⟨hu_eff, hsub_u⟩
  rcases hv with ⟨hv_eff, hsub_v⟩
  have hu_val :
      f u = (((f u).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hu_eff).ne hfu_bot).symm
  have hv_val :
      f v = (((f v).toReal : ℝ) : EReal) :=
    (EReal.coe_toReal (mem_effective_domain.mp hv_eff).ne hfv_bot).symm
  -- Convert the two subgradient inequalities to real inequalities at the opposite base points.
  have huv_real : (f u).toReal + gᵤ (v - u) ≤ (f v).toReal := by
    have huv := hsub_u v hv_eff
    rw [hu_val, hv_val] at huv
    have huv' :
        ((((f u).toReal + gᵤ (v - u) : ℝ)) : EReal) ≤ (((f v).toReal : ℝ) : EReal) := by
      simpa [ge_iff_le, EReal.coe_add, add_comm, add_left_comm, add_assoc] using huv
    exact EReal.coe_le_coe_iff.mp huv'
  have hvu_real : (f v).toReal + gᵥ (u - v) ≤ (f u).toReal := by
    have hvu := hsub_v u hu_eff
    rw [hv_val, hu_val] at hvu
    have hvu' :
        ((((f v).toReal + gᵥ (u - v) : ℝ)) : EReal) ≤ (((f u).toReal : ℝ) : EReal) := by
      simpa [ge_iff_le, EReal.coe_add, add_comm, add_left_comm, add_assoc] using hvu
    exact EReal.coe_le_coe_iff.mp hvu'
  have hsum : gᵤ (v - u) + gᵥ (u - v) ≤ 0 := by
    linarith
  have hgᵤ_neg : gᵤ (v - u) = -gᵤ (u - v) := by
    have hneg : v - u = -(u - v) := by
      abel
    rw [hneg, map_neg]
  -- Re-express the dual difference on `u - v` in the monotone form obtained above.
  have hgoal_eq : (gᵤ - gᵥ) (u - v) = -(gᵤ (v - u) + gᵥ (u - v)) := by
    change gᵤ (u - v) - gᵥ (u - v) = -(gᵤ (v - u) + gᵥ (u - v))
    rw [hgᵤ_neg]
    ring
  have hgoal_nonneg : 0 ≤ -(gᵤ (v - u) + gᵥ (u - v)) := by
    linarith
  simpa [hgoal_eq] using hgoal_nonneg

-- Proof sketch: specialize `strongDualSubdifferential_mono` to
-- `gᵤ = toDualMap ℝ E (x - u)` and `gᵥ = toDualMap ℝ E (y - v)`, then rewrite the dual pairings
-- with the inner product and expand the resulting algebraic identity to obtain
-- `⟪x - y, u - v⟫ ≥ ‖u - v‖²`.
/- Helper for Theorem 6.42: firm nonexpansiveness specialized to the proximal strong-dual data
`toDualMap ℝ E (x - u) ∈ strongDualSubdifferential f u` and
`toDualMap ℝ E (y - v) ∈ strongDualSubdifferential f v`. The singleton proximal formulation of
Theorem 6.42 is derived from this bridge theorem through Theorem 6.39. -/
end FirmlyNonexpansive

end
