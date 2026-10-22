module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Real

/-- Inversion takes values at least as large as any prescribed real number on every
positive open interval with left endpoint zero. -/
theorem exists_mem_Ioo_inv_ge {b : ℝ} (hb : 0 < b) (M : ℝ) :
    ∃ x ∈ Set.Ioo 0 b, M ≤ x⁻¹ := by
  let d : ℝ := max b⁻¹ M + 1
  have hd_gt : b⁻¹ < d := by
    have := le_max_left b⁻¹ M
    dsimp [d]
    linarith
  have hd_pos : 0 < d := lt_trans (inv_pos.mpr hb) hd_gt
  refine ⟨d⁻¹, ⟨inv_pos.mpr hd_pos, ?_⟩, ?_⟩
  · simpa [one_div] using one_div_lt_one_div_of_lt (inv_pos.mpr hb) hd_gt
  · simp only [inv_inv]
    have := le_max_right b⁻¹ M
    dsimp [d]
    linarith

end Real
