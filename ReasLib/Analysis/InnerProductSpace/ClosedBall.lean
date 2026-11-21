module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.Normalize

public section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `y` lies in the closed unit ball of a real inner product space, then
`inner ℝ x y` is bounded above by `‖x‖`. -/
theorem real_inner_le_norm_of_mem_closedUnitBall (x y : E)
    (hy : y ∈ Metric.closedBall (0 : E) 1) :
    inner ℝ x y ≤ ‖x‖ := by
  calc
    inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
    _ ≤ ‖x‖ * 1 :=
      mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hy) (norm_nonneg _)
    _ = ‖x‖ := mul_one _

/-- The normalized vector `NormedSpace.normalize x = ‖x‖⁻¹ • x` attains
the value `‖x‖` under the real inner product map `y ↦ inner ℝ x y`. -/
theorem real_inner_normalize_right (x : E) :
    inner ℝ x (NormedSpace.normalize x) = ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, NormedSpace.normalize]
  · calc
      inner ℝ x (NormedSpace.normalize x) = ‖x‖⁻¹ * inner ℝ x x := by
        rw [NormedSpace.normalize, real_inner_smul_right]
      _ = ‖x‖⁻¹ * ‖x‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
      _ = ‖x‖ := by
        rw [pow_two, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx), one_mul]

/-- The supremum of `y ↦ inner ℝ x y` over the closed unit ball of a real inner
product space is `‖x‖`. -/
theorem sSup_real_inner_closedUnitBall_eq_norm (x : E) :
    sSup ((fun y : E ↦ inner ℝ x y) '' Metric.closedBall (0 : E) 1) = ‖x‖ := by
  let s : Set ℝ := (fun y : E ↦ inner ℝ x y) '' Metric.closedBall (0 : E) 1
  have hs_nonempty : s.Nonempty := by
    refine ⟨0, ?_⟩
    refine ⟨0, Metric.mem_closedBall_self zero_le_one, ?_⟩
    simp
  have hs_bdd : BddAbove s := by
    refine ⟨‖x‖, ?_⟩
    rintro z ⟨y, hy, rfl⟩
    exact real_inner_le_norm_of_mem_closedUnitBall x y hy
  refine le_antisymm (csSup_le hs_nonempty ?_) (le_csSup hs_bdd ?_)
  · rintro z ⟨y, hy, rfl⟩
    exact real_inner_le_norm_of_mem_closedUnitBall x y hy
  · refine ⟨NormedSpace.normalize x, ?_, real_inner_normalize_right x⟩
    refine mem_closedBall_zero_iff.2 ?_
    by_cases hx : x = 0
    · simp [hx, NormedSpace.normalize]
    · exact le_of_eq (NormedSpace.norm_normalize hx)
