module

public import Mathlib.Analysis.Convex.Mul
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.NormNum

@[expose] public section

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The half squared norm is convex on a real normed space. -/
lemma half_norm_sq_convexOn_univ :
    ConvexOn ℝ Set.univ (fun x : E ↦ (‖x‖ ^ 2) / 2) := by
  -- First prove convexity of the squared norm from convexity of the norm.
  have hnorm : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖) := convexOn_univ_norm
  have hsq : ConvexOn ℝ Set.univ (fun x : E ↦ ‖x‖ ^ 2) :=
    hnorm.pow (fun x _ ↦ norm_nonneg x) 2
  -- Then scale by the nonnegative constant `1 / 2`.
  simpa [one_div, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    hsq.smul (show 0 ≤ (1 / 2 : ℝ) by norm_num)

end

noncomputable section

@[expose] public section

/-- The negative half squared norm is the real-valued function `x ↦ -‖x‖² / 2`. -/
def negative_half_norm_sq {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ℝ := -(‖x‖ ^ 2 / 2)

/-- The negative half squared norm is concave on every real normed space. -/
theorem negative_half_norm_sq_concaveOn_univ {E : Type u} [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ConcaveOn ℝ Set.univ (negative_half_norm_sq (E := E)) := by
  rw [← neg_convexOn_iff]
  change ConvexOn ℝ Set.univ (fun x : E ↦ -negative_half_norm_sq x)
  simpa [negative_half_norm_sq, one_div, div_eq_mul_inv, smul_eq_mul, mul_comm,
    mul_left_comm, mul_assoc] using (half_norm_sq_convexOn_univ (E := E))

end
