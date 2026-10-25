/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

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
