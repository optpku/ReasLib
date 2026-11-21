module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open WithLp

noncomputable section

-- Proof sketch: apply `WithLp.prod_norm_eq_of_L2` to the difference pair and simplify the real
-- norms to absolute values, then square the absolutes back to plain squares.
/-- Expanding the canonical `L²` norm of the difference pair gives the formula
`√((x - y)^2 + (x - z)^2)`. -/
@[simp] theorem centered_pairwise_difference_norm_eq (x y z : ℝ) :
    ‖toLp 2 (x - y, x - z)‖ =
      Real.sqrt ((x - y) ^ (2 : ℕ) + (x - z) ^ (2 : ℕ)) := by
  simpa [Real.norm_eq_abs, sq_abs] using
    (prod_norm_eq_of_L2 (toLp 2 (x - y, x - z)))
