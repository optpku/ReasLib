/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Real.Sqrt

/-!
# The ℓ² norm on a product of two spaces

For a pair of real differences from the same center, the `WithLp 2` norm is the
square root of the sum of their squares. For pairs in normed additive groups, a
gap tending to zero in the ℓ² norm also tends to zero in the usual product metric.

## References

* Amir Beck, *First-Order Methods in Optimization*, Chapter 12, for the centered
  pair of differences.
-/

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

open Filter
open scoped Topology

/-- Vanishing ℓ² gaps give vanishing gaps in the product metric. -/
theorem WithLp.tendsto_prod_dist_zero_of_norm_toLp_sub {E F ι : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {l : Filter ι} {u v : ι → E × F}
    (h : Tendsto (fun k ↦ ‖WithLp.toLp 2 (u k - v k)‖) l (𝓝 0)) :
    Tendsto (fun k ↦ dist (u k) (v k)) l (𝓝 0) := by
  -- Forgetting the ℓ² norm is 1-Lipschitz.
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) h
  simpa only [WithLp.ofLp_toLp, NNReal.coe_one, one_mul, dist_eq_norm, ← WithLp.toLp_sub] using
    (WithLp.prod_lipschitzWith_ofLp 2 E F).dist_le_mul (WithLp.toLp 2 (u k))
      (WithLp.toLp 2 (v k))
