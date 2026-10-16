import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap12.Definition_12_24
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_bdf30172bded1ddb1e5b6714



-- Declarations for this item will be appended below by the statement pipeline.

open WithLp

noncomputable section

/- Definition 12.24 is a `bridge/view`: the scalar penalty
`h(x, y, z) = √((x - y)^2 + (x - z)^2)` is exactly the canonical `L²` norm of the difference pair
`(x - y, x - z)`.

Domain sampling in the surrounding normed-space API and Chapter 12 TV files gives:
- `core/canonical`: `WithLp 2 (ℝ × ℝ)` together with `WithLp.prod_norm_eq_of_L2`;
- `bridge/view`: the textbook square-root expansion of that canonical norm;
- downstream chapter alignment: Proposition 12.4 already uses the same `WithLp 2` owner for
  isotropic horizontal/vertical TV pairs.

This file should therefore reuse the canonical `L²` owner directly instead of keeping a parallel
local wrapper for the same norm expression. -/

/- Definition 12.24: the three-variable penalty is the `L²` norm of the pair of differences from
`x` to `y` and `z`. -/
#check fun x y z : ℝ ↦ ‖toLp 2 (x - y, x - z)‖

-- Proof sketch: apply `WithLp.prod_norm_eq_of_L2` to the difference pair and simplify the real
-- norms to absolute values, then square the absolutes back to plain squares.
/-  Expanding the canonical `L²` norm of the difference pair gives the formula
`√((x - y)^2 + (x - z)^2)`. -/

@[simp] theorem recovered_0 (x y z : ℝ) :
    ‖toLp 2 (x - y, x - z)‖ =
      Real.sqrt ((x - y) ^ (2 : ℕ) + (x - z) ^ (2 : ℕ)) := by
  first
  | exact _root_.centered_pairwise_difference_norm_eq
  | exact _root_.centered_pairwise_difference_norm_eq (x := x) (y := y) (z := z)
  | solve | apply _root_.centered_pairwise_difference_norm_eq <;> assumption

#print axioms recovered_0


end


end Recovery_F_bdf30172bded1ddb1e5b6714
