import Lean
import Mathlib
import FirstOrderMethodsOptimization_Beck_2017.Chap02.Proposition_2_13
set_option pp.fullNames true
open scoped Matrix
set_option maxHeartbeats 2000000
namespace Recovery_F_a360e6e0962e83f6d3dee35a




-- Declarations for this item will be appended below by the statement pipeline.

universe u

open Matrix

noncomputable section

-- Proof sketch: unfold `support_function` as the supremum of `dotProduct y x` over
-- `x ∈ stdSimplex ℝ (Fin n)`. Since every simplex point is a convex combination of the vertices,
-- each value `dotProduct y x` is bounded above by the largest coordinate of `y`; evaluating at the
-- vertex corresponding to `i : Fin n` gives the reverse inequality and hence the coordinate
-- supremum.
/-  Proposition 2.13: for the unit simplex `Δ_n = stdSimplex ℝ (Fin n)` in `ℝ^n`, the support
function at the Euclidean-dual vector corresponding to `y` is the supremum, equivalently the
maximum, of the coordinates of `y`. -/

theorem recovered_0 {n : ℕ} (y : Fin n → ℝ) :
    support_function (stdSimplex ℝ (Fin n)) (dotProductEquiv ℝ (Fin n) y) =
      ⨆ i : Fin n, (y i : EReal) := by
  first
  | exact _root_.support_function_unit_simplex_eq_coordinate_max
  | exact _root_.support_function_unit_simplex_eq_coordinate_max (n := n) (y := y)
  | solve | apply _root_.support_function_unit_simplex_eq_coordinate_max <;> assumption

#print axioms recovered_0
end



end Recovery_F_a360e6e0962e83f6d3dee35a
