module

public import Mathlib.Analysis.Real.Sqrt

namespace ReasLib.Optimization.Duality

/-- The ordered pair of primal-dual smoothing parameters for budgets `D1` and `D2`,
scalar operator norm `opNorm12`, and weights `lambda1` and `lambda2`. The two
weighted norm factors are scaled by the square roots of the reciprocal budget
ratios `D2 / D1` and `D1 / D2`, respectively. -/
@[expose] public noncomputable def smoothingParameters
    (D1 D2 opNorm12 lambda1 lambda2 : ℝ) : ℝ × ℝ :=
  ( lambda1 * opNorm12 * Real.sqrt (D2 / D1)
  , lambda2 * opNorm12 * Real.sqrt (D1 / D2) )

/-- The first smoothing parameter is the first weight times the scalar operator
norm, scaled by the square root of the second budget divided by the first. -/
public theorem smoothingParameters_fst
    (D1 D2 opNorm12 lambda1 lambda2 : ℝ) :
    (smoothingParameters D1 D2 opNorm12 lambda1 lambda2).1 =
      lambda1 * opNorm12 * Real.sqrt (D2 / D1) := by
  rfl

/-- The second smoothing parameter is the second weight times the scalar operator
norm, scaled by the square root of the first budget divided by the second. -/
public theorem smoothingParameters_snd
    (D1 D2 opNorm12 lambda1 lambda2 : ℝ) :
    (smoothingParameters D1 D2 opNorm12 lambda1 lambda2).2 =
      lambda2 * opNorm12 * Real.sqrt (D1 / D2) := by
  rfl

end ReasLib.Optimization.Duality
