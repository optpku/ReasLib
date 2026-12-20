/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Qiming Dai
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.EndpointLower
public import ReasLib.Optimization.Algorithms.ADMM.Period48.Endpoint

/-!
# Strict bounds on the uniform ADMM convergence endpoint

The endpoint of the range of relaxation factors guaranteeing uniform
convergence of exact two-block ADMM is strictly greater than `377 / 200`.
It is strictly smaller than the critical relaxation factor for consensus
ADMM. The theorem combines the improved convergence lower bound with the
upper bound from a period-48 counterexample.

## References

* Benqi Liu, Qiming Dai, and Zaiwen Wen,
  *The multiplier step size in classical two-block ADMM: convergence and counterexamples* (2026).
-/

public section

namespace ADMM

/-- The uniform-convergence endpoint for exact two-block ADMM lies strictly between
`377 / 200` and the consensus ADMM critical relaxation factor. -/
theorem uniformConvergenceEndpoint_bounds :
    (377 : ℝ) / 200 < uniformConvergenceEndpoint ∧
      uniformConvergenceEndpoint < ConsensusADMM.criticalFactor := by
  exact ⟨uniformConvergenceEndpoint_gt_377_div_200,
    prefix_bddAbove_and_endpoint_lt_criticalFactor.2⟩

end ADMM
