module

public import ReasLib.Optimization.Algorithms.ADMM.EndpointLower
public import ReasLib.Optimization.Algorithms.ADMM.Period48.Endpoint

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
