module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.Convergence
import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LowerCoercivityCertificate

public section

namespace ADMM.RefinedEndpoint

/-- Every exact finite-dimensional two-block ADMM trajectory with closed proper convex
objectives, a KKT triple, and positive penalty has the full convergence limits for
every positive relaxation factor up to and including the refined lower factor.
Both constraint images converge, the primal residual and second-block increment vanish,
and the objective values and multipliers converge. The entire trajectory converges to
a KKT triple when both constraint maps are injective. -/
theorem convergesThroughLower : ConvergesThroughLower :=
  convergesThroughLower_of_lowerCoercivity hasLowerCoercivityCertificate

/-- The refined lower test factor is strictly below the uniform convergence endpoint,
as the concrete lower coercivity certificate extends convergence beyond that factor. -/
theorem lower_lt_uniformConvergenceEndpoint : lower < uniformConvergenceEndpoint :=
  isLowerBound_of_lowerCoercivity hasLowerCoercivityCertificate

end ADMM.RefinedEndpoint
