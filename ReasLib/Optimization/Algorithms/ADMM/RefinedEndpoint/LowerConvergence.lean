/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.Convergence
import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LowerCoercivityCertificate

/-!
# ADMM convergence through the refined lower factor

For closed proper convex objectives with a KKT triple and positive penalty, the
verified coercivity certificate yields convergence for every positive relaxation
factor through the refined lower test factor. The constraint images, objective
values, and multipliers converge, while the primal residual and second-image
increment vanish. With injective constraint maps, the full trajectory converges
to a KKT triple.

The certificate extends the convergence interval past the test factor, giving
a strict lower bound on the uniform convergence endpoint.
-/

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
