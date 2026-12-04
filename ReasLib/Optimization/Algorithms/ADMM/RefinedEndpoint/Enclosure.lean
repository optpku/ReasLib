module

public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.Convergence
public import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.UpperBound
import ReasLib.Optimization.Algorithms.ADMM.RefinedEndpoint.LowerConvergence

public section

namespace ADMM.RefinedEndpoint

open UnitCircle

/-- A reduced convergence criterion and a lower coercivity certificate give the strict
endpoint enclosure with its exact width using the period-1024 upper certificate. -/
theorem enclosesUniformEndpoint_of_criterion
    (hC1 : ReducedConvergenceCriterion) (hC2 : HasLowerCoercivityCertificate) :
    EnclosesUniformEndpoint :=
  enclosesUniformEndpoint_of_criterion_and_upper hC1 hC2 uniformConvergenceEndpoint_lt_upper

/-- A lower coercivity certificate gives both strict endpoint comparisons and the exact
width using the unit-circle convergence criterion and the period-1024 upper certificate. -/
theorem enclosesUniformEndpoint_of_lowerCoercivity (hC2 : HasLowerCoercivityCertificate) :
    EnclosesUniformEndpoint :=
  enclosesUniformEndpoint_of_criterion reducedConvergence_of_coercivity hC2

/-- The refined lower and upper factors strictly enclose the uniform convergence endpoint,
and their difference is exactly `2171721 / 12500000000000`. -/
theorem enclosesUniformEndpoint : EnclosesUniformEndpoint :=
  enclosesUniformEndpoint_of_bounds
    lower_lt_uniformConvergenceEndpoint uniformConvergenceEndpoint_lt_upper

end ADMM.RefinedEndpoint
