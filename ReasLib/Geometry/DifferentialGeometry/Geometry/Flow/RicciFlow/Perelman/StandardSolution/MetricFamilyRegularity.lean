/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.Cartesian
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.Defs

set_option autoImplicit false
noncomputable section
open DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.PDE.RicciFlow

theorem PartialStandardSolution.metricFamilySmoothOn (S : PartialStandardSolution) :
    MetricFamilySmoothOn (lifetimeInterval S.lifetime S.lifetime_pos) S.metric := by
  exact metricFamilySmoothOn_of_cartesian_smooth _ S.metric S.smooth

end DifferentialGeometry.PDE.RicciFlow
