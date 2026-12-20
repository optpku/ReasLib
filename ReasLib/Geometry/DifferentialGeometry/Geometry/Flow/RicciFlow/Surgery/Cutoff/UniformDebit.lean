/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Pinching.ThroughSurgery
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Cutoff.UniformDebit.StrongNecks
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Horn.FineNecks.UniformExistence
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Surgery.Neck.Cutoff

set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

theorem uniform_debit_surgery_step (P₀ : OrientedThreeStage.{u}) (g₀ : P₀.Metric) :
    UniformDebitSurgeryStepStrong P₀ g₀ :=
  uniformDebitSurgeryStepStrong_of_strongNecks_of_fineCutNeckSupplyStrong P₀ g₀
    (pinchingThroughSurgery P₀ g₀) (strong_necks_of_cutoff_class P₀ g₀)
    (exists_uniform_fine_necks_of_history_strong_necks P₀ g₀)

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

end
