/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.MinimalSurface.Plateau.OpenTargetDifferential
import ReasLib.Geometry.DifferentialGeometry.Geometry.MinimalSurface.Plateau.Energy.MinimizingSequence

section

noncomputable section

open Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M]

theorem riemannianDiskEnergy_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (N : TopologicalSpace.Opens M) [T2Space N] (q : closedDisk → N) :
    riemannianDiskEnergy (g.restrictOpen N) q =
      riemannianDiskEnergy g (Subtype.val ∘ q) := by
  unfold riemannianDiskEnergy
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => diskMapEnergyDensity_restrictOpen g N _ z

end DifferentialGeometry.Geometry

end

end
