/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastAreaAnnulus
import ReasLib.Geometry.DifferentialGeometry.Geometry.Measure.Area.LeastAreaComponent
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.LoopSpace.C1DerivativeBounds
import ReasLib.Geometry.DifferentialGeometry.Topology.LoopSpace.C1.Contractible

noncomputable section

open Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [Nonempty M]

def regularContractibleToLipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : regularContractibleLoop E M) : lipschitzContractibleLoop g :=
  ⟨regularContractibleLoopInclusion γ, regularLoop_riemannian_lipschitz g γ.val⟩

def regularLeastArea (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : regularContractibleLoop E M) : ℝ :=
  leastSpanningArea g (regularContractibleLoopInclusion γ).val

theorem regularLeastArea_nonneg
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : regularContractibleLoop E M) :
    0 ≤ regularLeastArea g γ :=
  leastSpanningArea_nonneg g _

theorem regularLeastArea_constant
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) :
    regularLeastArea g (regularContractibleLoopConst q) = 0 :=
  leastSpanningArea_constant g q

end DifferentialGeometry.Geometry
