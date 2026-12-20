/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.ChartTensor.Inner.InnerBridge
import ReasLib.Geometry.DifferentialGeometry.Topology.Manifold.OpenSubtypeModel

noncomputable section
open scoped Manifold
namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]

theorem chartGramBilin_opens_model
    (U : TopologicalSpace.Opens E) (g : SmoothRiemannianMetric 𝓘(ℝ, E) U)
    (α b : U) (u w : E) :
    DifferentialGeometry.Tensor.Coordinates.chartGramBilin (I := 𝓘(ℝ, E)) g α b u w = g.inner b u w := by
  rw [DifferentialGeometry.Tensor.Coordinates.chartGramBilin_eq_innerJinv]
  simp only [TensorMetric.modelInnerAt_apply]
  unfold Tensor.Tensor0SRiemannian.chartTrivializationLinearMapSymm
  rw [symmL_opens_model]
  rfl

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
