/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.WithinSmoothness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.SolutionOn

open Set Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {D : RealTimeInterval}

variable (S : SolutionOn (I := I) (M := M) D) {J : Set ℝ}
    (hmetric : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (S.base.metric z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))

include hmetric

theorem chartGramFamilySmoothWithinOn_of_jointContMDiffOn (α : M) :
    chartGramFamilySmoothWithinOn (I := I) S.base.metric α J :=
  chartGramFamilySmoothWithinOn_of_contMDiffOn S.base.metric α
    (fun i j => chartGramMatrix_joint_contMDiffOn S.base.metric J hmetric α i j)

end DifferentialGeometry.PDE.RicciFlow.SolutionOn
