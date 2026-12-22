/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.GoodPointDerivatives
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.CurvatureBounds.ScalarLaplacian
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.AncientKappaModelCurvatureWindow

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

open Bundle
open DifferentialGeometry.Geometry.Curvature
open scoped _root_.Manifold ContDiff

universe u uE uH

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

theorem exists_goodPointBoundsOn_closedOpen_of_modelBound [I.Boundaryless]
    (hdim : Module.finrank ℝ E = 3) {kappa : ℝ}
    (hmod : ModelCurvatureBoundNearBase.{u, uE, uH} I kappa) :
    ∃ CStar : ℝ, 0 ≤ CStar ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [IsManifold I 1 M] [T2Space M] [SigmaCompactSpace M]
        {T : ℝ} {hT : (0 : ℝ) < T}
        (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 T hT)),
        IsSolutionOn (I := I) S → ∀ eps : ℝ, 0 < eps → eps ≤ 1 / 4 →
          GoodPointBoundsOn.{u, uE, uH} (I := I) S eps kappa CStar := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; decide⟩
  obtain ⟨CStar, hCStar, hbound⟩ := goodPointBoundsOn_of_modelBound hmod
  refine ⟨CStar, hCStar, ?_⟩
  intro M _ _ _ _ _ _ T hT S hS eps heps hepsle
  let : IsManifold I 2 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  exact fun x t hgood => hbound M S hS x t eps heps hepsle hgood

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood

end
