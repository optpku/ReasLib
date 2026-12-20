/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Localization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.ChartInvariance
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.POUReduction

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

theorem divergence_g_smoothSmul [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, divergenceG (I := I) g (smoothSmul (I := I) φ hφ X) x =
      φ x * divergenceG (I := I) g X x +
        tangentSectionAction (I := I) X φ x := by
  simpa only [WithBoundary.divergence_g_with_boundary_eq_divergence_g] using
    WithBoundary.divergence_g_with_boundary_smoothSmul g φ hφ X

theorem divergence_g_pou_tsum [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (ρ : SmoothPartitionOfUnity M I M univ)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, divergenceG (I := I) g X x =
      ∑' α : M, divergenceG (I := I) g
        (smoothSmul (I := I) (ρ α : M → ℝ) (ρ α).contMDiff X) x := by
  simpa only [WithBoundary.divergence_g_with_boundary_eq_divergence_g] using
    WithBoundary.divergence_g_with_boundary_pou_tsum g ρ X

theorem divergence_g_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ∀ x : M, divergenceG (I := I) g (X + Y) x =
      divergenceG (I := I) g X x + divergenceG (I := I) g Y x := by
  simpa only [WithBoundary.divergence_g_with_boundary_eq_divergence_g] using
    WithBoundary.divergence_g_with_boundary_add g X Y

theorem divergence_g_zero [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) :
    ∀ x : M, divergenceG (I := I) g
      (0 : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) x = 0 := by
  simpa only [WithBoundary.divergence_g_with_boundary_eq_divergence_g] using
    WithBoundary.divergence_g_with_boundary_zero g

end DivergenceTheorem
end Integral
end DifferentialGeometry
