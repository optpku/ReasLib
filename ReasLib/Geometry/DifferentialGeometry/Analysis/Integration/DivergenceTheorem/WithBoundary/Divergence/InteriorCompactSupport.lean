/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Global.Support

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_divergence_with_boundary_eq_zero_of_hasCompactSupport_of_interior_support
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX : HasCompactSupport X)
    (hX_int : tsupport X ⊆ I.interior M) :
    ∫ x, divergenceGWithBoundary (I := I) g X x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  simpa only [mul_one, tangentSectionAction_const, integral_zero, neg_zero] using
    WithBoundary.integral_divergence_mul_eq_neg_of_hasCompactSupport g X hX hX_int
      (f := fun _ => 1) contMDiff_const

theorem integral_divergence_with_boundary_eq_zero_of_compact_of_interior_support
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hX_int : tsupport X ⊆ I.interior M) :
    ∫ x, divergenceGWithBoundary (I := I) g X x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  exact integral_divergence_with_boundary_eq_zero_of_hasCompactSupport_of_interior_support
    g X (HasCompactSupport.of_compactSpace _) hX_int

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
