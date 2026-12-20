/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.LocalFormula
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.ChartInvariance
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary


noncomputable section

open Bundle Manifold Set
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

def divergenceGWithBoundary
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun x => localDivergenceWithin (I := I) g x X x

@[simp] lemma divergence_g_with_boundary_def
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    divergenceGWithBoundary (I := I) g X x =
      localDivergenceWithin (I := I) g x X x := rfl

theorem voss_weyl_divergence_with_boundary_formula [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) :
    divergenceGWithBoundary (I := I) g X x =
      localDivergenceWithin (I := I) g α X x := by
  unfold divergenceGWithBoundary
  exact localDivergenceWithin_chart_invariance
    (I := I) g x α X (mem_chart_source H x) hx_α

theorem divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_int : x ∈ I.interior M) :
    divergenceGWithBoundary (I := I) g X x = divergenceG (I := I) g X x := by
  unfold divergenceGWithBoundary
  rw [divergence_g_def]
  exact localDivergenceWithin_eq_localDivergence_of_isInteriorPoint
    (I := I) g x X (mem_chart_source H x) hx_int

/-- The two coordinate formulas agree everywhere on a manifold without boundary. -/
theorem divergence_g_with_boundary_eq_divergence_g [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    divergenceGWithBoundary g X = divergenceG g X := by
  funext x
  exact divergence_g_with_boundary_eq_divergence_g_of_isInteriorPoint g X
    (by rw [I.interior_eq_univ]; exact Set.mem_univ x)

/-- Divergence depends only on the germ of a vector field, also at the boundary. -/
theorem divergence_g_with_boundary_congr
    (g : SmoothRiemannianMetric I M) {X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯}
    {x : M} (he : (X : ∀ z, TangentSpace I z) =ᶠ[𝓝 x] (Y : ∀ z, TangentSpace I z)) :
    divergenceGWithBoundary g X x = divergenceGWithBoundary g Y x := by
  have hx := mem_chart_source H x
  have hs : x ∈ (extChartAt I x).source := by simp
  have hy := (extChartAt I x).map_source hs
  have ht := (continuousOn_extChartAt_symm (I := I) x _ hy).tendsto
  rw [(extChartAt I x).left_inv hs] at ht
  let F := fun (Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (y : E) =>
    chartDensityOnE g x y • ((trivializationAt E (TangentSpace I) x)
      ⟨(extChartAt I x).symm y, Z ((extChartAt I x).symm y)⟩).2
  have hF : F X =ᶠ[𝓝[(extChartAt I x).target] (extChartAt I x x)] F Y := by
    filter_upwards [ht.eventually he] with y hy'
    dsimp only [F]
    rw [show X ((extChartAt I x).symm y) = Y ((extChartAt I x).symm y) from hy']
  rw [divergence_g_with_boundary_def, divergence_g_with_boundary_def,
    localDivergenceWithin_eq_trace_fderivWithin g x X hx,
    localDivergenceWithin_eq_trace_fderivWithin g x Y hx,
    hF.fderivWithin_eq (hF.eq_of_nhdsWithin hy)]

theorem divergence_g_with_boundary_contMDiff [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(Real) ∞ (divergenceGWithBoundary g X) := by
  intro x
  have hx := (chartAt H x).open_source.mem_nhds (mem_chart_source H x)
  have hlocal := (localDivergenceWithin_contMDiffOn g x X x (mem_chart_source H x)).contMDiffAt hx
  apply hlocal.congr_of_eventuallyEq
  filter_upwards [hx] with y hy
  exact voss_weyl_divergence_with_boundary_formula g x X hy


theorem divergence_g_with_boundary_contMDiffOn_interior [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞ (divergenceGWithBoundary (I := I) g X)
      (I.interior M) :=
  (divergence_g_with_boundary_contMDiff g X).contMDiffOn


theorem divergence_g_with_boundary_continuousOn_interior [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContinuousOn (divergenceGWithBoundary (I := I) g X) (I.interior M) :=
  (divergence_g_with_boundary_contMDiffOn_interior (I := I) g X).continuousOn

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
