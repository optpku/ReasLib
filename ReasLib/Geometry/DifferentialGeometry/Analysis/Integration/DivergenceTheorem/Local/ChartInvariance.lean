/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.Formula
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.DirectionalDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.Local.IntegrationByParts
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix ENNReal

namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_localDivergence_eq_of_overlap_support [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) ∞ φ)
    (hφ_compactSupport : HasCompactSupport φ)
    (hφ_support : tsupport φ ⊆ (chartAt H α).source ∩ (chartAt H β).source) :
    ∫ x, localDivergence (I := I) g α X x * φ x ∂(chartLocalMeasure (I := I) g α) =
      ∫ x, localDivergence (I := I) g β X x * φ x ∂(chartLocalMeasure (I := I) g β) := by
  rw [chart_local_ibp g α X hφ hφ_compactSupport (hφ_support.trans inter_subset_left),
    chart_local_ibp g β X hφ hφ_compactSupport (hφ_support.trans inter_subset_right)]
  congr 1
  exact integral_chartLocalMeasure_eq_of_support_in_overlap g α β fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun hy =>
      hx (hφ_support (tsupport_tangentSectionAction_subset_right X φ hy))

theorem localDivergence_chart_invariance [I.Boundaryless]
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (α β : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) (hx_β : x ∈ (chartAt H β).source) :
    localDivergence (I := I) g α X x = localDivergence (I := I) g β X x := by
  have hi : x ∈ I.interior M := by simp [I.interior_eq_univ]
  rw [← WithBoundary.localDivergenceWithin_eq_localDivergence_of_isInteriorPoint g α X hx_α hi,
    ← WithBoundary.localDivergenceWithin_eq_localDivergence_of_isInteriorPoint g β X hx_β hi,
    WithBoundary.localDivergenceWithin_chart_invariance g α β X hx_α hx_β]

theorem voss_weyl_divergence_formula [I.Boundaryless]
    [T2Space M]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    {x : M} (hx_α : x ∈ (chartAt H α).source) :
    divergenceG (I := I) g X x = localDivergence (I := I) g α X x := by
  unfold divergenceG
  exact localDivergence_chart_invariance (I := I) g x α X (mem_chart_source H x) hx_α

theorem localDivergence_contMDiffOn_baseSet [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn I 𝓘(ℝ) ∞ (localDivergence (I := I) g α X) (chartAt H α).source := by
  refine (WithBoundary.localDivergenceWithin_contMDiffOn g α X).congr fun x hx => ?_
  exact (WithBoundary.localDivergenceWithin_eq_localDivergence_of_isInteriorPoint g α X hx
    (by simp [I.interior_eq_univ])).symm

theorem divergence_g_contMDiff [I.Boundaryless]
    [T2Space M]
    (g : SmoothRiemannianMetric I M)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I 𝓘(ℝ) ∞ (divergenceG (I := I) g X) := by
  rw [← WithBoundary.divergence_g_with_boundary_eq_divergence_g]
  exact WithBoundary.divergence_g_with_boundary_contMDiff g X

end DivergenceTheorem
end Integral
end DifferentialGeometry
