/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Calculus.PartialDerivative.Coordinates
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Chart.Density
import ReasLib.Geometry.DifferentialGeometry.Analysis.Integration.Measure.Jacobian.Derivative

/-! # Spatial variation of the Riemannian density in a chart -/

noncomputable section

open DifferentialGeometry.Tensor.Coordinates
open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

lemma partialDeriv_chartDensityOnE
    (g : SmoothRiemannianMetric I M) (α : M)
    (y₀ : E) (l : Fin (Module.finrank ℝ E))
    (hy : y₀ ∈ interior (extChartAt I α).target) :
    partialDeriv l (chartDensityOnE (I := I) g α) y₀ =
      (1 / 2) *
        Matrix.trace ((chartGramMatrix (I := I) g α ((extChartAt I α).symm y₀))⁻¹ *
          Matrix.of (fun i j => partialDeriv l
            (chartGramOnE (I := I) g α i j) y₀)) *
        chartDensityOnE (I := I) g α y₀ := by
  let y (t : ℝ) := y₀ + t • chartModelBasis E l
  let G (t : ℝ) := chartGramMatrix (I := I) g α ((extChartAt I α).symm (y t))
  let B := Matrix.of fun i j => partialDeriv l (chartGramOnE (I := I) g α i j) y₀
  have h₀ : y 0 = y₀ := by simp [y]
  have hdet : 0 < (G 0).det := by
    dsimp only [G]
    rw [h₀]
    exact chartGramMatrix_det_pos (I := I) g α
      (extChartAt_symm_mem_trivializationAt_baseSet α (interior_subset hy))
  have hd := hasDerivAt_sqrt_det_eq_half_trace_inv_mul G B 0
    (fun i j => partialDeriv.hasDerivAt_line l
      (chartGramOnE_differentiableAt_interior (I := I) g α i j hy)) hdet
  have hρ := ((chartDensityOnE_contDiffOn (I := I) g α).contDiffAt
    (mem_interior_iff_mem_nhds.mp hy)).differentiableAt (by simp)
  have he := (partialDeriv.hasDerivAt_line l hρ).unique hd
  dsimp only [G] at he
  rw [h₀] at he
  exact he

end Operator
end Geometry
end DifferentialGeometry
