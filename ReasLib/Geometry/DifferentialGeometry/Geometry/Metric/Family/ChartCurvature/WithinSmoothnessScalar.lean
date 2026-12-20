/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Coordinates.ScalarTrace
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.ChartBridge.Curvature.BasisIdentityOffCenter

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

section Parameter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {J : Set P}

/-- Contract the Ricci tensor with the inverse metric in the same chart. -/
theorem chartScalar_contDiffOn_of_chartGram
    (g : P → SmoothRiemannianMetric I M) (p : M)
    (hG : ∀ i j, ContDiffOn ℝ ∞ (fun z : P × E => chartGramOnE (g z.1) p i j z.2)
      (J ×ˢ interior (extChartAt I p).target)) :
    ContDiffOn ℝ ∞ (fun z : P × E =>
      scalarOnE (I := I) p (fun x => metricScalarAt (g z.1) x) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  have htrace : ContDiffOn ℝ ∞
      (fun z : P × E => ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramOnE (g z.1) p i j z.2 * chartRicciTensor (g z.1) p i j z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
    intro z hz
    have h := ChartGramSmoothWithinAt.of_contDiffOn (g := g) (α := p) (p := z) hG hz
    exact ContDiffWithinAt.sum fun i _ => ContDiffWithinAt.sum fun j _ =>
      (h.inv i j).mul (h.ricci i j)
  refine htrace.congr ?_
  rintro ⟨t, y⟩ ⟨_, hy⟩
  have hx : (extChartAt I p).symm y ∈ chartLeviCivitaGoodSet (I := I) p := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source]
    exact (extChartAt I p).map_target (interior_subset hy)
  change metricScalarAt (g t) ((extChartAt I p).symm y) = _
  rw [DifferentialGeometry.PDE.RicciFlow.metricScalar_chartTrace_eq (g t) p hx]
  simp only [ricciTensor_chartBasisVec_alpha_eq (g t) p _ _ hx,
    (extChartAt I p).right_inv (interior_subset hy)]

/-- Joint smoothness of scalar curvature, including along a closed parameter set. -/
theorem metricScalarAt_joint_contMDiffOn_of_chartGram
    (g : P → SmoothRiemannianMetric I M)
    (hG : ∀ (a : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
        (fun z : P × M => chartGramMatrix (g z.1) a z.2 i j)
        (J ×ˢ (trivializationAt E (TangentSpace I) a).baseSet)) :
    ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ) ∞
      (fun z : P × M => metricScalarAt (I := I) (g z.1) z.2) (J ×ˢ univ) := by
  refine contMDiffOn_of_comp_prod_extChartAt_symm ?_
  intro a
  exact chartScalar_contDiffOn_of_chartGram g a fun i j =>
    (chartGramOnE_contDiffOn_of_chartGram g J a i j (hG a i j)).mono (prod_mono_right interior_subset)

end Parameter

theorem chartScalar_contDiffOn_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (p : M) :
    ContDiffOn ℝ ∞ (fun z : ℝ × E =>
      scalarOnE (I := I) p (fun x => metricScalarAt (g z.1) x) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  exact chartScalar_contDiffOn_of_chartGram g p fun i j =>
    (chartGramOnE_joint_contDiffOn g J hg p i j).mono (prod_mono_right interior_subset)

theorem chartScalar_spatial_fderiv_continuousOn_of_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2, (g z.1).inner z.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (J ×ˢ (univ : Set M)))
    (p : M) :
    ContinuousOn (fun z : ℝ × E => fderiv ℝ
      (scalarOnE (I := I) p (fun x => metricScalarAt (g z.1) x)) z.2)
      (J ×ˢ interior (extChartAt I p).target) := by
  exact ((chartScalar_contDiffOn_of_contMDiffOn g hg p).fderiv_snd
    (G := fun t => scalarOnE (I := I) p (fun x => metricScalarAt (g t) x))
    isOpen_interior (m := 0) (by simp)).continuousOn

end DifferentialGeometry.Geometry.Curvature

end
