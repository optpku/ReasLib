/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Regularity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ChartCurvature.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Family.ConnectionRegularity
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.Coordinates.ChartGram
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Hessian.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Hessian.TraceFormula
import ReasLib.Geometry.DifferentialGeometry.Geometry.Operator.Gradient.Basic
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Local
import ReasLib.Geometry.DifferentialGeometry.Geometry.Connection.LeviCivita.Chart.Smoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.DeTurckRicci.RHS.Defs
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.VectorField
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Formula
import ReasLib.Geometry.DifferentialGeometry.Geometry.Metric.DeTurck.Coordinates.Components
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.MatrixChartIdentification
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.Riemann.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Comp
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow

open Bundle
open scoped Manifold ContDiff NNReal ENNReal Topology BigOperators Pointwise
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

variable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [BoundarylessManifold I M]
      [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

def JointChartGramSmooth (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M) : Prop :=
  ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun p : ℝ × M =>
        DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) α p.2 i j)
      (Set.Icc 0 T ×ˢ (trivializationAt E (TangentSpace I) α).baseSet)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
lemma JointChartGramSmooth.atPoint {T : ℝ} {g : ℝ → SmoothRiemannianMetric I M}
    (h : JointChartGramSmooth (I := I) T g) (α : M) {q : ℝ × E}
    (hq : q ∈ Set.Icc 0 T ×ˢ interior (extChartAt I α).target) :
    ChartGramSmoothWithinAt (I := I) g α (Set.Icc 0 T) q :=
  ChartGramSmoothWithinAt.of_contDiffOn (chartGramOnE_set g (Set.Icc 0 T) α h) hq

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem deTurckChartGramOnE_iteratedFDeriv_jointContinuousOn_of_jointChartGram
    (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) :
    ∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ),
      ContinuousOn
        (fun q : ℝ × M => iteratedFDeriv ℝ k
          (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)
          (extChartAt I α q.2))
        (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  intro α i j k
  exact (contMDiffOn_iteratedFDeriv_comp_prod_extChartAt
    (chartGramOnE_set g_DT (Set.Icc 0 T) α hJ i j) (Set.Subset.refl _) k).continuousOn

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckVF_jointContMDiffOn_of_jointChartGram
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT)
    {s : Set ℝ} (hs : s ⊆ Set.Icc 0 T) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
        : TangentBundle I M))
      (s ×ˢ Set.univ) := by
  exact (deTurckVF_contMDiffOn_of_chartGram g_DT g_bg
    (fun α => chartGramOnE_set g_DT (Set.Icc 0 T) α hJ)).mono
    (Set.prod_mono hs (Set.Subset.refl _))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurckRicci_chartRegularity_of_jointChartGramSmooth
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ) (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.univ) ∧
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × M => (TotalSpace.mk' E q.2 (deTurckVF (I := I) (g_DT q.1) g_bg q.2)
          : TangentBundle I M))
        (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ioo (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (x₀ : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun p : ℝ × M =>
            DifferentialGeometry.Tensor.Coordinates.chartGramMatrix (I := I) (g_DT p.1) x₀ p.2 i j)
          (Set.Ico (0 : ℝ) T ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
        ContinuousOn
          (fun q : ℝ × M =>
            DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j
              (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ (chartAt H α).source)) ∧
      (∀ (α : M) (i j : Fin (Module.finrank ℝ E)) (k : ℕ), k ≤ 2 →
        ContinuousOn
          (fun q : ℝ × M => iteratedFDeriv ℝ k
            (DifferentialGeometry.Geometry.Operator.chartGramOnE (I := I) (g_DT q.1) α i j)
            (extChartAt I α q.2))
          (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact deTurckVF_jointContMDiffOn_of_jointChartGram (I := I) g_bg T g_DT hJ
      (Set.Ioo_subset_Icc_self)
  · exact deTurckVF_jointContMDiffOn_of_jointChartGram (I := I) g_bg T g_DT hJ
      (subset_refl _)
  · intro x₀ i j
    exact (hJ x₀ i j).mono
      (Set.prod_mono Set.Ioo_subset_Icc_self (subset_refl _))
  · intro x₀ i j
    exact ((hJ x₀ i j).mono
      (Set.prod_mono Set.Ico_subset_Icc_self (subset_refl _))).continuousOn
  · intro α i j
    have hcont := (hJ α i j).continuousOn
    rw [trivializationAt_baseSet_eq_chartAt_source] at hcont
    refine hcont.congr fun q hq => ?_
    have hx : q.2 ∈ (extChartAt I α).source := by
      rw [extChartAt_source]
      exact hq.2
    rw [chartGramOnE_def, (extChartAt I α).left_inv hx]
  · intro α i j k _hk
    exact deTurckChartGramOnE_iteratedFDeriv_jointContinuousOn_of_jointChartGram
      (I := I) T g_DT hJ α i j k

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
private lemma jointChartDeTurckRicciRHS_contDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × E =>
        DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.chartDeTurckRicciRHS
          (I := I) (g_DT q.1) g_bg α i k q.2)
      (Set.Icc 0 T ×ˢ interior (extChartAt I α).target) := by
  simp_rw [chartDeTurckRicciRHS_def]
  intro q hq
  have h := hJ.atPoint α hq
  exact (contDiffWithinAt_const.mul (h.ricci i k)).add
    (h.lieDeTurck (ChartGramSmoothWithinAt.const g_bg hq) i k)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M] [I.Boundaryless]
    [T2Space M] [SigmaCompactSpace M] in
theorem jointChartDeTurckRicciRHS_alongChart_contMDiffOn
    (g_bg : SmoothRiemannianMetric I M) (T : ℝ)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (hJ : JointChartGramSmooth (I := I) T g_DT) (α : M)
    (i k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞
      (fun q : ℝ × M =>
        DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients.chartDeTurckRicciRHS (I := I)
          (g_DT q.1) g_bg α i k
          (extChartAt I α q.2))
      (Set.Icc 0 T ×ˢ chartLeviCivitaGoodSet (I := I) α) := by
  exact contMDiffOn_comp_prod_extChartAt
    (jointChartDeTurckRicciRHS_contDiffOn g_bg T g_DT hJ α i k) (Set.Subset.refl _)

end DifferentialGeometry.PDE.RicciFlow
