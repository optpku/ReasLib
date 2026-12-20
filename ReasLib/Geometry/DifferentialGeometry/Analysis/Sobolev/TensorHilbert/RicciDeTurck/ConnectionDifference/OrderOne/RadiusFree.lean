/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.GridWindow.OperatorComposition

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)

noncomputable section
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Integral.Connection

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
theorem insertAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Cins : ℕ → ℝ, (∀ l, 0 ≤ Cins l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound g₀ (ccTensorBilinSymm g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq g₀ 3 (4 + l) x
            ((iteratedCovGrad g₀ 3 4 l
              (connectionDifferenceContravariantInsertionField g₀ g₁)).toSection x) ≤
          Cins l * Combinatorics.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid g₀ P x) (l + 2) := by
  obtain ⟨Ccd, hCcd_nn, hcd⟩ := riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceSection_antidiagonalTupleGridWindow_rf g₀ hδ₀
  refine ⟨fun l => (Module.finrank ℝ E : ℝ) ^ 2 * Ccd l,
    fun l => mul_nonneg (sq_nonneg _) (hCcd_nn l), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ l x
  refine (riemannianFiberNormSq_iteratedCovGrad_connectionDifferenceContravariantInsertionField_le
    g₀ g₁ l x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hcd g₁ P htie hδ_le hδ0 hδ l x) (sq_nonneg _)

omit [SigmaCompactSpace M] in
theorem ricciKerAntidiagonalTupleGridWindow (g₀ : SmoothRiemannianMetric I M) {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Kk : ℕ → ℝ, (∀ l, 0 ≤ Kk l) ∧
      ∀ (g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
        (_htie : ∀ (y : M) (v w : TangentSpace I y),
          g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm g₀ P y v w)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀) (_hδ0 : 0 ≤ δ)
        (_hδ : gFibreOpBound g₀ (ccTensorBilinSymm g₀ P) δ)
        (l : ℕ) (x : M),
        riemannianFiberNormSq g₀ 3 (4 + l) x
            ((iteratedCovGrad g₀ 3 4 l
              (linearizedRicciConnectionDifferenceOrder1KernelField g₀ g₁)).toSection x) ≤
          Kk l * Combinatorics.antidiagonalTupleGridWindow
            (covariantJetFiberNormSqGrid g₀ P x) (l + 2) := by
  obtain ⟨Cins, hCins_nn, hins⟩ := insertAntidiagonalTupleGridWindow g₀ hδ₀
  refine ⟨fun l => 25 * Cins l, fun l => mul_nonneg (by norm_num) (hCins_nn l), ?_⟩
  intro g₁ P htie δ hδ_le hδ0 hδ l x
  rw [linearizedRicciConnectionDifferenceOrder1KernelField]
  refine (riemannianFiberNormSq_iteratedCovGrad_ricciOrderOneKernel_le g₀ _ l x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hins g₁ P htie hδ_le hδ0 hδ l x) (by norm_num)

end DifferentialGeometry.Integral.Connection

end
