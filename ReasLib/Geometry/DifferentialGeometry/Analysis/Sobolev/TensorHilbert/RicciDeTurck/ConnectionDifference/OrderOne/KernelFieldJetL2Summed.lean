/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.ConnectionDifference.ContravariantInsertion.JetL2Summed

open DifferentialGeometry.TensorMetric
  (riemannianFiberNormSq)
open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem linearizedRicciConnectionDifferenceOrder1KernelField_metricPerturbationPath_jet_l2_sq_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℕ → ℝ, (∀ i, 0 ≤ Kc i) ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
        ∀ (i : ℕ), i ≤ a →
          ‖iteratedCovGrad g₀ 3 4 i
              (linearizedRicciConnectionDifferenceOrder1KernelField g₀
                (metricPerturbationPath g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            Ktop * (‖iteratedCovGrad g₀ 0 2 (i + 1) T‖ ^ 2 +
              ‖iteratedCovGrad g₀ 0 2 (i + 1) T'‖ ^ 2) +
            Kc i * (1 + ∑ j ∈ Finset.range (i + 2),
              (‖iteratedCovGrad g₀ 0 2 j T‖ ^ 2 +
                ‖iteratedCovGrad g₀ 0 2 j T'‖ ^ 2)) := by
  obtain ⟨Ktop, hKtop_nn, Kc, hKc_nn, hcd⟩ :=
    connectionDifferenceContravariantInsertionField_metricPerturbationPath_jet_l2_sq_le
      g₀ a ha_super hR hδ₀
  refine ⟨25 * Ktop, mul_nonneg (by norm_num) hKtop_nn,
    fun i => 25 * Kc i, fun i => mul_nonneg (by norm_num) (hKc_nn i), ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs i hi
  rw [linearizedRicciConnectionDifferenceOrder1KernelField]
  refine (norm_sq_iteratedCovGrad_ricciOrderOneKernel_le g₀ _ i).trans ?_
  have hc := hcd T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs i hi
  exact (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 25)).trans_eq (by ring)

theorem linearizedRicciConnectionDifferenceOrder1KernelField_metricPerturbationPath_sum_jet_l2_sq_le
    (g₀ : SmoothRiemannianMetric I M) (a : ℕ)
    (ha_super : 2 * Module.finrank ℝ E + 10 ≤ a) {R : ℝ} (hR : 0 ≤ R)
    {δ₀ : ℝ} (hδ₀ : δ₀ < 1) :
    ∃ Ktop : ℝ, 0 ≤ Ktop ∧ ∃ Kc : ℝ, 0 ≤ Kc ∧
      ∀ (T T' : SmoothCcTensor g₀ 0 2)
        {δ : ℝ} (_hδ_le : δ ≤ δ₀)
        (hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T) δ)
        {δ' : ℝ} (_hδ'_le : δ' ≤ δ₀)
        (hδ' : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T') δ'),
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j T‖ ≤ R) →
        (∀ j : ℕ, j ≤ a + 2 → ‖iteratedCovGrad g₀ 0 2 j T'‖ ≤ R) →
        ∀ (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
          ∑ i ∈ Finset.range (a + 1),
              ‖iteratedCovGrad g₀ 3 4 i
                (linearizedRicciConnectionDifferenceOrder1KernelField g₀
                  (metricPerturbationPath g₀ T T' hδ hδ' s))‖ ^ 2 ≤
            Ktop * (∑ j ∈ Finset.range (a + 2),
                (‖iteratedCovGrad g₀ 0 2 j T‖ ^ 2 +
                  ‖iteratedCovGrad g₀ 0 2 j T'‖ ^ 2)) +
            Kc * (1 + ∑ j ∈ Finset.range (a + 2),
                (‖iteratedCovGrad g₀ 0 2 j T‖ ^ 2 +
                  ‖iteratedCovGrad g₀ 0 2 j T'‖ ^ 2)) := by
  obtain ⟨Ktop, hKtop_nn, Kc, hKc_nn, hcd⟩ :=
    connectionDifferenceContravariantInsertionField_metricPerturbationPath_sum_jet_l2_sq_le
      g₀ a ha_super hR hδ₀
  refine ⟨25 * Ktop, mul_nonneg (by norm_num) hKtop_nn,
    25 * Kc, mul_nonneg (by norm_num) hKc_nn, ?_⟩
  intro T T' δ hδ_le hδ δ' hδ'_le hδ' hTball hT'ball s hs
  have hcd' := hcd T T' hδ_le hδ hδ'_le hδ' hTball hT'ball s hs
  simp only [linearizedRicciConnectionDifferenceOrder1KernelField]
  refine (covariantJetNormSq_ricciOrderOneKernel_le g₀
    (connectionDifferenceContravariantInsertionField g₀ (metricPerturbationPath g₀ T T' hδ hδ' s)) a).trans ?_
  exact (mul_le_mul_of_nonneg_left hcd' (by norm_num : (0 : ℝ) ≤ 25)).trans_eq (by ring)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
