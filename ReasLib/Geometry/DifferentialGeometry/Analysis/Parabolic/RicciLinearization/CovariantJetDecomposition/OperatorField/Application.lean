/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartRicciDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.LinearizedChristoffel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Coefficients
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.ConnectionDifference.Bounds.Coefficients
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CorrectionFields.TameEnvelope
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.CoefficientIntegral
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.CovariantDerivative.Cm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.FibreNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.CovariantDerivativeComponents
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.CoefficientBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.CorrectionFields
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem exists_linearizedRicciOrder1DivCoeff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    ∃ (Φ₀ : ℝ → SmoothCcTensor g₀ 2 2) (Φ₁ : ℝ → SmoothCcTensor g₀ 3 2)
      (Φ₂ : ℝ → SmoothCcTensor g₀ 4 2),
      JointlySmoothCcTensorFamily g₀ 2 2 (metricPerturbationPathDomain δ δ') Φ₀ ∧
      JointlySmoothCcTensorFamily g₀ 3 2 (metricPerturbationPathDomain δ δ') Φ₁ ∧
      JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ') Φ₂ ∧
      ∀ (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 →
        ∀ (x : M) (v : Fin 2 → TangentSpace I x),
          linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
            unitModel (I := I) (M := M) g₀ 2
              (operatorFieldApply (I := I) (M := M) g₀ 2 2 (Φ₀ s)
                  (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
                + operatorFieldApply (I := I) (M := M) g₀ 3 2 (Φ₁ s)
                  (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
                + operatorFieldApply (I := I) (M := M) g₀ 4 2 (Φ₂ s)
                  (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x
              (tangentTupleToModel (I := I) x v) := by
  refine ⟨linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ',
    linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ',
    linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ',
    linearizedRicciConnectionDifferenceOrder0Coeff_jointContMDiffOn_smallPerturbationSet (I := I) g₀ T T' hδ hδ',
    linearizedRicciConnectionDifferenceOrder1Coeff_jointContMDiffOn_smallPerturbationSet (I := I) g₀ T T' hδ hδ',
    linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth (I := I) g₀ T T' hδ hδ',
    ?_⟩
  intro s hs x v
  exact linearizedRicciAt_eq_covariantJet_connectionDifferenceCoeff g₀ T T'
    hTsymm hT'symm hδ_lt hδ hδ'_lt hδ' s hs x v

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem ricciTensor_realize_sub_eq_covariantJet_operatorFieldApply (c : ℝ)
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    ∃ (R₀ : SmoothCcTensor g₀ 2 2) (R₁ : SmoothCcTensor g₀ 3 2) (R₂ : SmoothCcTensor g₀ 4 2),
      ∀ (x : M) (v : Fin 2 → TangentSpace I x),
        c * ricciTensor (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ) x (v 0) (v 1) -
            c * ricciTensor (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ') x (v 0)
              (v 1) =
          unitModel (I := I) (M := M) g₀ 2
            (operatorFieldApply (I := I) (M := M) g₀ 2 2 R₀
              (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
              + operatorFieldApply (I := I) (M := M) g₀ 3 2 R₁
                (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
              + operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂
                (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x
            (tangentTupleToModel (I := I) x v) := by
  classical
  obtain ⟨Φ₀, Φ₁, Φ₂, hj0, hj1, hj2, hid⟩ :=
    exists_linearizedRicciOrder1DivCoeff (I := I) (M := M) g₀ T T'
      hTsymm hT'symm hδ_lt hδ hδ'_lt hδ'
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ' := by
    rw [Set.uIcc_of_le (zero_le_one)]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain δ δ') := metricPerturbationPathDomain_isOpen
  refine ⟨c • pathIntegralCoeffField g₀ 2 2 Φ₀ _ hSopen hSI hj0,
    c • pathIntegralCoeffField g₀ 3 2 Φ₁ _ hSopen hSI hj1,
    c • pathIntegralCoeffField g₀ 4 2 Φ₂ _ hSopen hSI hj2, fun x v => ?_⟩
  rw [← mul_sub, ricciTensor_realized_sub_eq_integral_linearizedRicci g₀ T T' hδ_lt hδ hδ'_lt hδ',
    operatorFieldApplication_smul_left, operatorFieldApplication_smul_left,
    operatorFieldApplication_smul_left, ← smul_add, ← smul_add, unitModel_smul,
    smul_apply, smul_eq_mul]
  refine congrArg (fun z : ℝ => c * z) ?_
  exact integral_eq_unitModel_pathIntegralCoeffField_three g₀
    (iteratedCovGrad g₀ 0 2 0 (T - T')) (iteratedCovGrad g₀ 0 2 1 (T - T'))
    (iteratedCovGrad g₀ 0 2 2 (T - T')) hSopen hSI hj0 hj1 hj2 x
    (tangentTupleToModel (I := I) x v) (fun s hs => hid s hs x v)
end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
