/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.EnergyBound.GradientEnergyBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.Basic
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.LowerOrder.CoefficientLimits
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.Cross.RightDivergence

open DifferentialGeometry.Analysis.Spectral
noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Sobolev.Euclidean

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.Analysis.Spectral in
theorem eLpNorm_clm_eigenvectorResolvent_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M)
    (T : TensorH1Compl g r s →L[ℝ] Lp ℝ 2 (chartLebesgueMeasure (I := I) α)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : TensorEigenIdx (I := I) g r s,
      eLpNorm (T (eigenvectorResolvent g r s i)) 2 (chartLebesgueMeasure (I := I) α) ≤
        ENNReal.ofReal (C * Real.sqrt i.fst.val) *
          ENNReal.ofReal ‖tensorResolventEigenbasisVec
            (tensorResolventL2_isCompactOperator g r s) i‖ := by
  refine ⟨‖T‖, norm_nonneg _, fun i => ?_⟩
  rw [← Lp.enorm_def, ← ofReal_norm,
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  exact ENNReal.ofReal_le_ofReal (norm_clm_eigenvectorResolvent_le g r s T i)

open DifferentialGeometry.Analysis.Spectral in
lemma partialLpLimit_eq_clm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    partialLpLimit (I := I) (M := M) g r s i α P k =
      eigenvectorChartPartialCLM (I := I) (M := M) g r s α P k
        (eigenvectorResolvent (I := I) (M := M) g r s i) := by
  rw [partialLpLimit, eigenvectorChartPartialLp, smul_smul, mul_inv_cancel₀ i.fst.val_ne_zero, one_smul]

open DifferentialGeometry.Analysis.Spectral in
theorem partialLpLimit_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      eLpNorm ((partialLpLimit (I := I) (M := M)
            g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal
            (C * Real.sqrt (i.fst.val)) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
  simp only [partialLpLimit_eq_clm]
  exact eLpNorm_clm_eigenvectorResolvent_le g r s α (eigenvectorChartPartialCLM g r s α P k)

open DifferentialGeometry.Analysis.Spectral in
lemma cutoffPartialLpLimit_eq_clm
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    cutoffPartialLpLimit (I := I) (M := M) g r s i α P k =
      eigenvectorCutoffChartPartialCLM (I := I) (M := M) g r s α P k
        (eigenvectorResolvent (I := I) (M := M) g r s i) := by
  rw [cutoffPartialLpLimit, eigenvectorCutoffChartPartialLp, smul_smul, mul_inv_cancel₀ i.fst.val_ne_zero, one_smul]

open DifferentialGeometry.Analysis.Spectral in
theorem cutoffPartialLpLimit_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      eLpNorm ((cutoffPartialLpLimit (I := I) (M := M)
            g r s i α P k :
          Lp ℝ 2 (chartLebesgueMeasure (I := I) (M := M) α)) : EuclN → ℝ) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal
            (C * Real.sqrt (i.fst.val)) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
  simp only [cutoffPartialLpLimit_eq_clm]
  exact eLpNorm_clm_eigenvectorResolvent_le g r s α (eigenvectorCutoffChartPartialCLM g r s α P k)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
