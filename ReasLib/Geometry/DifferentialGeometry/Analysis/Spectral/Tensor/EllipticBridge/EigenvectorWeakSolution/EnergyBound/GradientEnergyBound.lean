/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.ChartPartial.WeakPartials
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Spectrum.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.L2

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
theorem eigenvectorResolvent_h1NormSq_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖eigenvectorResolvent (I := I) (M := M) g r s i‖ ^ 2 =
      i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ ^ 2 := by
  exact (mul_norm_sq_eq_h1Norm_tensorResolvent_sq g r s
    (tensorResolventEigenbasisVec_mem (tensorResolventL2_isCompactOperator g r s) i)).symm

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvectorResolvent_h1Norm_eq
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖eigenvectorResolvent (I := I) (M := M) g r s i‖ =
      Real.sqrt i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (eigenvectorResolvent g r s i)),
    eigenvectorResolvent_h1NormSq_eq, Real.sqrt_mul i.fst.val_pos.le,
    Real.sqrt_sq (norm_nonneg _)]

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvectorResolvent_h1Norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖eigenvectorResolvent (I := I) (M := M) g r s i‖ ≤
      Real.sqrt i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ := by
  exact (eigenvectorResolvent_h1Norm_eq g r s i).le

open DifferentialGeometry.Analysis.Spectral in
theorem tensorCovGradL2Compl_eigenvectorResolvent_l2Norm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (i : TensorEigenIdx (I := I) (M := M) g r s) :
    ‖tensorCovGradL2Compl (I := I) (M := M) g r s
        (eigenvectorResolvent (I := I) (M := M) g r s i)‖ ≤
      Real.sqrt i.fst.val *
        ‖tensorResolventEigenbasisVec (I := I) (M := M)
          (tensorResolventL2_isCompactOperator (I := I) (M := M)
            g r s) i‖ := by
  exact (tensorCovGradL2Compl_apply_norm_le g r s _).trans
    (eigenvectorResolvent_h1Norm_le g r s i)

open DifferentialGeometry.Analysis.Spectral in
/-- Apply an arbitrary continuous observation to the resolvent. The scale
is exact before applying the operator norm bound. -/
theorem norm_clm_eigenvectorResolvent_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (T : TensorH1Compl g r s →L[ℝ] F) (i : TensorEigenIdx (I := I) g r s) :
    ‖T (eigenvectorResolvent g r s i)‖ ≤ ‖T‖ * Real.sqrt i.fst.val *
      ‖tensorResolventEigenbasisVec (tensorResolventL2_isCompactOperator g r s) i‖ := by
  rw [mul_assoc, ← eigenvectorResolvent_h1Norm_eq]
  exact T.le_opNorm _

private lemma inv_mul_sqrt_eq_sqrt_inv {μ : ℝ} (hμ : 0 < μ) :
    μ⁻¹ * Real.sqrt μ = Real.sqrt μ⁻¹ := by
  have h_sqrt_pos : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  have h_sqrt_ne : Real.sqrt μ ≠ 0 := ne_of_gt h_sqrt_pos
  have hμ_ne : μ ≠ 0 := ne_of_gt hμ
  have h_mul_self : Real.sqrt μ * Real.sqrt μ = μ :=
    Real.mul_self_sqrt (le_of_lt hμ)
  rw [Real.sqrt_inv]
  field_simp
  linarith [h_mul_self]

open DifferentialGeometry.Analysis.Spectral in
theorem eigenvectorChartWeakPartial_eLpNorm_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (α : M) (P₀ : TensorCompIdx (E := E) r s)
    (k : Fin (Module.finrank ℝ E)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : TensorEigenIdx (I := I) (M := M) g r s),
      eLpNorm (eigenvectorChartWeakPartial (I := I) (M := M)
            g r s i α P₀ k) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal
            (C * Real.sqrt ((i.fst.val)⁻¹)) *
          ENNReal.ofReal
            ‖tensorResolventEigenbasisVec (I := I) (M := M)
              (tensorResolventL2_isCompactOperator (I := I) (M := M)
                g r s) i‖ := by
  let T := eigenvectorChartPartialCLM g r s α P₀ k
  refine ⟨‖T‖, norm_nonneg _, fun i => ?_⟩
  unfold eigenvectorChartWeakPartial
  change eLpNorm (eigenvectorChartPartialLp g r s i α P₀ k : EuclN → ℝ) 2
    (chartLebesgueMeasure (I := I) α) ≤ _
  rw [← Lp.enorm_def, ← ofReal_norm, eigenvectorChartPartialLp, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr i.fst.val_pos),
    ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
    (norm_clm_eigenvectorResolvent_le g r s T i) (inv_pos.mpr i.fst.val_pos).le).trans ?_)
  rw [← mul_assoc, mul_left_comm _ ‖T‖, inv_mul_sqrt_eq_sqrt_inv i.fst.val_pos]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
