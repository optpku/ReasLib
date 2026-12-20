/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.PartitionOfUnityChartKernel
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.EigenvectorWeakSolution.CovariantDerivative.PartitionOfUnityLeibniz
import ReasLib.MeasureTheory.Function.LpSpace.SmoothLinearCombination
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.TensorRegularity.CovDeriv.ComponentFormula
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.Estimates.ChristoffelCorrection.ChristoffelBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.EllipticBridge.Representation.TensorReprFromFrame
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal NNReal BigOperators
  RealInnerProductSpace InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- Localizing commutes with the algebraic correction of a covariant derivative. -/
lemma localized_lowerOrderTerm_eq_sum
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (S : SmoothCcTensor g r s) (α : M)
    (m : Fin (Module.finrank ℝ E))
    (Idx : Fin r → Fin (Module.finrank ℝ E)) (Jdx : Fin s → Fin (Module.finrank ℝ E))
    (χ : M → ℝ) (F : TensorCompIdx (E := E) r s → EuclN → ℝ)
    {y : EuclN} (hy : y ∈ chartTargetEuclid (I := I) α)
    (hF : ∀ p, F p y = chartPushedRaw I α χ y *
      chartPushedRaw I α (tensorChartComponentRaw g r s S α p.1 p.2) y) :
    chartPushedRaw I α χ y * covDerivLowerOrderTerm g r s S α m Idx Jdx y =
      ∑ p, covDerivLowerOrderCoeff g r s α m Idx p.1 Jdx p.2 y * F p y := by
  rw [covDerivComponent_lowerOrder_eq_linearCombination g r s S α m Idx Jdx y, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [hF p, chartPushedRaw_apply_of_mem (I := I) α
    (tensorChartComponentRaw g r s S α p.1 p.2) hy, mul_left_comm]

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
/-- Only the common compact support and an L² estimate on the localized
components enter the bound for the Christoffel correction. -/
theorem exists_const_sum_eLpNorm_localized_lowerOrder_le
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) (χ : M → ℝ)
    {K : Set EuclN} (hK : IsCompact K) (hs : K ⊆ chartTargetEuclid (I := I) α)
    (F : SmoothCcTensor g r s → TensorCompIdx (E := E) r s → EuclN → ℝ)
    (hF : ∀ S p y, y ∈ chartTargetEuclid (I := I) α → F S p y =
      chartPushedRaw I α χ y * chartPushedRaw I α (tensorChartComponentRaw g r s S α p.1 p.2) y)
    (hz : ∀ S p y, y ∉ K → F S p y = 0)
    {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ S p, eLpNorm (F S p) 2 (chartLebesgueMeasure (I := I) α) ≤
      ENNReal.ofReal D * ENNReal.ofReal ‖S‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensorH1 g r s)
      (Idx : Fin r → Fin (Module.finrank ℝ E)) (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      ∑ m : Fin (Module.finrank ℝ E),
        eLpNorm (fun y => chartPushedRaw I α χ y *
          covDerivLowerOrderTerm g r s S.toCcTensor α m Idx Jdx y)
          2 (chartLebesgueMeasure (I := I) α) ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  classical
  let A := fun S : SmoothCcTensorH1 g r s => (‖S‖₊ : ℝ≥0∞)
  let μ := chartLebesgueMeasure (I := I) α
  let B := ENNReal.HasPolynomialBound (fun _ => 1) A
  let u := fun p : TensorCompIdx (E := E) r s => fun S : SmoothCcTensorH1 g r s => F S.toCcTensor p
  have hu (p) : B (fun S => eLpNorm (u p S) 2 μ) := by
    refine ENNReal.HasPolynomialBound.of_uniform hd fun S => (h S.toCcTensor p).trans ?_
    exact mul_le_mul' le_rfl S.ofReal_tensorL2Norm_le
  let L := fun (P : TensorCompIdx (E := E) r s) m (S : SmoothCcTensorH1 g r s) y =>
    chartPushedRaw I α χ y * covDerivLowerOrderTerm g r s S.toCcTensor α m P.1 P.2 y
  have hb (P : TensorCompIdx (E := E) r s) : B (fun S => ∑ m, eLpNorm (L P m S) 2 μ) := by
    refine ENNReal.HasPolynomialBound.sum _ (fun m _ => ?_) (fun _ => le_rfl)
    let c := fun p : TensorCompIdx (E := E) r s =>
      covDerivLowerOrderCoeff g r s α m P.1 p.1 P.2 p.2
    have hx := ENNReal.HasPolynomialBound.eLpNorm_sum (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (fun _ => le_rfl) (fun p S y => c p y • u p S y) (fun p =>
        (hu p).eLpNorm_smul_of_ae_zero_off hK hK.measurableSet
          ((covDerivLowerOrderCoeff_contDiffOn g r s α m P.1 p.1 P.2 p.2).continuousOn.mono hs)
          (fun S => Eventually.of_forall fun y => hz S.toCcTensor p y))
    refine hx.mono fun S => le_of_eq (eLpNorm_congr_ae ?_)
    filter_upwards [ae_restrict_mem (chartTargetEuclid_isOpen (I := I) α).measurableSet] with y hy
    exact localized_lowerOrderTerm_eq_sum g r s S.toCcTensor α m P.1 P.2 χ (F S.toCcTensor)
      hy (fun p => hF _ p y hy)
  obtain ⟨C, hC, hC'⟩ := ENNReal.HasPolynomialBound.uniform_finite hb
  exact ⟨C, hC, fun S i j => hC' S (i, j)⟩

omit [CompleteSpace E] [NeZero (Module.finrank ℝ E)] in
theorem exists_const_sum_eLpNorm_pou_covDerivLowerOrderTerm_le_uniform
    (g : SmoothRiemannianMetric I M) (r s : ℕ) (α : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : SmoothCcTensorH1 g r s)
      (Idx : Fin r → Fin (Module.finrank ℝ E))
      (Jdx : Fin s → Fin (Module.finrank ℝ E)),
      ∑ m : Fin (Module.finrank ℝ E),
        eLpNorm
          (fun y : EuclN =>
            chartPushedRaw (I := I) (M := M) α
                (⇑(chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯)) y *
              covDerivLowerOrderTerm (I := I) (M := M) g r s S.toCcTensor α
                m Idx Jdx y) 2
          ((volume : Measure EuclN).restrict
            (chartTargetEuclid (I := I) (M := M) α))
        ≤ ENNReal.ofReal C * (‖S‖₊ : ℝ≥0∞) := by
  obtain ⟨C, hC, h⟩ := tensorChartComponent_eLpNorm_le_uniform g r s α
  exact exists_const_sum_eLpNorm_localized_lowerOrder_le g r s α (chartAtlasPOU I M α)
    (chartCutoffSupport_isCompact (I := I) α) (chartCutoffSupport_subset_target (I := I) α)
    (fun S p => tensorChartComponent g r s S α p.1 p.2)
    (fun S p _ hy => tensorChartComponent_eq_chartPushedRaw_pou_mul_chartPushedRaw_raw_on_target
      g r s S α p.1 p.2 hy)
    (fun S p _ hy => tensorChartComponent_eq_zero_off_chartCutoffSupport g r s S α p.1 p.2 hy)
    hC (fun S p => h S p.1 p.2)

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
