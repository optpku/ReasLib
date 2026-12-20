/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.TimeDependent
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Regularity.DuhamelBootstrap

noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal NNReal InnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Analysis.Parabolic.QuasiLinear
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private abbrev metricH1 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (1 : ℝ)

private abbrev metricH2 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (2 : ℝ)

private abbrev metricThirdOrderSobolev (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 2)

private abbrev metricH4 (g : SmoothRiemannianMetric I M) :=
  TensorHs (I := I) (M := M) g 0 2 (4 : ℝ)

def orderOneH2Iso (g : SmoothRiemannianMetric I M) :
    TensorHs (I := I) (M := M) g 0 2 ((1 : ℝ) + 1) ≃ₗᵢ[ℝ]
      metricH2 (I := I) (M := M) g := by
  rw [show (1 : ℝ) + 1 = 2 by norm_num]
  exact LinearIsometryEquiv.refl ℝ _

def lowRegularityStateL2
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    timeL2 (metricH2 (I := I) (M := M) g) T :=
  (orderOneH2Iso (I := I) (M := M) g).toLinearIsometry.toContinuousLinearMap.compLpL
    2 (timeMeasure T)
      (duhamelReprL2 (I := I) (M := M)
        g 0 2 (1 : ℝ) hT 0 f hR hball)

omit [BoundarylessManifold I M] in
theorem lowRegularityState_ae
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    lowRegularityStateL2 (I := I) (M := M)
        g hT f hR hball =ᵐ[timeMeasure T]
      fun t => orderOneH2Iso (I := I) (M := M) g
        (tensorHsInclusion (I := I) (M := M)
          (g := g) (r := 0) (s := 2)
          (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
          (maximalRegularityDuhamelSolutionField (I := I) (M := M)
            (1 : ℝ) hT
            (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)) := by
  have hmap :=
    (orderOneH2Iso (I := I) (M := M) g).toLinearIsometry.toContinuousLinearMap.coeFn_compLpL
      (p := 2) (μ := timeMeasure T)
      (duhamelReprL2 (I := I) (M := M)
        g 0 2 (1 : ℝ) hT 0 f hR hball)
  have hcoe := duhamelReprL2_ae (I := I) (M := M)
    g 0 2 (1 : ℝ) hT 0 f hR hball
  have hfield := duhamelRepr_field_ae (I := I) (M := M)
    g 0 2 (1 : ℝ) hT 0 f
  filter_upwards [hmap, hcoe, hfield] with t hm hc hf
  simpa only [lowRegularityStateL2] using
    hm.trans (congrArg
      (orderOneH2Iso (I := I) (M := M) g) (hc.trans hf))

omit [BoundarylessManifold I M] in
theorem lowRegularityState_ae_le
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 (I := I) (M := M) g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion (I := I) (M := M)
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField (I := I) (M := M)
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev (I := I) (M := M) g) f t)‖ ≤ R) :
    ∀ᵐ t ∂timeMeasure T,
      ‖lowRegularityStateL2 (I := I) (M := M)
        g hT f hR hball t‖ ≤ R := by
  filter_upwards [
    lowRegularityState_ae (I := I) (M := M)
      g hT f hR hball,
    hball] with t ht hbound
  rw [ht, LinearIsometryEquiv.norm_map]
  exact hbound

def lowRegularityPrincipalSecondOrderActionTime
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev g) f t)‖ ≤ R) :
    ℝ → (metricH4 g →L[ℝ]
      metricH2 g) :=
  timeDependentPrincipalOperator g 2 2 hR (lowRegularityStateL2 g hT f hR hball)

theorem lowRegularityPrincipalSecondOrderActionTime_ae
    (g : SmoothRiemannianMetric I M) {T R : ℝ}
    (hT : 0 < T)
    (f : timeL2 (metricH1 g) T)
    (hR : 0 ≤ R)
    (hball : ∀ᵐ t ∂timeMeasure T,
      ‖tensorHsInclusion
        (g := g) (r := 0) (s := 2)
        (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
        (maximalRegularityDuhamelSolutionField
          (1 : ℝ) hT
          (0 : metricThirdOrderSobolev g) f t)‖ ≤ R) :
    lowRegularityPrincipalSecondOrderActionTime
        g hT f hR hball =ᵐ[timeMeasure T]
      fun t => lowRegularityPrincipalOperator g 2 2
        (orderOneH2Iso g
          (tensorHsInclusion
            (g := g) (r := 0) (s := 2)
            (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
            (maximalRegularityDuhamelSolutionField
              (1 : ℝ) hT
              (0 : metricThirdOrderSobolev g) f t))) := by
  have hprincipal := timeDependentPrincipalOperator_ae_eq g 2 2 hR
    (lowRegularityStateL2 g hT f hR hball) (lowRegularityState_ae_le g hT f hR hball)
  filter_upwards [hprincipal, lowRegularityState_ae g hT f hR hball] with t hp hf
  exact hp.trans (congrArg (lowRegularityPrincipalOperator g 2 2) hf)

theorem lowRegularityPrincipalSecondOrderActionTime_measurable_bounded_and_ae_eq
    (g : SmoothRiemannianMetric I M) :
    ∃ (ρ : ℝ) (C : NNReal), 0 < ρ ∧
      ∀ {R : ℝ} (hR : 0 ≤ R), R ≤ ρ →
        ∀ {T : ℝ} (hT : 0 < T)
          (f : timeL2 (metricH1 g) T)
          (hball : ∀ᵐ t ∂timeMeasure T,
            ‖tensorHsInclusion
              (g := g) (r := 0) (s := 2)
              (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
              (maximalRegularityDuhamelSolutionField
                (1 : ℝ) hT
                (0 : metricThirdOrderSobolev g) f t)‖ ≤ R),
          AEStronglyMeasurable
              (lowRegularityPrincipalSecondOrderActionTime
                g hT f hR hball)
              (timeMeasure T) ∧
            (∀ᵐ t ∂timeMeasure T,
              ‖lowRegularityPrincipalSecondOrderActionTime
                g hT f hR hball t‖ ≤ (C : ℝ) * R) ∧
            lowRegularityPrincipalSecondOrderActionTime
                g hT f hR hball =ᵐ[timeMeasure T]
              fun t => lowRegularityPrincipalOperator g 2 2
                (orderOneH2Iso g
                  (tensorHsInclusion
                    (g := g) (r := 0) (s := 2)
                    (show (1 : ℝ) + 1 ≤ (1 : ℝ) + 2 by linarith)
                    (maximalRegularityDuhamelSolutionField
                      (1 : ℝ) hT
                      (0 : metricThirdOrderSobolev g) f t))) := by
  obtain ⟨ρ, C, hρ, hdata⟩ := exists_timeDependentPrincipalOperator_bounds g 2 2
  refine ⟨ρ, C, hρ, ?_⟩
  intro R hR hRρ T hT f hball
  obtain ⟨hmeas, hbound⟩ := hdata hR hRρ
    (lowRegularityStateL2 g hT f hR hball) (lowRegularityState_ae_le g hT f hR hball)
  exact ⟨hmeas, Filter.Eventually.of_forall hbound,
    lowRegularityPrincipalSecondOrderActionTime_ae g hT f hR hball⟩

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
