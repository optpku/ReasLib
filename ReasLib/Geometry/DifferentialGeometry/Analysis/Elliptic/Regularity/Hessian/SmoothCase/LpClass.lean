/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.Hessian.Chart.ChristoffelCorrection

noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function FiberBundle
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace HessianBridgeSmoothLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid chartTargetEuclid_isOpen
open DifferentialGeometry.Analysis.Laplacian.HessianLpClass
open DifferentialGeometry.Analysis.Laplacian.HessianPairingChart
open DifferentialGeometry.Analysis.Laplacian.HessianPairingLapDom
open DifferentialGeometry.Analysis.Laplacian.HessianBridge
open DifferentialGeometry.Analysis.Laplacian.HessianTensorChartSmooth
open DifferentialGeometry.Analysis.Laplacian.HessianChartInvariance
open DifferentialGeometry.Analysis.Laplacian.HessianChartAlphaMatrix
open DifferentialGeometry.Analysis.Laplacian.HessianChartAlphaFrobenius
open DifferentialGeometry.Analysis.Laplacian.HessianChartAlphaLp
open DifferentialGeometry.Analysis.Laplacian.HessianChartAlphaChristoffelDischarge
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [CompactSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]

omit [NeZero (Module.finrank ℝ E)] in
theorem perChartAeTransferable_smoothCase
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (α : M) :
    hessPairingMChartContribution (I := I) (M := M) g φ α
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
      =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => (chartAtlasPOU I M α : M → ℝ) x *
        smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v
          ((toEuclidean (E := E)) (extChartAt I α x))) := by
  classical
  have h_chart_ae := hessPairingChartLocal_smoothCase_aeEq_smoothEuclidPairing
    (I := I) (M := M) g α φ v
  set badSet : Set EuclN :=
    { y : EuclN |
        hessPairingChartLocal (I := I) (M := M) g α φ
            (u_h := smoothToH1Compl (I := I) (M := M) g v) y ≠
          smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v y } with hbadSet_def
  have h_bad_null : ((volume : Measure EuclN).restrict
      (chartTargetEuclid (I := I) (M := M) α)) badSet = 0 := h_chart_ae
  obtain ⟨N, h_bad_sub_N, hN_meas, hN_null_restricted⟩ :=
    exists_measurable_superset_of_null h_bad_null
  have hN_null : (volume : Measure EuclN)
      (N ∩ chartTargetEuclid (I := I) (M := M) α) = 0 := by
    rw [MeasureTheory.Measure.restrict_apply hN_meas] at hN_null_restricted
    exact hN_null_restricted
  have hpre_null := riemannianVolumeMeasure_pullback_null
    (I := I) (M := M) g α hN_meas hN_null
  rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
  refine MeasureTheory.measure_mono_null ?_ hpre_null
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx
  by_cases hx_source : x ∈ (chartAt H α).source
  · refine ⟨hx_source, ?_⟩
    simp only [Set.mem_ofPred_eq]
    by_contra h_not_in_N
    have h_y_in_target :
        (toEuclidean (E := E)) ((extChartAt I α) x) ∈
          chartTargetEuclid (I := I) (M := M) α := by
      refine ⟨(extChartAt I α) x, ?_, rfl⟩
      have h_source_ext : x ∈ (extChartAt I α).source := by
        rwa [extChartAt_source_eq_chartAt_source]
      exact (extChartAt I α).map_source h_source_ext
    have h_y_not_bad :
        (toEuclidean (E := E)) ((extChartAt I α) x) ∉ badSet := fun hyb =>
      h_not_in_N (h_bad_sub_N hyb)
    have h_chart_agree :
        hessPairingChartLocal (I := I) (M := M) g α φ
            (u_h := smoothToH1Compl (I := I) (M := M) g v)
            ((toEuclidean (E := E)) ((extChartAt I α) x)) =
          smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v
            ((toEuclidean (E := E)) ((extChartAt I α) x)) := by
      by_contra hne
      exact h_y_not_bad hne
    apply hx
    rw [hessPairingMChartContribution_eq_on_source (I := I) (M := M) g φ α
      (u_h := smoothToH1Compl (I := I) (M := M) g v)]
    rw [h_chart_agree]
  · exfalso
    apply hx
    rw [hessPairingMChartContribution_zero_off_source (I := I) (M := M) g φ α
      (u_h := smoothToH1Compl (I := I) (M := M) g v) hx_source]
    have h_pou_subord :
        tsupport ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) ⊆
          (chartAt H α).source :=
      DifferentialGeometry.Integral.Measure.chartAtlasPOU_isSubordinate I M α
    have hx_notsupp : x ∉ tsupport
        ((chartAtlasPOU I M α : C^∞⟮I, M; ℝ⟯) : M → ℝ) := fun h => hx_source (h_pou_subord h)
    have hρ_zero : (chartAtlasPOU I M α : M → ℝ) x = 0 :=
      image_eq_zero_of_notMem_tsupport hx_notsupp
    rw [hρ_zero]
    ring

omit [NeZero (Module.finrank ℝ E)] in
theorem hessPairingMOnLapDom_aeEq_pou_weighted_euclid_pairing_smoothCase
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g) :
    hessPairingMOnLapDom (I := I) (M := M) g φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
      =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      (fun x : M => ∑ α ∈ chartAtlasPOUFinset (I := I) (M := M),
        (chartAtlasPOU I M α : M → ℝ) x *
          smoothEuclidHessianPairingChart (I := I) (M := M) g α φ v
            ((toEuclidean (E := E)) (extChartAt I α x))) :=
  hessPairingMOnLapDom_aeEq_sum g φ _ (fun α _ => perChartAeTransferable_smoothCase g φ v α)

theorem hessPairingMOnLapDom_aeEq_hessPairingChart_smoothCase_of_discharge
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_discharge : christoffelDischargeSmoothCase (I := I) (M := M) g φ v) :
    hessPairingMOnLapDom (I := I) (M := M) g φ
        (u_h := smoothToH1Compl (I := I) (M := M) g v)
      =ᵐ[riemannianVolumeMeasure (I := I) (M := M) g]
      hessPairingChart (I := I) g φ
        (SmoothScalar.toContMDiffMap (I := I) (g := g) v) := by
  exact (hessPairingMOnLapDom_aeEq_pou_weighted_euclid_pairing_smoothCase g φ v).trans
    (Eventually.of_forall (pou_weighted_euclid_pairing_eq_hessPairingChart_pointwise_of_discharge
      g φ v h_discharge))

theorem hessPairingLpOnLapDom_eq_hessPairingSmoothLp_smoothCase_of_discharge
    (g : SmoothRiemannianMetric I M) (φ : C^∞⟮I, M; ℝ⟯) (v : SmoothScalar g)
    (h_discharge : christoffelDischargeSmoothCase (I := I) (M := M) g φ v) :
    hessPairingLpOnLapDom (I := I) (M := M) g φ
        (smoothToH1Compl_mem_laplacianDomain (I := I) (M := M) v) =
      hessPairingSmoothLp (I := I) (M := M) g φ v :=
  hessPairingLpOnLapDom_eq_hessPairingSmoothLp_of_globalHypothesis g φ v
    (hessPairingMOnLapDom_aeEq_hessPairingChart_smoothCase_of_discharge g φ v h_discharge)

end HessianBridgeSmoothLp
end Laplacian
end Analysis
end DifferentialGeometry

end
