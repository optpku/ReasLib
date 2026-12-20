/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.ChartBilinear.H1ComplFromDom
import ReasLib.MeasureTheory.Function.LpConvergence
import ReasLib.Geometry.DifferentialGeometry.Analysis.Elliptic.Regularity.H1Compl.GradientH1LipschitzBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Euclidean.WeakDerivative.Closedness
import Mathlib.MeasureTheory.Function.LpSpace.Basic


noncomputable section

open Bundle Manifold Set MeasureTheory Filter Topology Function
open scoped Manifold Topology ContDiff Matrix InnerProductSpace BigOperators
  RealInnerProductSpace ENNReal NNReal

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace ChartPushedWeakPartialOnVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Laplacian.MetricExtension
  hiding chartTargetEuclid
open DifferentialGeometry.Analysis.Laplacian.ChartBilinearH1Compl
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitz
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientLipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplGradientH1LipschitzBound
open DifferentialGeometry.Analysis.Laplacian.H1ComplToLpChartBridge
open DifferentialGeometry.Analysis.Laplacian.H1ComplWeakPartialLimit
open DifferentialGeometry.Analysis.Sobolev.Chart

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

local notation "EuclN" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [T2Space M] [CompactSpace M] in
theorem eLpNorm_volume_restrict_le_eLpNorm_chartPulledWeighted_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : EuclN → ℝ),
      eLpNorm f 2 ((volume : Measure EuclN).restrict K) ≤
        ENNReal.ofReal C *
          eLpNorm f 2 ((chartPulledWeightedMeasure (I := I) g α).restrict
            (chartTargetEuclid (I := I) (M := M) α)) := by
  exact eLpNorm_volume_restrict_le_euclideanChartMeasure g α hK_compact hK_in 2

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedWeakPartialLp_smoothToH1Compl_eq_partial
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g) :
    ((chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
        (smoothToH1Compl (I := I) (M := M) g v)) : EuclN → ℝ) =ᵐ[
      (chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α)]
      chartPushedPartial (I := I) (M := M) g α j v := by
  have h_identity := chartPushedWeakPartialLp_smoothToH1Compl
    (I := I) (M := M) g α j
    (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) v
  rw [h_identity]
  unfold chartPushedPartialLp
  exact MeasureTheory.MemLp.coeFn_toLp _

omit [NeZero (Module.finrank ℝ E)] in
theorem chartPushedWeakPartialLp_locally_memLp
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (u_h : H1Compl g)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    MemLp (((chartPushedWeakPartialLp (I := I) (M := M) g α j
      (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
     ) : EuclN → ℝ))
      2 ((volume : Measure EuclN).restrict K) := by
  obtain ⟨C, _, h⟩ := volume_restrict_le_smul_euclideanChartMeasure g α hK_compact hK_in
  exact (Lp.memLp _).of_measure_le_smul ENNReal.ofReal_ne_top h

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushed_lp_tendsto_of_smoothApprox
    (g : SmoothRiemannianMetric I M) (α : M)
    {u_h : H1Compl g} {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n)) atTop (𝓝 u_h)) :
    Tendsto (fun n => eLpNorm
      (fun y =>
        chartPushed (I := I) (M := M) (chartAtlasPOU I M) α (v n).toFun y -
          chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
            (((H1ComplToLp (I := I) (M := M) g u_h)) : M → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))) atTop (𝓝 0) := by
  have h := ((H1ComplToLp g).continuous.tendsto u_h).comp h_tendsto
  apply chartPushed_tendsto_chartPulledWeightedMeasure g α
    (fun n => (v n).smooth.continuous.measurable) (Lp.stronglyMeasurable _).measurable
  refine h.eLpNorm_sub_of_ae_eq (fun n => ?_) (EventuallyEq.refl _ _)
  rw [Function.comp_apply, H1ComplToLp_smoothToH1Compl]
  exact MemLp.coeFn_toLp (v n).memLp_two

omit [NeZero (Module.finrank ℝ E)] in
private lemma chartPushedWeakPartial_lp_tendsto_of_smoothApprox
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    {u_h : H1Compl g} {v : ℕ → SmoothScalar g}
    (h_tendsto : Tendsto (fun n =>
      smoothToH1Compl (I := I) (M := M) g (v n)) atTop (𝓝 u_h)) :
    Tendsto (fun n => eLpNorm
      (fun y =>
        chartPushedPartial (I := I) (M := M) g α j (v n) y -
          ((chartPushedWeakPartialLp (I := I) (M := M) g α j
            (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j)
            u_h) : EuclN → ℝ) y) 2
      ((chartPulledWeightedMeasure (I := I) g α).restrict
        (chartTargetEuclid (I := I) (M := M) α))) atTop (𝓝 0) := by
  have h := chartPushedWeakPartialLp_continuous g α j
    (chartPushedPartialLipschitzCanonical g α j)
  exact ((h.tendsto u_h).comp h_tendsto).eLpNorm_sub_of_ae_eq
    (fun n => chartPushedWeakPartialLp_smoothToH1Compl_eq_partial g α j (v n))
    (EventuallyEq.refl _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
private lemma chartPushed_eqOn_chartTarget_smoothChartExt
    (g : SmoothRiemannianMetric I M) (α : M) (v : SmoothScalar g) :
    Set.EqOn (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun)
      (smoothChartExt (I := I) (M := M) g α v)
      (chartTargetEuclid (I := I) (M := M) α) := by
  intro y hy
  classical
  have h_toE_symm_in : (toEuclidean (E := E)).symm y ∈ (extChartAt I α).target := by
    rcases hy with ⟨w, hw_target, hwy⟩
    have h_eq : (toEuclidean (E := E)).symm y = w := by
      rw [← hwy]; exact (toEuclidean (E := E)).symm_apply_apply w
    rw [h_eq]; exact hw_target
  rw [smoothChartExt_apply_of_mem_target (I := I) (M := M) g α v h_toE_symm_in]
  unfold chartPushed
  rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma hasWeakPartialDeriv_chartPushedPartial_smooth
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (v : SmoothScalar g)
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    (hΩ_in : Ω ⊆ chartTargetEuclid (I := I) (M := M) α) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (chartPushedPartial (I := I) (M := M) g α j v)
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun) Ω := by
  classical
  intro φ hφ_smooth hφ_support hφ_sub
  have h_chartTarget_eqOn := chartPushed_eqOn_chartTarget_smoothChartExt (I := I) (M := M) g α v
  have h_eq_on : Set.EqOn (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun)
      (smoothChartExt (I := I) (M := M) g α v) Ω :=
    h_chartTarget_eqOn.mono hΩ_in
  have h_partial_eq_on : Set.EqOn (chartPushedPartial (I := I) (M := M) g α j v)
      (smoothChartExtPartial (I := I) (M := M) g α j v) Ω := by
    intro y hy
    exact chartPushedPartial_eq_smoothChartExtPartial_on_target
      (I := I) (M := M) g α j v (hΩ_in hy)
  have h_smooth_contDiff : ContDiff ℝ ∞ (smoothChartExt (I := I) (M := M) g α v) :=
    smoothChartExt_contDiff (I := I) (M := M) g α v
  have h_smooth_C1 : ContDiff ℝ 1 (smoothChartExt (I := I) (M := M) g α v) :=
    h_smooth_contDiff.of_le (by norm_cast)
  have h_weak_smooth :
      DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
        (fun y => (fderiv ℝ (smoothChartExt (I := I) (M := M) g α v) y)
          (EuclideanSpace.single j 1))
        (smoothChartExt (I := I) (M := M) g α v) Ω :=
    DeGiorgi.HasWeakPartialDeriv.of_contDiff hΩ_open h_smooth_C1
  have h_identity := h_weak_smooth φ hφ_smooth hφ_support hφ_sub
  have h_LHS_eq :
      ∫ x in Ω, chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun x *
          (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
        ∫ x in Ω, smoothChartExt (I := I) (M := M) g α v x *
          (fderiv ℝ φ x) (EuclideanSpace.single j 1) := by
    apply setIntegral_congr_fun hΩ_open.measurableSet
    intro x hx
    simp only
    rw [h_eq_on hx]
  have h_RHS_eq :
      ∫ x in Ω, chartPushedPartial (I := I) (M := M) g α j v x * φ x =
        ∫ x in Ω, smoothChartExtPartial (I := I) (M := M) g α j v x * φ x := by
    apply setIntegral_congr_fun hΩ_open.measurableSet
    intro x hx
    simp only
    rw [h_partial_eq_on hx]
  change ∫ x in Ω, chartPushed (I := I) (M := M) (chartAtlasPOU I M) α v.toFun x *
        (fderiv ℝ φ x) (EuclideanSpace.single j 1) =
      -∫ x in Ω, chartPushedPartial (I := I) (M := M) g α j v x * φ x
  rw [h_LHS_eq, h_RHS_eq]
  unfold smoothChartExtPartial
  exact h_identity

omit [NeZero (Module.finrank ℝ E)] in
theorem hasWeakPartialDeriv_chartPushedWeakPartialLp_on_compact
    (g : SmoothRiemannianMetric I M) (α : M)
    (j : Fin (Module.finrank ℝ E))
    (u_h : H1Compl g)
    {Ω : Set EuclN} (hΩ_open : IsOpen Ω)
    {K : Set EuclN} (hK_compact : IsCompact K)
    (hΩ_in_K : Ω ⊆ K)
    (hK_in : K ⊆ chartTargetEuclid (I := I) (M := M) α) :
    DeGiorgi.HasWeakPartialDeriv (d := Module.finrank ℝ E) j
      (((chartPushedWeakPartialLp (I := I) (M := M) g α j
        (chartPushedPartialLipschitzCanonical (I := I) (M := M) g α j) u_h
       ) : EuclN → ℝ))
      (chartPushed (I := I) (M := M) (chartAtlasPOU I M) α
        ((H1ComplToLp (I := I) (M := M) g u_h) : M → ℝ)) Ω := by
  obtain ⟨v, hv⟩ := ChartBilinearH1ComplFromDom.exists_smooth_approx_seq g u_h
  obtain ⟨C, _, hK⟩ := volume_restrict_le_smul_euclideanChartMeasure g α hK_compact hK_in
  have hΩ := (Measure.restrict_mono_set volume hΩ_in_K).trans hK
  have transfer {f : EuclN → ℝ} (h : MemLp f 2
      ((chartPulledWeightedMeasure g α).restrict (chartTargetEuclid (I := I) α))) :
      MemLp f 2 (volume.restrict Ω) :=
    h.of_measure_le_smul ENNReal.ofReal_ne_top hΩ
  refine DifferentialGeometry.Analysis.Sobolev.Euclidean.hasWeakPartialDeriv_of_tendsto_eLpNorm
    (p := 2) (by norm_num) j
    (u_n := fun n => chartPushed (chartAtlasPOU I M) α (v n).toFun)
    (g_n := fun n => chartPushedPartial g α j (v n))
    (fun n => transfer (chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
      g α (v n).smooth.continuous.measurable (v n).memLp_two))
    (fun n => transfer (chartPushedPartial_memLp g α j (v n)))
    (transfer (chartPushed_memLp_chartPulledWeightedMeasure_restrict_of_memLp
      g α (Lp.stronglyMeasurable _).measurable (Lp.memLp _)))
    (transfer (Lp.memLp _)) (fun n => hasWeakPartialDeriv_chartPushedPartial_smooth
      g α j (v n) hΩ_open (hΩ_in_K.trans hK_in)) ?_ ?_
  · exact tendsto_eLpNorm_zero_of_measure_le_smul
      (chartPushed_lp_tendsto_of_smoothApprox g α hv) ENNReal.ofReal_ne_top hΩ
  · exact tendsto_eLpNorm_zero_of_measure_le_smul
      (chartPushedWeakPartial_lp_tendsto_of_smoothApprox g α j hv) ENNReal.ofReal_ne_top hΩ

end ChartPushedWeakPartialOnVolume
end Laplacian
end Analysis
end DifferentialGeometry

end
