/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.PrincipalOperator.Bounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.CovariantDifferentialOperator

/-! # Compatibility of principal operators on the Sobolev scale

Metric perturbation commutes with restriction in Sobolev order by density.
Intertwining is preserved by inversion whenever the two perturbations are
invertible, in particular on a common ball about the background metric.
-/

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators NNReal

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem tensorHsInclusion_metricPerturbationOperator
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (s : ℕ) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ 2)
    (T : TensorHs g 0 2 (2 : ℝ)) (U : TensorHs g 0 (s + 1) (m : ℝ)) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (metricPerturbationOperator g s m T U) =
      metricPerturbationOperator g s n T
        (tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) U) := by
  refine (ccTensorToHs_denseRange g 2 (2 : ℝ)).induction_on T ?_ ?_
  · exact isClosed_eq
      ((tensorHsInclusion _).continuous.comp
        ((metricPerturbationOperator g s m).continuous.clm_apply continuous_const))
      ((metricPerturbationOperator g s n).continuous.clm_apply continuous_const)
  intro S
  rw [metricPerturbationOperator_apply_smoothCore hDim g s m hm,
    metricPerturbationOperator_apply_smoothCore hDim g s n (hnm.trans hm),
    tensorHsInclusion_appHs g _ _ hnm]

theorem tensorHsInclusion_inverseMetricPerturbationCorrection
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (s : ℕ) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ 2)
    (T : TensorHs g 0 2 (2 : ℝ))
    (hU : IsUnit (1 + metricPerturbationOperator g s m T))
    (hV : IsUnit (1 + metricPerturbationOperator g s n T))
    (U : TensorHs g 0 (s + 1) (m : ℝ)) :
    tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))
        (inverseMetricPerturbationCorrection g s m T U) =
      inverseMetricPerturbationCorrection g s n T
        (tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ)) U) := by
  simp only [inverseMetricPerturbationCorrection, sub_apply,
    one_apply_eq_self, map_sub]
  congr 1
  refine ContinuousLinearMap.map_ringInverse_apply_of_intertwine _ _ _ hU hV ?_ U
  intro V
  simp only [add_apply, one_apply_eq_self, map_add,
    tensorHsInclusion_metricPerturbationOperator hDim g s hnm hm]

theorem lowRegularityPrincipalOperators_commute
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (s : ℕ) {n m : ℕ} (hnm : n ≤ m) (hm : m ≤ 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ T, ‖T‖ ≤ ρ →
      (tensorHsInclusion (by exact_mod_cast hnm : (n : ℝ) ≤ (m : ℝ))).comp
          (lowRegularityPrincipalOperator g s m T) =
        (lowRegularityPrincipalOperator g s n T).comp
          (tensorHsInclusion (by exact_mod_cast Nat.add_le_add_right hnm 2 :
            ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ))) := by
  obtain ⟨ρ, _, hρ, h₁, _⟩ := lowRegularityPrincipalOperator_bounds g s m
  obtain ⟨σ, _, hσ, h₂, _⟩ := lowRegularityPrincipalOperator_bounds g s n
  refine ⟨min ρ σ, lt_min hρ hσ, fun T hT => ?_⟩
  have hU : IsUnit (1 + metricPerturbationOperator g (s + 1) m T) :=
    Ring.isUnit_one_add_of_norm_lt_one (x := metricPerturbationOperator g (s + 1) m T)
      ((h₁ T (hT.trans (min_le_left _ _))).1.trans_lt (by norm_num : (1 : ℝ) / 2 < 1))
  have hV : IsUnit (1 + metricPerturbationOperator g (s + 1) n T) :=
    Ring.isUnit_one_add_of_norm_lt_one (x := metricPerturbationOperator g (s + 1) n T)
      ((h₂ T (hT.trans (min_le_right _ _))).1.trans_lt (by norm_num : (1 : ℝ) / 2 < 1))
  apply ContinuousLinearMap.ext
  intro U
  simp only [lowRegularityPrincipalOperator, ContinuousLinearMap.comp_apply]
  rw [tensorHsInclusion_appHs g _ _ hnm,
    tensorHsInclusion_inverseMetricPerturbationCorrection hDim g _ hnm hm T hU hV,
    tensorHsInclusion_iterCovGradHs g s 2 le_rfl le_rfl hnm
      (by exact_mod_cast Nat.add_le_add_right hnm 2 : ((n + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ))]

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
