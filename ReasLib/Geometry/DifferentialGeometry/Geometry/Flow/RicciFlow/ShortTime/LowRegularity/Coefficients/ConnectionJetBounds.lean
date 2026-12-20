/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Uniform.Coefficients.TraceLipschitzBounds
import ReasLib.Geometry.DifferentialGeometry.Geometry.Flow.RicciFlow.ShortTime.LowRegularity.Action.LowerScale

/-! # Sobolev estimates for the Ricci connection coefficients

The H² bounds for the inverse metric give size and Lipschitz estimates for
every lifted slot. The Koszul operator, the metric weight, and both factors
of the second-order Ricci coefficient preserve these estimates.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Analysis.Parabolic
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

/-- Insert a metric comparison after any number of extra slots, with one
common radius for all the resulting bounds. -/
theorem metricComparisonSlot_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : ℕ, ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (fun t _ =>
        slotInsertEndoCc g (p + 1) (metricComparisonEndomorphismField g t)) ρ C B := by
  obtain ⟨Λ, hΛ, hj⟩ := metricCovDerivNorm_bddOn_le isCompact_univ 3 g g
  obtain ⟨ρ, K, hρ, hK, hinv⟩ := invCoeff_h2_lip_uniform hDim g hΛ
  refine ⟨ρ, hρ, ?_⟩
  intro p
  let C := Real.sqrt ((Module.finrank ℝ E : ℝ) ^ p) * K
  let F := slotInsertEndoCc g (p + 1) (metricComparisonEndomorphismField g g)
  let A := Real.sqrt (covariantJetNormSq g 2 F)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hbase : covariantJetNormSq g 2 F ≤ A ^ 2 :=
    (Real.sq_sqrt (covariantJetNormSq_nonneg g F)).symm.le
  refine ⟨C, C * ρ + A, hC, by positivity,
    MetricCoefficientJetBounds.of_sub_le hρ.le hC hA hbase ?_⟩
  intro T U gT gU ht hu hT hU
  have hd := (hinv g (.refl _ g hΛ) hj T U gT gU ht hu hT hU).2
  rw [show C = Real.sqrt ((Module.finrank ℝ E : ℝ) ^ p) * K from rfl, mul_assoc]
  exact covariantJetNormSq_slotInsertEndoCc_metricComparison_sub_le g gT gU p 2 hd

open RicciDeTurckLowOrder

theorem connectionDifferenceLowOrderOperator_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (fun t _ => connectionDifferenceLowOrderOperator g t)
        ρ C B := by
  obtain ⟨ρ, hρ, hslot⟩ := metricComparisonSlot_h2_bounds hDim g
  obtain ⟨C, B, hC, hB, h⟩ := hslot 1
  refine ⟨ρ, 3 / 2 * C, 3 / 2 * B, hρ, by positivity, by positivity, ?_⟩
  refine h.map (fun D => ccOperatorFieldComp g 3 3 3
    (permCoeff g connectionDifferenceLowOrderPermutation)
    (ccOperatorFieldComp g 3 3 3 D (koszulOperator g))) ?_ (K := 3 / 2) ?_
  · intro X Y
    rw [operatorFieldComposition_sub_left, operatorFieldComposition_sub_right]
  · intro X
    rw [show ((3 : ℝ) / 2) ^ 2 = 9 / 4 by norm_num]
    exact covariantJetNormSq_connectionDifferenceKernel_le g 2 X

theorem ricciConnectionPrincipalCoefficient_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (fun t _ => ricciConnectionPrincipalCoefficient g t)
        ρ C B := by
  obtain ⟨ρ, C, B, hρ, hC, hB, h⟩ := connectionDifferenceLowOrderOperator_h2_bounds hDim g
  refine ⟨ρ, Real.sqrt 3 * C, Real.sqrt 3 * B, hρ, by positivity, by positivity, ?_⟩
  refine h.map (fun X => ccOperatorFieldComp g 4 4 4
    (permCoeff g ricciConnectionDifferenceDerivativeCyclicPermutation)
    (slotExtend g 3 3 X)) ?_ (K := Real.sqrt 3) ?_
  · intro X Y
    rw [slotExtend_sub, operatorFieldComposition_sub_right]
  · intro X
    rw [covariantJetNormSq_comp_permCoeff, Real.sq_sqrt (by norm_num)]
    simpa only [hDim, Nat.cast_ofNat] using covariantJetNormSq_slotExtend_le g 3 3 (m := 2) X

theorem ricciConnectionDifferenceDerivativeMetricWeight_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (ricciConnectionDifferenceDerivativeMetricWeight g)
        ρ C B := by
  obtain ⟨ρ, hρ, hslot⟩ := metricComparisonSlot_h2_bounds hDim g
  obtain ⟨C, B, hC, hB, h⟩ := hslot 0
  obtain ⟨D, hD, hjet⟩ := hs2_low2 g 2
  obtain ⟨K, hK, hcomp, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 0 2 2 (k := 2) (.inr rfl)
  have hid : MetricCoefficientJetBounds g 2 2 (fun _ T => T) ρ D (D * ρ) := by
    constructor
    · intro T U _ _ _ _ _ _
      exact hjet (T - U)
    · intro T _ _ hT
      exact (hjet T).trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT hD) 2)
  exact ⟨ρ, K * (C * (D * ρ) + B * D), K * B * (D * ρ), hρ, by positivity, by positivity,
    h.comp hid hC hB hD (by positivity) hK hcomp⟩

theorem ricciConnectionDifferenceDerivativeTransposedCoefficient_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (ricciConnectionDifferenceDerivativeTransposedCoefficient g)
        ρ C B := by
  obtain ⟨ρ, D, _, hρ, hD, _, hw⟩ := ricciConnectionDifferenceDerivativeMetricWeight_h2_bounds hDim g
  obtain ⟨K, hK, hmono⟩ := curv_pair_h2 hDim g
  let C := 2 * (K * D)
  let F := ricciConnectionDifferenceDerivativeTransposedCoefficient g g 0
  let A := Real.sqrt (covariantJetNormSq g 2 F)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hC : 0 ≤ C := by unfold C; positivity
  have hbase : covariantJetNormSq g 2 F ≤ A ^ 2 :=
    (Real.sq_sqrt (covariantJetNormSq_nonneg g F)).symm.le
  refine ⟨ρ, C, C * ρ + A, hρ, hC, by positivity,
    MetricCoefficientJetBounds.of_sub_le hρ.le hC hA hbase ?_⟩
  intro T U gT gU ht hu hT hU
  let N := ‖ccTensorToHs g 2 2 (T - U)‖
  have hN : 0 ≤ N := norm_nonneg _
  let V := fun σ => ricciConnectionDifferenceDerivativeTransposedMonomial g gT T σ -
    ricciConnectionDifferenceDerivativeTransposedMonomial g gU U σ
  have hm (σ : Equiv.Perm (Fin 4)) : covariantJetNormSq g 2 (V σ) ≤ (K * (D * N)) ^ 2 :=
    hmono _ _ σ (D * N) (by positivity) (hw.sub_le T U gT gU ht hu hT hU)
  change covariantJetNormSq g 2 ((_ - _) - (_ - _)) ≤ _
  rw [sub_sub_sub_comm]
  exact (covariantJetNormSq_sub_le_sq g (by positivity) (by positivity)
    (hm ricciConnectionDifferenceDerivativeCyclicPermutation)
    (hm ricciConnectionDifferenceDerivativeFirstPairSwap)).trans_eq (by unfold C N; ring)

theorem ricciConnectionDifferenceTopOrderCoefficient_h2_bounds
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M) :
    ∃ ρ C B : ℝ, 0 < ρ ∧ 0 ≤ C ∧ 0 ≤ B ∧
      MetricCoefficientJetBounds g 2 2 (ricciConnectionDifferenceTopOrderCoefficient g) ρ C B := by
  obtain ⟨ρ, C, B, hρ, hC, hB, hF⟩ :=
    ricciConnectionDifferenceDerivativeTransposedCoefficient_h2_bounds hDim g
  obtain ⟨ε, D, R, hε, hD, hR, hW⟩ := ricciConnectionPrincipalCoefficient_h2_bounds hDim g
  obtain ⟨K, hK, hcomp, _⟩ :=
    exists_operatorFieldComposition_jet_estimates hDim g 4 4 2 (k := 2) (.inr rfl)
  exact ⟨min ρ ε, K * (C * R + B * D), K * B * R, lt_min hρ hε, by positivity, by positivity,
    (hF.mono (min_le_left ρ ε)).comp (hW.mono (min_le_right ρ ε)) hC hB hD hR hK hcomp⟩

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciConnectionDifferenceDerivativeTransposedCoefficient_smul
    (g gm : SmoothRiemannianMetric I M)
    (s : ℝ) (T : SmoothCcTensor g 0 2) :
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient g gm (s • T) =
      s • RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient g gm T := by
  simp only [RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedCoefficient, RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeTransposedMonomial,
    RicciDeTurckLowOrder.ricciConnectionDifferenceDerivativeMetricWeight, operatorFieldApplication_smul_right,
    curvatureDecompositionMonomialCoeffField_unitValue_smul]
  module

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
