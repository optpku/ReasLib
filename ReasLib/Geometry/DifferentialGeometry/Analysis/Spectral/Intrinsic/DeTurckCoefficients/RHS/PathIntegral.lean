/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.CovariantJetCancellation
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Set Bundle Manifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap MeasureTheory
    intervalIntegral
open scoped Topology Manifold BigOperators ContDiff

namespace DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.PDE.DeTurck.DeTurckLinearization
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [SigmaCompactSpace M] [T2Space M]
  [I.Boundaryless] [BoundarylessManifold I M]

private local instance instCompleteSpaceE : CompleteSpace E :=
  FiniteDimensional.complete ℝ E

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem rhs_top_path_joint
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ}
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ}
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    JointlySmoothCcTensorFamily g₀ 4 2 (metricPerturbationPathDomain δ δ')
      (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)) := by
  have hLie := deTurckLieSecondOrderPrincipalCoeff_metricPerturbationPath_jointSmooth
    (I := I) g₀ T T' hδ hδ'
  have hLich := linearizedRicci_secondOrderFieldLichnerowicz_jointSmooth
    (I := I) g₀ T T' hδ hδ'
  rw [funext (fun t => deTurckMetricPrincipalDefectTotal_metricPerturbationPath_eq
    g₀ T T' hδ hδ' t)]
  exact JointlySmoothCcTensorFamily.sub g₀ hLie (JointlySmoothCcTensorFamily.add g₀ hLich hLich)

def rhsTopPathIntegral
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 4 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 4 2
    (fun s => deTurckMetricPrincipalDefectTotal (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
    (metricPerturbationPathDomain δ δ') metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (rhs_top_path_joint (I := I) (M := M) g₀ T T' hδ hδ')

def ricciDeTurckRemainderZeroOrderPathIntegral
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 2 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 2 2
    (fun s => ricciDeTurckRemainderZeroOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
    (metricPerturbationPathDomain δ δ') metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (ricciDeTurckRemainderZeroOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ')

def ricciDeTurckRemainderFirstOrderPathIntegral
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    SmoothCcTensor g₀ 3 2 :=
  pathIntegralCoeffField (I := I) (M := M) g₀ 3 2
    (fun s => ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M) g₀ g_bg T T' hδ hδ' s)
    (metricPerturbationPathDomain δ δ') metricPerturbationPathDomain_isOpen
    (by
      rw [Set.uIcc_of_le zero_le_one]
      exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt)
    (ricciDeTurckRemainderFirstOrderCoefficient_path_joint (I := I) (M := M) g₀ g_bg T T' hδ hδ')

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma ricciDeTurckRemainderFirstOrderPathIntegral_toModel
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ') (x : M) :
    TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M)
          g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ').toSection x) =
      ∫ s in (0 : ℝ)..1, TensorRSSpace.toModel
        ((ricciDeTurckRemainderFirstOrderCoefficient (I := I) (M := M)
          g₀ g_bg T T' hδ hδ' s).toSection x) := by
  unfold ricciDeTurckRemainderFirstOrderPathIntegral
  exact pathIntegralCoeffField_toModel (I := I) (M := M) g₀ 3 2 _ _ _ _ _ x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Compute the increment of the full right-hand side from the two intrinsic
linearizations. Only the interior slope is used in the integral. -/
theorem unitModel_deTurckRHSAtMetricPerturbation_sub_eq_integral
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T') δ')
    (x : M) (v : Fin 2 → E) :
    unitModel g₀ 2 (deTurckRHSAtMetricPerturbation g₀ g_bg T hδ_lt hδ -
      deTurckRHSAtMetricPerturbation g₀ g_bg T' hδ'_lt hδ') x v =
      ∫ s in (0 : ℝ)..1, rhsSumSlope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) s := by
  let a := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0)
  let b := (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)
  have hR := linearizedRicciAt_intervalIntegrable g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b
  have hL := linearizedDeTurckLieAt_intervalIntegrable g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x a b
  have heq : EqOn (rhsSumSlope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x a b)
      (fun s => (-2 : ℝ) * linearizedRicciAt g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b s +
        linearizedDeTurckLieAt g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x a b s) (Ioo 0 1) := by
    intro s hs
    rw [rhsSlope_eq_lin g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x a b hs,
      ← linearizedDeTurckLieAt_eq_lieSumSlope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x a b hs]
  rw [unitModel_sub, sub_apply,
    unitModel_of_deTurckRHSSection_realize g₀ g_bg T hδ_lt hδ _ rfl,
    unitModel_of_deTurckRHSSection_realize g₀ g_bg T' hδ'_lt hδ' _ rfl,
    deTurckRicciRHS_apply, deTurckRicciRHS_apply,
    intervalIntegral.integral_congr_Ioo_of_le zero_le_one heq,
    intervalIntegral.integral_add (hR.const_mul (-2)) hL,
    intervalIntegral.integral_const_mul,
    ← ricciTensor_realized_sub_eq_integral_linearizedRicci g₀ T T' hδ_lt hδ hδ'_lt hδ' x a b,
    ← lieDerivMetricClm_realized_sub_eq_integral_linearizedDeTurckLie g₀ g_bg T T'
      hδ_lt hδ hδ'_lt hδ' x a b]
  simp only [lieDerivMetricClm_apply, a, b, smoothRiemannianMetricToInfty]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
/-- Integrate a three-term decomposition of the Ricci–DeTurck slope.
The fixed arguments need not be successive derivatives. -/
theorem deTurckRHSAtMetricPerturbation_sub_eq_of_slope
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound g₀ (ccTensorBilinSymm g₀ T') δ')
    {a b c : ℕ} {A : ℝ → SmoothCcTensor g₀ a 2} {B : ℝ → SmoothCcTensor g₀ b 2}
    {C : ℝ → SmoothCcTensor g₀ c 2}
    (U : SmoothCcTensor g₀ 0 a) (V : SmoothCcTensor g₀ 0 b) (W : SmoothCcTensor g₀ 0 c)
    {S : Set ℝ} (hS : IsOpen S) (hSI : Set.uIcc (0 : ℝ) 1 ⊆ S)
    (hA : JointlySmoothCcTensorFamily g₀ a 2 S A)
    (hB : JointlySmoothCcTensorFamily g₀ b 2 S B)
    (hC : JointlySmoothCcTensorFamily g₀ c 2 S C)
    (h : ∀ (x : M) (v w : TangentSpace I x) {s : ℝ}, s ∈ Ioo (0 : ℝ) 1 →
      rhsSumSlope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ' x v w s =
        unitModel g₀ 2 (operatorFieldApply g₀ a 2 (A s) U +
          operatorFieldApply g₀ b 2 (B s) V + operatorFieldApply g₀ c 2 (C s) W) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x v,
            tangentSpaceModelContinuousLinearEquiv (I := I) x w]) :
    deTurckRHSAtMetricPerturbation g₀ g_bg T hδ_lt hδ -
        deTurckRHSAtMetricPerturbation g₀ g_bg T' hδ'_lt hδ' =
      operatorFieldApply g₀ a 2 (pathIntegralCoeffField g₀ a 2 A S hS hSI hA) U +
      operatorFieldApply g₀ b 2 (pathIntegralCoeffField g₀ b 2 B S hS hSI hB) V +
      operatorFieldApply g₀ c 2 (pathIntegralCoeffField g₀ c 2 C S hS hSI hC) W := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = ![v 0, v 1] := by
    funext i
    fin_cases i <;> rfl
  rw [unitModel_deTurckRHSAtMetricPerturbation_sub_eq_integral]
  refine integral_eq_unitModel_pathIntegralCoeffField_three g₀ U V W hS hSI hA hB hC x
    v ?_
  intro s hs
  simpa only [ContinuousLinearEquiv.apply_symm_apply, ← hv] using
    h x ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) hs

omit [SigmaCompactSpace M] in
theorem de_turck_rhs_at_metric_perturbation_sub_eq_path_integrals
    (g₀ g_bg : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T hδ_lt hδ -
        deTurckRHSAtMetricPerturbation (I := I) g₀ g_bg T' hδ'_lt hδ' =
      operatorFieldApply (I := I) (M := M) g₀ 2 2
          (ricciDeTurckRemainderZeroOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ')
          (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T')) +
        operatorFieldApply (I := I) (M := M) g₀ 3 2
          (ricciDeTurckRemainderFirstOrderPathIntegral (I := I) (M := M) g₀ g_bg T T'
            hδ_lt hδ hδ'_lt hδ')
          (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T')) +
        operatorFieldApply (I := I) (M := M) g₀ 4 2
          (rhsTopPathIntegral (I := I) (M := M) g₀ T T'
            hδ_lt hδ hδ'_lt hδ')
          (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T')) := by
  classical
  have hSI : Set.uIcc (0 : ℝ) 1 ⊆ metricPerturbationPathDomain δ δ' := by
    rw [Set.uIcc_of_le zero_le_one]
    exact Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt
  have hSopen : IsOpen (metricPerturbationPathDomain δ δ') :=
    metricPerturbationPathDomain_isOpen
  refine deTurckRHSAtMetricPerturbation_sub_eq_of_slope g₀ g_bg T T' hδ_lt hδ hδ'_lt hδ'
    (iteratedCovGrad g₀ 0 2 0 (T - T')) (iteratedCovGrad g₀ 0 2 1 (T - T'))
    (iteratedCovGrad g₀ 0 2 2 (T - T')) hSopen hSI
    (ricciDeTurckRemainderZeroOrderCoefficient_path_joint g₀ g_bg T T' hδ hδ')
    (ricciDeTurckRemainderFirstOrderCoefficient_path_joint g₀ g_bg T T' hδ hδ')
    (rhs_top_path_joint g₀ T T' hδ hδ') ?_
  intro x v w s hs
  rw [ricciDeTurckRemainderSlope_eq_terms g₀ g_bg T T' hTsymm hT'symm hδ_lt hδ hδ'_lt hδ' x v w hs]

end DifferentialGeometry.Analysis.Spectral.DeTurckCoefficients
