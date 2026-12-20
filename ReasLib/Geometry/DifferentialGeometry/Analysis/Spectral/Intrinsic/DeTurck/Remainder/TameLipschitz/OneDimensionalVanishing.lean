/-
Copyright 2026 The DifferentialGeometry contributors
Released under Apache 2.0 license as described in LICENSES/DifferentialGeometry/LICENSE.
Source: https://github.com/qinz1yang/differential-geometry
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.MoserTameProduct
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.GagliardoNirenberg.ProductTwoTerm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.FiberNormJets
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.JointSmoothness
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.UniformChartBounds.FiberNorm.RawComponentBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RawComponentIdentification
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RicciRHSRealizeJet
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.RHS.ChartComponentIdentity
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.CurvatureCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurck.RHS.Realization.Section
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.OperatorField.Application
import ReasLib.Geometry.DifferentialGeometry.Geometry.Curvature.DimensionOne.Flat
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Parametric.PathIntegralFibreNorm
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.RicciDeTurck.Remainder.Coefficient.L2JetMoser
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.PrincipalCoefficientBackgroundJetBounds
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.Embedding.Tensor.ContinuousRealization
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieHigherOrderCoefficientField
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.ChartLieDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.LieCoefficientApplication
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Intrinsic.DeTurckCoefficients.LieCorrection.ChartComponents
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.Coefficient.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.FirstOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.DeTurckLie.SecondOrderTerm.L2JetBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Jet.Bounds.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Parabolic.RicciLinearization.PalatiniDecomposition.TameEstimates

open DifferentialGeometry.Geometry.Curvature

noncomputable section

open MeasureTheory Set Filter Topology Bundle Manifold DifferentialGeometry.Tensor0SBundle
    ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Manifold ContDiff

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance instCompleteSpaceE_tame : CompleteSpace E :=
  FiniteDimensional.complete ℝ E



omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] in
private lemma dim1_smul_rep (h1 : Module.finrank ℝ E = 1) (e : E) (he : e ≠ 0) (v : E) :
    ∃ c : ℝ, c • e = v :=
  exists_smul_eq_of_finrank_eq_one (K := ℝ) (V := E) h1 he v

omit [NeZero (Module.finrank ℝ E)] in
lemma dim1_domDomCongr_eq (h1 : Module.finrank ℝ E = 1) {d : ℕ}
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin d => E) ℝ) (ρ : Equiv.Perm (Fin d)) :
    ContinuousMultilinearMap.domDomCongr ρ f = f := by
  classical
  have hpos : 0 < Module.finrank ℝ E := h1 ▸ Nat.one_pos
  set b := Module.finBasis ℝ E with hb
  set e : E := b ⟨0, hpos⟩ with he_def
  have he : e ≠ 0 := b.ne_zero _
  apply ContinuousMultilinearMap.ext
  intro v
  have hrep : ∀ i : Fin d, ∃ c : ℝ, c • e = v i := fun i => dim1_smul_rep h1 e he (v i)
  choose c hc using hrep
  have hv : v = fun i => c i • e := by
    funext i
    exact (hc i).symm
  rw [ContinuousMultilinearMap.domDomCongr_apply, hv]
  have hL : (f fun i => c (ρ i) • e) = (∏ i, c (ρ i)) • f (fun _ => e) :=
    f.map_smul_univ (fun i => c (ρ i)) (fun _ => e)
  have hR : (f fun i => c i • e) = (∏ i, c i) • f (fun _ => e) :=
    f.map_smul_univ c (fun _ => e)
  rw [hL, hR, Equiv.prod_comp ρ c]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma dim1_slotPermCLM_eq (h1 : Module.finrank ℝ E = 1) {d : ℕ}
    (ρ : Equiv.Perm (Fin d)) (x : M) (D : Tensor0SBundle.Tensor0SSpace d I x) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ x D = D := by
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM_apply]
  rw [dim1_domDomCongr_eq h1 (Tensor0SBundle.Tensor0SSpace.toModel D) ρ]
  exact Tensor0SBundle.Tensor0SSpace.ofModel_toModel (𝕜 := ℝ) D

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciCometricFourTraceCLM_eq_zero_of_finrank_eq_one (h1 : Module.finrank ℝ E = 1)
    (g₁ : SmoothRiemannianMetric I M) (x : M) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCLM
      (I := I) g₁ x = 0 := by
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciCometricFourTraceCLM]
  have hF : ∀ ρ₁ ρ₂ ρ₃ : Equiv.Perm (Fin 4),
      (DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceFib
            (I := I) g₁ 2 x).comp
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ₁ x)
        + (DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceFib
            (I := I) g₁ 2 x).comp
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ₂ x)
        - DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceFib
            (I := I) g₁ 2 x
        - (DifferentialGeometry.Analysis.Spectral.DeTurck.cometricDoubleTraceFib
            (I := I) g₁ 2 x).comp
          (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.slotPermCLM (I := I) ρ₃ x)
        = 0 := by
    intro ρ₁ ρ₂ ρ₃
    apply ContinuousLinearMap.ext
    intro Z
    rw [sub_apply, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    rw [dim1_slotPermCLM_eq (I := I) h1 ρ₁ x Z, dim1_slotPermCLM_eq (I := I) h1 ρ₂ x Z,
      dim1_slotPermCLM_eq (I := I) h1 ρ₃ x Z]
    rw [zero_apply]
    abel
  rw [hF]
  rw [smul_zero]

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma dim1_linearizedRicciConnectionDifferenceOrder0CoeffField_eq_zero
    (h1 : Module.finrank ℝ E = 1) (g₀ g₁ : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField
      (I := I) (M := M) g₀ g₁ = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw
    [Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CoeffField_toSection]
  change
    (Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CometricTracedCLM
      (I := I) g₀ g₁ x) = _
  rw
    [Analysis.Parabolic.TensorSpectral.linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
  rw [ricciCometricFourTraceCLM_eq_zero_of_finrank_eq_one (I := I) h1 g₁ x]
  rw [ContinuousLinearMap.zero_comp]
  rfl

omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma dim1_ricciOrderZeroRiemannCoeff_eq_zero (h1 : Module.finrank ℝ E = 1)
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff
      (I := I) (M := M) g₀ g₁ = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.ricciOrderZeroRiemannCoeff_toSection]
  change (Tensor0SBundle.TensorRSSpace.ofCLM
      (DifferentialGeometry.Analysis.Parabolic.TensorSpectral.riemannBiContrFib (I := I) g₁ x)) = _
  have hfib : DifferentialGeometry.Analysis.Parabolic.TensorSpectral.riemannBiContrFib
      (I := I) g₁ x = 0 := by
    rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.riemannBiContrFib]
    apply ContinuousLinearMap.ext
    intro D
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective (𝕜 := ℝ)
    apply ContinuousMultilinearMap.ext
    intro v
    rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.riemannBiContrFibFixedFrame_toModel]
    have hz : ∀ a b : Fin (Module.finrank ℝ E),
        (g₁.inner x) (DifferentialGeometry.Geometry.Curvature.riemannOp
            (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g₁) x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g₁ x a x)
            (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame (I := I) g₁ x b x))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1)) *
          D.toModel ![
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
                (I := I) g₁ x a x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x
              (DifferentialGeometry.Geometry.Connection.smoothOrthoFrame
                (I := I) g₁ x b x)] = 0 := by
      intro a b
      rw [riemannOp_eq_zero_of_finrank_le_one
        (DifferentialGeometry.Geometry.Connection.LeviCivita g₁) h1.le]
      rw [map_zero, zero_apply, zero_mul]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hz a b))]
    rw [Finset.sum_const, Finset.sum_const]
    simp only [smul_zero, mul_zero]
    have : (Tensor0SBundle.Tensor0SSpace.toModel (𝕜 := ℝ)
        ((0 : Tensor0SBundle.TensorRSSpace 2 2 I x) D)) v = 0 := by
      change (Tensor0SBundle.Tensor0SSpace.toModel (𝕜 := ℝ)
        ((0 : Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x) D)) v = 0
      rw [zero_apply]
      rw [show (Tensor0SBundle.Tensor0SSpace.toModel (𝕜 := ℝ)
        (0 : Tensor0SBundle.Tensor0SSpace 2 I x)) = 0 from map_zero _]
      rfl
    rw [this]
  rw [hfib]
  rfl

end DifferentialGeometry.Analysis.Spectral

end
