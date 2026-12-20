/-
Project repository: https://github.com/optpku/ReasLib
-/

import Mathlib.Analysis.Normed.Operator.NormedSpace
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.SecondOrderSobolevBound
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Metric.SymmetricRaiseEndomorphism
import ReasLib.Geometry.DifferentialGeometry.Analysis.Sobolev.TensorHilbert.CovariantJet.Naturality

/-! # Metric perturbations acting on tensor Sobolev spaces

A symmetric metric variation acts on the first slot of a tensor. Its
second-order jet controls multiplication up to order two in dimension
three, independently of the number of remaining slots.
-/

noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.Connection
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature

variable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
      [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Raise one index of the symmetric part and insert the resulting
endomorphism in the first slot. -/
def metricPerturbationCoefficient (g : SmoothRiemannianMetric I M) (s : ℕ) :
    SmoothCcTensor g 0 2 →ₗ[ℝ] SmoothCcTensor g (s + 1) (s + 1) where
  toFun T := slotInsertEndoCc g s (symmRaiseEndo g T)
  map_add' T U := by rw [symmRaiseEndo_add, slotInsertEndoCc_add]
  map_smul' a T := by rw [symmRaiseEndo_smul, slotInsertEndoCc_smul, RingHom.id_apply]

theorem metricPerturbationCoefficient_jet_bound
    (g : SmoothRiemannianMetric I M) (s : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : SmoothCcTensor g 0 2,
      covariantJetNormSq g 2 (metricPerturbationCoefficient g s T) ≤
        (C * ‖ccTensorToHs g 2 (2 : ℝ) T‖) ^ 2 := by
  obtain ⟨K, hK, h⟩ := hs2_low2 g 2
  refine ⟨Real.sqrt ((Module.finrank ℝ E : ℝ) ^ s) * K, by positivity, fun T => ?_⟩
  rw [mul_assoc]
  exact covariantJetNormSq_slotInsertEndoCc_symmRaiseEndo_le_sq g s 2 T (h T)

/-- Bounded endomorphisms at rank `s` and Sobolev order `m`. -/
abbrev TensorHsEnd (g : SmoothRiemannianMetric I M) (s m : ℕ) :=
  TensorHs g 0 s (m : ℝ) →L[ℝ] TensorHs g 0 s (m : ℝ)

private def perturbCcLin
    (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    SmoothCcTensor g 0 2 →ₗ[ℝ] TensorHsEnd g (s + 1) m where
  toFun T := appHs g (s + 1) (s + 1) m (metricPerturbationCoefficient g s T)
  map_add' T U := by
    apply ContinuousLinearMap.ext
    intro V
    rw [map_add, appHs_add, add_apply]
  map_smul' a T := by
    apply ContinuousLinearMap.ext
    intro V
    simpa only [RingHom.id_apply, smul_apply, map_smul] using
      appHs_smul g (s + 1) (s + 1) m a (metricPerturbationCoefficient g s T) V

/-- Extension from smooth metric variations with respect to the H² norm.
The smooth-core identity below applies when `m ≤ 2`. -/
def metricPerturbationOperator (g : SmoothRiemannianMetric I M) (s m : ℕ) :
    TensorHs g 0 2 (2 : ℝ) →L[ℝ] TensorHsEnd g (s + 1) m :=
  LinearMap.extendOfNorm (σ₁₂ := RingHom.id ℝ)
    (perturbCcLin g s m) (ccToHsLin g 2 (2 : ℝ))

theorem metricPerturbationOperator_apply_smoothCore
    (hDim : Module.finrank ℝ E = 3) (g : SmoothRiemannianMetric I M)
    (s m : ℕ) (hm : m ≤ 2) (T : SmoothCcTensor g 0 2) :
    metricPerturbationOperator g s m (ccTensorToHs g 2 (2 : ℝ) T) =
      appHs g (s + 1) (s + 1) m (metricPerturbationCoefficient g s T) := by
  change ((perturbCcLin g s m).extendOfNorm (ccToHsLin g 2 (2 : ℝ)))
    (ccToHsLin g 2 (2 : ℝ) T) = perturbCcLin g s m T
  apply LinearMap.extendOfNorm_eq (ccToHsLin_dense g 2 (by positivity))
  obtain ⟨C, hC, h⟩ := appHs_norm_of_secondOrderJet hDim g (s + 1) (s + 1) m hm
  obtain ⟨K, hK, hjet⟩ := metricPerturbationCoefficient_jet_bound g s
  refine ⟨C * K, fun U => ?_⟩
  rw [mul_assoc]
  exact h _ _ (mul_nonneg hK (norm_nonneg _)) (hjet U)

end DifferentialGeometry.PDE.RicciFlow.IntrinsicSpectral

end
