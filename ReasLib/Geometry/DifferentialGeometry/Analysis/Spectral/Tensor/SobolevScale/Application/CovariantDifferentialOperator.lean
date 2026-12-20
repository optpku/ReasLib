/-
Project repository: https://github.com/optpku/ReasLib
-/

import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Application.IteratedCovariantDerivative
import ReasLib.Geometry.DifferentialGeometry.Analysis.Spectral.Tensor.SobolevScale.Parametric.ApplicationInclusion

/-! # A coefficient acting on a covariant derivative

The differential operator is the composition of differentiation and
multiplication on the spectral scale. Its restriction to smooth sections
and its compatibility across Sobolev orders hold for every derivative.
-/

noncomputable section

open Bundle Manifold
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.TensorMetric (riemannianFiberNormSq)
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

theorem tensorHsInclusion_iterCovGradHs (g : SmoothRiemannianMetric I M)
    (s j : ℕ) {k l : ℕ} {σ τ : ℝ} (h : ((k + j : ℕ) : ℝ) ≤ σ)
    (h' : ((l + j : ℕ) : ℝ) ≤ τ) (hlk : l ≤ k) (hτσ : τ ≤ σ)
    (u : TensorHs g 0 s σ) :
    tensorHsInclusion (by exact_mod_cast hlk : (l : ℝ) ≤ (k : ℝ))
        (iterCovGradHs g s j k h u) =
      iterCovGradHs g s j l h' (tensorHsInclusion hτσ u) := by
  let A := tensorHsInclusion (g := g) (r := 0) (s := s + j)
    (by exact_mod_cast hlk : (l : ℝ) ≤ (k : ℝ))
  let B := tensorHsInclusion (g := g) (r := 0) (s := s) hτσ
  refine (ccTensorToHs_denseRange g s σ).induction_on u ?_ ?_
  · exact isClosed_eq (A.continuous.comp (iterCovGradHs g s j k h).continuous)
      ((iterCovGradHs g s j l h').continuous.comp B.continuous)
  intro S
  rw [iterCovGradHs_apply_ccTensorToHs, tensorHsInclusion_ccTensorToHs,
    tensorHsInclusion_ccTensorToHs, iterCovGradHs_apply_ccTensorToHs]

/-- Multiply the `j`-fold covariant derivative by a smooth operator field.
The extension is linear in the coefficient as an operator on the Sobolev scale. -/
def covariantDifferentialOperatorHs (g : SmoothRiemannianMetric I M)
    (s c j k : ℕ) {σ : ℝ} (h : ((k + j : ℕ) : ℝ) ≤ σ) :
    SmoothCcTensor g (s + j) c →ₗ[ℝ] TensorHs g 0 s σ →L[ℝ] TensorHs g 0 c (k : ℝ) where
  toFun Φ := (appHs g (s + j) c k Φ).comp (iterCovGradHs g s j k h)
  map_add' Φ Ψ := by
    apply ContinuousLinearMap.ext
    intro U
    exact appHs_add g (s + j) c k Φ Ψ _
  map_smul' a Φ := by
    apply ContinuousLinearMap.ext
    intro U
    exact appHs_smul g (s + j) c k a Φ _

theorem covariantDifferentialOperatorHs_apply (g : SmoothRiemannianMetric I M)
    (s c j k : ℕ) {σ : ℝ} (h : ((k + j : ℕ) : ℝ) ≤ σ)
    (Φ : SmoothCcTensor g (s + j) c) (U : TensorHs g 0 s σ) :
    covariantDifferentialOperatorHs g s c j k h Φ U =
      appHs g (s + j) c k Φ (iterCovGradHs g s j k h U) := rfl

theorem covariantDifferentialOperatorHs_apply_ccTensorToHs
    (g : SmoothRiemannianMetric I M) (s c j k : ℕ)
    {σ : ℝ} (h : ((k + j : ℕ) : ℝ) ≤ σ) (Φ : SmoothCcTensor g (s + j) c)
    (U : SmoothCcTensor g 0 s) :
    covariantDifferentialOperatorHs g s c j k h Φ (ccTensorToHs g s σ U) =
      ccTensorToHs g c (k : ℝ)
        (operatorFieldApply g (s + j) c Φ (iteratedCovGrad g 0 s j U)) := by
  rw [covariantDifferentialOperatorHs_apply,
    iterCovGradHs_apply_ccTensorToHs, appHs_apply_ccTensorToHs]

/-- Control the full operator norm by bounds on the derivatives of
the coefficient up to the target order. -/
theorem covariantDifferentialOperatorHs_uniform
    (g : SmoothRiemannianMetric I M) (s c j k : ℕ)
    {σ : ℝ} (h : ((k + j : ℕ) : ℝ) ≤ σ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Φ : SmoothCcTensor g (s + j) c) (B : ℕ → ℝ),
      (∀ i, i ≤ k → 0 ≤ B i) →
      (∀ i, i ≤ k → ∀ x : M,
        riemannianFiberNormSq g (s + j) (c + i) x
          ((iteratedCovGrad g (s + j) c i Φ).toSection x) ≤ B i) →
      ‖covariantDifferentialOperatorHs g s c j k h Φ‖ ≤
        C * Real.sqrt (∑ i ∈ Finset.range (k + 1), B i) := by
  obtain ⟨C, hC, hΦ⟩ := appHs_uniform g (s + j) c k
  let D := iterCovGradHs g s j k h
  refine ⟨C * ‖D‖, by positivity, fun Φ B hB hjet => ?_⟩
  refine ((appHs g (s + j) c k Φ).opNorm_comp_le D).trans ?_
  rw [mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hΦ Φ B hB hjet) (norm_nonneg _)

theorem tensorHsInclusion_covariantDifferentialOperatorHs
    (g : SmoothRiemannianMetric I M) (s c j : ℕ) {k l : ℕ} {σ τ : ℝ}
    (h : ((k + j : ℕ) : ℝ) ≤ σ) (h' : ((l + j : ℕ) : ℝ) ≤ τ)
    (hlk : l ≤ k) (hτσ : τ ≤ σ) (Φ : SmoothCcTensor g (s + j) c)
    (u : TensorHs g 0 s σ) :
    tensorHsInclusion (by exact_mod_cast hlk : (l : ℝ) ≤ (k : ℝ))
      (covariantDifferentialOperatorHs g s c j k h Φ u) =
    covariantDifferentialOperatorHs g s c j l h' Φ (tensorHsInclusion hτσ u) := by
  simp only [covariantDifferentialOperatorHs_apply]
  rw [tensorHsInclusion_appHs g _ _ hlk,
    tensorHsInclusion_iterCovGradHs g s j h h' hlk hτσ]

end DifferentialGeometry.Analysis.Spectral

end
