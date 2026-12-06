/-
Copyright (c) 2026 Zichen Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang
-/

module

public import ReasLib.Optimization.DFP.Polar.Normalized.SingleStep

open Filter
open scoped Matrix Topology

/- dfp | Single-step fixed-input limit | DFPWolfe.MP20251124.SingleStepLimit
lem:fixed-single-limit. For an arbitrary positive definite matrix `X` with
`X₀₁ > 0`, the exact raw update of `Sτ⁻¹ X Sτ⁻¹` has eventually positive
secant scalar and converges after scaling to the displayed matrix. Only the right
limits `ζ → 1` and `η → 1` are required. The limit is positive definite with
determinant `X₀₀`.
-/
#check (_root_.DFP.Polar.Normalized.singleStepLimit :
  ∀ (a : ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ)
    (_ha : 0 < a) (_hX : X.PosDef) (_hC : 0 < X 0 1) {ζ η : ℝ → ℝ}
    (_hζ : Tendsto ζ (𝓝[>] 0) (𝓝 1)) (_hη : Tendsto η (𝓝[>] 0) (𝓝 1)),
    (∀ᶠ τ in 𝓝[>] 0,
      0 < DFP.Polar.sigmaOf
        (Matrix.diagonal ![τ⁻¹, 1] * X * Matrix.diagonal ![τ⁻¹, 1])
        (a * τ) (ζ τ) (η τ)) ∧
    Tendsto (fun τ ↦ Matrix.diagonal ![τ, 1] *
      DFP.Polar.matrixStep
        (Matrix.diagonal ![τ⁻¹, 1] * X * Matrix.diagonal ![τ⁻¹, 1])
        (a * τ) (ζ τ) (η τ) * Matrix.diagonal ![τ, 1]) (𝓝[>] 0)
      (𝓝 (RealSymmetric2.matrix (X 0 0) (X 0 0 * (X 1 1 / X 0 1 - a))
        (1 + X 0 0 * (X 1 1 / X 0 1 - a) ^ 2))) ∧
    (RealSymmetric2.matrix (X 0 0) (X 0 0 * (X 1 1 / X 0 1 - a))
      (1 + X 0 0 * (X 1 1 / X 0 1 - a) ^ 2)).PosDef ∧
    (RealSymmetric2.matrix (X 0 0) (X 0 0 * (X 1 1 / X 0 1 - a))
      (1 + X 0 0 * (X 1 1 / X 0 1 - a) ^ 2)).det = X 0 0)

#check _root_.DFP.Polar.Normalized.singleStepLimitCoordinates
#check _root_.DFP.Polar.Normalized.AngularScale.rawMatrix
#check _root_.DFP.Polar.Normalized.AngularScale.coordinates_rawMatrix
#check _root_.DFP.Polar.StageFeasibility.stateMatrix
#check _root_.DFP.Polar.StageFeasibility.continuous_stateMatrix
#check _root_.DFP.Polar.Normalized.rawMatrix_eq_congruence
#check _root_.DFP.Polar.Normalized.scaledRawUpdate_eq_linearStageMatrix
#check _root_.DFP.Polar.Normalized.linearStageSigma_eq_sigmaOf
#check _root_.DFP.Polar.Normalized.linearStageSigma_zero
#check _root_.DFP.Polar.Normalized.linearStage_tendsto
#check _root_.DFP.Polar.Normalized.linearStageSigma_tendsto
