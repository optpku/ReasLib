/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.SpectralDiscrepancy

/-!
# Theorem 7.27. Regularization parameter choice for the discrepancy principle

The three regimes give asymptotic equivalents along `Filter.atTop` for
Tikhonov regularization. The nonsaturated benchmark has exponent `p / (p + q)`.
The critical benchmark is eventually the small positive root of the logarithmic
profile equation. The saturated benchmark has exponent `p / (2 * p + 1)`
and uses the squared adjoint source norm `‖f_true‖_{K*}^2`.

The pointwise discrepancy equation (7.90) sets the squared reconstruction
residual divided by the positive sample size equal to the noise variance.
The asymptotic theorem assumes the separate renormalized spectral balance
`SequenceModel.HasBalance` of convergent scalar series and eventual positivity.
-/

public section

namespace TikhonovDiscrepancy

universe u v

variable (b c p q σ : ℝ) (alphaDiscrep : ℕ → ℝ) in
/-- Theorem 7.27 (2). In the critical regime, the exact renormalized spectral
balance gives the canonical small logarithmic-root benchmark. -/
theorem isEquivalent_critical
    (h_balance : SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_critical : p - q = -1) :
    Asymptotics.IsEquivalent Filter.atTop alphaDiscrep (betaDiscrep b c p σ) := by
  exact SequenceModel.critical h_b h_c h_p h_q h_σ h_critical h_balance

/- vogel | Chap07.Theorem_7_27 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_27
The three discrepancy-parameter asymptotic equivalents for Tikhonov regularization. -/
#check (_root_.TikhonovDiscrepancy.parameterAsymptotics :
  ∀ {H : Type u} {F : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (K : ℕ → H →L[ℝ] F)
    (S : (n : ℕ) → ContinuousLinearMap.SingularSystem (K n))
    (h_length : ∀ n, (S n).length = ⊤)
    (fTrue : H) (b c p q σ : ℝ)
    (alphaDiscrep : ℕ → ℝ) (normKStarSq : ℝ),
    SequenceModel.HasBalance b c p q σ alphaDiscrep →
    (S 0).HasAlgebraicSingularValueSquareDecay (h_length 0) c p →
    (S 0).HasAlgebraicFourierCoefficientSquareDecay (h_length 0) fTrue b q →
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ →
    (p - q < -1 → HasSourceConditionNormSq S h_length fTrue normKStarSq) →
    (p - q < -1 → 0 < normKStarSq) →
    ParameterAsymptotics b c p q σ alphaDiscrep normKStarSq)

end TikhonovDiscrepancy
