/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PredictiveRisk.Discrepancy

/-! Remark 7.28.

Comparing the critical discrepancy benchmark from Theorem 7.27 with the
predictive-risk discussion around `(7.86)`, the source says that the
predictive-risk parameter sequence `α_P` and the discrepancy-principle
sequence `α_discrep` decay at the same rate as `n → ∞`.

The discrepancy-side critical theorem is
`TikhonovDiscrepancy.SequenceModel.critical`. The formal comparison assumes
that the predictive critical benchmark `β_P` is asymptotically equivalent to
the canonical discrepancy benchmark `β_discrep`. Under this premise, every
predictive family asymptotically optimal relative to `β_P` has the same rate
as every discrepancy-principle family `α_discrep` satisfying the scalar balance.
-/

open scoped Asymptotics

#check (_root_.TikhonovPredictiveRisk.benchmark_isEquivalent_criticalDiscrepancy :
  ∀ (b c p q σ : ℝ) (betaP alphaDiscrep : ℕ → ℝ),
    Asymptotics.IsEquivalent Filter.atTop betaP (TikhonovDiscrepancy.betaDiscrep b c p σ) →
    TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep →
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q = -1 →
    Asymptotics.IsEquivalent Filter.atTop betaP alphaDiscrep)

#check (_root_.TikhonovPredictiveRisk.benchmark_isTheta_criticalDiscrepancy :
  ∀ (b c p q σ : ℝ) (betaP alphaDiscrep : ℕ → ℝ),
    Asymptotics.IsEquivalent Filter.atTop betaP (TikhonovDiscrepancy.betaDiscrep b c p σ) →
    TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep →
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q = -1 →
    betaP =Θ[Filter.atTop] alphaDiscrep)

/- vogel | Chap07.Remark_7_28 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Remark_7_28
Optimality relative to a predictive benchmark transfers to asymptotic equivalence
with a critical discrepancy family when the two benchmarks are equivalent. -/
#check (_root_.TikhonovPredictiveRisk.isEquivalent_criticalDiscrepancy :
  ∀ (b c p q σ : ℝ) (betaP alphaP alphaDiscrep : ℕ → ℝ),
    ParameterChoice.IsAsymptoticallyOptimal alphaP betaP →
    Asymptotics.IsEquivalent Filter.atTop betaP (TikhonovDiscrepancy.betaDiscrep b c p σ) →
    TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep →
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q = -1 →
    Asymptotics.IsEquivalent Filter.atTop alphaP alphaDiscrep)

#check (_root_.TikhonovPredictiveRisk.isTheta_criticalDiscrepancy :
  ∀ (b c p q σ : ℝ) (betaP alphaP alphaDiscrep : ℕ → ℝ),
    ParameterChoice.IsAsymptoticallyOptimal alphaP betaP →
    Asymptotics.IsEquivalent Filter.atTop betaP (TikhonovDiscrepancy.betaDiscrep b c p σ) →
    TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep →
    0 < b → 0 < c → 1 < p → 1 < q → 0 < σ → p - q = -1 →
    alphaP =Θ[Filter.atTop] alphaDiscrep)
