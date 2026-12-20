/-
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.InverseProblems.ParameterChoice
public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyAsymptotics
public import Mathlib.Analysis.Asymptotics.Theta

/-!
# Critical Tikhonov predictive-risk and discrepancy comparisons

In the critical scalar spectral-balance regime, asymptotic equivalence of a predictive
benchmark to the small logarithmic-root discrepancy benchmark gives equivalence and
Θ comparisons with balanced discrepancy families. These comparisons extend to
parameter families asymptotically optimal relative to the predictive benchmark.
-/

public section

open scoped Asymptotics

namespace TikhonovPredictiveRisk

variable (b c p q σ : ℝ) (betaP alphaP alphaDiscrep : ℕ → ℝ)

/-- For positive spectral scales and noise amplitude, `p, q > 1`, and `p - q = -1`,
a predictive benchmark equivalent to the canonical discrepancy benchmark is
asymptotically equivalent to every parameter family satisfying the scalar discrepancy
balance. -/
theorem benchmark_isEquivalent_criticalDiscrepancy
    (h_betaP_discrep :
      Asymptotics.IsEquivalent Filter.atTop betaP
        (TikhonovDiscrepancy.betaDiscrep b c p σ))
    (h_balance : TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_critical : p - q = -1) :
    Asymptotics.IsEquivalent Filter.atTop betaP alphaDiscrep := by
  have h_alphaDiscrep_beta :=
    TikhonovDiscrepancy.SequenceModel.critical h_b h_c h_p h_q h_σ h_critical h_balance
  exact h_betaP_discrep.trans h_alphaDiscrep_beta.symm

/-- For positive spectral scales and noise amplitude, `p, q > 1`, and `p - q = -1`,
a predictive benchmark equivalent to the canonical discrepancy benchmark has the
same Θ rate as every parameter family satisfying the scalar discrepancy balance. -/
theorem benchmark_isTheta_criticalDiscrepancy
    (h_betaP_discrep :
      Asymptotics.IsEquivalent Filter.atTop betaP
        (TikhonovDiscrepancy.betaDiscrep b c p σ))
    (h_balance : TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_critical : p - q = -1) :
    betaP =Θ[Filter.atTop] alphaDiscrep :=
  (benchmark_isEquivalent_criticalDiscrepancy b c p q σ betaP alphaDiscrep
    h_betaP_discrep h_balance h_b h_c h_p h_q h_σ h_critical).isTheta

/-- For positive spectral scales and noise amplitude, `p, q > 1`, and `p - q = -1`,
a parameter family asymptotically optimal relative to a predictive benchmark equivalent
to the canonical discrepancy benchmark is asymptotically equivalent to every family
satisfying the scalar discrepancy balance. -/
theorem isEquivalent_criticalDiscrepancy
    (h_alphaP : ParameterChoice.IsAsymptoticallyOptimal alphaP betaP)
    (h_betaP_discrep :
      Asymptotics.IsEquivalent Filter.atTop betaP
        (TikhonovDiscrepancy.betaDiscrep b c p σ))
    (h_balance : TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_critical : p - q = -1) :
    Asymptotics.IsEquivalent Filter.atTop alphaP alphaDiscrep := by
  have h_alphaP_betaP := ParameterChoice.IsAsymptoticallyOptimal.isEquivalent h_alphaP
  have h_betaP_alphaDiscrep :=
    benchmark_isEquivalent_criticalDiscrepancy b c p q σ betaP alphaDiscrep
      h_betaP_discrep h_balance h_b h_c h_p h_q h_σ h_critical
  exact h_alphaP_betaP.trans h_betaP_alphaDiscrep

/-- For positive spectral scales and noise amplitude, `p, q > 1`, and `p - q = -1`,
a parameter family asymptotically optimal relative to a predictive benchmark equivalent
to the canonical discrepancy benchmark has the same Θ rate as every family satisfying
the scalar discrepancy balance. -/
theorem isTheta_criticalDiscrepancy
    (h_alphaP : ParameterChoice.IsAsymptoticallyOptimal alphaP betaP)
    (h_betaP_discrep :
      Asymptotics.IsEquivalent Filter.atTop betaP
        (TikhonovDiscrepancy.betaDiscrep b c p σ))
    (h_balance : TikhonovDiscrepancy.SequenceModel.HasBalance b c p q σ alphaDiscrep)
    (h_b : 0 < b) (h_c : 0 < c) (h_p : 1 < p) (h_q : 1 < q)
    (h_σ : 0 < σ) (h_critical : p - q = -1) :
    alphaP =Θ[Filter.atTop] alphaDiscrep :=
  (isEquivalent_criticalDiscrepancy b c p q σ betaP alphaP alphaDiscrep
    h_alphaP h_betaP_discrep h_balance h_b h_c h_p h_q h_σ h_critical).isTheta

end TikhonovPredictiveRisk
