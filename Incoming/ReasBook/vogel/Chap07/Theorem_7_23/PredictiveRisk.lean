/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.PredictiveRisk

/-!
# Predictive risk in Vogel's Theorem 7.23

The nonsaturated predictive-risk objective in formula (7.86) uses the bias
coefficient `C₁` from the kernel moment `I_{p,3}^{p - q}` and the variance
coefficient `C₂` from `I_{p,3}^p`. The source-condition objective uses the
squared source norm `‖f_true‖_{K*}^2` as the coefficient of its linear bias.
The benchmark `β_pred` has a sample-size-independent factor multiplying
`(σ² / n) ^ (p / q)`.
-/

open TikhonovPredictiveRisk

#check (_root_.TikhonovPredictiveRisk.predictiveRiskC1 : ℝ → ℝ → ℝ → ℝ → ℝ)
#check (_root_.TikhonovPredictiveRisk.predictiveRiskC2 : ℝ → ℝ → ℝ)
#check (_root_.TikhonovPredictiveRisk.objective : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → ℝ)
#check (_root_.TikhonovPredictiveRisk.sourceConditionObjective : ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → ℝ)
#check (_root_.TikhonovPredictiveRisk.betaPredConstant : ℝ → ℝ → ℝ → ℝ → ℝ)
#check (_root_.TikhonovPredictiveRisk.betaPred : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ)
#check (_root_.TikhonovPredictiveRisk.BetaPredRootEquation : ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ → Prop)

#check (_root_.TikhonovPredictiveRisk.predictiveRiskC1_def :
  ∀ (b c p q : ℝ), predictiveRiskC1 b c p q =
    b * c ^ (-(q - 1) / p) * KernelMoment.integral p 3 (p - q))

#check (_root_.TikhonovPredictiveRisk.predictiveRiskC2_def :
  ∀ (c p : ℝ), predictiveRiskC2 c p =
    c ^ (1 / p) * KernelMoment.integral p 3 p)

#check (_root_.TikhonovPredictiveRisk.objective_def :
  ∀ (b c p q σ : ℝ) (n : ℕ) (α : ℝ), objective b c p q σ n α =
    predictiveRiskC1 b c p q * α ^ ((q - 1) / p) +
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * α ^ (-(1 / p)))

#check (_root_.TikhonovPredictiveRisk.sourceConditionObjective_def :
  ∀ (sourceNormSq c p σ : ℝ) (n : ℕ) (α : ℝ), sourceConditionObjective sourceNormSq c p σ n α =
    sourceNormSq * α +
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * α ^ (-(1 / p)))

#check (_root_.TikhonovPredictiveRisk.betaPredConstant_def :
  ∀ (b c p q : ℝ), betaPredConstant b c p q =
    (predictiveRiskC2 c p / ((q - 1) * predictiveRiskC1 b c p q)) ^ (p / q))

#check (_root_.TikhonovPredictiveRisk.betaPred_def :
  ∀ (b c p q σ : ℝ) (n : ℕ), betaPred b c p q σ n =
    betaPredConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / q)))

#check (_root_.TikhonovPredictiveRisk.betaPredRootEquation_iff :
  ∀ (b c p q σ : ℝ) (n : ℕ) (α : ℝ), BetaPredRootEquation b c p q σ n α ↔
    (q - 1) * predictiveRiskC1 b c p q * α ^ (q / p) =
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)))

/- vogel | Chap07.Theorem_7_23 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_23.PredictiveRisk
The benchmark for the nonsaturated predictive-risk minimizer satisfies the
displayed root equation under the stated positivity assumptions. The proof
normalizes the real powers of the positive ratio and scale, then cancels
the denominator in the ratio defining `betaPredConstant`.
-/
#check (_root_.TikhonovPredictiveRisk.betaPred_rootEquation :
  ∀ (b c p q σ : ℝ)
    (hC1_pos : 0 < predictiveRiskC1 b c p q)
    (hC2_pos : 0 < predictiveRiskC2 c p)
    (h_p : 0 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (n : ℕ+),
    BetaPredRootEquation b c p q σ n (betaPred b c p q σ n))
