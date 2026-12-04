/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.PNat.Defs
public import ReasLib.Analysis.SpecialFunctions.KernelMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar Tikhonov predictive risk

The nonsaturated predictive-risk profile combines a bias term proportional to
`α ^ ((q - 1) / p)` and a variance term proportional to
`(σ² / n) * α ^ (-(1 / p))`. Kernel moments give the two coefficients.
The source-condition profile instead has bias linear in `α`, with the squared
source norm as its coefficient.

`TikhonovPredictiveRisk.betaPred` scales as `(σ² / n) ^ (p / q)`. The
module proves that it solves the predictive-risk root equation under the
positivity assumptions on the coefficients, exponents, noise and sample size.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
-/

public section

noncomputable section

namespace TikhonovPredictiveRisk

/-- The nonsaturated bias coefficient `C₁` in the scalar Tikhonov predictive-risk
profile, expressed using the kernel moment `I_{p,3}^{p - q}`. -/
@[expose]
def predictiveRiskC1 (b c p q : ℝ) : ℝ :=
  b * c ^ (-(q - 1) / p) * KernelMoment.integral p 3 (p - q)

/-- The variance coefficient `C₂` in the scalar Tikhonov predictive-risk
profile, expressed using the kernel moment `I_{p,3}^p`. -/
@[expose]
def predictiveRiskC2 (c p : ℝ) : ℝ :=
  c ^ (1 / p) * KernelMoment.integral p 3 p

/-- The nonsaturated predictive-risk objective at sample size `n`, with a
power-law bias and an inverse-power variance in the regularization parameter `α`. -/
@[expose]
def objective (b c p q σ : ℝ) : ℕ → ℝ → ℝ :=
  fun n α ↦
    predictiveRiskC1 b c p q * α ^ ((q - 1) / p) +
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * α ^ (-(1 / p))

/-- The source-condition predictive-risk objective with linear bias in `α`,
whose coefficient `sourceNormSq` is the squared source norm `‖f_true‖_{K*}^2`. -/
@[expose]
def sourceConditionObjective (sourceNormSq c p σ : ℝ) : ℕ → ℝ → ℝ :=
  fun n α ↦
    sourceNormSq * α +
      predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * α ^ (-(1 / p))

/-- The sample-size-independent coefficient multiplying `(σ² / n) ^ (p / q)`
in the root-equation benchmark `β_pred`. -/
@[expose]
def betaPredConstant (b c p q : ℝ) : ℝ :=
  (predictiveRiskC2 c p / ((q - 1) * predictiveRiskC1 b c p q)) ^ (p / q)

/-- The closed-form benchmark sequence `β_pred` for the nonsaturated
predictive-risk root equation, indexed by sample size. -/
@[expose]
def betaPred (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ betaPredConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / q))

/-- The scalar predictive-risk root equation for a candidate regularization
parameter `α` at sample size `n`. -/
def BetaPredRootEquation (b c p q σ : ℝ) (n : ℕ) (α : ℝ) : Prop :=
  (q - 1) * predictiveRiskC1 b c p q * α ^ (q / p) =
    predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ))

/-- The nonsaturated bias coefficient is the product of `b`, a power of `c`,
and the kernel moment with exponents `p` and `p - q` and denominator power three. -/
theorem predictiveRiskC1_def (b c p q : ℝ) :
    predictiveRiskC1 b c p q =
      b * c ^ (-(q - 1) / p) * KernelMoment.integral p 3 (p - q) := rfl

/-- The variance coefficient is the product of `c ^ (1 / p)` and the kernel
moment with both exponents equal to `p` and denominator power three. -/
theorem predictiveRiskC2_def (c p : ℝ) :
    predictiveRiskC2 c p =
      c ^ (1 / p) * KernelMoment.integral p 3 p := rfl

/-- At `n` and `α`, the nonsaturated objective is the sum of the power-law bias
and the inverse-power variance scaled by `σ² / n`. -/
theorem objective_def (b c p q σ : ℝ) (n : ℕ) (α : ℝ) :
    objective b c p q σ n α =
      predictiveRiskC1 b c p q * α ^ ((q - 1) / p) +
        predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * α ^ (-(1 / p)) := rfl

/-- At `n` and `α`, the source-condition objective is the sum of the linear
bias `sourceNormSq * α` and the inverse-power variance scaled by `σ² / n`. -/
theorem sourceConditionObjective_def
    (sourceNormSq c p σ : ℝ) (n : ℕ) (α : ℝ) :
    sourceConditionObjective sourceNormSq c p σ n α =
      sourceNormSq * α +
        predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) * α ^ (-(1 / p)) := rfl

/-- The benchmark coefficient is the ratio of `C₂` to `(q - 1) * C₁`, raised
to the power `p / q`. -/
theorem betaPredConstant_def (b c p q : ℝ) :
    betaPredConstant b c p q =
      (predictiveRiskC2 c p / ((q - 1) * predictiveRiskC1 b c p q)) ^ (p / q) := rfl

/-- At sample size `n`, the benchmark is its sample-size-independent
coefficient times `(σ² / n) ^ (p / q)`. -/
theorem betaPred_def (b c p q σ : ℝ) (n : ℕ) :
    betaPred b c p q σ n =
      betaPredConstant b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / q)) := rfl

/-- A candidate satisfies the root equation exactly when its `q / p` power
weighted by `(q - 1) * C₁` equals the variance coefficient times `σ² / n`. -/
theorem betaPredRootEquation_iff (b c p q σ : ℝ) (n : ℕ) (α : ℝ) :
    BetaPredRootEquation b c p q σ n α ↔
      (q - 1) * predictiveRiskC1 b c p q * α ^ (q / p) =
        predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) :=
  Iff.rfl

/-- The closed-form benchmark satisfies the predictive-risk root equation
when both coefficients are positive, `p > 0`, `q > 1`, `σ > 0`, and the
sample size is a positive natural number. -/
theorem betaPred_rootEquation
    (b c p q σ : ℝ)
    (hC1_pos : 0 < predictiveRiskC1 b c p q)
    (hC2_pos : 0 < predictiveRiskC2 c p)
    (h_p : 0 < p) (h_q : 1 < q) (h_σ : 0 < σ)
    (n : ℕ+) :
    BetaPredRootEquation b c p q σ n (betaPred b c p q σ n) := by
  have hq_pos : 0 < q := by
    linarith
  have hp_ne : p ≠ 0 := ne_of_gt h_p
  have hq_ne : q ≠ 0 := ne_of_gt hq_pos
  have hq1 : 0 < q - 1 := by
    linarith
  set ratio : ℝ :=
    predictiveRiskC2 c p / ((q - 1) * predictiveRiskC1 b c p q)
  set scale : ℝ := (σ ^ 2) / (n : ℝ)
  have hden_pos :
      0 < (q - 1) * predictiveRiskC1 b c p q := by
    exact mul_pos hq1 hC1_pos
  have hratio_pos : 0 < ratio := by
    exact div_pos hC2_pos hden_pos
  have hscale_pos : 0 < scale := by
    have hσ_sq : 0 < σ ^ 2 := by
      nlinarith [sq_pos_of_pos h_σ]
    exact div_pos hσ_sq (by exact_mod_cast n.2)
  have hexp : (p / q) * (q / p) = (1 : ℝ) := by
    field_simp [hp_ne, hq_ne]
  have hratio_cancel :
      (q - 1) * predictiveRiskC1 b c p q * ratio = predictiveRiskC2 c p := by
    dsimp [ratio]
    field_simp [hden_pos.ne']
  -- Normalize the positive closed form of `β_pred` and cancel the ratio
  -- hidden inside `betaPredConstant`.
  rw [betaPredRootEquation_iff, betaPred_def, betaPredConstant_def]
  calc
    (q - 1) * predictiveRiskC1 b c p q *
        ((ratio ^ (p / q) * scale ^ (p / q)) ^ (q / p))
        =
          (q - 1) * predictiveRiskC1 b c p q *
            ((ratio ^ (p / q)) ^ (q / p) * (scale ^ (p / q)) ^ (q / p)) := by
              congr 1
              exact
                Real.mul_rpow
                  (show 0 ≤ ratio ^ (p / q) by positivity)
                  (show 0 ≤ scale ^ (p / q) by positivity)
    _ =
          (q - 1) * predictiveRiskC1 b c p q *
            (ratio ^ ((p / q) * (q / p)) * scale ^ ((p / q) * (q / p))) := by
              congr 1
              rw [← Real.rpow_mul hratio_pos.le (p / q) (q / p)]
              rw [← Real.rpow_mul hscale_pos.le (p / q) (q / p)]
    _ = (q - 1) * predictiveRiskC1 b c p q * (ratio * scale) := by
          simp [hexp]
    _ = ((q - 1) * predictiveRiskC1 b c p q * ratio) * scale := by ring
    _ = predictiveRiskC2 c p * scale := by rw [hratio_cancel]
    _ = predictiveRiskC2 c p * ((σ ^ 2) / (n : ℝ)) := by rfl

end TikhonovPredictiveRisk
