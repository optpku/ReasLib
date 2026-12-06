/-
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f40e785158f79d8f0e645890825b840af912e327:ReasBook/Books/ComputationalMethodsInverseProblems_Vogel_2002/README.md (Contributors).
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyConstants
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrepancy-principle constants

This module identifies Vogel's nonsaturated and saturated scalar coefficients
and provides their defining formulas under the names used in the benchmark.
-/

public section

noncomputable section

/- vogel | Chap07.Theorem_7_27 | ComputationalMethodsInverseProblems_Vogel_2002.Chap07.Theorem_7_27.Constants
The nonsaturated discrepancy-principle constant `C₁^discrep` uses the kernel moment
`I_{p,2}^{p - q}`.
-/
#check (_root_.TikhonovDiscrepancy.nonsaturatedConstant : (b c p q : ℝ) → ℝ)

#check (_root_.TikhonovDiscrepancy.nonsaturatedConstant_def :
  ∀ (b c p q : ℝ),
    _root_.TikhonovDiscrepancy.nonsaturatedConstant b c p q =
      (((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
          KernelMoment.integral p 2 (p - q)) *
        (c ^ (q / p) / b)) ^ (p / (p + q)))

/- The saturated discrepancy-principle constant `C₂^discrep` is parameterized by the
squared source norm `‖f_true‖_{K*}^2`. -/
#check (_root_.TikhonovDiscrepancy.saturatedConstant : (c p normKStarSq : ℝ) → ℝ)

#check (_root_.TikhonovDiscrepancy.saturatedConstant_def :
  ∀ (c p normKStarSq : ℝ),
    _root_.TikhonovDiscrepancy.saturatedConstant c p normKStarSq =
      ((c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)) /
        normKStarSq) ^ (p / (2 * p + 1)))

namespace TikhonovDiscrepancy

/-- The nonsaturated discrepancy-principle constant `C₁^discrep` from Theorem
7.27, written using the kernel moment `I_{p,2}^{p - q}`. -/
def parameterConstant1 (b c p q : ℝ) : ℝ :=
  nonsaturatedConstant b c p q

/-- The defining formula for `parameterConstant1`. -/
theorem parameterConstant1_def (b c p q : ℝ) :
    parameterConstant1 b c p q =
      (((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
          KernelMoment.integral p 2 (p - q)) *
        (c ^ (q / p) / b)) ^ (p / (p + q)) := by
  simpa only [parameterConstant1] using nonsaturatedConstant_def b c p q

/-- The saturated discrepancy-principle constant `C₂^discrep` from Theorem
7.27, parameterized by the source scalar `‖f_true‖_{K*}^2`. -/
def parameterConstant2 (c p normKStarSq : ℝ) : ℝ :=
  saturatedConstant c p normKStarSq

/-- The defining formula for `parameterConstant2`. -/
theorem parameterConstant2_def (c p normKStarSq : ℝ) :
    parameterConstant2 c p normKStarSq =
      ((c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)) /
        normKStarSq) ^ (p / (2 * p + 1)) := by
  simpa only [parameterConstant2] using saturatedConstant_def c p normKStarSq

end TikhonovDiscrepancy
