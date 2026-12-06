/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic

/-!
# Scalar coefficients for the Tikhonov discrepancy principle

The nonsaturated coefficient uses a ratio of kernel moments and algebraic decay prefactors.
The saturated coefficient uses a kernel-moment sum and the squared adjoint source norm.
-/

public section

noncomputable section

namespace TikhonovDiscrepancy

/-- The nonsaturated Tikhonov discrepancy-principle coefficient `C₁^discrep`,
expressed using the kernel moment `I_{p,2}^{p - q}`. -/
@[expose]
def nonsaturatedConstant (b c p q : ℝ) : ℝ :=
  (((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
      KernelMoment.integral p 2 (p - q)) *
    (c ^ (q / p) / b)) ^ (p / (p + q))

/-- The nonsaturated coefficient is the kernel-moment ratio times
`c ^ (q / p) / b`, raised to the power `p / (p + q)`. -/
theorem nonsaturatedConstant_def (b c p q : ℝ) :
    nonsaturatedConstant b c p q =
      (((2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0) /
          KernelMoment.integral p 2 (p - q)) *
        (c ^ (q / p) / b)) ^ (p / (p + q)) := rfl

/-- The saturated Tikhonov discrepancy-principle coefficient `C₂^discrep`,
parameterized by the squared source norm `‖f_true‖_{K*}^2`. -/
@[expose]
def saturatedConstant (c p normKStarSq : ℝ) : ℝ :=
  ((c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)) /
    normKStarSq) ^ (p / (2 * p + 1))

/-- The saturated coefficient is the kernel-moment sum scaled by `c ^ (1 / p)`
and divided by the squared source norm, then raised to the power `p / (2 * p + 1)`. -/
theorem saturatedConstant_def (c p normKStarSq : ℝ) :
    saturatedConstant c p normKStarSq =
      ((c ^ (1 / p) * (2 * KernelMoment.integral p 2 p + KernelMoment.integral p 2 0)) /
        normKStarSq) ^ (p / (2 * p + 1)) := rfl

end TikhonovDiscrepancy
