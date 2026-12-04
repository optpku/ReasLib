/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import ReasLib.Analysis.SpecialFunctions.KernelMoment
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.PNat.Basic

/-!
# The discrepancy principle for Tikhonov regularization

At each positive data size, the discrepancy equation sets the squared residual
of the reconstructed data divided by the data size equal to the noise variance.
A discrepancy parameter family chooses a nonnegative solution at every positive
data size.

The nonsaturated coefficient uses a ratio of kernel moments and the algebraic
decay prefactors. The saturated coefficient uses a kernel-moment sum and the
squared adjoint source norm.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems* (2002), Chapter 7.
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

universe u v

section DiscrepancyEquation

variable {H : Type u} {F : Type v}
variable [NormedAddCommGroup H] [NormedSpace ℝ H]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- At a positive data size `n`, a Tikhonov parameter solves the discrepancy equation
when the squared reconstruction residual divided by `n` equals `σ ^ 2`. -/
@[expose]
def IsTikhonovDiscrepancyParameter
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (σ : ℝ) (n : ℕ+) (α : ℝ) : Prop :=
  ‖K n (Rtikh n α (d n)) - d n‖ ^ 2 / (n : ℝ) = σ ^ 2

/-- The defining characterization of `IsTikhonovDiscrepancyParameter`. -/
theorem isTikhonovDiscrepancyParameter_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (σ : ℝ) (n : ℕ+) (α : ℝ) :
    IsTikhonovDiscrepancyParameter K d Rtikh σ n α ↔
      ‖K n (Rtikh n α (d n)) - d n‖ ^ 2 / (n : ℝ) = σ ^ 2 := by
  -- The exposed owner is definitionally the displayed discrepancy equation.
  rfl

/-- A Tikhonov discrepancy parameter family is nonnegative and solves the normalized
squared residual equation at every positive data size. -/
@[expose]
def IsTikhonovDiscrepancyParameterFamily
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (σ : ℝ) (alphaDiscrep : ℕ → ℝ) : Prop :=
  ∀ n : ℕ+, 0 ≤ alphaDiscrep n ∧
    IsTikhonovDiscrepancyParameter K d Rtikh σ n (alphaDiscrep n)

/-- The defining pointwise characterization of
`IsTikhonovDiscrepancyParameterFamily`. -/
theorem isTikhonovDiscrepancyParameterFamily_iff
    (K : ℕ → H →L[ℝ] F) (d : ℕ → F)
    (Rtikh : ℕ → ℝ → F →L[ℝ] H)
    (σ : ℝ) (alphaDiscrep : ℕ → ℝ) :
    IsTikhonovDiscrepancyParameterFamily K d Rtikh σ alphaDiscrep ↔
      ∀ n : ℕ+, 0 ≤ alphaDiscrep n ∧
        IsTikhonovDiscrepancyParameter K d Rtikh σ n (alphaDiscrep n) := by
  -- The family owner is definitionally pointwise.
  rfl

end DiscrepancyEquation

end TikhonovDiscrepancy
