/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Integration reference: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Analysis.InverseProblems.Tikhonov.DiscrepancyConstants
public import ReasLib.Analysis.SpecialFunctions.KernelMoment
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.PNat.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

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

/-- At a positive data size, a Tikhonov discrepancy parameter family gives a
nonnegative parameter that solves the normalized squared residual equation. -/
theorem IsTikhonovDiscrepancyParameterFamily.spec
    {K : ℕ → H →L[ℝ] F} {d : ℕ → F} {Rtikh : ℕ → ℝ → F →L[ℝ] H}
    {σ : ℝ} {α : ℕ → ℝ}
    (h : IsTikhonovDiscrepancyParameterFamily K d Rtikh σ α) (n : ℕ+) :
    0 ≤ α n ∧ IsTikhonovDiscrepancyParameter K d Rtikh σ n (α n) :=
  (isTikhonovDiscrepancyParameterFamily_iff K d Rtikh σ α).mp h n

/-- A discrepancy parameter family specified at each positive sample size
is eventually nonnegative along the natural numbers. -/
lemma discrepancyParameterFamily_eventually_nonneg
    {K : ℕ → H →L[ℝ] F} {d : ℕ → F} {Rtikh : ℕ → ℝ → F →L[ℝ] H}
    {σ : ℝ} {alphaDiscrep : ℕ → ℝ}
    (h_alphaDiscrep : IsTikhonovDiscrepancyParameterFamily K d Rtikh σ alphaDiscrep) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ alphaDiscrep n := by
  filter_upwards [Filter.Ici_mem_atTop 1] with n hn
  exact ((isTikhonovDiscrepancyParameterFamily_iff K d Rtikh σ alphaDiscrep).mp
    h_alphaDiscrep ⟨n, lt_of_lt_of_le Nat.zero_lt_one hn⟩).1

end DiscrepancyEquation

end TikhonovDiscrepancy
