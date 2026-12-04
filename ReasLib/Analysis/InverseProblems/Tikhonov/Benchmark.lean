/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReasLib.Analysis.SpecialFunctions.KernelMoment

/-!
# Tikhonov estimation benchmarks across saturation regimes

The nonsaturated and saturated parameter benchmarks are powers of the
noise variance divided by sample size, with coefficients expressed through
kernel moments and, in the saturated case, a squared source norm. The
critical parameter sequence is specified by a logarithmic root equation.
The module gives the corresponding expected squared error benchmarks for
all three regimes.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 7.
-/

public section

noncomputable section

namespace TikhonovEstimation

/-- The nonsaturated parameter prefactor `C₁` is the kernel-moment ratio weighted by
`c ^ (q / p) / b` and raised to the power `p / (p + q)`. -/
@[expose] def parameterConstantC1 (b c p q : ℝ) : ℝ :=
  ((c ^ (q / p) * KernelMoment.integral p 3 (2 * p)) /
      (b * KernelMoment.integral p 3 (2 * p - q))) ^ (p / (p + q))

/-- The nonsaturated parameter prefactor equals its closed formula in kernel moments. -/
theorem parameterConstantC1_def (b c p q : ℝ) :
    parameterConstantC1 b c p q =
      ((c ^ (q / p) * KernelMoment.integral p 3 (2 * p)) /
          (b * KernelMoment.integral p 3 (2 * p - q))) ^ (p / (p + q)) :=
  rfl

/-- The saturated parameter prefactor `C₂` raises the kernel moment scaled by
`c ^ (1 / p) / kStarKNormSq` to the power `p / (3 * p + 1)`. The input
`kStarKNormSq` represents the squared spectral source term for `K* K`. -/
@[expose] def parameterConstantC2 (c p kStarKNormSq : ℝ) : ℝ :=
  ((c ^ (1 / p) * KernelMoment.integral p 3 (2 * p)) / kStarKNormSq) ^
    (p / (3 * p + 1))

/-- The saturated parameter prefactor equals its closed formula in the kernel moment
and the squared spectral source term. -/
theorem parameterConstantC2_def (c p kStarKNormSq : ℝ) :
    parameterConstantC2 c p kStarKNormSq =
      ((c ^ (1 / p) * KernelMoment.integral p 3 (2 * p)) / kStarKNormSq) ^
        (p / (3 * p + 1)) :=
  rfl

/-- The right-hand side of the critical parameter equation is a kernel moment scaled
by the noise-to-sample-size ratio and the factors `b⁻¹`, `c²`, and `p`. -/
@[expose] def criticalRootRhs (b c p σ : ℝ) (n : ℕ) : ℝ :=
  ((σ ^ 2) / (n : ℝ)) * b ^ ((-1 : ℝ)) * c ^ 2 * p * KernelMoment.integral p 3 (2 * p)

/-- The nonsaturated error prefactor `C₃` is the kernel moment at exponent `2 * p - q`
scaled by `b * c ^ (-(q - 1) / p)`. -/
@[expose] def errorConstantC3 (b c p q : ℝ) : ℝ :=
  b * c ^ (-(q - 1) / p) * KernelMoment.integral p 2 (2 * p - q)

/-- The critical error prefactor `C₄` is the kernel moment at exponent `p` scaled by `c ^ (1 / p)`. -/
@[expose] def errorConstantC4 (c p : ℝ) : ℝ :=
  c ^ (1 / p) * KernelMoment.integral p 2 p

/-- The saturated error prefactor `C₅` is the unit normalization. -/
@[expose] def errorConstantC5 : ℝ :=
  1

/-- A parameter `β` satisfies the critical root equation when its power weighted by
`-Real.log β` equals the scaled kernel moment at index `n`. -/
@[expose] def SatisfiesCriticalRootEquation (b c p σ : ℝ) (n : ℕ) (β : ℝ) : Prop :=
  -(β ^ ((3 * p + 1) / p)) * Real.log β = criticalRootRhs b c p σ n

/-- A sequence `βe` is a critical benchmark when it satisfies the logarithmic root
equation at every natural index. -/
@[expose] def IsCriticalBenchmark (b c p σ : ℝ) (βe : ℕ → ℝ) : Prop :=
  ∀ n, SatisfiesCriticalRootEquation b c p σ n (βe n)

/-- The critical benchmark condition is equivalent to the logarithmic root equation
holding at each index of the supplied sequence. -/
@[simp] theorem isCriticalBenchmark_iff
    (b c p σ : ℝ) (βe : ℕ → ℝ) :
    IsCriticalBenchmark b c p σ βe ↔
      ∀ n, SatisfiesCriticalRootEquation b c p σ n (βe n) :=
  Iff.rfl

/-- The nonsaturated parameter benchmark scales `(σ² / n) ^ (p / (p + q))` by `C₁`. -/
@[expose] def nonsaturatedParameterBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ parameterConstantC1 b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q)))

/-- The saturated parameter benchmark scales `(σ² / n) ^ (p / (3 * p + 1))` by the
prefactor `C₂` determined by the squared spectral source term. -/
@[expose] def saturatedParameterBenchmark (c p σ kStarKNormSq : ℝ) : ℕ → ℝ :=
  fun n ↦
    parameterConstantC2 c p kStarKNormSq * (((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1)))

/-- The nonsaturated error benchmark scales `(σ² / n) ^ ((q - 1) / (p + q))` by `C₃`. -/
@[expose] def nonsaturatedErrorBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦
    errorConstantC3 b c p q * (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q)))

/-- The critical error benchmark scales the supplied critical parameter sequence
raised to the power `-p - 1` by `C₄`. -/
@[expose] def criticalErrorBenchmark (c p : ℝ) (βe : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ errorConstantC4 c p * (βe n ^ (-p - 1))

/-- The saturated error benchmark scales `(σ² / n) ^ (2 * p / (3 * p + 1))` by `C₅`. -/
@[expose] def saturatedErrorBenchmark (p σ : ℝ) : ℕ → ℝ :=
  fun n ↦ errorConstantC5 * (((σ ^ 2) / (n : ℝ)) ^ (2 * p / (3 * p + 1)))

/-- At index `n`, the nonsaturated parameter benchmark is the power `p / (p + q)`
of the noise-to-sample-size ratio times the nonsaturated parameter prefactor. -/
@[simp] theorem nonsaturatedParameterBenchmark_apply
    (b c p q σ : ℝ) (n : ℕ) :
    nonsaturatedParameterBenchmark b c p q σ n =
      parameterConstantC1 b c p q * (((σ ^ 2) / (n : ℝ)) ^ (p / (p + q))) :=
  rfl

/-- At index `n`, the saturated parameter benchmark is the power `p / (3 * p + 1)`
of the noise-to-sample-size ratio times the saturated parameter prefactor. -/
@[simp] theorem saturatedParameterBenchmark_apply
    (c p σ kStarKNormSq : ℝ) (n : ℕ) :
    saturatedParameterBenchmark c p σ kStarKNormSq n =
      parameterConstantC2 c p kStarKNormSq * (((σ ^ 2) / (n : ℝ)) ^ (p / (3 * p + 1))) :=
  rfl

/-- At index `n`, the nonsaturated error benchmark is the power `(q - 1) / (p + q)`
of the noise-to-sample-size ratio times the nonsaturated error prefactor. -/
@[simp] theorem nonsaturatedErrorBenchmark_apply
    (b c p q σ : ℝ) (n : ℕ) :
    nonsaturatedErrorBenchmark b c p q σ n =
      errorConstantC3 b c p q * (((σ ^ 2) / (n : ℝ)) ^ ((q - 1) / (p + q))) :=
  rfl

/-- At index `n`, the critical error benchmark is the power `-p - 1` of `βe n`
times the critical error prefactor. -/
@[simp] theorem criticalErrorBenchmark_apply
    (c p : ℝ) (βe : ℕ → ℝ) (n : ℕ) :
    criticalErrorBenchmark c p βe n =
      errorConstantC4 c p * (βe n ^ (-p - 1)) :=
  rfl

/-- At index `n`, the saturated error benchmark is the power `2 * p / (3 * p + 1)`
of the noise-to-sample-size ratio times the saturated error prefactor. -/
@[simp] theorem saturatedErrorBenchmark_apply
    (p σ : ℝ) (n : ℕ) :
    saturatedErrorBenchmark p σ n =
      errorConstantC5 * (((σ ^ 2) / (n : ℝ)) ^ (2 * p / (3 * p + 1))) :=
  rfl

end TikhonovEstimation
