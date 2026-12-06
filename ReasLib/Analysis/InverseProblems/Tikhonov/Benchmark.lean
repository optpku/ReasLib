/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasLib, ReasBook, ReasBook Team, Yifan Bai, Wanli Ma, Zichen Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import ReasLib.Analysis.SpecialFunctions.KernelMoment.Basic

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
by the noise-to-sample-size ratio and the factors `b⁻¹`, `c²`, `c ^ (1 / p)`, and `p`. -/
@[expose] def criticalRootRhs (b c p σ : ℝ) (n : ℕ) : ℝ :=
  ((σ ^ 2) / (n : ℝ)) * b ^ (-1 : ℝ) * c ^ 2 * c ^ (1 / p) * p *
    KernelMoment.integral p 3 (2 * p)

/-- The nonsaturated error prefactor `C₃` combines the variance kernel moment and
the bias contribution expressed through a ratio of kernel moments. Their sum is
scaled by `c ^ (1 / p)` and `C₁ ^ (-(p + 1) / p)`. -/
@[expose] def errorConstantC3 (b c p q : ℝ) : ℝ :=
  c ^ (1 / p) * (parameterConstantC1 b c p q) ^ (-(p + 1) / p) *
    (KernelMoment.integral p 2 p + KernelMoment.integral p 3 (2 * p) *
      (KernelMoment.integral p 2 (2 * p - q) / KernelMoment.integral p 3 (2 * p - q)))

/-- The critical error prefactor `C₄` scales the sum of the kernel moments with
orders and exponents `(2, p)` and `(3, 2 * p)` by `c ^ (1 / p)`. -/
@[expose] def errorConstantC4 (c p : ℝ) : ℝ :=
  c ^ (1 / p) * (KernelMoment.integral p 2 p + KernelMoment.integral p 3 (2 * p))

/-- The squared spectral source term for the power-law model is the totalized sum
of the shifted powers `(k + 1) ^ (2 * p - q)`, scaled by `b / c²`. -/
@[expose] def scalarSourceNormSq (b c p q : ℝ) : ℝ :=
  (b / c ^ 2) * ∑' k : ℕ, ((k : ℝ) + 1) ^ (2 * p - q)

/-- The saturated error prefactor `C₅` scales the sum of two kernel moments by
`c ^ (1 / p)` and the power `-(p + 1) / p` of the parameter prefactor determined
by the squared spectral source term `sourceNormSq`. -/
@[expose] def errorConstantC5 (c p sourceNormSq : ℝ) : ℝ :=
  c ^ (1 / p) * (parameterConstantC2 c p sourceNormSq) ^ (-(p + 1) / p) *
    (KernelMoment.integral p 2 p + KernelMoment.integral p 3 (2 * p))

/-- A parameter `β` satisfies the critical root equation when its power weighted by
`-Real.log β` equals the scaled kernel moment at index `n`. -/
@[expose] def SatisfiesCriticalRootEquation (b c p σ : ℝ) (n : ℕ) (β : ℝ) : Prop :=
  -(β ^ ((3 * p + 1) / p)) * Real.log β = criticalRootRhs b c p σ n

/-- A sequence `βe` is a critical benchmark when it satisfies the logarithmic root
equation at all sufficiently large natural indices. -/
@[expose] def IsCriticalBenchmark (b c p σ : ℝ) (βe : ℕ → ℝ) : Prop :=
  ∀ᶠ n in Filter.atTop, SatisfiesCriticalRootEquation b c p σ n (βe n)

/-- The critical benchmark condition is equivalent to the logarithmic root equation
holding eventually along the supplied sequence. -/
@[simp] theorem isCriticalBenchmark_iff
    (b c p σ : ℝ) (βe : ℕ → ℝ) :
    IsCriticalBenchmark b c p σ βe ↔
      ∀ᶠ n in Filter.atTop, SatisfiesCriticalRootEquation b c p σ n (βe n) :=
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

/-- The critical error benchmark multiplies the power `-(p + 1) / p` of the
supplied parameter sequence by `C₄` and the noise-to-sample-size ratio. -/
@[expose] def criticalErrorBenchmark (c p σ : ℝ) (βe : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ errorConstantC4 c p * (σ ^ 2 / (n : ℝ)) * (βe n ^ (-(p + 1) / p))

/-- The saturated error benchmark scales `(σ² / n) ^ (2 * p / (3 * p + 1))` by
`C₅` evaluated at the squared source term for power-law decay. -/
@[expose] def saturatedErrorBenchmark (b c p q σ : ℝ) : ℕ → ℝ :=
  fun n ↦ errorConstantC5 c p (scalarSourceNormSq b c p q) *
    (((σ ^ 2) / (n : ℝ)) ^ (2 * p / (3 * p + 1)))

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

/-- At index `n`, the critical error benchmark is the power `-(p + 1) / p` of
`βe n` times the critical error prefactor and the noise-to-sample-size ratio. -/
@[simp] theorem criticalErrorBenchmark_apply
    (c p σ : ℝ) (βe : ℕ → ℝ) (n : ℕ) :
    criticalErrorBenchmark c p σ βe n =
      errorConstantC4 c p * (σ ^ 2 / (n : ℝ)) * (βe n ^ (-(p + 1) / p)) :=
  rfl

/-- At index `n`, the saturated error benchmark is the power `2 * p / (3 * p + 1)`
of the noise-to-sample-size ratio times the saturated error prefactor for the
squared source term in the power-law model. -/
@[simp] theorem saturatedErrorBenchmark_apply
    (b c p q σ : ℝ) (n : ℕ) :
    saturatedErrorBenchmark b c p q σ n =
      errorConstantC5 c p (scalarSourceNormSq b c p q) *
        (((σ ^ 2) / (n : ℝ)) ^ (2 * p / (3 * p + 1))) :=
  rfl

end TikhonovEstimation
