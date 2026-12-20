/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Convolution
public import Mathlib.Data.PNat.Defs
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Infinite divisibility under convolution

A probability law is infinitely divisible if it has an additive
convolution root of every positive integer order. On the real line, the
Dirac measure at `x / n` is an `n`th root of the Dirac measure at `x`.
On an additive commutative monoid with measurable addition, convolution
of two infinitely divisible laws is again infinitely divisible.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 16.
-/

public section

open MeasureTheory

namespace MeasureTheory.ProbabilityMeasure

universe u

variable {E : Type u} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E]

/-- A probability law on an additive measurable space is infinitely divisible if,
for every positive integer `n`, it admits an `n`th additive convolution root. -/
class IsInfinitelyDivisible (μ : ProbabilityMeasure E) : Prop where
  /-- For each positive integer `n`, there is a probability law whose `n`th convolution power is
  `μ`. -/
  exists_root : ∀ n : ℕ+, ∃ ν : ProbabilityMeasure E, ν ^ (n : ℕ) = μ

-- For `δ_x`, take the `n`th root `δ_(x / n)`.
/-- Every Dirac probability measure on `ℝ` is infinitely divisible. -/
instance diracProba_isInfinitelyDivisible (x : ℝ) :
    IsInfinitelyDivisible (diracProba x) where
  exists_root n := by
    refine ⟨diracProba (x / (n : ℝ)), ?_⟩
    have hn : (n : ℝ) ≠ 0 := by
      exact_mod_cast n.ne_zero
    rw [diracProba_pow_eq_nsmul, nsmul_eq_mul, mul_comm _ (x / (n : ℝ)), div_mul_cancel₀ _ hn]

/-- Convolution preserves infinite divisibility over a measurable additive commutative monoid. -/
theorem IsInfinitelyDivisible.mul
    {A : Type u} [AddCommMonoid A] [MeasurableSpace A] [MeasurableAdd₂ A]
    {μ ν : ProbabilityMeasure A}
    (hμ : IsInfinitelyDivisible μ) (hν : IsInfinitelyDivisible ν) :
    IsInfinitelyDivisible (μ * ν) := by
  refine ⟨fun n ↦ ?_⟩
  obtain ⟨μroot, hμroot⟩ := hμ.exists_root n
  obtain ⟨νroot, hνroot⟩ := hν.exists_root n
  have hcomm : Commute μroot νroot := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [toMeasure_mul, toMeasure_mul, Measure.conv_comm]
  exact ⟨μroot * νroot, by rw [hcomm.mul_pow, hμroot, hνroot]⟩

/-- The convolution of two infinitely divisible probability laws is infinitely divisible. -/
instance instIsInfinitelyDivisibleMul
    {A : Type u} [AddCommMonoid A] [MeasurableSpace A] [MeasurableAdd₂ A]
    (μ ν : ProbabilityMeasure A) [hμ : IsInfinitelyDivisible μ] [hν : IsInfinitelyDivisible ν] :
    IsInfinitelyDivisible (μ * ν) :=
  hμ.mul hν

end MeasureTheory.ProbabilityMeasure
