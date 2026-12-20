/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.InfiniteDivisibility
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Infinite divisibility of real Gaussian laws

For each positive integer `n`, the Gaussian law with mean `m / n` and variance
`σ² / n` has `n`-fold convolution equal to the Gaussian with mean `m` and
variance `σ²`. The proof uses additivity of both parameters under convolution
and applies also to variance zero.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory NNReal

noncomputable section

namespace MeasureTheory.ProbabilityMeasure

/-- Along an additive orbit, repeated convolution with the root law
recovers the successive parameter multiples. -/
private theorem convolutionPower_succ_eq_of_additiveOrbit
    {E α : Type*} [AddMonoid E] [MeasurableSpace E] [MeasurableAdd₂ E] [AddMonoid α]
    (ν : α → ProbabilityMeasure E) (a : α)
    (hstep : ∀ k : ℕ,
      (((ν (((k + 1 : ℕ) • a)) : ProbabilityMeasure E) : Measure E) ∗ (ν a : Measure E) =
        (ν (((k + 2 : ℕ) • a)) : Measure E))) :
    ∀ k : ℕ, (ν a) ^ (k + 1) = ν (((k + 1 : ℕ) • a))
  | 0 => by
      -- Proof comment: the first convolution power is the root law itself.
      simp
  | k + 1 => by
      -- Proof comment: add one more convolution factor and use the additive-orbit recursion.
      rw [pow_succ, convolutionPower_succ_eq_of_additiveOrbit ν a hstep k]
      exact ProbabilityMeasure.toMeasure_injective (hstep k)

/-- Every real Gaussian law is infinitely divisible, with roots obtained by dividing both the
mean and the variance by the positive convolution order. -/
instance gaussianReal_infinitelyDivisible (m : ℝ) (σ2 : NNReal) :
    IsInfinitelyDivisible
      (⟨gaussianReal m σ2, inferInstance⟩ : ProbabilityMeasure ℝ) := by
  refine ⟨fun n ↦ ?_⟩
  let gaussianLaw : ℝ × NNReal → ProbabilityMeasure ℝ :=
    fun p ↦ ⟨gaussianReal p.1 p.2, inferInstance⟩
  refine ⟨gaussianLaw (m / (n : ℝ), σ2 / (n : NNReal)), ?_⟩
  change gaussianLaw (m / (n : ℝ), σ2 / (n : NNReal)) ^ (n : ℕ) = gaussianLaw (m, σ2)
  have hpow :=
    convolutionPower_succ_eq_of_additiveOrbit
      (ν := gaussianLaw) (a := (m / (n : ℝ), σ2 / (n : NNReal)))
      (hstep := by
        intro k
        -- Proof comment: Gaussian convolution adds the mean and variance parameters.
        rw [succ_nsmul (n := k + 1)]
        simp [gaussianLaw, ProbabilityTheory.gaussianReal_conv_gaussianReal])
      n.natPred
  have hnR : (n : ℝ) ≠ 0 := by
    exact_mod_cast n.ne_zero
  have hnNN : (n : NNReal) ≠ 0 := by
    exact_mod_cast n.ne_zero
  rw [n.natPred_add_one] at hpow
  calc
    gaussianLaw (m / (n : ℝ), σ2 / (n : NNReal)) ^ (n : ℕ)
        = gaussianLaw ((n : ℕ) • (m / (n : ℝ), σ2 / (n : NNReal))) := by
            simpa using hpow
    _ = gaussianLaw (m, σ2) := by
          congr 1
          apply Prod.ext
          · -- Summing the root means recovers the original mean.
            change (n : ℕ) • (m / (n : ℝ)) = m
            rw [nsmul_eq_mul]
            change (n : ℝ) * (m / (n : ℝ)) = m
            rw [mul_comm, div_mul_cancel₀ _ hnR]
          · -- Summing the root variances recovers the original variance.
            change (n : ℕ) • (σ2 / (n : NNReal)) = σ2
            rw [nsmul_eq_mul]
            change (n : NNReal) * (σ2 / (n : NNReal)) = σ2
            rw [mul_comm, div_mul_cancel₀ _ hnNN]

end MeasureTheory.ProbabilityMeasure
