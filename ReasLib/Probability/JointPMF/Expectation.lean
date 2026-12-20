/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yifan Bai, Wanli Ma, Zichen Wang
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.JointPMF
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Conditional expectation from a joint probability mass function

Given a joint probability mass function and a first-coordinate value of positive
mass, the conditional expectation of a function of the second coordinate is
its Bochner integral against the conditional probability mass function.
For an integrable function, this is the sum of its values weighted by the
conditional masses.

## References

* Curtis R. Vogel, *Computational Methods for Inverse Problems*, Chapter 4.
-/

public section

noncomputable section

namespace ProbabilityTheory.JointPmf

universe u v w

open MeasureTheory

variable {α : Type u} {β : Type v} {E : Type w}

/-- For a value `x` of nonzero first-marginal mass, the conditional expectation of `φ(Y)`
given `X = x` is the Bochner integral of `φ` against the conditional PMF of the second
coordinate given the first. -/
@[expose]
def condSndExpectationGivenFst
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (joint : PMF (α × β)) (φ : β → E) (x : α)
    (hx : fstMarginal joint x ≠ 0) : E :=
  ∫ y, φ y ∂(condSndGivenFst joint x hx).toMeasure

/-- If `φ` is integrable against the conditional PMF at a value `x` of nonzero
first-marginal mass, the conditional expectation of `φ(Y)` given `X = x` is the
`tsum` of `φ y` weighted by the real mass `p_{Y | X}(y | x)`. -/
theorem condSndExpectationGivenFst_eq_tsum
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (joint : PMF (α × β)) (φ : β → E) (x : α)
    (hx : fstMarginal joint x ≠ 0)
    (hφ : Integrable φ ((condSndGivenFst joint x hx).toMeasure)) :
    condSndExpectationGivenFst joint φ x hx =
      ∑' y, ((condSndGivenFst joint x hx y).toReal) • φ y := by
  -- Rewrite the conditional expectation as the integral against the conditional PMF.
  unfold condSndExpectationGivenFst
  -- Apply the standard PMF integral formula to the already-constructed conditional PMF.
  simpa using PMF.integral_eq_tsum (condSndGivenFst joint x hx) φ hφ

end ProbabilityTheory.JointPmf
