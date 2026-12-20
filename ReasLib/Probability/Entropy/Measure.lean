/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Entropy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Shannon entropy of finite discrete probability measures

`MeasureTheory.ProbabilityMeasure.shannonEntropy` takes the natural-log
entropy of the probability mass function induced by a finite discrete
probability measure. Its finite-sum formula is the negative sum of each
singleton mass times its logarithm, viewed in the extended reals.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 20.
-/

@[expose] public section

open scoped BigOperators

universe u

namespace MeasureTheory.ProbabilityMeasure

variable {E : Type u} [MeasurableSpace E] [DiscreteMeasurableSpace E]

/-- The Shannon entropy of a probability measure on a finite discrete space is the
natural-log entropy of its probability mass function. -/
noncomputable def shannonEntropy [Fintype E] (π : ProbabilityMeasure E) : EReal :=
  _root_.entropy ((π : Measure E).toPMF)

/-- On a finite discrete space, Shannon entropy is the negative real sum of the
singleton masses times their natural logarithms, viewed in `EReal`. -/
theorem shannonEntropy_eq_sum [Fintype E] (π : ProbabilityMeasure E) :
    shannonEntropy π =
      ((-∑ e : E, ((π : Measure E) ({e} : Set E)).toReal *
          Real.log (((π : Measure E) ({e} : Set E)).toReal) : ℝ) : EReal) := by
  simpa only [shannonEntropy, Measure.toPMF_apply] using
    _root_.entropy_eq_sum ((π : Measure E).toPMF)

end MeasureTheory.ProbabilityMeasure
