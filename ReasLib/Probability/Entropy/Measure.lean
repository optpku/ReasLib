module

public import ReasLib.Probability.Entropy
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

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
