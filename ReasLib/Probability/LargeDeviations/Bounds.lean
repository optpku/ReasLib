module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.MeasureTheory.Measure.CompleteLattice
public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Filter
public import Mathlib.MeasureTheory.Measure.Interval
public import Mathlib.MeasureTheory.Measure.Module
public import Mathlib.MeasureTheory.Measure.OuterMeasure
public import Mathlib.MeasureTheory.Measure.Sum
public import Mathlib.Order.LiminfLimsup

@[expose] public section

open Filter MeasureTheory

noncomputable section

namespace ProbabilityTheory

/-- The large-deviation upper bound for a sequence of measures on `ℝ` with speed `n` and
rate function `I`, tested on closed sets. -/
def HasLargeDeviationUpperBound (μ : ℕ+ → Measure ℝ) (I : ℝ → EReal) : Prop :=
  ∀ s : Set ℝ, IsClosed s →
    Filter.limsup (fun n : ℕ+ ↦ ENNReal.log (μ n s) / (n : EReal)) atTop ≤ -sInf (I '' s)

/-- The large-deviation lower bound for a sequence of measures on `ℝ` with speed `n` and
rate function `I`, tested on open sets. -/
def HasLargeDeviationLowerBound (μ : ℕ+ → Measure ℝ) (I : ℝ → EReal) : Prop :=
  ∀ s : Set ℝ, IsOpen s →
    -sInf (I '' s) ≤ Filter.liminf (fun n : ℕ+ ↦ ENNReal.log (μ n s) / (n : EReal)) atTop

/-- A sequence of measures on `ℝ` satisfies the large deviation principle with speed `n` and rate
function `I` if it satisfies the standard closed-set upper bound and open-set lower bound. -/
def SatisfiesLargeDeviationPrinciple (μ : ℕ+ → Measure ℝ) (I : ℝ → EReal) : Prop :=
  HasLargeDeviationUpperBound μ I ∧ HasLargeDeviationLowerBound μ I

-- Proof comment: the upper bound is exactly the first component of the defining conjunction.
/-- Extract the closed-set upper bound from a large deviation principle. -/
theorem SatisfiesLargeDeviationPrinciple.upper
    {μ : ℕ+ → Measure ℝ} {I : ℝ → EReal}
    (h : SatisfiesLargeDeviationPrinciple μ I) :
    HasLargeDeviationUpperBound μ I := by
  exact h.1

-- Proof comment: the lower bound is exactly the second component of the defining conjunction.
/-- Extract the open-set lower bound from a large deviation principle. -/
theorem SatisfiesLargeDeviationPrinciple.lower
    {μ : ℕ+ → Measure ℝ} {I : ℝ → EReal}
    (h : SatisfiesLargeDeviationPrinciple μ I) :
    HasLargeDeviationLowerBound μ I := by
  exact h.2

end ProbabilityTheory
