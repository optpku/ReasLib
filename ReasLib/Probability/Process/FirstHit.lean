/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Process.HittingTime

/-!
# First-hit probabilities for a killed path

`F_A` measures the probability under the starting law `P x` that a discrete path
first enters `insert y A` at `y` in finite time, with time zero allowed. For
`y ∉ A` this is the probability of reaching `y` before `A`. For `y ∈ A` it is
the first-hit mass at `y`. The set `S_A` consists of the targets with positive
first-hit probability.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 19.
-/

public section

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace ProbabilityTheory

variable {E Ω : Type*} [MeasurableSpace Ω]

/-- The event that `X` first enters `insert y A` at `y` in finite time, possibly at time
`0`. For `y ∉ A`, this is the event `τ_y < τ_A`. For `y ∈ A`, it is finite first
entrance into `A` at `y`. -/
@[expose] def firstEntranceAtStateEvent (X : ℕ → Ω → E) (A : Set E) (y : E) : Set Ω :=
  {ω | hittingAfter X (insert y A) 0 ω < ⊤ ∧
      stoppedValue X (hittingAfter X (insert y A) 0) ω = y}

/-- The probability under `P x` of finite first entrance into `insert y A` at `y`, possibly
at time `0`. For `y ∉ A`, this is the probability of `τ_y < τ_A`. For `y ∈ A`, it is
the mass at `y` of the first-hit distribution of `A`. -/
@[expose] def F_A (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (x y : E) : ℝ :=
  (P x : Measure Ω).real (firstEntranceAtStateEvent X A y)

/-- The set `S_A x` consists of states that can be reached from `x` with positive probability
as the first point where the trajectory enters `insert y A`; in particular it contains the
boundary points of `A` that occur with positive first-hit probability. -/
@[expose] def S_A (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (x : E) : Set E :=
  {y | 0 < F_A P X A x y}

/-- Membership in `S_A x` is equivalent to strict positivity of the first-hit probability
`F_A x y`. -/
theorem mem_S_A_iff
    (P : E → ProbabilityMeasure Ω) (X : ℕ → Ω → E) (A : Set E) (x y : E) :
    y ∈ S_A P X A x ↔ 0 < F_A P X A x y :=
  Iff.rfl

end ProbabilityTheory
