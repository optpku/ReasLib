/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import ReasLib.Probability.Process.PartialSum

/-!
# Measurability of partial sums

A sum uses only the increments before its final index. This applies to both
arrival times of renewal processes and filtrations of partial sums.
-/

public section

open MeasureTheory ProbabilityTheory

variable {Ω : Type*}

namespace ProbabilityTheory

/-- A finite partial sum is measurable if each increment with index less than its length
is measurable. -/
theorem measurable_partialSum_of_lt {m : MeasurableSpace Ω} (Y : ℕ → Ω → ℝ) (n : ℕ)
    (hY : ∀ i < n, Measurable[m] (Y i)) : Measurable[m] (partialSum Y n) := by
  unfold partialSum
  exact Finset.measurable_fun_sum (Finset.range n) fun i hi ↦ hY i (Finset.mem_range.mp hi)

end ProbabilityTheory

variable [MeasurableSpace Ω]

/-- Every finite partial sum of measurable real-valued increments is measurable. -/
theorem partialSum_measurable (Y : ℕ → Ω → ℝ) (hY : ∀ n, Measurable (Y n)) :
    ∀ n, Measurable (partialSum Y n) :=
  fun n ↦ measurable_partialSum_of_lt Y n fun i _ ↦ hY i
