/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.UnitInterval

/-!
# Probabilities of indexed events

A fixed probability measure assigns each event a real probability in
`[0, 1]`. Applying this assignment to an indexed family gives a
unit-interval-valued function of the index. If the family increases
by set inclusion, its probability function is monotone.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 2.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω]

/-- The real probability of a set under a probability measure belongs to `[0, 1]`. -/
theorem measureReal_mem_unitInterval (P : Measure Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P.real s ∈ unitInterval :=
  ⟨MeasureTheory.measureReal_nonneg, MeasureTheory.measureReal_le_one⟩

/-- Under a fixed probability measure `P`, an indexed family of events `E` gives a function
from the index type to `[0, 1]` by taking the real probability of `E i` at each index `i`. -/
noncomputable def eventFamilyProbability (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ι → Set Ω) : ι → unitInterval :=
  fun i ↦ ⟨P.real (E i), measureReal_mem_unitInterval P (E i)⟩

/-- At index `i`, the event-family probability is the real probability of `E i` together
with its bounds in `[0, 1]`. -/
theorem eventFamilyProbability_apply (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ι → Set Ω) (i : ι) :
    eventFamilyProbability P E i = ⟨P.real (E i), measureReal_mem_unitInterval P (E i)⟩ :=
  rfl

/-- If an event family `E` on a preorder is increasing under set inclusion, its probabilities
under a fixed probability measure `P` are increasing in the order on `[0, 1]`. -/
theorem eventFamilyProbability_monotone [Preorder ι] (P : Measure Ω) [IsProbabilityMeasure P]
    (E : ι → Set Ω) (hmono : Monotone E) : Monotone (eventFamilyProbability P E) := by
  intro i j hij
  show P.real (E i) ≤ P.real (E j)
  exact MeasureTheory.measureReal_mono (hmono hij)

end ProbabilityTheory
