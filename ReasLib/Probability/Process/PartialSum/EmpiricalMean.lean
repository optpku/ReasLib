/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Map
public import ReasLib.Probability.Process.PartialSum

/-!
# Laws of empirical means

For a positive sample size `n`, the normalized partial-sum law is
the pushforward of the underlying measure by the sum of the first
`n` real observations divided by `n`. The observations are indexed
from zero.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 23.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace ProbabilityTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The law of the normalized partial sum `n⁻¹ (X₁ + ⋯ + Xₙ)` under `P`, using the first
`n` terms of the zero-based sequence `X`. -/
def normalizedPartialSumLaw (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ+) : Measure ℝ :=
  Measure.map (fun ω ↦ _root_.partialSum X (n : ℕ) ω / (n : ℝ)) P

/-- The normalized partial-sum law is the pushforward of `P` by the first `n` terms'
empirical mean. -/
theorem normalizedPartialSumLaw_eq_map (X : ℕ → Ω → ℝ) (P : Measure Ω) (n : ℕ+) :
    normalizedPartialSumLaw X P n =
      Measure.map (fun ω ↦ _root_.partialSum X (n : ℕ) ω / (n : ℝ)) P :=
  rfl

end ProbabilityTheory
