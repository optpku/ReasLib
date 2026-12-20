/-
Project repository: https://github.com/optpku/ReasLib
-/

/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Authors: Xuanzhi Ren
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Shifted sample paths

For a process `X`, shifting by `s` sends a sample to the path with value
`X (t + s)` at time `t`. The module also forms finite tuples of shifted
coordinates. Both maps are measurable for the respective product σ-algebras
when the coordinates of the original process are measurable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 17.
-/

public section

namespace ProbabilityTheory

variable {I Ω E : Type*} [Add I]

/-- The future path of `X` shifted by `s` evaluates at `t` as `X (t + s)`. -/
@[expose] def futurePath (X : I → Ω → E) (s : I) : Ω → I → E :=
  fun ω t ↦ X (t + s) ω

/-- The sample of the future path shifted by `s` at the times in a finite tuple `t`. -/
@[expose] def futurePathCoordinates {n : ℕ} (X : I → Ω → E) (s : I) (t : Fin n → I) :
    Ω → Fin n → E :=
  fun ω i ↦ X (t i + s) ω

/-- The shifted path at time `t` evaluates the process at `t + s`. -/
@[simp] lemma futurePath_eval (X : I → Ω → E) (s : I) (ω : Ω) (t : I) :
    futurePath X s ω t = X (t + s) ω := rfl

variable [MeasurableSpace Ω] [MeasurableSpace E]

/-- The future-path map of a coordinatewise measurable process is measurable. -/
lemma measurable_futurePath
    (X : I → Ω → E) (hX_meas : ∀ t, Measurable (X t)) (s : I) :
    Measurable (futurePath X s) := by
  -- Proof comment: each future coordinate is the measurable slice `X (t + s)`.
  refine Measurable.of_eval fun t ↦ ?_
  simpa [futurePath] using hX_meas (t + s)

/-- Any finite sample of the future path of a coordinatewise measurable process is measurable. -/
lemma measurable_futurePathCoordinates {n : ℕ}
    (X : I → Ω → E) (hX_meas : ∀ t, Measurable (X t)) (s : I) (t : Fin n → I) :
    Measurable (futurePathCoordinates X s t) := by
  -- Proof comment: each tuple coordinate is the measurable slice `X (t i + s)`.
  refine Measurable.of_eval fun i ↦ ?_
  simpa [futurePathCoordinates] using hX_meas (t i + s)

end ProbabilityTheory
