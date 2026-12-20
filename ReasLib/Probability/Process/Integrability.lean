/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-!
# Integrability of real-valued processes

A real-valued process is integrable under `μ` when `X t` is integrable under
`μ` at every time `t`. Square integrability requires `X t` to belong to `L²(μ)`
at each time. The module provides the defining equivalences and lemmas to
extract the corresponding condition for a fixed time.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

universe u v

variable {I : Type u} {Ω : Type v} [MeasurableSpace Ω]

/-- A real-valued process is integrable if each time
marginal is integrable. -/
@[expose] def IsIntegrableProcess (X : I → Ω → ℝ) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ t, Integrable (X t) μ

namespace IsIntegrableProcess

variable {X : I → Ω → ℝ} {μ : Measure Ω}

/-- Every time marginal of an integrable real-valued process is integrable. -/
theorem integrable (hX : IsIntegrableProcess X μ) (t : I) :
    Integrable (X t) μ :=
  hX t

end IsIntegrableProcess

/-- The defining condition for an integrable real-valued process is integrability of every time
marginal. -/
theorem isIntegrableProcess_iff (X : I → Ω → ℝ) (μ : Measure Ω := by volume_tac) :
    IsIntegrableProcess X μ ↔ ∀ t, Integrable (X t) μ :=
  Iff.rfl

/-- A real-valued process is square integrable
if each time marginal belongs to `L²`. -/
@[expose] def IsSquareIntegrableProcess (X : I → Ω → ℝ) (μ : Measure Ω := by volume_tac) : Prop :=
  ∀ t, MemLp (X t) 2 μ

namespace IsSquareIntegrableProcess

variable {X : I → Ω → ℝ} {μ : Measure Ω}

/-- Every time marginal of a square-integrable real-valued process belongs to `L²`. -/
theorem memLp (hX : IsSquareIntegrableProcess X μ) (t : I) :
    MemLp (X t) 2 μ :=
  hX t

end IsSquareIntegrableProcess

/-- The defining condition for a square-integrable real-valued process is the `L²` condition on
each time marginal. -/
theorem isSquareIntegrableProcess_iff (X : I → Ω → ℝ) (μ : Measure Ω := by volume_tac) :
    IsSquareIntegrableProcess X μ ↔ ∀ t, MemLp (X t) 2 μ :=
  Iff.rfl

end ProbabilityTheory
