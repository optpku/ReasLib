/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.MeasureTheory.MeasurableSpace.Defs

/-!
# Stochastic processes and sample paths

`IsStochasticProcess` expresses measurability of the random variable at
each time, for an arbitrary time index and measurable state space. Constant
families satisfy this property. Fixing a sample gives a path, whose value
at any time agrees with the corresponding process coordinate.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course* (2020), Chapter 9.
-/

public section

open MeasureTheory

universe u v w

variable {I : Type u} {Ω : Type v} [mΩ : MeasurableSpace Ω]
variable {E : Type w} [MeasurableSpace E]

/-- A stochastic process is a time-indexed family of `E`-valued random variables,
i.e. each time marginal `X t` is measurable on `Ω`. -/
@[expose]
def IsStochasticProcess (X : I → Ω → E) : Prop :=
  ∀ t, Measurable (X t)

namespace IsStochasticProcess

variable {X : I → Ω → E}

/-- Every time marginal of a stochastic process is measurable. -/
theorem measurable (hX : IsStochasticProcess X) (t : I) : Measurable (X t) :=
  hX t

end IsStochasticProcess

/-- Unfolding `IsStochasticProcess` gives the coordinatewise measurability condition. -/
theorem isStochasticProcess_iff (X : I → Ω → E) :
    IsStochasticProcess X ↔ ∀ t, Measurable (X t) :=
  Iff.rfl

/-- Constant families are stochastic processes on any time set. -/
theorem isStochasticProcess_const (x : E) :
    IsStochasticProcess (fun _ _ ↦ x : I → Ω → E) :=
  fun _ ↦ measurable_const

namespace ProbabilityTheory

/-- The full path of the process `X` through a sample point `ω`. -/
@[expose]
def processPath {I : Type u} {Ω : Type v} {E : Type w} (X : I → Ω → E) (ω : Ω) : I → E :=
  fun t ↦ X t ω

-- Proof sketch: this is immediate from the definition of `processPath` as coordinate evaluation
-- along the sample point `ω`.
/-- Evaluating `processPath X ω` at time `t` recovers `X t ω`. -/
theorem processPath_apply {I : Type u} {Ω : Type v} {E : Type w}
    (X : I → Ω → E) (ω : Ω) (t : I) :
    processPath X ω t = X t ω :=
  rfl

end ProbabilityTheory
