/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanzhi Ren
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.Probability.Process.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# Adaptedness to the top filtration

The top filtration gives every time index the full measurable space on the
sample space. A process is adapted to this filtration exactly when each of
its time coordinates is measurable.

## References

* Achim Klenke, *Probability Theory: A Comprehensive Course*, Chapter 9.
-/

public section

open MeasureTheory

universe u v w

variable {I : Type u} {Ω : Type v} [mΩ : MeasurableSpace Ω]
variable {E : Type w} [MeasurableSpace E]

variable [Preorder I]
variable {X : I → Ω → E}

/-- A stochastic process is adapted to the top filtration. -/
theorem IsStochasticProcess.adapted_top (hX : IsStochasticProcess X) :
    Adapted (⊤ : Filtration I mΩ) X := by
  intro t
  exact hX t

/-- For the top filtration, adaptedness is exactly coordinatewise measurability of the
process. -/
theorem isStochasticProcess_iff_adapted_top (X : I → Ω → E) :
    IsStochasticProcess X ↔ Adapted (⊤ : Filtration I mΩ) X := by
  constructor
  · exact IsStochasticProcess.adapted_top
  · intro hX t
    exact hX t
